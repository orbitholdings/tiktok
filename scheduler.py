#!/usr/bin/env python3
"""TikTok scheduler: reads a Google Sheet and keeps every Buffer channel's queue topped up.

Run:    python scheduler.py          (normal run, every 5 min from GitHub Actions)
Setup:  python scheduler.py setup    (prints your Buffer channel IDs)
Test:   DRY_RUN=1 python scheduler.py
"""
import base64, csv, hashlib, io, json, os, re, shutil, sys, tempfile, time, uuid
import urllib.error, urllib.request
from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo

HERE = os.path.dirname(os.path.abspath(__file__))
API_URL = os.environ.get("BUFFER_API_URL", "https://api.buffer.com")
UPLOAD_URL = os.environ.get("BUFFER_UPLOAD_URL", "https://uploads.buffer.com")
ZERNIO_URL = os.environ.get("ZERNIO_API_URL", "https://zernio.com/api/v1")
CTYPES = {"png": "image/png", "jpg": "image/jpeg", "webp": "image/webp", "gif": "image/gif",
          "mp4": "video/mp4", "mov": "video/quicktime", "webm": "video/webm", "avi": "video/x-msvideo"}
TZ = ZoneInfo(os.environ.get("TIMEZONE", "Africa/Cairo"))
MIN_LEAD = timedelta(minutes=int(os.environ.get("MIN_LEAD_MINUTES", "3")))
MAX_LATE = timedelta(minutes=int(os.environ.get("MAX_LATE_MINUTES", "120")))
STATE_FILE = os.environ.get("STATE_FILE", os.path.join(HERE, "state.json"))
CONFIG_FILE = os.environ.get("CONFIG_FILE", os.path.join(HERE, "accounts.json"))
DRY = os.environ.get("DRY_RUN") == "1"
MAX_ATTEMPTS = 3
UA = "tiktok-scheduler/1.0"
VIDEO_EXT = {"mp4", "mov", "m4v", "avi", "webm"}
LIMIT_WORDS = ("limit", "maximum", "too many", "quota", "queue is full")


def secret(name):
    """Read a secret from its own env var, or from the ALL_SECRETS json GitHub passes in."""
    v = os.environ.get(name, "").strip()
    if v:
        return v
    try:
        return str(json.loads(os.environ.get("ALL_SECRETS") or "{}").get(name, "")).strip()
    except ValueError:
        return ""


class ApiError(Exception):
    def __init__(self, msg, limit=False):
        super().__init__(msg)
        self.limit = limit


class SheetError(Exception):
    pass


class RateLimited(Exception):
    pass


def log(*a):
    print(*a, flush=True)


def http(method, url, headers=None, data=None, timeout=120):
    h = {"User-Agent": UA}
    h.update(headers or {})
    req = urllib.request.Request(url, data=data, method=method, headers=h)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return (getattr(r, "status", None) or 200), {k.lower(): v for k, v in r.headers.items()}, r.read()
    except urllib.error.HTTPError as e:
        return e.code, {k.lower(): v for k, v in e.headers.items()}, e.read()


def gql(key, query):
    st, h, b = http("POST", API_URL, {"Authorization": f"Bearer {key}", "Content-Type": "application/json"},
                    json.dumps({"query": query}).encode())
    if st == 429:
        raise RateLimited(h.get("retry-after", "?"))
    try:
        j = json.loads(b)
    except ValueError:
        raise ApiError(f"HTTP {st}: {b[:200]!r}")
    if j.get("errors"):
        msg = "; ".join(e.get("message", "?") for e in j["errors"])
        if any(e.get("extensions", {}).get("code") == "RATE_LIMIT_EXCEEDED" for e in j["errors"]):
            raise RateLimited(msg)
        raise ApiError(msg)
    return j["data"]


# ---------- sheet ----------
ALIASES = {
    "account": ("account", "acc", "حساب", "الحساب"),
    "time": ("time", "date", "datetime", "post_time", "schedule", "ميعاد", "الميعاد", "الوقت"),
    "video": ("video", "video_url", "url", "link", "رابط", "الفيديو"),
    "description": ("description", "caption", "text", "desc", "الوصف"),
}
TIME_FORMATS = ["%Y-%m-%d %H:%M", "%Y-%m-%d %H:%M:%S", "%Y-%m-%dT%H:%M", "%Y-%m-%dT%H:%M:%S",
                "%Y/%m/%d %H:%M", "%Y/%m/%d %H:%M:%S", "%d/%m/%Y %H:%M", "%d/%m/%Y %H:%M:%S",
                "%m/%d/%Y %H:%M", "%m/%d/%Y %H:%M:%S"]


def normalize_sheet_url(u):
    m = re.search(r"docs\.google\.com/spreadsheets/d/([\w-]+)", u)
    if m and "/pub" not in u and "output=csv" not in u and "format=csv" not in u:
        g = re.search(r"gid=(\d+)", u)
        base = f"https://docs.google.com/spreadsheets/d/{m.group(1)}/export?format=csv"
        return base + (f"&gid={g.group(1)}" if g else "")
    return u


def direct_video_url(u):
    u = u.strip()
    m = re.search(r"drive\.google\.com/file/d/([\w-]+)", u) or re.search(r"drive\.google\.com/.*[?&]id=([\w-]+)", u)
    if m:
        return f"https://drive.usercontent.google.com/download?id={m.group(1)}&export=download&confirm=t"
    if "dropbox.com" in u:
        u = re.sub(r"[?&]dl=0", "", u)
        return u + ("&" if "?" in u else "?") + "dl=1"
    return u


def parse_time(s):
    s = s.strip()
    for f in TIME_FORMATS:
        try:
            return datetime.strptime(s, f).replace(tzinfo=TZ).astimezone(timezone.utc)
        except ValueError:
            pass
    return None


def load_rows(url, account=None):
    """Read one sheet. With account=<label> the sheet belongs to that account and needs no account column."""
    try:
        st, _, body = http("GET", normalize_sheet_url(url))
    except (urllib.error.URLError, OSError) as e:
        raise SheetError(f"could not reach the sheet ({e})")
    if st != 200:
        raise SheetError(f"could not read the sheet (HTTP {st}). Share it as 'Anyone with the link can view'.")
    text = body.decode("utf-8-sig")
    if text.lstrip().lower().startswith("<!doctype html") or "<html" in text[:200].lower():
        raise SheetError("the link returned a web page, not data. Share the sheet as 'Anyone with the link can view'.")
    reader = csv.reader(io.StringIO(text))
    header = [h.strip().lower() for h in next(reader, [])]
    idx = {}
    for field, names in ALIASES.items():
        for n in names:
            if n in header:
                idx[field] = header.index(n)
                break
    need = [f for f in ALIASES if f != "account"] if account else list(ALIASES)
    missing = [f for f in need if f not in idx]
    if missing:
        raise SheetError(f"sheet is missing columns: {missing}. Needed: {', '.join(need)}")
    idx.setdefault("account", 10**6)
    rows = []
    for n, r in enumerate(reader, start=2):
        if not any(c.strip() for c in r):
            continue
        get = lambda f: r[idx[f]].strip() if idx[f] < len(r) else ""
        due = parse_time(get("time"))
        if not (account or get("account")) or not get("video"):
            log(f"row {n}: skipped (account or video empty)")
            continue
        if due is None:
            log(f"row {n}: skipped, cannot read time '{get('time')}' (use 2026-12-15 18:30)")
            continue
        acc = account or get("account")
        media = [direct_video_url(x) for x in re.split(r"[\s|]+", get("video")) if x]
        vid = " ".join(media)
        key = hashlib.sha1(f"{acc.lower()}|{due.isoformat()}|{vid}".encode()).hexdigest()[:16]
        rows.append({"key": key, "account": acc, "due": due, "media": media, "video": vid,
                     "text": get("description"), "row": n, "raw_time": get("time"), "raw_video": get("video"),
                     "sheet": url})
    return rows


# ---------- buffer ----------
_org_cache = {}


def org_id(acc, key):
    if acc.get("organization_id"):
        return acc["organization_id"]
    if key not in _org_cache:
        _org_cache[key] = gql(key, "query { account { organizations { id } } }")["account"]["organizations"][0]["id"]
    return _org_cache[key]


def wait_ready(key, org, asset_id):
    for delay in (0, 5, 10, 20, 40, 60, 60):
        time.sleep(delay)
        d = gql(key, f'query {{ assets(input: {{ organizationId: {json.dumps(org)}, ids: [{json.dumps(asset_id)}] }}) '
                     f'{{ edges {{ node {{ id status }} }} }} }}')
        edges = d["assets"]["edges"]
        status = edges[0]["node"]["status"] if edges else "missing"
        if status == "ready":
            return
        if status in ("failed", "missing"):
            raise ApiError(f"asset {status}")
    raise ApiError("video still processing, will retry next run")


def upload_file_fallback(key, org, url, name):
    tmp = tempfile.NamedTemporaryFile(delete=False, suffix=".mp4")
    try:
        req = urllib.request.Request(url, headers={"User-Agent": UA})
        with urllib.request.urlopen(req, timeout=300) as r:
            if "text/html" in r.headers.get("Content-Type", ""):
                raise ApiError("video link opens a web page, not a file (set sharing to 'Anyone with the link')")
            shutil.copyfileobj(r, tmp, 1 << 20)
        tmp.close()
        size = os.path.getsize(tmp.name)
        if size > 100 * 1024 * 1024:
            raise ApiError("video is over 100 MB, compress it")
        b64 = lambda s: base64.b64encode(s.encode()).decode()
        with open(tmp.name, "rb") as f:
            st, _, body = http("POST", f"{UPLOAD_URL}/uploads", {
                "Authorization": f"Bearer {key}", "Tus-Resumable": "1.0.0",
                "Content-Type": "application/offset+octet-stream", "Upload-Length": str(size),
                "Content-Length": str(size),
                "Upload-Metadata": f"filename {b64(name)},organizationId {b64(org)}"}, f, timeout=600)
        if st == 429:
            raise RateLimited("upload")
        if st not in (200, 201):
            raise ApiError(f"file upload failed HTTP {st}: {body[:200]!r}")
        return json.loads(body)
    finally:
        os.unlink(tmp.name)


def sniff_kind(url):
    """Look at the first bytes of the file to know if it is an image or a video."""
    try:
        req = urllib.request.Request(url, headers={"User-Agent": UA})
        with urllib.request.urlopen(req, timeout=60) as r:
            head = r.read(4096)
            ctype = r.headers.get("Content-Type", "")
    except urllib.error.HTTPError as e:
        raise ApiError(f"cannot open the link (HTTP {e.code}), check sharing = Anyone with the link")
    return sniff_bytes(head, ctype)


def sniff_bytes(head, ctype=""):
    if head[:4] == b"\x89PNG":
        return "image", "png"
    if head[:3] == b"\xff\xd8\xff":
        return "image", "jpg"
    if head[:4] == b"RIFF" and head[8:12] == b"WEBP":
        return "image", "webp"
    if head[:3] == b"GIF":
        return "image", "gif"
    if head[4:8] == b"ftyp":
        return "video", ("mov" if head[8:12] == b"qt  " else "mp4")
    if head[:4] == b"\x1aE\xdf\xa3":
        return "video", "webm"
    if head[:4] == b"RIFF" and head[8:12] == b"AVI ":
        return "video", "avi"
    if b"<html" in head.lower() or b"<!doctype" in head.lower() or "text/html" in ctype:
        raise ApiError("link opens a web page, not a file (sharing must be Anyone with the link)")
    raise ApiError("unknown file type (use mp4, mov, png, jpg or webp)")


def upload_asset(acc, key, video_url, name_key, ext):
    org = org_id(acc, key)
    name = f"{name_key}.{ext}"
    st, _, body = http("POST", f"{UPLOAD_URL}/uploads/url", {
        "Authorization": f"Bearer {key}", "Content-Type": "application/json", "Prefer": "wait=60"},
        json.dumps({"url": video_url, "metadata": {"name": name, "organizationId": org}}).encode(), timeout=150)
    if st == 429:
        raise RateLimited("upload")
    if st in (200, 201, 202):
        asset = json.loads(body)
    elif st in (400, 422, 502, 504):
        log("   Buffer could not fetch the link, downloading the file myself...")
        asset = upload_file_fallback(key, org, video_url, name)
    else:
        raise ApiError(f"upload HTTP {st}: {body[:200]!r}")
    return org, asset


def create_post(key, channel_id, text, assets, due, sched):
    items = ", ".join("{ %s: { id: %s } }" % (a["kind"], json.dumps(a["id"])) for a in assets)
    q = ("mutation { createPost(input: { text: %s, channelId: %s, schedulingType: %s, mode: customScheduled, "
         "dueAt: %s, assets: [%s] }) { __typename ... on PostActionSuccess { post { id dueAt } } "
         "... on MutationError { message } } }") % (
        json.dumps(text, ensure_ascii=False), json.dumps(channel_id), sched,
        json.dumps(due.strftime("%Y-%m-%dT%H:%M:%S.000Z")), items)
    r = gql(key, q)["createPost"]
    if "post" in r:
        return r["post"]["id"]
    msg = r.get("message") or r.get("__typename", "unknown error")
    raise ApiError(msg, limit=any(w in msg.lower() for w in LIMIT_WORDS))


# ---------- main ----------
def download_media(url):
    """Download a link to a temp file; returns (path, kind, ext)."""
    tmp = tempfile.NamedTemporaryFile(delete=False)
    try:
        req = urllib.request.Request(url, headers={"User-Agent": UA})
        with urllib.request.urlopen(req, timeout=300) as r:
            ctype = r.headers.get("Content-Type", "")
            shutil.copyfileobj(r, tmp, 1 << 20)
        tmp.close()
        with open(tmp.name, "rb") as f:
            kind, ext = sniff_bytes(f.read(4096), ctype)
        return tmp.name, kind, ext
    except urllib.error.HTTPError as e:
        tmp.close()
        os.unlink(tmp.name)
        raise ApiError(f"cannot open the link (HTTP {e.code}), check sharing = Anyone with the link")
    except Exception:
        tmp.close()
        os.unlink(tmp.name)
        raise


def zernio_api(key, method, path, body=None, headers=None):
    h = {"Authorization": f"Bearer {key}", "Content-Type": "application/json"}
    h.update(headers or {})
    st, hd, b = http(method, f"{ZERNIO_URL}{path}", h, json.dumps(body).encode() if body is not None else None)
    if st == 429:
        raise RateLimited(hd.get("retry-after", "?"))
    try:
        j = json.loads(b) if b else {}
    except ValueError:
        j = {"raw": b[:200].decode("utf-8", "replace")}
    return st, j


def zernio_err(j):
    return str(j.get("error") or j.get("message") or j)[:250]


def zernio_upload(key, path, name, ext):
    ctype = CTYPES[ext]
    st, j = zernio_api(key, "POST", "/media/presign", {"filename": name, "contentType": ctype})
    if st not in (200, 201) or "uploadUrl" not in j:
        raise ApiError(f"upload prepare failed (HTTP {st}): {zernio_err(j)}")
    size = os.path.getsize(path)
    with open(path, "rb") as f:
        st2, _, b2 = http("PUT", j["uploadUrl"], {"Content-Type": ctype, "Content-Length": str(size)}, f, timeout=600)
    if st2 not in (200, 201, 204):
        raise ApiError(f"file upload failed (HTTP {st2}): {b2[:150]!r}")
    return j["publicUrl"]


def schedule_zernio(acc, key, r, due, ent):
    if not ent.get("media"):
        got = []
        try:
            for u in r["media"]:
                got.append(download_media(u))
            if any(k == "video" for _, k, _ in got) and len(got) > 1:
                raise ApiError("a post can be one video or several images, not a mix")
            ent["media"] = [{"type": kind, "url": zernio_upload(key, p, f"{r['key']}-{i}.{ext}", ext)}
                            for i, (p, kind, ext) in enumerate(got)]
        finally:
            for p, _, _ in got:
                os.unlink(p)
    is_video = ent["media"][0]["type"] == "video"
    data = {"privacyLevel": acc.get("privacy_level", "PUBLIC_TO_EVERYONE"), "allowComment": True,
            "contentPreviewConfirmed": True, "expressConsentGiven": True}
    if is_video:
        data.update(allowDuet=True, allowStitch=True)
    elif acc.get("auto_add_music", True):
        data["autoAddMusic"] = True
    base = {"content": r["text"], "mediaItems": ent["media"],
            "scheduledFor": due.strftime("%Y-%m-%dT%H:%M:%SZ")}
    hdr = {"Idempotency-Key": str(uuid.uuid5(uuid.NAMESPACE_URL, "tiktok-scheduler/" + r["key"]))}
    variants = (
        {**base, "platforms": [{"platform": "tiktok", "accountId": acc["channel_id"], "platformSpecificData": data}]},
        {**base, "platforms": [{"platform": "tiktok", "accountId": acc["channel_id"]}],
         "tiktokSettings": {re.sub(r"([A-Z])", lambda m: "_" + m.group(1).lower(), k): v for k, v in data.items()}},
    )
    for i, body in enumerate(variants):
        st, j = zernio_api(key, "POST", "/posts", body, hdr)
        if st in (200, 201, 207):
            post = j.get("post") or {}
            if post.get("status") == "failed":
                raise ApiError("Zernio could not publish: " + json.dumps(post.get("platforms", post))[:250])
            time.sleep(2)  # stay under Zernio's request limit
            return post.get("_id") or post.get("id") or "ok"
        if st != 400 or i == len(variants) - 1:
            raise ApiError(f"Zernio HTTP {st}: {zernio_err(j)}")


def schedule_buffer(acc, key, r, due, ent):
    org = org_id(acc, key)
    if not ent.get("assets"):
        kinds = [sniff_kind(u) for u in r["media"]]
        if any(k == "video" for k, _ in kinds) and len(kinds) > 1:
            raise ApiError("a post can be one video or several images, not a mix")
        ent["assets"] = []
        for i, (u, (kind, ext)) in enumerate(zip(r["media"], kinds)):
            org, asset = upload_asset(acc, key, u, f"{r['key']}-{i}", ext)
            ent["assets"].append({"id": asset["id"], "kind": kind, "ready": asset.get("status") == "ready"})
    for a in ent["assets"]:
        if not a["ready"]:
            wait_ready(key, org, a["id"])
            a["ready"] = True
    return create_post(key, acc["channel_id"], r["text"], ent["assets"], due, acc.get("scheduling_type", "automatic"))


def load_config():
    with open(CONFIG_FILE, encoding="utf-8") as f:
        accounts = json.load(f)["accounts"]
    ok = []
    for a in accounts:
        key = secret(a.get("key_env", ""))
        if not key:
            log(f"[{a.get('label')}] skipped: secret {a.get('key_env')} is empty")
        elif not a.get("channel_id") or str(a["channel_id"]).startswith("PASTE"):
            log(f"[{a.get('label')}] skipped: channel_id not filled in accounts.json (run the 'setup' command)")
        else:
            a["_key"] = key
            ok.append(a)
    return ok


def setup():
    with open(CONFIG_FILE, encoding="utf-8") as f:
        provs = {a["key_env"]: a.get("provider", "buffer") for a in json.load(f)["accounts"]}
    for n in range(1, 5):
        for prefix, prov in (("BUFFER_KEY_", "buffer"), ("ZERNIO_KEY_", "zernio")):
            if secret(prefix + str(n)):
                provs.setdefault(prefix + str(n), prov)
    for env in sorted(provs):
        key = secret(env)
        log(f"\n=== {env} ({provs[env]}) ===")
        if not key:
            log("empty secret, skipped")
            continue
        if provs[env] == "zernio":
            st, j = zernio_api(key, "GET", "/accounts")
            if st != 200:
                log(f"error HTTP {st}: {zernio_err(j)}")
                continue
            items = j.get("accounts", j) if isinstance(j, dict) else j
            for a in items:
                log(f"  channel_id: {a.get('_id') or a.get('id')}   service: {a.get('platform')}   "
                    f"name: {a.get('username') or a.get('displayName') or a.get('name') or ''}")
            continue
        try:
            orgs = gql(key, "query { account { organizations { id } } }")["account"]["organizations"]
            for o in orgs:
                log(f"organization_id: {o['id']}")
                try:
                    chans = gql(key, f'query {{ channels(input: {{ organizationId: "{o["id"]}" }}) {{ id service type name }} }}')["channels"]
                except ApiError:
                    chans = gql(key, f'query {{ channels(input: {{ organizationId: "{o["id"]}" }}) {{ id service type }} }}')["channels"]
                for c in chans:
                    log(f"  channel_id: {c['id']}   service: {c.get('service')}   name: {c.get('name', '')}")
        except (ApiError, RateLimited) as e:
            log(f"error: {e}")


def delete_buffer_post(key, post_id):
    d = gql(key, 'mutation { deletePost(input: { id: %s }) { __typename ... on DeletePostSuccess { id } '
                 '... on VoidMutationError { message } } }' % json.dumps(post_id))
    res = d["deletePost"]
    if res.get("__typename") != "DeletePostSuccess":
        raise ApiError(f"{res.get('__typename')}: {res.get('message', '')}")


def migrate_from_buffer(state, accounts, now):
    """Accounts switched to Zernio: remove their still-waiting Buffer posts so Zernio takes over (no double posting)."""
    moved = {a["label"] for a in accounts if a.get("provider") == "zernio"}
    keys = [secret(f"BUFFER_KEY_{i}") for i in range(1, 5)]
    keys = [k for k in keys if k]
    changed, reasons, failed = False, set(), 0
    for k, st in list(state.items()):
        if st.get("account") not in moved or st.get("provider", "buffer") != "buffer":
            continue
        if st.get("status") != "scheduled" or datetime.fromisoformat(st["due"]) <= now:
            continue
        if DRY:
            log(f"   DRY: would delete Buffer post for {st['account']} due {st['due']}")
            continue
        for key in keys:
            try:
                delete_buffer_post(key, st["post"])
                del state[k]
                changed = True
                log(f"   removed old Buffer post for {st['account']} ({st['due'][:16]} UTC), Zernio will repost it")
                break
            except RateLimited:
                log("   Buffer rate limit while removing old posts, will continue next run")
                return changed
            except ApiError as e:
                reasons.add(str(e)[:200])
        else:
            failed += 1
    if failed:
        log(f"   could not remove {failed} old Buffer posts (they stay on Buffer and will still publish). Reason: "
            + " | ".join(sorted(reasons) or ["no Buffer key found in secrets"]))
    return changed


def gather_rows(accts):
    """Rows from each account's own sheet (sheet_env) plus the shared SHEET_URL for the other accounts."""
    rows, errors, own = [], [], set()
    for a in accts:
        url = secret(a["sheet_env"]) if a.get("sheet_env") else ""
        if url:
            own.add(a["label"].lower())
            try:
                rows += load_rows(url, a["label"])
            except SheetError as e:
                errors.append(f"[{a['label']}] {e}")
    shared = secret("SHEET_URL")
    if shared:
        try:
            rows += [r for r in load_rows(shared) if r["account"].lower() not in own]
        except SheetError as e:
            errors.append(f"[shared sheet] {e}")
    elif not own:
        errors.append("no sheet found: add the SHEET_URL secret or one sheet secret per account")
    return rows, errors


def check():
    """Validate the sheets without scheduling anything."""
    with open(CONFIG_FILE, encoding="utf-8") as f:
        cfg = json.load(f)["accounts"]
    labels = {a["label"].lower(): a["label"] for a in cfg}
    rows, errors = gather_rows(cfg)
    now = datetime.now(timezone.utc)
    problems = len(errors)
    for e in errors:
        log("PROBLEM " + e)
    seen = set()
    per = {}
    for r in rows:
        bad = []
        if r["account"].lower() not in labels:
            bad.append(f"account '{r['account']}' is not in accounts.json (known: {', '.join(labels.values())})")
        if r["due"] < now - MAX_LATE:
            bad.append("time is in the past")
        if not r["media"] or not all(m.startswith("http") for m in r["media"]):
            bad.append("video/image is not a link")
        if len(r["text"]) > 2200:
            bad.append("description is longer than 2200 characters")
        dup = (r["account"].lower(), r["due"])
        if dup in seen:
            bad.append("same account and same time appears twice")
        seen.add(dup)
        per.setdefault(r["account"].lower(), []).append(r)
        if bad:
            problems += 1
            log(f"row {r['row']}: PROBLEM - " + "; ".join(bad))
    for lab, rs in sorted(per.items()):
        ts = sorted(x["due"] for x in rs)
        log(f"[{labels.get(lab, lab)}] {len(rs)} posts, first {ts[0].astimezone(TZ):%Y-%m-%d %H:%M}, last {ts[-1].astimezone(TZ):%Y-%m-%d %H:%M} (Cairo time)")
    log("RESULT: " + ("everything looks fine" if not problems else f"{problems} rows need fixing before running"))


def clean_sheets(rows, state):
    """Delete from each Google Sheet the rows that are already scheduled (needs the Apps Script helper)."""
    hook, token = secret("SHEET_CLEANER_URL"), secret("SHEET_CLEANER_TOKEN")
    if not hook or not token or DRY:
        return
    groups = {}
    for r in rows:
        if state.get(r["key"], {}).get("status") == "scheduled":
            groups.setdefault(r["sheet"], []).append({"time": r["raw_time"], "video": r["raw_video"]})
    for url, items in groups.items():
        m = re.search(r"/d/([\w-]+)", url)
        if not m:
            continue
        g = re.search(r"gid=(\d+)", url)
        body = {"token": token, "sheet_id": m.group(1), "gid": g.group(1) if g else None, "rows": items}
        try:
            st, _, b = http("POST", hook, {"Content-Type": "text/plain"}, json.dumps(body).encode(), timeout=120)
            res = json.loads(b) if st == 200 else {"error": f"HTTP {st}"}
        except (ValueError, urllib.error.URLError, OSError) as e:
            res = {"error": str(e)[:100]}
        if "deleted" in res:
            log(f"   sheet cleanup: removed {res['deleted']} posted rows from sheet ...{m.group(1)[-6:]}")
        else:
            log(f"   sheet cleanup failed (posts are fine): {res.get('error', res)}")


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "setup":
        return setup()
    if len(sys.argv) > 1 and sys.argv[1] == "check":
        return check()
    accounts = load_config()
    rows, errors = gather_rows(accounts)
    for e in errors:
        log("SHEET PROBLEM " + e)
    state, wiped = {}, False
    if os.path.exists(STATE_FILE):
        with open(STATE_FILE, encoding="utf-8") as f:
            raw = json.load(f)
        if raw.get("_version") == 2:
            state = raw["posts"]
        else:
            log("old state format found, starting fresh")
            wiped = True
    now = datetime.now(timezone.utc)
    known = {a["label"].lower() for a in accounts}
    unknown = {r["account"] for r in rows if r["account"].lower() not in known}
    if unknown:
        log(f"note: sheet accounts without a usable config: {sorted(unknown)}")
    limited_keys, made = set(), 0
    changed = wiped
    if migrate_from_buffer(state, accounts, now):
        changed = True

    for acc in accounts:
        label, key = acc["label"], acc["_key"]
        if key in limited_keys:
            continue
        zern_acc = acc.get("provider", "buffer") == "zernio"
        max_q = int(acc.get("max_queue", 100 if zern_acc else 10))
        queued = sum(1 for s in state.values() if s.get("account") == label and s.get("status") == "scheduled"
                     and datetime.fromisoformat(s["due"]) > now)
        slots = max_q - queued
        todo = sorted((r for r in rows if r["account"].lower() == label.lower() and r["key"] not in state
                       or r["account"].lower() == label.lower() and state.get(r["key"], {}).get("status") == "retry"),
                      key=lambda r: r["due"])
        log(f"[{label}] queue {queued}/{max_q}, {len(todo)} waiting in sheet")
        streak = 0
        for r in todo:
            if slots <= 0:
                break
            if streak >= 3:
                log("   3 failures in a row, pausing this account until the next run")
                break
            due = r["due"]
            if due < now + MIN_LEAD:
                if now - due > MAX_LATE:
                    continue  # too old, ignore
                due = now + MIN_LEAD
            ent = state.get(r["key"], {"attempts": 0})
            if DRY:
                log(f"   DRY: would schedule row {r['row']} at {due.astimezone(TZ):%Y-%m-%d %H:%M}")
                slots -= 1
                continue
            try:
                pid = (schedule_zernio if zern_acc else schedule_buffer)(acc, key, r, due, ent)
                state[r["key"]] = {"account": label, "provider": "zernio" if zern_acc else "buffer", "status": "scheduled",
                                   "post": pid, "due": due.isoformat()}
                log(f"   OK row {r['row']} -> {due.astimezone(TZ):%Y-%m-%d %H:%M}")
                slots -= 1
                made += 1
                streak = 0
            except RateLimited as e:
                log(f"   rate limit, pausing this key until next run ({e})")
                limited_keys.add(key)
                break
            except ApiError as e:
                if e.limit:
                    log(f"   queue full on the platform side: {e}")
                    break
                ent.update(account=label, due=due.isoformat(), attempts=ent.get("attempts", 0) + 1, error=str(e)[:200])
                ent["status"] = "failed" if ent["attempts"] >= MAX_ATTEMPTS else "retry"
                state[r["key"]] = ent
                streak += 1
                log(f"   FAIL row {r['row']} ({ent['status']}, try {ent['attempts']}): {e}")
            except (urllib.error.URLError, OSError, TimeoutError) as e:
                log(f"   network problem on row {r['row']}: {e}")
                break
            changed = True

    clean_sheets(rows, state)
    changed = changed or made > 0
    cutoff = now - timedelta(days=3)
    for k in [k for k, s in state.items() if datetime.fromisoformat(s["due"]) < cutoff]:
        del state[k]
        changed = True
    if changed and not DRY:
        with open(STATE_FILE, "w", encoding="utf-8") as f:
            json.dump({"_version": 2, "posts": state}, f, indent=1, ensure_ascii=False, sort_keys=True)
    log(f"done: {made} new posts scheduled")


if __name__ == "__main__":
    main()
