#!/usr/bin/env python3
"""kindle-news 1.4 - a personal daily newspaper for Kindle.

  python3 kindle-news.py setup     first-time setup (asks a few questions)
  python3 kindle-news.py run       build an issue and send it now
  python3 kindle-news.py preview   build an issue, don't send it
  python3 kindle-news.py times 06:30        change the daily delivery time
  python3 kindle-news.py times 06:30,17:30  deliver more than once a day

Needs only Python 3.7+. If Pillow (python3-pil) is installed, pictures are
also shrunk and WebP ones converted. Feeds live in ~/.kindle-news/feeds.txt.
"""
import concurrent.futures as futures
import datetime as dt
import email
import email.policy
import email.utils
import getpass
import hashlib
import html
import imaplib
import io
import ipaddress
import json
import os
import re
import shlex
import smtplib
import socket
import ssl
import subprocess
import sys
import time
import traceback
import urllib.parse
import urllib.request
import uuid
import xml.etree.ElementTree as ET
import zipfile
from email.message import EmailMessage
from html.parser import HTMLParser

try:
    from PIL import Image
    Image.MAX_IMAGE_PIXELS = 40000000
except ImportError:
    Image = None

VERSION = "1.4"
HOME = os.path.join(os.path.expanduser("~"), ".kindle-news")
CONFIG = os.path.join(HOME, "config.json")
FEEDS = os.path.join(HOME, "feeds.txt")
STATE = os.path.join(HOME, "state.json")
LOG = os.path.join(HOME, "log.txt")
AGENT = "Mozilla/5.0 (compatible; kindle-news/%s; personal reader)" % VERSION
MAX_BYTES = 5 * 1024 * 1024
PICS_PER_STORY = 3
MAX_PIC = 700 * 1024            # one picture, as stored in the issue
MAX_PICS = 13 * 1024 * 1024     # all pictures; Gmail refuses mail over 25 MB

DEFAULT_FEEDS = """\
# One feed per line:  Section | Name | Feed address | Max stories per issue
# Put a # in front of a line to switch it off. Sections print in this order.

Austin | KUT | https://www.kut.org/kut-rss-feed-all-content.rss | 6
Austin | KXAN | https://www.kxan.com/feed/ | 5
US and world | NPR | https://feeds.npr.org/1001/rss.xml | 6
US and world | PBS News Hour | https://www.pbs.org/newshour/feeds/rss/headlines | 4
Politics | The Hill | https://thehill.com/homenews/feed/ | 5
Politics | NPR Politics | https://feeds.npr.org/1014/rss.xml | 4
Politics | Fox News Politics | https://moxie.foxnews.com/google-publisher/politics.xml | 4
Money | MarketWatch | https://feeds.content.dowjones.io/public/rss/mw_topstories | 5
Money | NPR Economy | https://feeds.npr.org/1017/rss.xml | 3
Video games | PC Gamer | https://www.pcgamer.com/rss/ | 5
Video games | VGC | https://www.videogameschronicle.com/feed/ | 5
Video games | Game Developer | https://www.gamedeveloper.com/rss.xml | 4
Tech and internet | 404 Media | https://www.404media.co/rss/ | 4
Tech and internet | Hacker News | https://hnrss.org/frontpage | 5
Music gear | CDM | https://cdm.link/feed/ | 3
Music gear | Synthtopia | https://www.synthtopia.com/feed/ | 4
Security | Krebs on Security | https://krebsonsecurity.com/feed/ | 2

# YouTube channels show up as a list of new uploads (Shorts are skipped).
YouTube | Atrioc | https://www.youtube.com/feeds/videos.xml?channel_id=UCgv4dPk_qZNAbUW9WkuLPSA | 3
YouTube | Everything is Science | https://www.youtube.com/feeds/videos.xml?channel_id=UCA4OPrTS5RjKXugNAEcHXEw | 3
YouTube | Game Maker's Toolkit | https://www.youtube.com/feeds/videos.xml?channel_id=UCqJ-Xo29CKyLTjn6z2XwYAw | 3
YouTube | Andrew Huang | https://www.youtube.com/feeds/videos.xml?channel_id=UCdcemy56JtVTrsFIOoqvV8g | 3
YouTube | Kurzgesagt | https://www.youtube.com/feeds/videos.xml?channel_id=UCsXVk37bltHxD1rDPwtNM8Q | 3
"""

# Feed lists shipped by earlier versions. One that was never edited is upgraded.
OLD_DEFAULTS = {"8be2ceaa80c9331789cf31821ef06aa02584393facc9d48bacc4d19f26065618"}

WEATHER = "30.2672,-97.7431"  # Austin, TX. Override with "weather" in config.json

# Mail that should never be copied to Amazon's servers.
SECRET_MAIL = re.compile(
    r"(verification|security|login|log-in|sign-?in|access|confirmation|"
    r"authentication|one[- ]time)\s+(pass)?(code|pin|link)|passcode|"
    r"one[- ]time password|\botp\b|2fa|two[- ]factor|magic link|"
    r"(reset|change|forgot)[\w ]{0,15}password|password[\w ]{0,10}reset|"
    r"code is:?\s*\d{4,8}|\d{4,8} is your", re.I)


# ---------- small helpers ----------

def clean(text):
    """Collapse whitespace and drop characters that are illegal in XML."""
    text = re.sub(u"[\u200b-\u200f\u2060\ufeff\u00ad\u034f]", "", text or "")
    text = re.sub(u"[^\t\n\r\u0020-\ud7ff\ue000-\ufffd\U00010000-\U0010ffff]",
                  "", text)
    return re.sub(r"\s+", " ", text).strip()


def esc(text):
    return html.escape(clean(text), quote=True)


def shorten(text, limit):
    text = clean(text)
    if len(text) <= limit:
        return text
    return text[:limit].rsplit(" ", 1)[0].rstrip(",.;: ") + u"\u2026"


def load(path, default):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except FileNotFoundError:
        return default


def save(path, data):
    """Write privately (owner-only) and atomically."""
    tmp = path + ".tmp"
    if os.path.exists(tmp):
        os.remove(tmp)
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=1)
    os.replace(tmp, path)


# ---------- downloading ----------

def check_url(url):
    """Only public web addresses: a feed must not reach into the home network."""
    parts = urllib.parse.urlsplit(url)
    if parts.scheme not in ("http", "https") or not parts.hostname:
        raise ValueError("not a web address")
    for info in socket.getaddrinfo(parts.hostname, None):
        if not ipaddress.ip_address(info[4][0].split("%")[0]).is_global:
            raise ValueError("address is blocked or not public")


class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        check_url(newurl)
        return super().redirect_request(req, fp, code, msg, headers, newurl)


OPENER = urllib.request.build_opener(SafeRedirect)


def fetch(url, accept="*/*"):
    url = urllib.parse.quote(url, safe="%/:=&?~#+!$,;'@()*[]")
    check_url(url)
    req = urllib.request.Request(url, headers={
        "User-Agent": AGENT, "Accept": accept})
    with OPENER.open(req, timeout=25) as r:
        return r.read(MAX_BYTES), r.headers


# ---------- turning a web page into readable blocks ----------

VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link",
        "meta", "source", "track", "wbr"}
SKIP = {"script", "style", "nav", "footer", "aside", "form", "noscript", "svg",
        "button", "iframe", "figcaption", "select", "template",
        "head", "header"}
BLOCK = {"p", "h2", "h3", "h4", "li", "blockquote", "pre"}
CLOSES_P = BLOCK | {"div", "ul", "ol", "section", "article", "table", "h1"}
JUNK = re.compile(r"comment|sidebar|related|promo|newsletter|share|social|"
                  r"cookie|subscribe|advert|breadcrumb|recirc", re.I)
BOILER = re.compile(r"^(read more|continue reading|advertisement|sign up|"
                    r"subscribe|share this|copyright|\u00a9|the post .* "
                    r"appeared first)", re.I)


class Node:
    __slots__ = ("tag", "parent", "kids", "skip", "src")

    def __init__(self, tag, parent, skip=False):
        self.tag, self.parent, self.skip = tag, parent, skip
        self.kids = []
        self.src = ""


NOT_PHOTO = re.compile(r"logo|icon|avatar|gravatar|pixel|spacer|badge|emoji|"
                       r"sprite|tracking|\.svg|placeholder|blank\.", re.I)


def image_src(a):
    """Best address for an <img>, allowing for lazy loading and srcset."""
    if re.match(r"^\d+$", a.get("width") or "") and int(a["width"]) < 200:
        return ""
    choices = []
    for part in re.split(r",\s+", a.get("srcset") or a.get("data-srcset") or ""):
        m = re.match(r"^(\S+)\s+(\d+)w$", part.strip())
        if m:
            choices.append((int(m.group(2)), m.group(1)))
    good = sorted(c for c in choices if c[0] >= 600)
    src = good[0][1] if good else next(
        (a[k] for k in ("data-src", "data-lazy-src", "data-original", "src")
         if a.get(k) and not a[k].startswith("data:")), "")
    return "" if NOT_PHOTO.search(src) else src.strip()


class Tree(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.root = self.cur = Node("root", None)

    def handle_starttag(self, tag, attrs):
        if tag in VOID:
            if tag == "br":
                self.cur.kids.append(" ")
            elif tag == "img":
                src = image_src(dict(attrs))
                if src:
                    node = Node("img", self.cur)
                    node.src = src
                    self.cur.kids.append(node)
            return
        if tag in CLOSES_P and self.cur.tag == "p":
            self.cur = self.cur.parent
        if tag == "li" and self.cur.tag == "li":
            self.cur = self.cur.parent
        a = dict(attrs)
        label = "%s %s" % (a.get("class") or "", a.get("id") or "")
        junk = tag in ("div", "section", "ul") and bool(JUNK.search(label))
        node = Node(tag, self.cur, tag in SKIP or junk)
        self.cur.kids.append(node)
        self.cur = node

    def handle_endtag(self, tag):
        n = self.cur
        while n is not None and n.tag != tag:
            n = n.parent
        if n is not None and n.parent is not None:
            self.cur = n.parent

    def handle_data(self, data):
        self.cur.kids.append(data)


def text_of(node, links_only=False, inside=False):
    """Text under a node, walked without recursion so odd pages can't crash."""
    out, stack = [], [(node, inside)]
    while stack:
        item, linked = stack.pop()
        if isinstance(item, str):
            if linked or not links_only:
                out.append(item)
        elif not item.skip:
            linked = linked or item.tag == "a"
            stack.extend((k, linked) for k in reversed(item.kids))
    return clean("".join(out))


def walk(node):
    stack = [node]
    while stack:
        n = stack.pop()
        yield n
        if n.tag not in BLOCK or n.tag == "blockquote":
            stack.extend(k for k in reversed(n.kids)
                         if isinstance(k, Node) and not k.skip)


def images_in(node):
    stack, out = [node], []
    while stack:
        n = stack.pop()
        if n.src:
            out.append(n.src)
        stack.extend(k for k in reversed(n.kids)
                     if isinstance(k, Node) and not k.skip)
    return out


def lead_image(source):
    """The picture a page nominates for link previews."""
    for tag in re.findall(r"<meta\b[^>]*>", source[:300000], re.I):
        if re.search(r"""["'](og:image|twitter:image)["']""", tag, re.I):
            m = re.search(r"""content\s*=\s*(?:"([^"]+)"|'([^']+)')""", tag, re.I)
            if m:
                src = html.unescape(m.group(1) or m.group(2)).strip()
                if not NOT_PHOTO.search(src):
                    return src
    return ""


def parse_html(source):
    t = Tree()
    t.feed(source)
    t.close()
    return t.root


def readable(source):
    """Return [(tag, text)] for the main article on a page."""
    root = parse_html(source)
    score = {}
    for n in walk(root):
        if n.tag == "p":
            size = len(text_of(n))
            if size > 40:
                up, weight = n.parent, 1.0
                for _ in range(3):
                    if up is None:
                        break
                    old = score.get(id(up), (0, up))[0]
                    score[id(up)] = (old + size * weight, up)
                    up, weight = up.parent, weight * 0.6
    if not score:
        return []
    best = max(score.values(), key=lambda s: s[0])[1]
    blocks, seen = [], set()
    for n in walk(best):
        if n.tag == "img" or n.tag in BLOCK and n.tag != "blockquote":
            for src in images_in(n):
                if src not in seen:
                    seen.add(src)
                    blocks.append(("img", src))
        if n.tag not in BLOCK or n.tag == "blockquote" and any(
                isinstance(k, Node) and k.tag == "p" for k in n.kids):
            continue
        text = text_of(n)
        if not text or text in seen or BOILER.match(text):
            continue
        linked = len(text_of(n, links_only=True))
        if n.tag != "pre" and linked > len(text) * 0.6:
            continue
        if n.tag == "li" and len(text) < 25:
            continue
        seen.add(text)
        blocks.append((n.tag, text))
    while blocks and blocks[-1][0] in ("h2", "h3", "h4"):
        blocks.pop()
    return blocks


def plain(source):
    """Rough text version of a small bit of HTML."""
    if "<" not in source:
        return clean(html.unescape(source))
    spaced = re.sub(r"(?i)</(p|div|li|h\d|tr|td)>|<br\s*/?>", " ", source)
    return text_of(parse_html(spaced))


# ---------- feeds ----------

def local(tag):
    return tag.rsplit("}", 1)[-1].lower()


def when(text):
    text = (text or "").strip()
    d = None
    try:
        d = email.utils.parsedate_to_datetime(text)
    except (TypeError, ValueError, IndexError):
        try:
            d = dt.datetime.fromisoformat(
                re.sub(r"\.\d+", "", text).replace("Z", "+00:00"))
        except ValueError:
            return None
    if d is None:
        return None
    if d.tzinfo is None:
        d = d.replace(tzinfo=dt.timezone.utc)
    return d


def parse_feed(data):
    root = ET.fromstring(data)
    items = []
    for el in root.iter():
        if local(el.tag) not in ("item", "entry"):
            continue
        it = {"title": "", "link": "", "date": None, "summary": "",
              "body": "", "comments": "", "image": ""}
        for c in el.iter():
            kind = (c.get("type") or "") + (c.get("medium") or "")
            if c.get("url") and not it["image"] and (
                    local(c.tag) == "thumbnail" or "image" in kind) and \
                    not NOT_PHOTO.search(c.get("url")):
                it["image"] = c.get("url")
        for c in el:
            name, value = local(c.tag), (c.text or "").strip()
            if name == "title" and not it["title"]:
                it["title"] = plain(value or "".join(c.itertext()))
            elif name == "link":
                href = c.get("href")
                if href and c.get("rel", "alternate") == "alternate":
                    it["link"] = href
                elif value and not it["link"]:
                    it["link"] = value
            elif name in ("pubdate", "published", "date"):
                it["date"] = when(value) or it["date"]
            elif name == "updated" and not it["date"]:
                it["date"] = when(value)
            elif name in ("description", "summary"):
                it["summary"] = value
            elif name in ("encoded", "content"):
                it["body"] = value or it["body"]
            elif name == "group":  # YouTube tucks the description in here
                for g in c:
                    if local(g.tag) == "description":
                        it["summary"] = g.text or ""
            elif name == "comments" and value.startswith("http"):
                it["comments"] = value
        if it["title"] and it["link"]:
            items.append(it)
    return items


def upgrade_feeds():
    with open(FEEDS, encoding="utf-8") as f:
        current = f.read()
    if hashlib.sha256(current.encode("utf-8")).hexdigest() in OLD_DEFAULTS:
        with open(FEEDS, "w", encoding="utf-8") as f:
            f.write(DEFAULT_FEEDS)
        print("  feed list upgraded to the %s set." % VERSION)


def is_video(it):
    host = urllib.parse.urlsplit(it["link"]).hostname or ""
    return host == "youtu.be" or host.endswith("youtube.com")


def get_weather(place):
    """Next few forecast periods and active alerts (National Weather Service)."""
    base = "https://api.weather.gov/"
    grid = json.loads(fetch(base + "points/" + place)[0].decode("utf-8"))
    data = json.loads(fetch(grid["properties"]["forecast"])[0].decode("utf-8"))
    lines = []
    for p in data["properties"]["periods"][:3]:
        text = "%s\u00b0%s, %s" % (p["temperature"],
                                  p.get("temperatureUnit") or "F",
                                  p["shortForecast"])
        rain = (p.get("probabilityOfPrecipitation") or {}).get("value")
        if rain:
            text += " (%d%% chance of rain)" % rain
        lines.append((p["name"], text))
    alerts = []
    try:
        found = json.loads(fetch(base + "alerts/active?point=" + place)[0]
                           .decode("utf-8"))
        for a in found.get("features", []):
            event = a["properties"].get("event")
            if event and event not in alerts:
                alerts.append(event)
    except Exception:
        pass  # the forecast is still worth printing
    return {"lines": lines, "alerts": alerts}


def read_feeds_file():
    rows = []
    with open(FEEDS, encoding="utf-8") as f:
        for number, line in enumerate(f, 1):
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            parts = [p.strip() for p in line.split("|")]
            if len(parts) < 3 or not parts[2].startswith("http"):
                print("feeds.txt line %d skipped, can't read it: %s"
                      % (number, line))
                continue
            limit = int(parts[3]) if len(parts) > 3 and parts[3].isdigit() else 5
            rows.append((parts[0], parts[1], parts[2], limit))
    return rows


def fill_story(it):
    """Attach the readable text: from the feed if complete, else the page."""
    if is_video(it):
        text = re.sub(r"https?://\S+", "", it["summary"])
        it["blocks"], it["short"] = [("p", shorten(text, 300))], False
        return it
    size = lambda b: sum(len(x) for t, x in b if t != "img")
    blocks = readable(it["body"]) if it["body"] else []
    if size(blocks) < 1200:
        try:
            data, headers = fetch(it["link"])
            if "html" in (headers.get_content_type() or ""):
                charset = headers.get_content_charset()
                if not charset:
                    m = re.search(br'charset=["\']?([\w-]+)', data[:3000])
                    charset = m.group(1).decode() if m else "utf-8"
                try:
                    source = data.decode(charset, "replace")
                except LookupError:
                    source = data.decode("utf-8", "replace")
                it["image"] = lead_image(source) or it["image"]
                page = readable(source)
                if size(page) > size(blocks):
                    blocks = page
        except Exception:
            pass  # paywall, timeout, block: fall back to the feed's summary
    it["short"] = size(blocks) < 300
    if it["short"]:
        summary = shorten(plain(it["summary"]), 1200)
        if it["comments"] and summary.startswith("Article URL"):
            summary = ""  # Hacker News puts only links here
        blocks = [("p", summary)] if summary else []
    # Lead picture first, unless the article already contains the same one.
    stem = lambda u: re.sub(r"(-\d+x\d+)?\.\w+$", "", urllib.parse.unquote(
        urllib.parse.urlsplit(u).path).rsplit("/", 1)[-1]).lower()
    inline = {stem(x) for t, x in blocks if t == "img"}
    if it["image"] and stem(it["image"]) not in inline:
        blocks = [("img", it["image"])] + blocks
    kept, it["blocks"] = 0, []
    for t, x in blocks:
        if t == "img":
            kept += 1
            if kept > PICS_PER_STORY:
                continue
            x = urllib.parse.urljoin(it["link"], x)
        it["blocks"].append((t, x))
    return it


def collect_news(state, now):
    rows = read_feeds_file()
    last = state.get("last_run", 0)
    hours = 72 if not last else min(96, max(36, (now.timestamp() - last) / 3600 + 12))
    cutoff = now - dt.timedelta(hours=hours)
    seen, problems, sections, picked = set(state.get("seen", {})), [], {}, []

    def get(row):
        for attempt in (1, 2):
            try:
                return row, parse_feed(fetch(row[2])[0]), None
            except Exception as e:
                error = e
                if attempt == 1:
                    time.sleep(3)
        return row, [], error

    with futures.ThreadPoolExecutor(4) as pool:
        for (section, name, url, limit), items, error in pool.map(get, rows):
            if error is not None:
                problems.append("%s: %s" % (name, shorten(str(error), 120)))
            fresh = []
            for it in items:
                if "/shorts/" in it["link"]:
                    continue
                if it["link"] in seen or (it["date"] and it["date"] < cutoff):
                    continue
                it["source"] = name
                fresh.append(it)
            floor = dt.datetime.min.replace(tzinfo=dt.timezone.utc)
            fresh.sort(key=lambda i: i["date"] or floor, reverse=True)
            chosen = []
            for it in fresh:
                if len(chosen) < limit and it["link"] not in seen:
                    seen.add(it["link"])
                    chosen.append(it)
            sections.setdefault(section, []).extend(chosen)
            picked.extend(chosen)
        list(pool.map(fill_story, picked))
    return [(s, i) for s, i in sections.items() if i], problems


# ---------- pictures ----------

def picture(url):
    """Return (extension, bytes) for a Kindle-friendly picture, or None."""
    try:
        data, _ = fetch(url, "image/jpeg,image/png,image/gif;q=0.8,*/*;q=0.1")
        if len(data) < 3000 or len(data) >= MAX_BYTES:
            return None
        if Image is not None:
            im = Image.open(io.BytesIO(data))
            if im.width < 150 or im.height < 100:
                return None
            im.draft("RGB", (1000, 1000))
            im.thumbnail((1000, 1000))
            if im.mode != "RGB":
                im = im.convert("RGBA")
                flat = Image.new("RGB", im.size, "white")
                flat.paste(im, mask=im.split()[3])
                im = flat
            out = io.BytesIO()
            im.save(out, "JPEG", quality=72)
            return "jpg", out.getvalue()
        ext = ("jpg" if data[:3] == b"\xff\xd8\xff" else
               "png" if data[:8] == b"\x89PNG\r\n\x1a\n" else
               "gif" if data[:4] == b"GIF8" else None)
        return (ext, data) if ext and len(data) <= MAX_PIC else None
    except Exception:
        return None  # a missing picture never holds up the paper


def collect_pictures(sections):
    """Download pictures, every story's first one before any extras."""
    ranked, uses = [], {}
    for _, items in sections:
        for it in items:
            urls = [x for t, x in it["blocks"] if t == "img"]
            if is_video(it):
                urls = [it["image"]] if it["image"] else []
            for rank, u in enumerate(urls):
                ranked.append((rank, len(ranked), u))
                if rank == 0:
                    uses[u] = uses.get(u, 0) + 1
    # The same lead on several stories is a site's stock banner, not a photo.
    wanted = list(dict.fromkeys(u for _, _, u in sorted(ranked)
                                if uses.get(u, 0) < 3))
    pics, total = {}, 0
    with futures.ThreadPoolExecutor(4) as pool:
        for start in range(0, len(wanted), 12):
            batch = wanted[start:start + 12]
            for u, got in zip(batch, pool.map(picture, batch)):
                if got and total + len(got[1]) <= MAX_PICS:
                    total += len(got[1])
                    pics[u] = ("i%03d.%s" % (len(pics) + 1, got[0]), got[1])
            if total > MAX_PICS * 0.97:
                break
    return pics


# ---------- Gmail (read-only) ----------

def mail_text(msg):
    part = msg.get_body(preferencelist=("plain", "html"))
    if part is None:
        return ""
    try:
        body = part.get_content()
    except Exception:
        raw = part.get_payload(decode=True) or b""
        body = raw.decode("utf-8", "replace")
    if part.get_content_type() == "text/html":
        body = plain(body)
    body = re.sub(r"(?m)^>.*$", "", body)
    body = re.sub(r"[<(\[]?https?://\S+", "", body)
    return clean(re.sub(r"[-=_*]{4,}", " ", body))


def open_mail(cfg):
    box = imaplib.IMAP4_SSL("imap.gmail.com", 993,
                            ssl_context=ssl.create_default_context())
    box.login(cfg["gmail"], cfg["app_password"])
    return box


def collect_mail(cfg, state):
    """Newest Primary-tab mail. Never marks anything as read."""
    box = open_mail(cfg)
    mails, held, ids = [], 0, []
    try:
        box.select("INBOX", readonly=True)
        _, found = box.uid("SEARCH", "X-GM-RAW",
                           '"category:primary newer_than:1d"')
        done = set(state.get("mail", []))
        ids = [u.decode() for u in (found[0] or b"").split()]
        for uid in reversed([u for u in ids if u not in done]):
            if len(mails) >= cfg.get("max_emails", 15):
                break
            _, data = box.uid("FETCH", uid, "(BODY.PEEK[]<0.300000>)")
            raw = next((d[1] for d in data if isinstance(d, tuple)), None)
            if not raw:
                continue
            msg = email.message_from_bytes(raw, policy=email.policy.default)
            subject = clean(str(msg["subject"] or "(no subject)"))
            body = mail_text(msg)
            if SECRET_MAIL.search(subject + " " + body[:1500]):
                held += 1
                continue
            name, address = email.utils.parseaddr(str(msg["from"] or ""))
            mails.append({"from": clean(name) or address, "subject": subject,
                          "date": when(str(msg["date"] or "")),
                          "text": shorten(body, cfg.get("email_chars", 600))})
    finally:
        try:
            box.logout()
        except Exception:
            pass
    return mails, held, ids


# ---------- making the EPUB ----------

CSS = """body{margin:0 2%;line-height:1.4}
h1{font-size:1.4em;line-height:1.2;margin:0 0 .3em}
h2{font-size:1.15em;margin:1.3em 0 .4em}h3,h4{font-size:1em;margin:1em 0 .3em}
p{margin:0 0 .7em}.by{font-size:.85em;font-style:italic}
.mast{text-align:center;font-size:1.8em;margin:.5em 0 0}
.date{text-align:center;border-bottom:1px solid;padding-bottom:.6em}
.item{margin:0 0 .55em}.mail{border-bottom:1px solid;margin:0 0 1em}
pre{white-space:pre-wrap;font-size:.8em}
.pic{margin:.6em 0;text-align:center}.pic img{max-width:100%;height:auto}
.front{font-size:.8em;line-height:1.2}
.front .date{margin:0 0 .5em;padding-bottom:.4em}
.front h2{font-size:1em;margin:.8em 0 .2em;text-transform:uppercase}
.front .item{margin:0 0 .25em}.front .by{font-size:.8em}
nav{font-size:.8em;line-height:1.2}nav ol{margin:0;padding-left:1.2em}
"""


def page(title, body):
    return ('<?xml version="1.0" encoding="utf-8"?>\n<!DOCTYPE html>\n'
            '<html xmlns="http://www.w3.org/1999/xhtml" '
            'xmlns:epub="http://www.idpf.org/2007/ops" lang="en" xml:lang="en">'
            '<head><title>%s</title><link rel="stylesheet" type="text/css" '
            'href="style.css"/></head><body>%s</body></html>' % (esc(title), body))


def stamp(d):
    if not d:
        return ""
    d = d.astimezone()
    return "%s %d, %s" % (d.strftime("%a %b"), d.day,
                          d.strftime("%I:%M %p").lstrip("0"))


def pic_tag(pics, url):
    if url not in pics:
        return ""
    return '<div class="pic"><img src="%s" alt="Picture"/></div>' % pics[url][0]


def story_page(it, pics):
    by = " \u00b7 ".join(x for x in (it["source"], stamp(it["date"])) if x)
    out = ["<h1>%s</h1><p class=\"by\">%s</p>" % (esc(it["title"]), esc(by))]
    out += [pic_tag(pics, x) if t == "img"
            else "<%s>%s</%s>" % (t, esc(x), t) if t != "li"
            else "<p>\u2022 %s</p>" % esc(x)
            for t, x in ((("p" if t == "blockquote" else t), x)
                         for t, x in it["blocks"])]
    if it["short"]:
        out.append("<p class=\"by\">Only a summary was available.</p>")
    links = [("Read on the web", it["link"]), ("Comments", it["comments"])]
    out.append("<p class=\"by\">%s</p>" % " \u00b7 ".join(
        '<a href="%s">%s</a>' % (esc(u), n) for n, u in links
        if u.startswith("http")))
    return page(it["title"], "".join(out))


def build_epub(path, name, now, sections, mails, held, problems,
               weather=None, pics=None):
    pics = pics or {}
    title = "%s - %s %d, %d" % (name, now.strftime("%b"), now.day, now.year)
    files, toc = [], []          # (filename, xhtml), (label, file, children)
    front = ['<h1 class="mast">%s</h1><p class="date">%s %d, %d</p>' % (
        esc(name), now.strftime("%A, %B"), now.day, now.year)]

    if weather:
        front.append("<h2>Weather</h2>")
        front += ['<p class="item"><b>Alert: %s</b></p>' % esc(a)
                  for a in weather["alerts"]]
        front += ['<p class="item"><b>%s</b>: %s</p>' % (esc(n), esc(t))
                  for n, t in weather["lines"]]

    if mails or held:
        body = ["<h1>Your email</h1>"]
        front.append('<h2><a href="mail.xhtml">Your email (%d)</a></h2>' % len(mails))
        for m in mails:
            body.append('<div class="mail"><h2>%s</h2><p class="by">%s</p>'
                        '<p>%s</p></div>' % (
                            esc(m["subject"]),
                            esc(" \u00b7 ".join(x for x in (m["from"], stamp(m["date"])) if x)),
                            esc(m["text"]) or "(no text)"))
            front.append('<p class="item"><b>%s</b>: %s</p>'
                         % (esc(shorten(m["from"], 30)),
                            esc(shorten(m["subject"], 70))))
        if held:
            body.append('<p class="by">%d security email%s (codes, password '
                        'resets) left out on purpose.</p>'
                        % (held, "" if held == 1 else "s"))
        files.append(("mail.xhtml", page("Your email", "".join(body))))
        toc.append(("Your email", "mail.xhtml", []))

    count = lists = 0
    for section, items in sections:
        videos = [i for i in items if is_video(i)]
        items = [i for i in items if not is_video(i)]
        if videos:
            lists += 1
            fn = "v%03d.xhtml" % lists
            body = ["<h1>New videos</h1>"]
            front.append('<h2><a href="%s">%s: new videos (%d)</a></h2>'
                         % (fn, esc(section), len(videos)))
            for v in videos:
                about = v["blocks"][0][1]
                body.append('<div class="mail"><h2>%s</h2><p class="by">%s</p>'
                            '%s%s<p class="by"><a href="%s">Watch on YouTube</a>'
                            '</p></div>' % (
                                esc(v["title"]),
                                esc(" \u00b7 ".join(x for x in (
                                    v["source"], stamp(v["date"])) if x)),
                                pic_tag(pics, v["image"]),
                                "<p>%s</p>" % esc(about) if about else "",
                                esc(v["link"])))
                front.append('<p class="item"><b>%s</b>: %s</p>'
                             % (esc(v["source"]), esc(v["title"])))
            files.append((fn, page("New videos", "".join(body))))
            toc.append((section + ": new videos", fn, []))
        if not items:
            continue
        kids = []
        front.append("<h2>%s</h2>" % esc(section))
        for it in items:
            count += 1
            fn = "s%03d.xhtml" % count
            files.append((fn, story_page(it, pics)))
            kids.append((shorten(it["title"], 60), fn, []))
            front.append('<p class="item"><a href="%s">%s</a> <span class="by">'
                         '%s</span></p>' % (fn, esc(it["title"]), esc(it["source"])))
        toc.append((section, kids[0][1], kids))
    if problems:
        front.append("<h2>Didn't load today</h2>" + "".join(
            '<p class="by">%s</p>' % esc(p) for p in problems))
    files.insert(0, ("front.xhtml", page(title, '<div class="front">%s</div>' % "".join(front))))
    toc.insert(0, ("Front page", "front.xhtml", []))

    def nav(rows):
        return "<ol>%s</ol>" % "".join(
            '<li><a href="%s">%s</a>%s</li>' % (f, esc(l), nav(k) if k else "")
            for l, f, k in rows)

    order = [0]

    def ncx(rows):
        out = []
        for l, f, k in rows:
            order[0] += 1
            out.append('<navPoint id="n%d" playOrder="%d"><navLabel><text>%s'
                       '</text></navLabel><content src="%s"/>%s</navPoint>'
                       % (order[0], order[0], esc(l), f, ncx(k)))
        return "".join(out)

    book = "urn:uuid:" + str(uuid.uuid4())
    opf = ('<?xml version="1.0" encoding="utf-8"?>\n'
           '<package xmlns="http://www.idpf.org/2007/opf" version="3.0" '
           'unique-identifier="id"><metadata '
           'xmlns:dc="http://purl.org/dc/elements/1.1/">'
           '<dc:identifier id="id">%s</dc:identifier><dc:title>%s</dc:title>'
           '<dc:language>en</dc:language><dc:creator>Daily edition</dc:creator><dc:date>%s</dc:date>'
           '<meta property="dcterms:modified">%s</meta></metadata><manifest>'
           '<item id="nav" href="nav.xhtml" properties="nav" '
           'media-type="application/xhtml+xml"/>'
           '<item id="ncx" href="toc.ncx" media-type="application/x-dtbncx+xml"/>'
           '<item id="css" href="style.css" media-type="text/css"/>%s</manifest>'
           '<spine toc="ncx">%s</spine></package>') % (
        book, esc(title), now.strftime("%Y-%m-%d"),
        now.astimezone(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "".join('<item id="%s" href="%s" media-type="application/xhtml+xml"/>'
                % (f[:-6], f) for f, _ in files) + "".join(
            '<item id="%s" href="%s" media-type="image/%s"/>'
            % (f[:-4], f, "jpeg" if f.endswith("jpg") else f[-3:])
            for f, _ in pics.values()),
        "".join('<itemref idref="%s"/>' % f[:-6] for f, _ in files))
    with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as z:
        z.writestr("mimetype", "application/epub+zip", zipfile.ZIP_STORED)
        z.writestr("META-INF/container.xml",
                   '<?xml version="1.0"?><container version="1.0" xmlns="urn:oasis:'
                   'names:tc:opendocument:xmlns:container"><rootfiles><rootfile '
                   'full-path="OEBPS/content.opf" media-type="application/'
                   'oebps-package+xml"/></rootfiles></container>')
        z.writestr("OEBPS/content.opf", opf)
        z.writestr("OEBPS/style.css", CSS)
        z.writestr("OEBPS/nav.xhtml", page(
            "Contents", '<nav epub:type="toc" id="toc"><h1>Contents</h1>%s</nav>'
            % nav(toc)))
        z.writestr("OEBPS/toc.ncx",
                   '<?xml version="1.0" encoding="utf-8"?><ncx xmlns="http://www.'
                   'daisy.org/z3986/2005/ncx/" version="2005-1"><head><meta '
                   'name="dtb:uid" content="%s"/></head><docTitle><text>%s</text>'
                   '</docTitle><navMap>%s</navMap></ncx>'
                   % (book, esc(title), ncx(toc)))
        for f, content in files:
            z.writestr("OEBPS/" + f, content)
        for f, content in pics.values():
            z.writestr("OEBPS/" + f, content, zipfile.ZIP_STORED)
    return title, count


# ---------- commands ----------

def send(cfg, path, title):
    m = EmailMessage()
    m["From"], m["To"], m["Subject"] = cfg["gmail"], cfg["kindle"], title
    m.set_content("Today's issue is attached.")
    with open(path, "rb") as f:
        m.add_attachment(f.read(), maintype="application", subtype="epub+zip",
                         filename=re.sub(r'[\\/:*?"<>|]', "", title) + ".epub")
    with smtplib.SMTP_SSL("smtp.gmail.com", 465, timeout=60,
                          context=ssl.create_default_context()) as s:
        s.login(cfg["gmail"], cfg["app_password"])
        s.send_message(m)


def run(deliver=True):
    cfg = load(CONFIG, None)
    if cfg is None:
        sys.exit("Not set up yet. Run: python3 kindle-news.py setup")
    state, now = load(STATE, {}), dt.datetime.now().astimezone()
    print("%s  building issue..." % now.strftime("%Y-%m-%d %H:%M"))
    upgrade_feeds()
    sections, problems = collect_news(state, now)
    weather = None
    if cfg.get("weather", WEATHER):
        try:
            weather = get_weather(cfg.get("weather", WEATHER))
        except Exception as e:
            problems.append("Weather: %s" % shorten(str(e), 120))
    mails, held, ids = [], 0, None
    if cfg.get("include_email", True):
        try:
            mails, held, ids = collect_mail(cfg, state)
        except Exception as e:
            problems.append("Gmail: %s" % shorten(str(e), 120))
    for p in problems:
        print("  problem - " + p)
    if not sections and not mails:
        print("  nothing new, so nothing sent.")
        return
    pics = collect_pictures(sections) if cfg.get("pictures", True) else {}
    path = os.path.join(HOME, "news-%s.epub" % now.strftime("%Y-%m-%d-%H%M"))
    title, count = build_epub(path, cfg["name"], now, sections, mails, held, problems,
                              weather, pics)
    os.chmod(path, 0o600)
    print("  %d stories, %d pictures, %d emails: %s"
          % (count, len(pics), len(mails), path))
    if not deliver:
        return
    send(cfg, path, title)
    # Only remember what was used once it has really gone out.
    seen = {u: t for u, t in state.get("seen", {}).items()
            if t > now.timestamp() - 60 * 86400}
    seen.update((i["link"], now.timestamp()) for _, its in sections for i in its)
    state.update(seen=seen, last_run=now.timestamp())
    if ids is not None:
        state["mail"] = ids
    save(STATE, state)
    old = sorted(f for f in os.listdir(HOME) if re.match(r"news-.*\.epub$", f))
    for f in old[:-7]:
        os.remove(os.path.join(HOME, f))
    print("  sent to your Kindle.")


def ask(question, default="", check=None):
    while True:
        answer = input("%s%s: " % (
            question, " [%s]" % default if default else "")).strip() or default
        if answer and (check is None or check(answer)):
            return answer
        print("  Hmm, that doesn't look right. Try again.")


def parse_times(text):
    out = []
    for t in text.split(","):
        m = re.match(r"^\s*(\d{1,2}):(\d{2})\s*$", t)
        if not m or int(m.group(1)) > 23 or int(m.group(2)) > 59:
            return []
        out.append((int(m.group(1)), int(m.group(2))))
    return out


def schedule(times):
    got = subprocess.run(["crontab", "-l"], stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, universal_newlines=True)
    if got.returncode and "no crontab" not in got.stderr.lower():
        raise RuntimeError(got.stderr.strip())
    keep = [l for l in got.stdout.splitlines() if "# kindle-news" not in l]
    cmd = "%s %s run >> %s 2>&1" % tuple(shlex.quote(p) for p in (
        sys.executable, os.path.abspath(__file__), LOG))
    cmd = cmd.replace("%", r"\%")
    keep += ["%d %d * * * %s # kindle-news" % (m, h, cmd) for h, m in times]
    subprocess.run(["crontab", "-"], input="\n".join(keep) + "\n",
                   universal_newlines=True, check=True)


def setup():
    os.makedirs(HOME, mode=0o700, exist_ok=True)
    os.chmod(HOME, 0o700)
    old = load(CONFIG, {})
    print("kindle-news %s setup\n" % VERSION)
    cfg = dict(old)
    cfg["name"] = ask("Name of your newspaper", old.get("name", "Last Night's Internet"))
    is_mail = lambda a: re.match(r"^[^@\s]+@[^@\s]+\.[^@\s]+$", a)
    cfg["gmail"] = ask("Your Gmail address", old.get("gmail", ""), is_mail)
    cfg["kindle"] = ask("Your Send-to-Kindle address", old.get("kindle", ""),
                        lambda a: is_mail(a) and a.lower().endswith("kindle.com"))
    while True:
        typed = getpass.getpass("Gmail app password (hidden as you type%s): " % (
            ", Enter keeps the old one" if old.get("app_password") else ""))
        cfg["app_password"] = re.sub(r"\s", "", typed) or old.get("app_password", "")
        try:
            open_mail(cfg).logout()
            print("  Gmail login works.")
            break
        except imaplib.IMAP4.error:
            print("  Gmail said no. Use an app password, not your normal one.")
    cfg["include_email"] = ask("Include your email in the paper? (y/n)", "y",
                               lambda a: a.lower() in ("y", "n")).lower() == "y"
    print("This machine's clock says %s." % time.strftime("%H:%M %Z"))
    times = parse_times(ask("Delivery time, 24-hour (add more with commas)",
                            "06:30", parse_times))
    save(CONFIG, cfg)
    if not os.path.exists(FEEDS):
        with open(FEEDS, "w", encoding="utf-8") as f:
            f.write(DEFAULT_FEEDS)
    schedule(times)
    print("\nScheduled. Sending your first issue now (takes a minute or so)...")
    run()
    print("\nDone! Change your feeds any time with: nano " + FEEDS)


def main():
    command = sys.argv[1] if len(sys.argv) == 2 else ""
    if len(sys.argv) == 3 and sys.argv[1] == "times":
        times = parse_times(sys.argv[2])
        if not times:
            sys.exit("Use 24-hour times, like 06:30 or 06:30,17:30")
        schedule(times)
        print("The paper now goes out every day at " + " and ".join(
            "%02d:%02d" % t for t in times) + ", and at no other time.")
        return
    if command not in ("setup", "run", "preview"):
        sys.exit(__doc__)
    try:
        setup() if command == "setup" else run(deliver=command == "run")
    except (KeyboardInterrupt, EOFError):
        sys.exit("\nStopped.")
    except Exception:
        traceback.print_exc()
        sys.exit(1)


if __name__ == "__main__":
    main()
