#!/usr/bin/env python3
"""kindle-news 1.5 - a personal daily newspaper for Kindle.

  python3 kindle-news.py setup     first-time setup (asks a few questions)
  python3 kindle-news.py run       build an issue and send it now
  python3 kindle-news.py preview   build an issue, don't send it
  python3 kindle-news.py times 06:30        change the daily delivery time
  python3 kindle-news.py times 06:30,17:30  deliver more than once a day

Needs only Python 3.7+. If Pillow (python3-pil) is installed, pictures are
also shrunk and WebP ones converted. Feeds live in ~/.kindle-news/feeds.txt.
"""
import base64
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
import struct
import subprocess
import sys
import time
import traceback
import urllib.parse
import urllib.request
import uuid
import xml.etree.ElementTree as ET
import zipfile
import zlib
from email.message import EmailMessage
from html.parser import HTMLParser

try:
    from PIL import Image
    Image.MAX_IMAGE_PIXELS = 40000000
except ImportError:
    Image = None

VERSION = "1.5"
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

BRAND = "Last Night's Internet"  # the name the artwork was drawn for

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


# ---------- cover and logo ----------

def art_rows(packed, width):
    raw, step = zlib.decompress(base64.b64decode(packed)), width // 8
    return [raw[i:i + step] for i in range(0, len(raw), step)]


def png_1bit(rows, width):
    """Write a black and white PNG using only the standard library."""
    def chunk(kind, data):
        return (struct.pack(">I", len(data)) + kind + data +
                struct.pack(">I", zlib.crc32(kind + data) & 0xffffffff))
    return (b"\x89PNG\r\n\x1a\n" +
            chunk(b"IHDR", struct.pack(">IIBBBBB", width, len(rows), 1, 0, 0, 0, 0)) +
            chunk(b"IDAT", zlib.compress(b"".join(b"\0" + r for r in rows), 9)) +
            chunk(b"IEND", b""))


def make_cover(now):
    """The cover, with the date stamped in black on its paper label."""
    width = 1200
    rows = [int.from_bytes(r, "big") for r in art_rows(ART_COVER, width)]
    glyphs = json.loads(zlib.decompress(base64.b64decode(ART_GLYPHS)).decode())
    text = "%s %s %d %d" % (now.strftime("%a"), now.strftime("%b"), now.day, now.year)
    text = [c for c in text.upper() if c in glyphs or c == " "]
    size = lambda c: 34 if c == " " else glyphs[c][0]
    x = (width - sum(size(c) for c in text)) // 2 + 2
    for n, c in enumerate(text):
        if c != " ":
            top = 1414 + (n * 5) % 7  # a slightly drunk rubber stamp
            for i, row in enumerate(glyphs[c][1]):
                rows[top + i] &= ~(int(row, 16) << (width - x - size(c)))
        x += size(c)
    return png_1bit([r.to_bytes(width // 8, "big") for r in rows], width)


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
.mast{margin:0;text-align:center}.mast img,.cover img{width:100%;height:auto}
.cover{text-align:center;margin:0}
.dateline{font-family:monospace;font-size:.9em;font-weight:bold;text-align:center;
border-bottom:3px solid;margin:.2em 0 .5em;padding-bottom:.4em}
.front h2{font-size:1em;margin:1em 0 .35em;border-bottom:3px solid}
.tag{background:#000;color:#fff;font-family:sans-serif;font-weight:bold;
text-transform:uppercase;padding:.1em .5em}
.front h2 a{color:#fff;text-decoration:none}
.front .item{margin:0 0 .3em}.front .item a,.lead a{text-decoration:none;color:#000}
.front .by{font-size:.8em}
.lead{border:3px solid;padding:.5em;margin:.6em 0}
.lead h3{font-family:sans-serif;font-size:1.6em;line-height:1.1;margin:.3em 0}
.lead p{margin:0}.kick{margin:0 0 .5em;font-size:.75em}
.end{text-align:center;font-family:monospace;margin-top:1.2em}
.end img{width:28%;height:auto}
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


def tag(text):
    return '<span class="tag">%s</span>' % esc(text)


def story_page(it, pics, section=""):
    by = " \u00b7 ".join(x for x in (it["source"], stamp(it["date"])) if x)
    out = ['<p class="kick">%s</p>' % tag(section)] if section else []
    out.append("<h1>%s</h1><p class=\"by\">%s</p>" % (esc(it["title"]), esc(by)))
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
    branded, art = name == BRAND, []
    today = "%s %d, %d" % (now.strftime("%A, %B"), now.day, now.year)
    if branded:
        art = [("cover.png", make_cover(now)),
               ("mast.png", png_1bit(art_rows(ART_MAST, 1200), 1200)),
               ("icon.png", png_1bit(art_rows(ART_ICON, 360), 360))]
        front = ['<h1 class="mast"><img src="mast.png" alt="%s"/></h1>'
                 '<p class="dateline">%s<br/>STALE POSTS. FRESH INK.</p>'
                 % (esc(name), esc(today.upper()))]
    else:
        front = ['<h1 class="mast">%s</h1><p class="dateline">%s</p>'
                 % (esc(name), esc(today))]

    # Lead with the first story that has a photo.
    lead = next((i for _, its in sections for i in its if not is_video(i)
                 and any(t == "img" and x in pics for t, x in i["blocks"])), None)
    if lead:
        photo = next(x for t, x in lead["blocks"] if t == "img" and x in pics)
        words = next((x for t, x in lead["blocks"] if t == "p"), "")
        front.append(None)  # filled in once its page has a name

    if weather:
        front.append("<h2>%s</h2>" % tag("Weather"))
        front += ['<p class="item"><b>Alert: %s</b></p>' % esc(a)
                  for a in weather["alerts"]]
        front += ['<p class="item"><b>%s</b>: %s</p>' % (esc(n), esc(t))
                  for n, t in weather["lines"]]

    if mails or held:
        body = ["<h1>Your email</h1>"]
        front.append('<h2><span class="tag"><a href="mail.xhtml">Your email (%d)'
                     '</a></span></h2>' % len(mails))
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
            front.append('<h2><span class="tag"><a href="%s">%s: new videos (%d)'
                         '</a></span></h2>'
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
        if items != [lead]:
            front.append("<h2>%s</h2>" % tag(section))
        for it in items:
            count += 1
            fn = "s%03d.xhtml" % count
            files.append((fn, story_page(it, pics, section)))
            kids.append((shorten(it["title"], 60), fn, []))
            if it is lead:
                front[front.index(None)] = (
                    '<div class="lead">%s<h3><a href="%s">%s</a></h3><p>%s '
                    '<span class="by">%s</span></p></div>' % (
                        pic_tag(pics, photo), fn, esc(it["title"]),
                        esc(shorten(words, 180)), esc(it["source"])))
                continue
            front.append('<p class="item"><a href="%s">%s</a> <span class="by">'
                         '%s</span></p>' % (fn, esc(it["title"]), esc(it["source"])))
        toc.append((section, kids[0][1], kids))
    if problems:
        front.append("<h2>%s</h2>" % tag("Didn't load today") + "".join(
            '<p class="by">%s</p>' % esc(p) for p in problems))
    if branded:
        front.append('<div class="end"><img src="icon.png" alt="Sleepy TV"/>'
                     "<p>That's all of it. Go outside.</p></div>")
    files.insert(0, ("front.xhtml", page(title, '<div class="front">%s</div>' % "".join(front))))
    toc.insert(0, ("Front page", "front.xhtml", []))
    if branded:
        files.insert(0, ("cover.xhtml", page(title, '<div class="cover"><img '
                         'src="cover.png" alt="%s"/></div>' % esc(title))))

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
           '<meta property="dcterms:modified">%s</meta>%s</metadata><manifest>'
           '<item id="nav" href="nav.xhtml" properties="nav" '
           'media-type="application/xhtml+xml"/>'
           '<item id="ncx" href="toc.ncx" media-type="application/x-dtbncx+xml"/>'
           '<item id="css" href="style.css" media-type="text/css"/>%s</manifest>'
           '<spine toc="ncx">%s</spine>'
           '<guide>%s<reference type="text" title="Front page" '
           'href="front.xhtml"/></guide></package>') % (
        book, esc(title), now.strftime("%Y-%m-%d"),
        now.astimezone(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        '<meta name="cover" content="cover-image"/>' if branded else "",
        "".join('<item id="%s" href="%s" media-type="application/xhtml+xml"/>'
                % (f[:-6], f) for f, _ in files) + "".join(
            '<item id="%s" href="%s" media-type="image/%s"/>'
            % (f[:-4], f, "jpeg" if f.endswith("jpg") else f[-3:])
            for f, _ in pics.values()) + "".join(
            '<item id="%s" href="%s" media-type="image/png"%s/>' % (
                ("cover-image", f, ' properties="cover-image"')
                if f == "cover.png" else (f[:-4] + "-image", f, ""))
            for f, _ in art),
        "".join('<itemref idref="%s"/>' % f[:-6] for f, _ in files),
        '<reference type="cover" title="Cover" href="cover.xhtml"/>'
        if branded else "")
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
        for f, content in list(pics.values()) + art:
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
    cfg["name"] = ask("Name of your newspaper", old.get("name", BRAND))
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


# ---------- artwork (1-bit, packed) ----------

ART_COVER = (
    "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"
    "/Xyf2v0lfv4SUe25+v8BZO5koA=="
)
ART_MAST = (
    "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"
    "WqqbHhWOzAcZNifPBqhWqCrfr6dZPHv0a9x8quMzRxWKIYNUckjhscpce8ZjR3U9QHXLzWZMhFePvbGaU1vKKxJR"
    "v3JZWfuqewlmcJJIshr0b3jhqDCwnHP+HMrV39r57lAljXdvCh7WHm71/ZMiqqbwes+xrw+0Zup14QouCykpJP+9"
    "T5WmQrWlyO4RqtI0hIcSncZcBoifctFa2XjpUYHjfx/+8HihJ/CyBC2OXZF2oQqw0ZRXAAS/PsEMuoTcZX2qTKhW"
    "FWX433DCV2l6XujHG6DKDFV23ryKSoePeCF0HNrTZCNUUKm3tNl1ZBdxPm96Qax15UrMqFavBEQ06VE9geH9HlNt"
    "J9c6KxxV6VPVYPehU+mOTE+4UK+UM674/Ip8YalTng2aIsHhi03roapTcduwyVn5VImlglBlI8G7w6cnoDqwK7Ua"
    "oPoe7xjQFXtMUXa5eikSE69Tcfg78SJhnlL3zQ5VSgZLXGeg1F5KfRxayIYKk9t3WPLBYASz48C2Oa1GHlVjVSdR"
    "netbk4VemMuyltB5E7mChCBZ9O4W7VF9j7y+ukuVGyooWmh2soZTUcF6UPs2n6EerW+bS0CA6kBZBb2DlQ+SLSxU"
    "5QI3CQmsDs0pGuem1Kf6NO8Ik3ugKixVZMYKbdEmJaqAqHKfKkGqebll7VDZt4Ycgyv28D7qM0dFfgUR9zwI8jU1"
    "S4t+WmMtxsdhQXeo8CYq8Ys+NHzJJFGd+lSblLayIGmhO66JIFK1ktCytMtU9IfCTiFeO7jd6TBadi5AOeBPhONc"
    "7mawQ5U4x+2VUJEPlKnmLJWt+sCstAP+yMcf+lTh10Vj/W/4+VuzqRLq/RNSEMSnivX4L2XJtB6VLvbsFSFVd6xS"
    "G0vFsZIcAgjrF6auahVaUs7bC3WhveHWaDZVbQL3OjCJA3WCFueq8cksursSdTFKTNSy3iOqdUfVGqp4iqqiVmFK"
    "thj0LKrF1Y1nUFHfSSpnBCrYZbZY0WRApR3Vj1LTr6/Zo5KPLZF2j2o7slRjifSS99u7UXwpkv4x4mXrSntSO6rQ"
    "UpGFfMBvp9ulzKNqHBWXXdF7xw3PIB9bDyIupVGJT6XyeXfBylKwSK+Ekbhtg1z1xqquTHHoUtSlYoP+QbfLREUH"
    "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"
    "8vHLxy8fv3z8Qh//H5G18mQ="
)
ART_ICON = (
    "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"
    "f8/o3rCT97+8fgTXfwEGr7yk"
)
ART_GLYPHS = (
    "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"
    "g9M="
)


if __name__ == "__main__":
    main()
