#!/usr/bin/env python3
"""kindle-news 1.7 - a personal daily newspaper for Kindle.

  python3 kindle-news.py setup     first-time setup (asks a few questions)
  python3 kindle-news.py web       turn on the control panel, show its address and PIN
  python3 kindle-news.py run       build an issue and send it now
  python3 kindle-news.py run --all same, including stories already sent
  python3 kindle-news.py preview   build an issue, don't send it
  python3 kindle-news.py weekly    send a waiting Weekly Brief now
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
import fcntl
import getpass
import hashlib
import hmac
import html
import http.server
import imaplib
import io
import ipaddress
import json
import os
import re
import secrets
import shlex
import smtplib
import socket
import ssl
import struct
import subprocess
import sys
import threading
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

VERSION = "1.7"
HOME = os.path.join(os.path.expanduser("~"), ".kindle-news")
CONFIG = os.path.join(HOME, "config.json")
FEEDS = os.path.join(HOME, "feeds.txt")
STATE = os.path.join(HOME, "state.json")
WEEKLY = os.path.join(HOME, "weekly.json")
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

# The Weekly Brief arrives as an email from you to yourself with this subject.
BRIEF_SUBJECT = "Weekly Brief for Kindle"
BRIEF_SECTIONS = ["Top story", "The week ahead", "Needs your attention", "Deliveries",
                  "Last week", "Worth reading", "TL;DR"]
SIZES = {"full": 1.0, "medium": 0.5, "small": 0.2}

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


def collect_news(state, now, scale=1.0):
    rows = [(a, b, c, max(1, round(n * scale))) for a, b, c, n in read_feeds_file()]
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
    gap = (time.time() - state["last_run"]) / 86400 if state.get("last_run") else 1
    days = min(7, max(1, int(gap + 0.9)))  # reach back over skipped days
    mails, held, ids = [], 0, []
    try:
        box.select("INBOX", readonly=True)
        _, found = box.uid("SEARCH", "X-GM-RAW",
                           '"category:primary newer_than:%dd"' % days)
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
            if subject.startswith(BRIEF_SUBJECT):
                continue  # gets its own issue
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


def find_brief(cfg):
    """The newest Weekly Brief of the past week: (message id, date, html).

    Only mail in your own Sent label counts, so nobody else can put one here.
    """
    box = open_mail(cfg)
    try:
        folder = "INBOX"
        for line in box.list()[1] or []:
            text = line.decode("utf-8", "replace") if line else ""
            if "\\All" in text.split(")")[0]:
                folder = '"%s"' % text.rsplit(' "', 1)[-1].strip('"')
        if box.select(folder, readonly=True)[0] != "OK":
            box.select("INBOX", readonly=True)
        _, found = box.uid("SEARCH", "X-GM-RAW", '"in:sent from:me newer_than:7d '
                           'subject:(%s)"' % BRIEF_SUBJECT)
        for uid in reversed((found[0] or b"").split()):
            _, data = box.uid("FETCH", uid.decode(), "(BODY.PEEK[]<0.2000000>)")
            raw = next((d[1] for d in data if isinstance(d, tuple)), None)
            if not raw:
                continue
            msg = email.message_from_bytes(raw, policy=email.policy.default)
            sender = email.utils.parseaddr(str(msg["from"] or ""))[1].lower()
            if (sender != cfg["gmail"].lower() or not
                    clean(str(msg["subject"])).startswith(BRIEF_SUBJECT)):
                continue
            part = msg.get_body(preferencelist=("html", "plain"))
            if part is None:
                continue
            source = part.get_content()
            if part.get_content_type() != "text/html":
                source = "".join("<p>%s</p>" % html.escape(x)
                                 for x in re.split(r"\n\s*\n", source))
            key = clean(str(msg["message-id"] or "")) or uid.decode()
            return key, when(str(msg["date"] or "")), source
    finally:
        try:
            box.logout()
        except Exception:
            pass
    return None


class Tidy(HTMLParser):
    """Rebuild simple HTML as strict XHTML, split into (heading, body) parts."""
    KEEP = {"p": "p", "ul": "ul", "ol": "ol", "li": "li", "h3": "h3", "h4": "h3",
            "strong": "b", "b": "b", "em": "i", "i": "i", "a": "a",
            "blockquote": "blockquote", "div": "p"}
    DROP = {"script", "style", "head", "title"}

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.parts, self.open, self.drop, self.heading = [["", ""]], [], 0, None

    def put(self, text):
        self.parts[-1][1] += text

    def close_to(self, depth):
        while len(self.open) > depth:
            self.put("</%s>" % self.open.pop())

    def handle_starttag(self, tag, attrs):
        if tag in self.DROP:
            self.drop += 1
        elif self.drop:
            return
        elif tag in ("h1", "h2"):
            self.close_to(0)
            self.heading = ""
        elif tag == "br" and self.open and self.heading is None:
            self.put("<br/>")
        elif tag in self.KEEP and self.heading is None:
            new = self.KEEP[tag]
            if new in ("p", "h3", "ul", "ol", "blockquote"):
                # blocks can't sit inside a paragraph, a heading or a link
                for n, t in enumerate(self.open):
                    if t in ("p", "h3", "b", "i", "a"):
                        self.close_to(n)
                        break
            if new == "li":
                lists = [n for n, t in enumerate(self.open) if t in ("ul", "ol")]
                if not lists:
                    self.close_to(0)
                    self.put("<ul>")
                    self.open.append("ul")
                    lists = [0]
                self.close_to(lists[-1] + 1)
            elif self.open and self.open[-1] in ("ul", "ol"):
                return
            if new in ("b", "i", "a") and (new in self.open or not self.open):
                if new in self.open:
                    return
                self.put("<p>")
                self.open.append("p")
            href = dict(attrs).get("href") or ""
            if new == "a":
                if not href.startswith(("http://", "https://")):
                    return
                self.put('<a href="%s">' % esc(href))
            else:
                self.put("<%s>" % new)
            self.open.append(new)

    def handle_endtag(self, tag):
        if tag in self.DROP:
            self.drop = max(0, self.drop - 1)
        elif self.drop:
            return
        elif tag in ("h1", "h2") and self.heading is not None:
            self.parts.append([clean(self.heading), ""])
            self.heading = None
        elif self.KEEP.get(tag) in self.open:
            at = len(self.open) - 1 - self.open[::-1].index(self.KEEP[tag])
            self.close_to(at)

    def handle_data(self, data):
        if self.drop:
            return
        if self.heading is not None:
            self.heading += data
            return
        text = re.sub(r"\s+", " ", data)
        if not text.strip() and (not self.open or self.open[-1] in ("ul", "ol")):
            return
        if not self.open or self.open[-1] in ("ul", "ol", "blockquote"):
            block = "li" if self.open and self.open[-1] != "blockquote" else "p"
            self.put("<%s>" % block)
            self.open.append(block)
        lead = " " if text[:1] == " " else ""
        tail = " " if text[-1:] == " " and text.strip() else ""
        self.put(lead + esc(text) + tail)


def tidy_sections(source):
    t = Tidy()
    t.feed(source)
    t.close()
    if t.heading is not None:
        t.parts.append([clean(t.heading), ""])
    t.close_to(0)
    empty = re.compile(r"<(p|b|i|h3|li)>\s*(<br/>)*\s*</\1>")
    out = []
    for heading, body in t.parts:
        while empty.search(body):
            body = empty.sub("", body)
        if body.strip():
            out.append((heading, body))
    return out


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


def make_cover(now, art=None):
    """The cover, with the date stamped in black on its paper label."""
    width = 1200
    rows = [int.from_bytes(r, "big") for r in art_rows(art or ART_COVER, width)]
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
.weekly{font-size:.95em;line-height:1.35}
.weekly h2{font-size:.9em;margin:1.2em 0 .5em;border-bottom:3px solid}
.weekly .lead h2{margin-top:0}.weekly .lead p{margin:0 0 .5em}
.weekly h3{font-family:sans-serif;font-size:1.05em;margin:.8em 0 .2em}
.weekly ul,.weekly ol{margin:0 0 .6em;padding-left:1.2em}.weekly li{margin:0 0 .4em}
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

    write_epub(path, title, "Daily edition", now, files, toc,
               list(pics.values()), art)
    return title, count


def write_epub(path, title, author, now, files, toc, pics, art):
    """Package finished pages. Art, when given, includes the cover."""
    branded = bool(art)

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
           '<dc:language>en</dc:language><dc:creator>%s</dc:creator><dc:date>%s</dc:date>'
           '<meta property="dcterms:modified">%s</meta>%s</metadata><manifest>'
           '<item id="nav" href="nav.xhtml" properties="nav" '
           'media-type="application/xhtml+xml"/>'
           '<item id="ncx" href="toc.ncx" media-type="application/x-dtbncx+xml"/>'
           '<item id="css" href="style.css" media-type="text/css"/>%s</manifest>'
           '<spine toc="ncx">%s</spine>'
           '<guide>%s<reference type="text" title="Front page" '
           'href="front.xhtml"/></guide></package>') % (
        book, esc(title), esc(author), now.strftime("%Y-%m-%d"),
        now.astimezone(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        '<meta name="cover" content="cover-image"/>' if branded else "",
        "".join('<item id="%s" href="%s" media-type="application/xhtml+xml"/>'
                % (f[:-6], f) for f, _ in files) + "".join(
            '<item id="%s" href="%s" media-type="image/%s"/>'
            % (f[:-4], f, "jpeg" if f.endswith("jpg") else f[-3:])
            for f, _ in pics) + "".join(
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
        for f, content in pics + art:
            z.writestr("OEBPS/" + f, content, zipfile.ZIP_STORED)


def build_weekly(path, now, sections):
    """The Weekly Brief: one long front page, with the first section boxed."""
    title = "Weekly Brief - %s %d, %d" % (now.strftime("%b"), now.day, now.year)
    start = now - dt.timedelta(days=6)
    span = "%s %d \u2013 %s %d, %d" % (start.strftime("%B"), start.day,
                                      now.strftime("%B"), now.day, now.year)
    art = [("cover.png", make_cover(now, ART_WCOVER)),
           ("mast.png", png_1bit(art_rows(ART_WMAST, 1200), 1200)),
           ("icon.png", png_1bit(art_rows(ART_ICON, 360), 360))]
    out = ['<h1 class="mast"><img src="mast.png" alt="Weekly Brief"/></h1>'
           '<p class="dateline">%s<br/>SEVEN DAYS. ONE PAPER. NO REFUNDS.</p>'
           % esc(span.upper())]
    toc = [("Front page", "front.xhtml", [])]
    for n, (heading, body) in enumerate(sections):
        label = heading or "The week"
        toc.append((label, "front.xhtml#p%d" % n, []))
        out.append('<div class="%s" id="p%d"><h2>%s</h2>%s</div>'
                   % ("lead" if n == 0 else "part", n, tag(label), body))
    out.append('<div class="end"><img src="icon.png" alt="Sleepy TV"/>'
               "<p>See you next Sunday. Hydrate.</p></div>")
    files = [("cover.xhtml", page(title, '<div class="cover"><img src="cover.png" '
                                  'alt="%s"/></div>' % esc(title))),
             ("front.xhtml", page(title, '<div class="weekly">%s</div>'
                                  % "".join(out)))]
    write_epub(path, title, "Sunday edition", now, files, toc, [], art)
    return title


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


def paused_until(cfg, now):
    """'' when not paused, 'forever', or the date the paper comes back."""
    until = cfg.get("paused") or ""
    return until if until == "forever" or until > now.date().isoformat() else ""


def due_on(cfg, state, day):
    """Is `day` one of the days the daily paper goes out?"""
    if (day.weekday() + 1) % 7 not in (cfg.get("days") or range(7)):
        return False
    last, every = state.get("last_day"), cfg.get("every", 1)
    if every < 2 or not last:
        return True
    y, m, d = (int(x) for x in last.split("-"))
    gap = (day - dt.date(y, m, d)).days
    return gap <= 0 or gap >= every


def one_at_a_time():
    """Stop two copies from sending at once. Keep the result until done."""
    lock = open(os.path.join(HOME, "lock"), "w")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        sys.exit("  already busy sending something.")
    return lock


def run(deliver=True, scheduled=False, everything=False):
    cfg = load(CONFIG, None)
    if cfg is None:
        sys.exit("Not set up yet. Run: python3 kindle-news.py setup")
    state, now = load(STATE, {}), dt.datetime.now().astimezone()
    if scheduled and (paused_until(cfg, now) or not cfg.get("daily", True)
                      or not due_on(cfg, state, now.date())):
        print("%s  no paper today, as asked." % now.strftime("%Y-%m-%d %H:%M"))
        return
    if everything:
        state = {k: v for k, v in state.items() if k == "last_day"}
    print("%s  building issue..." % now.strftime("%Y-%m-%d %H:%M"))
    upgrade_feeds()
    sections, problems = collect_news(state, now, SIZES.get(cfg.get("size"), 1.0))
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
    if scheduled:
        state["last_day"] = now.date().isoformat()
    if ids is not None:
        state["mail"] = ids
    save(STATE, state)
    old = sorted(f for f in os.listdir(HOME) if re.match(r"news-.*\.epub$", f))
    for f in old[:-7]:
        os.remove(os.path.join(HOME, f))
    print("  sent to your Kindle.")


def brief_ready(cfg, written, now):
    """Has the chosen delivery day and hour come round since it was written?"""
    written = written.astimezone(now.tzinfo)
    wait = (cfg.get("weekly_day", 0) - (written.weekday() + 1)) % 7
    at = (written + dt.timedelta(days=wait)).replace(
        hour=cfg.get("weekly_hour", 18), minute=0, second=0, microsecond=0)
    return now >= at


def weekly(scheduled=False, again=False):
    """Send the newest Weekly Brief, once."""
    cfg = load(CONFIG, None)
    if cfg is None:
        sys.exit("Not set up yet. Run: python3 kindle-news.py setup")
    now = dt.datetime.now().astimezone()
    if scheduled and (paused_until(cfg, now) or not cfg.get("weekly", True)):
        return
    found = find_brief(cfg)
    if not found or (not again and load(WEEKLY, {}).get("sent") == found[0]):
        print("  no new Weekly Brief waiting.")
        return
    key, date, source = found
    if scheduled and date and not brief_ready(cfg, date, now):
        print("  the Weekly Brief is waiting for its delivery day.")
        return
    skip = {s.lower() for s in cfg.get("weekly_skip", [])}
    sections = tidy_sections(source)
    sections = [s for s in sections if s[0].lower() not in skip] or sections
    if not sections:
        print("  the Weekly Brief email was empty, so nothing sent.")
        return
    path = os.path.join(HOME, "weekly.epub")
    title = build_weekly(path, (date or dt.datetime.now(dt.timezone.utc))
                         .astimezone(), sections)
    os.chmod(path, 0o600)
    send(cfg, path, title)
    save(WEEKLY, {"sent": key})
    print("  %s sent to your Kindle." % title)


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


def read_crontab():
    got = subprocess.run(["crontab", "-l"], stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, universal_newlines=True)
    if got.returncode and "no crontab" not in got.stderr.lower():
        raise RuntimeError(got.stderr.strip())
    return got.stdout.splitlines()


def get_times(cfg):
    """Delivery times as (hour, minute); older versions kept them only in cron."""
    times = [t for x in cfg.get("times", []) for t in parse_times(x)]
    if not times:
        for l in read_crontab():
            m = re.match(r"^(\d+) (\d+) \* \* \* .* run .*# kindle-news$", l)
            if m:
                times.append((int(m.group(2)), int(m.group(1))))
    return times or [(6, 30)]


def schedule(cfg):
    keep = [l for l in read_crontab() if "# kindle-news" not in l]
    line = lambda when, what: "%s %s # kindle-news" % (
        when, ("%s %s %s >> %s 2>&1" % (
            shlex.quote(sys.executable), shlex.quote(os.path.abspath(__file__)),
            what, shlex.quote(LOG))).replace("%", r"\%"))
    days = cfg.get("days") or list(range(7))
    days = "*" if len(days) == 7 else ",".join(str(d) for d in days)
    keep += [line("%d %d * * %s" % (m, h, days), "run --scheduled")
             for h, m in get_times(cfg)]
    # Look for the Weekly Brief through the evening; the daily run catches stragglers.
    keep.append(line("5,35 %d-23 * * %d" % (cfg.get("weekly_hour", 18),
                                           cfg.get("weekly_day", 0)),
                     "weekly --scheduled"))
    if cfg.get("web_pin"):
        keep.append(line("@reboot", "serve"))
        keep.append(line("*/10 * * * *", "serve"))  # back up if it ever stops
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
                            ",".join("%02d:%02d" % t for t in get_times(old)),
                            parse_times))
    cfg["times"] = ["%02d:%02d" % t for t in times]
    save(CONFIG, cfg)
    if not os.path.exists(FEEDS):
        with open(FEEDS, "w", encoding="utf-8") as f:
            f.write(DEFAULT_FEEDS)
    schedule(cfg)
    print("\nScheduled. Sending your first issue now (takes a minute or so)...")
    run()
    print("\nDone! For a control panel you can open in a browser, run:\n"
          "  python3 %s web" % shlex.quote(os.path.abspath(__file__)))


# ---------- control panel ----------

PANEL_CSS = """*{box-sizing:border-box}
body{margin:0;background:#e9e6df;color:#111;font:17px/1.4 Georgia,serif}
main{max-width:640px;margin:0 auto;background:#fff;min-height:100vh;padding-bottom:3em}
main>img{display:block;width:100%}form,.pad{padding:0 18px}
h2{margin:1.8em 0 .8em;border-bottom:4px solid #111;font-size:1em}
.tag{background:#111;color:#fff;font:bold .95em/1 Impact,"Arial Narrow",sans-serif;
letter-spacing:.06em;text-transform:uppercase;padding:.35em .6em;display:inline-block}
label.row{display:flex;justify-content:space-between;align-items:center;gap:14px;
min-height:48px;border-bottom:1px dashed #999;padding:6px 0;cursor:pointer}
label.row small,.note{color:#555;font-size:.85em}label.row span{flex:1}
.note{margin:.5em 0}input,select,button{font:inherit;color:#111}
select,input[type=time],input[type=number],input[type=text],input[type=url],
input[type=password]{border:2px solid #111;background:#fff;padding:8px;min-height:44px;
border-radius:0;max-width:100%}
input[type=number]{width:4.4em}.wide{width:100%;margin:.3em 0}
input[type=checkbox].sw{appearance:none;-webkit-appearance:none;width:58px;height:32px;
border:3px solid #111;background:#fff;position:relative;flex:none;margin:0;cursor:pointer}
input.sw:before{content:"";position:absolute;left:3px;top:3px;width:20px;height:20px;
background:#111}input.sw:checked{background:#111}
input.sw:checked:before{left:29px;background:#fff}
input[type=radio]{width:24px;height:24px;accent-color:#111;flex:none;margin:0}
.days{display:flex;flex-wrap:wrap;gap:6px;margin:.4em 0 1em}
.days label{border:2px solid #111;padding:9px 10px;cursor:pointer;min-height:44px}
.days input{accent-color:#111;width:18px;height:18px;vertical-align:-3px}
button{border:3px solid #111;background:#fff;padding:12px 16px;font-weight:bold;
min-height:48px;cursor:pointer;margin:.3em .3em .3em 0}
button.go{background:#111;color:#fff;width:100%;font-size:1.1em;margin:1.2em 0 0}
:focus-visible{outline:3px solid #06c;outline-offset:2px}
.msg{background:#111;color:#fff;padding:12px 18px;margin:0;font-weight:bold}
.status{border:4px solid #111;margin:18px;padding:12px 16px}.status p{margin:.2em 0}
.big{font:1.5em/1.15 Impact,"Arial Narrow",sans-serif}
pre{white-space:pre-wrap;overflow-wrap:anywhere;font-size:.75em;background:#f3f1ec;padding:10px}
summary{cursor:pointer;min-height:44px;padding:10px 0;font-weight:bold}
"""
DAYS = ["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"]


def option(value, label, current):
    return '<option value="%s"%s>%s</option>' % (
        esc(str(value)), " selected" if str(value) == str(current) else "", esc(label))


def switch(name, label, on, note=""):
    return ('<label class="row"><span>%s%s</span><input type="checkbox" class="sw" '
            'name="%s" value="1"%s></label>' % (
                esc(label), "<br><small>%s</small>" % esc(note) if note else "",
                esc(name), " checked" if on else ""))


def clock(h, m=0):
    return "%d:%02d %s" % (h % 12 or 12, m, "AM" if h < 12 else "PM")


def feed_id(url):
    return hashlib.sha256(url.encode("utf-8")).hexdigest()[:12]


def feed_rows():
    """Every feed in feeds.txt, including ones switched off with a #."""
    rows = []
    with open(FEEDS, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            on = not line.startswith("#")
            parts = [p.strip() for p in line.lstrip("# ").split("|")]
            if len(parts) >= 3 and parts[2].startswith("http"):
                limit = int(parts[3]) if len(parts) > 3 and parts[3].isdigit() else 5
                rows.append([on] + parts[:3] + [limit])
    return rows


def save_feeds(rows):
    text = DEFAULT_FEEDS.split("\n\n")[0] + "\n\n" + "".join(
        "%s%s | %s | %s | %d\n" % ("" if on else "# ", section, name, url, limit)
        for on, section, name, url, limit in rows)
    tmp = FEEDS + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(text)
    os.replace(tmp, FEEDS)


def next_issue(cfg, state, now):
    """When the next daily issue is due, or None."""
    until = paused_until(cfg, now)
    if until == "forever" or not cfg.get("daily", True):
        return None
    for ahead in range(0, 40):
        day = now.date() + dt.timedelta(days=ahead)
        if (until and day.isoformat() < until) or not due_on(cfg, state, day):
            continue
        for h, m in sorted(get_times(cfg)):
            at = now.replace(year=day.year, month=day.month, day=day.day, hour=h,
                             minute=m, second=0, microsecond=0)
            if at > now:
                return at
    return None


def panel_page(cfg, message=""):
    state, now = load(STATE, {}), dt.datetime.now().astimezone()
    until, coming = paused_until(cfg, now), next_issue(cfg, state, now)
    if until:
        head = "Paused" if until == "forever" else "Paused until " + until
    elif coming:
        head = "Next paper: %s, %s" % (coming.strftime("%A"), clock(coming.hour, coming.minute))
    else:
        head = "Daily paper is off"
    last = state.get("last_run")
    last = stamp(dt.datetime.fromtimestamp(last, dt.timezone.utc)) if last else "never"
    days, every = cfg.get("days") or list(range(7)), cfg.get("every", 1)
    freq = "days" if len(days) < 7 else {2: "other", 3: "third"}.get(every, "daily")
    times = sorted(get_times(cfg))
    tval = lambda i: "%02d:%02d" % times[i] if len(times) > i else ""
    skip = cfg.get("weekly_skip", [])
    out = ['<img src="/mast.png" alt="Last Night\'s Internet">']
    if message:
        out.append('<p class="msg" role="status">%s</p>' % esc(message))
    out.append('<div class="status"><p class="big">%s</p><p>Last sent: %s</p></div>'
               % (esc(head), esc(last)))
    out.append('<form method="post" action="/save"><h2>%s</h2>' % tag("Too much?"))
    out.append('<label class="row"><span>Pause everything</span><select name="paused">%s'
               '</select></label>' % "".join(
                   ([option("keep", "Until " + until, "keep")]
                    if until and until != "forever" else []) +
                   [option("", "No, keep it coming", "" if not until else "x"),
                    option("3", "For 3 days", ""), option("7", "For a week", "x"),
                    option("14", "For 2 weeks", "x"),
                    option("forever", "Until I turn it back on", until)]))
    out.append('<label class="row"><span>Paper size</span><select name="size">%s</select>'
               '</label>' % "".join(option(v, l, cfg.get("size", "full")) for v, l in (
                   ("full", "Full"), ("medium", "About half"), ("small", "Just a few"))))
    out.append("<h2>%s</h2>" % tag("Daily paper"))
    out.append(switch("daily", "Send the daily paper", cfg.get("daily", True)))
    for value, label in (("daily", "Every day"), ("other", "Every other day"),
                         ("third", "Every 3 days"), ("days", "Only on the days I pick")):
        out.append('<label class="row"><span>%s</span><input type="radio" name="freq" '
                   'value="%s"%s></label>' % (label, value,
                                              " checked" if freq == value else ""))
    out.append('<div class="days">%s</div>' % "".join(
        '<label><input type="checkbox" name="day" value="%d"%s> %s</label>'
        % (n, " checked" if n in days else "", d[:3]) for n, d in enumerate(DAYS)))
    out.append('<label class="row"><span>Delivery time</span><input type="time" '
               'name="time1" value="%s" required></label>' % tval(0))
    out.append('<label class="row"><span>Second delivery<br><small>Leave blank for one '
               'a day</small></span><input type="time" name="time2" value="%s"></label>'
               % tval(1))
    out.append(switch("include_email", "Email previews", cfg.get("include_email", True)))
    out.append(switch("pictures", "Pictures", cfg.get("pictures", True)))
    out.append(switch("weather", "Weather", bool(cfg.get("weather", WEATHER))))
    out.append("<h2>%s</h2>" % tag("Weekly Brief"))
    out.append(switch("weekly", "Send the Weekly Brief", cfg.get("weekly", True)))
    out.append('<label class="row"><span>Deliver on</span><select name="weekly_day">%s'
               '</select></label>' % "".join(option(n, d, cfg.get("weekly_day", 0))
                                             for n, d in enumerate(DAYS)))
    out.append('<label class="row"><span>From</span><select name="weekly_hour">%s'
               '</select></label>' % "".join(option(h, clock(h), cfg.get("weekly_hour", 18))
                                             for h in range(5, 23)))
    out.append('<p class="note">Claude writes it on Sundays at 5:42 PM. Pick an '
               'earlier Sunday time and it goes out as soon as it is ready.</p><p><b>Sections to keep</b></p>')
    for s in BRIEF_SECTIONS:
        out.append(switch("sec:" + s, s, s not in skip))
    out.append('<button class="go">Save settings</button></form>')

    out.append('<form method="post" action="/send"><h2>%s</h2>'
               '<button name="what" value="run">Send what\'s new</button>'
               '<button name="what" value="full">Send a full issue</button>'
               '<button name="what" value="weekly">Send the latest Weekly Brief</button>'
               '<p class="note">These work even while paused.</p></form>' % tag("Send now"))

    out.append('<form method="post" action="/feeds"><h2>%s</h2>' % tag("Sources"))
    for on, section, name, url, limit in feed_rows():
        i = feed_id(url)
        out.append('<label class="row"><span>%s<br><small>%s</small></span>'
                   '<input type="number" name="max:%s" value="%d" min="1" max="30" '
                   'aria-label="Most stories from %s"><input type="checkbox" class="sw" '
                   'name="on:%s" value="1"%s></label>' % (
                       esc(name), esc(section), i, limit, esc(name), i,
                       " checked" if on else ""))
    out.append('<p class="note">The number is the most stories you get from that source.'
               '</p><button class="go">Save sources</button></form>')
    names = sorted({r[1] for r in feed_rows()})
    out.append('<form method="post" action="/addfeed"><details><summary>Add a source'
               '</summary><input class="wide" type="url" name="url" required '
               'placeholder="Feed address (https://...)" aria-label="Feed address">'
               '<input class="wide" type="text" name="name" required maxlength="40" '
               'placeholder="Name" aria-label="Name"><input class="wide" type="text" '
               'name="section" required maxlength="40" list="secs" '
               'placeholder="Section" aria-label="Section"><datalist id="secs">%s'
               '</datalist><button>Test it and add it</button></details></form>'
               % "".join('<option value="%s">' % esc(n) for n in names))
    try:
        with open(LOG, encoding="utf-8", errors="replace") as f:
            tail = f.read()[-1800:]
    except FileNotFoundError:
        tail = "Nothing yet."
    out.append('<div class="pad"><details><summary>Recent activity</summary><pre>%s</pre>'
               '</details><form method="post" action="/logout" style="padding:0">'
               '<button>Log out</button></form><p class="note">kindle-news %s</p></div>'
               % (html.escape(tail), VERSION))
    return "".join(out)


def login_page(message=""):
    return ('<img src="/mast.png" alt="Last Night\'s Internet">%s<form method="post" '
            'action="/login"><h2>%s</h2><input class="wide" type="password" name="pin" '
            'inputmode="numeric" autocomplete="current-password" aria-label="PIN" '
            'placeholder="PIN" autofocus required><button class="go">Let me in</button>'
            '<p class="note">Forgot it? Run <b>python3 ~/kindle-news.py web</b> on the '
            'Pi.</p></form>' % (
                '<p class="msg" role="alert">%s</p>' % esc(message) if message else "",
                tag("Who goes there?")))


def apply_settings(cfg, form):
    """Update cfg from the submitted form. Returns an error message or ''."""
    one = lambda k: (form.get(k) or [""])[0]
    times = [parse_times(one(k)[:5]) for k in ("time1", "time2") if one(k)]
    if not times or not all(times):
        return "Pick a delivery time."
    freq = one("freq")
    days = sorted({int(d) for d in form.get("day", []) if d in "0123456" and d})
    if freq == "days" and not days:
        return "Pick at least one day, or choose another schedule."
    paused = one("paused")
    if paused in ("3", "7", "14"):
        cfg["paused"] = (dt.date.today() + dt.timedelta(days=int(paused))).isoformat()
    elif paused in ("", "forever"):
        cfg["paused"] = paused
    cfg["times"] = sorted({"%02d:%02d" % t[0] for t in times})
    cfg["days"] = days if freq == "days" else list(range(7))
    cfg["every"] = {"other": 2, "third": 3}.get(freq, 1)
    if one("size") in SIZES:
        cfg["size"] = one("size")
    for key in ("daily", "include_email", "pictures", "weekly"):
        cfg[key] = bool(one(key))
    if not one("weather"):
        if cfg.get("weather", WEATHER):
            cfg["weather_place"] = cfg.get("weather", WEATHER)
        cfg["weather"] = ""
    elif not cfg.get("weather", WEATHER):
        cfg["weather"] = cfg.get("weather_place") or WEATHER
    if one("weekly_day") in list("0123456"):
        cfg["weekly_day"] = int(one("weekly_day"))
    if one("weekly_hour").isdigit() and 5 <= int(one("weekly_hour")) <= 22:
        cfg["weekly_hour"] = int(one("weekly_hour"))
    cfg["weekly_skip"] = [s for s in BRIEF_SECTIONS if not one("sec:" + s)]
    return ""


def background(*args):
    """Start this script again on its own, writing to the log."""
    with open(LOG, "a") as log:
        return subprocess.Popen(
            [sys.executable, os.path.abspath(__file__)] + list(args), stdout=log,
            stderr=log, stdin=subprocess.DEVNULL, start_new_session=True)


class Panel(http.server.BaseHTTPRequestHandler):
    server_version, sys_version, timeout = "kindle-news", "", 20
    tries, images, gate = {}, {}, threading.Lock()

    def log_message(self, *args):
        pass

    def reply(self, body, code=200, kind="text/html; charset=utf-8", extra=()):
        if isinstance(body, str):
            body = ('<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><meta '
                    'name="viewport" content="width=device-width,initial-scale=1">'
                    '<title>Last Night\'s Internet</title><link rel="icon" '
                    'href="/icon.png"><style>%s</style></head><body><main>%s</main>'
                    '</body></html>' % (PANEL_CSS, body)).encode("utf-8")
        self.send_response(code)
        for k, v in (("Content-Type", kind), ("Content-Length", str(len(body))),
                     ("X-Frame-Options", "DENY"), ("Referrer-Policy", "same-origin"),
                     ("X-Content-Type-Options", "nosniff"),
                     ("Content-Security-Policy", "default-src 'none'; img-src 'self'; "
                      "style-src 'unsafe-inline'; form-action 'self'; "
                      "frame-ancestors 'none'")) + tuple(extra):
            self.send_header(k, v)
        if kind.startswith("text/html"):
            self.send_header("Cache-Control", "no-store")
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)

    def go_home(self, note="", extra=()):
        self.reply(b"", 303, extra=(("Location", "/" + ("?m=" + note if note else "")),)
                   + tuple(extra))

    def at_home(self):
        """Only devices on the home network or its VPN may connect."""
        ip = ipaddress.ip_address(self.client_address[0].split("%")[0])
        ip = getattr(ip, "ipv4_mapped", None) or ip
        return not ip.is_global

    def token(self, cfg):
        return hmac.new(cfg["web_key"].encode(), cfg["web_pin"].encode(),
                        hashlib.sha256).hexdigest()

    def signed_in(self, cfg):
        m = re.search(r"(?:^|;\s*)kn=([0-9a-f]{64})", self.headers.get("Cookie") or "")
        return bool(m) and hmac.compare_digest(m.group(1), self.token(cfg))

    def do_GET(self):
        path = self.path.split("?")[0]
        if not self.at_home():
            return self.reply("<p>No.</p>", 403)
        if path == "/ping":
            return self.reply(b"kindle-news", kind="text/plain")
        if path in ("/mast.png", "/icon.png"):
            if path not in self.images:
                art, width = {"/mast.png": (ART_MAST, 1200),
                              "/icon.png": (ART_ICON, 360)}[path]
                self.images[path] = png_1bit(art_rows(art, width), width)
            return self.reply(self.images[path], kind="image/png")
        if path != "/":
            return self.reply("<p class='pad'>Nothing here.</p>", 404)
        cfg = load(CONFIG, {})
        if not self.signed_in(cfg):
            return self.reply(login_page())
        code = urllib.parse.parse_qs(self.path.partition("?")[2]).get("m", [""])[0]
        self.reply(panel_page(cfg, MESSAGES.get(code, "")))

    do_HEAD = do_GET

    def do_POST(self):
        if not self.at_home():
            return self.reply("<p>No.</p>", 403)
        origin = self.headers.get("Origin")
        if origin and origin != "null" and \
                urllib.parse.urlsplit(origin).netloc != self.headers.get("Host"):
            return self.reply("<p>No.</p>", 403)
        size = self.headers.get("Content-Length") or "0"
        if not size.isdigit() or int(size) > 100000:
            return self.reply("<p>Too big.</p>", 413)
        form = urllib.parse.parse_qs(self.rfile.read(int(size)).decode("utf-8", "replace"))
        one = lambda k: (form.get(k) or [""])[0].strip()
        with self.gate:
            cfg = load(CONFIG, {})
            if self.path == "/login":
                return self.login(cfg, one("pin"))
            if not self.signed_in(cfg):
                return self.reply(login_page("Log in first."), 403)
            if self.path == "/save":
                error = apply_settings(cfg, form)
                if error:
                    return self.reply(panel_page(load(CONFIG, {}), error))
                save(CONFIG, cfg)
                try:
                    schedule(cfg)
                except Exception as e:
                    return self.reply(panel_page(cfg, "Saved, but the schedule didn't "
                                                 "update: " + shorten(str(e), 120)))
                return self.go_home("saved")
            if self.path == "/send":
                what = {"run": ["run"], "full": ["run", "--all"],
                        "weekly": ["weekly", "--again"]}.get(one("what"))
                if what:
                    background(*what)
                    return self.go_home("weekly" if what[0] == "weekly" else "sending")
            if self.path == "/feeds":
                rows = feed_rows()
                for row in rows:
                    i = feed_id(row[3])
                    if "max:" + i in form:
                        row[0] = bool(one("on:" + i))
                        if one("max:" + i).isdigit():
                            row[4] = min(30, max(1, int(one("max:" + i))))
                save_feeds(rows)
                return self.go_home("feeds")
            if self.path == "/logout":
                return self.go_home(extra=(("Set-Cookie", "kn=; Max-Age=0; Path=/"),))
        if self.path == "/addfeed":
            return self.add_feed(cfg, one("url"), one("name"), one("section"))
        self.reply("<p class='pad'>Nothing here.</p>", 404)

    def login(self, cfg, pin):
        ip, now = self.client_address[0], time.time()
        recent = [t for t in self.tries.get(ip, []) if now - t < 300]
        if len(recent) >= 5:
            return self.reply(login_page("Too many tries. Wait 5 minutes."), 429)
        if not hmac.compare_digest(pin.encode(), cfg["web_pin"].encode()):
            self.tries[ip] = recent + [now]
            return self.reply(login_page("Wrong PIN."), 403)
        self.tries.pop(ip, None)
        self.go_home(extra=(("Set-Cookie", "kn=%s; Max-Age=31536000; Path=/; HttpOnly; "
                             "SameSite=Strict" % self.token(cfg)),))

    def add_feed(self, cfg, url, name, section):
        name, section = (clean(x.replace("|", "/").lstrip("# ")) for x in (name, section))
        url = clean(url)
        if not name or not section or "|" in url or " " in url:
            return self.reply(panel_page(cfg, "Fill in all three boxes."))
        if any(r[3] == url for r in feed_rows()):
            return self.reply(panel_page(cfg, "You already have that one."))
        try:
            found = len(parse_feed(fetch(url)[0]))
        except Exception:
            found = 0
        if not found:
            return self.reply(panel_page(cfg, "That address isn't a feed I can read. "
                                         "Try the site's RSS link."))
        with self.gate:
            rows = feed_rows()
            at = max([n for n, r in enumerate(rows) if r[1] == section] or [len(rows)])
            rows.insert(at + 1, [True, section, name, url, 5])
            save_feeds(rows)
        self.go_home("added")


MESSAGES = {
    "saved": "Saved. Fife yeah.", "feeds": "Sources saved.",
    "added": "Source added.",
    "sending": "On it. Give it a few minutes, then sync your Kindle.",
    "weekly": "Sending the latest Weekly Brief, if there is one from this week."}


def panel_running(port):
    try:
        with urllib.request.urlopen("http://127.0.0.1:%d/ping" % port, timeout=4) as r:
            return r.read(20) == b"kindle-news"
    except Exception:
        return False


def serve():
    """Run the control panel. Exits quietly if it is already running."""
    cfg = load(CONFIG, {})
    if not cfg.get("web_pin") or panel_running(cfg["web_port"]):
        return
    me = os.path.abspath(__file__)
    started = os.stat(me).st_mtime
    server = http.server.ThreadingHTTPServer(("", cfg["web_port"]), Panel)
    server.daemon_threads = True
    threading.Thread(target=server.serve_forever, daemon=True).start()
    while True:  # restart into a new version after an update
        time.sleep(3)
        try:
            if os.stat(me).st_mtime != started:
                started = os.stat(me).st_mtime
                with open(me, encoding="utf-8") as f:
                    compile(f.read(), me, "exec")
                server.shutdown()
                server.server_close()
                os.execv(sys.executable, [sys.executable, me, "serve"])
        except (OSError, SyntaxError, ValueError):
            pass


def web():
    """Turn the control panel on and say where it is."""
    cfg = load(CONFIG, None)
    if cfg is None:
        sys.exit("Not set up yet. Run: python3 kindle-news.py setup")
    upgrade_feeds()
    cfg.setdefault("web_pin", "%06d" % secrets.randbelow(1000000))
    cfg.setdefault("web_key", secrets.token_hex(32))
    cfg["times"] = ["%02d:%02d" % t for t in get_times(cfg)]
    port = cfg.get("web_port", 8765)
    if not panel_running(port):
        for port in range(port, port + 20):
            try:
                with socket.socket() as s:
                    s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
                    s.bind(("", port))
                break
            except OSError:
                continue
    cfg["web_port"] = port
    save(CONFIG, cfg)
    schedule(cfg)
    if not panel_running(port):
        background("serve")
        for _ in range(20):
            time.sleep(0.5)
            if panel_running(port):
                break
        else:
            sys.exit("The panel didn't start. Look at " + LOG)
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
        try:
            s.connect(("192.0.2.1", 9))
            ip = s.getsockname()[0]
        except OSError:
            ip = socket.gethostname()
    print("Your control panel is on.\n\n  Address:  http://%s:%d\n  PIN:      %s\n\n"
          "It works on your home network and starts by itself after a reboot."
          % (ip, port, cfg["web_pin"]))


def main():
    args = sys.argv[1:]
    command, flags = (args or [""])[0], set(args[1:])
    if command == "times" and len(args) == 2:
        times = parse_times(args[1])
        if not times:
            sys.exit("Use 24-hour times, like 06:30 or 06:30,17:30")
        cfg = load(CONFIG, None)
        if cfg is None:
            sys.exit("Not set up yet. Run: python3 kindle-news.py setup")
        cfg["times"] = ["%02d:%02d" % t for t in times]
        save(CONFIG, cfg)
        schedule(cfg)
        print("Delivery time is now " + " and ".join("%02d:%02d" % t for t in times) + ".")
        return
    if command not in ("setup", "run", "preview", "weekly", "web", "serve") or \
            flags - {"--scheduled", "--all", "--again"}:
        sys.exit(__doc__)
    try:
        if command == "setup":
            setup()
        elif command == "web":
            web()
        elif command == "serve":
            serve()
        else:
            os.makedirs(HOME, mode=0o700, exist_ok=True)
            lock = one_at_a_time()
            timed = "--scheduled" in flags
            if command == "weekly":
                weekly(timed, "--again" in flags)
            else:
                run(command == "run", timed, "--all" in flags)
                if timed:
                    weekly(True)
            lock.close()
    except (KeyboardInterrupt, EOFError):
        sys.exit("\nStopped.")
    except Exception:
        traceback.print_exc()
        sys.exit(1)


# ---------- artwork (1-bit, packed) ----------

ART_COVER = (
    "eNrsvc1vJdt16FfVRbNaEN3VwgUSCqK62u8BUWaioYGpqC+LLx546PwH5oOBeBJEFBxAvDEvq9ptmA5giAIyMRBB"
    "NJB/QEMNDLHaFEwPBB3PngeCWW0qoh7gJxZ9DLMoFmtnrbW/1t5VdT7YrcRAQgG6zY9T53f2x9prr88g+P/A19q/"
    "SaoX/yapNoL//+v/1a/dD/GQHfvP8NEPecr+vfeBP2VU/JsZqw9LFRYf4MN8mNGRX6V9YPzhRmflQ6CF70MVjwr6"
    "9Ud+vBnfLU5FH+nZwG/ei+rZ+51j41Qz18tiVI8+MfhDFtrVy2yLR1LJl20N/GbvfXSP9eADHMqS6qXzm5fDL1hd"
    "iGqLfbBq+UHnD9ldRAI+6x0rwehGmUc1Zw1vLS6XVxag2nG+k1RLLMZN+zKX4/GnhX1gOfuUHxcatHZC9pB5X1uz"
    "ltwQlVw7Tx6hko9Qrc1ZL0sIt9XHHX+ryw/x7Ac+cfS0J8tqOvIhyUJUO4usW64qzNuw1bJUL8f21rwFGAY+1cby"
    "VGOKw97jlLknA8O99LEjP8yrUaGx9Ncq43j+WF2VU20u/q7zxmqjd+w8QoPuU5Wzp3ptoXsOpyqDD3ARmSOXV5Z4"
    "4O7AIbTAVz32YR57J9wbO8cW/2CKKqwWeb/1hRbgbu/YefTtqxzeCEPrZXPxi7gcq+hx16NodHsuf99aYnRGt2dU"
    "2hvFvK+Xi+ymsHcory1Ppa6SvSP6+WxVYLEryqOpxnTVrdlU4a/Stjl+PjwP3tvGuv7YA2eVmUS3Fp+ZlSWoxjds"
    "sfhlKZgtiaNgcdWSU+0ucnrOUw52Fr9RPH8fbePpIufD4x/Sp9pdZMMuRrX0VM+hUrev4rEfs1pckVqff7PxxEjx"
    "HrbC5dS72eKsWHyqP8ilbXdZk+jqI6iCYbvq08deS7hmFi1hLllC1gTvc6N4tOX3Cfsw68EH+1rM+FjO3vXPPrTP"
    "a3WOvW6JY+exVE8WEf1LU42/bLHL0hfi8jHGpDnbc+s9nVO/Kconow8sF1mA42P1yKskfB2I78fLWBGXl9Q7jzCf"
    "C/EqmfNpikf5KRc/pzasVWmton9GQmzn9eCNIny/y+ViJtFtpAKtYSutcEEQShK8EfDVzb3nzLN+7zx2WWdoJknr"
    "4CCdls8O1kVNuvU5UokZx87qHAG/+XiqlbCMRBHEIu+CNhPlapeJBscvvAKmWhTzXHu/kq80+edQiCKFyYL/ijKG"
    "/0OqjEbqbohqbc6hvLP42nnqKSvbSq5kRFPkgBBpKpzBzxGVaHf60p7fc56/34qWVHWm1RW1YHI5RgUS4EIqI0UV"
    "Sqpmd7YOtPkBpiv8ud7qkXgr/wPDAQBvhfoyY0VUuej2fJG2+cEXUXhJawY3PgDI/4g2Evar0usKf9jkknDAtbf7"
    "AamiSrT7cpEDDS5ffO+YU6XC/uZWiEk9fI7tPvoc6xu2gYreUm4xPSIJo6pTJTrVDyffe4y2Mecrd58S11pa53JI"
    "aG07VJkSnSAUiOovh9xVxXtBNZk7/2mrpbWiiv2xaogK3lU09P31X47evqLFnIn9xd2iIFjTuyatMnOGCEmVjFGF"
    "Aj4A/vsv32NQaufDRG+l7Is6OG6DpFHbOYP5u2cz2Mjl1aS9GQSqEzh5Uo8qWupmExbCGaxYvCwKWrEnNU7b88+3"
    "kmQipmwGGzlkEkTvQT2DF11MY/W9Ebvh/FtgUgtnA0ddVsKYhde0sT/GvY+QeUdzVVkqklQFpypSva46KTC+/2jj"
    "Y/L3+SsSJJGm+moHcxhf047by9qYULI2uVYyklMFDlUil14IVN0sqrnqbpR+R5z8/c5hyKhwnpDhxz8KdpCqllRn"
    "6jxxqPi6ovXfoci4Siq1JZaiirQGFp2g2ngjLs06g2+/DQsKqC5a3E5EtZl1yRFS7Rqq0IAYKiXb8T91vhQVaSJX"
    "n5cSMtyJTuQB33GqWonnNvgNAdocfPsyE0RVVUoy1GNUPwFV9AGpmmWp8uvihuYi2ouEFIqd1ntCuXoiiRqJ9gBV"
    "hZe5OD6+gDeulUZQS7iSn4NSVuCtC1W+1lfc5x3KuajkColgfmiNdp0+PRWVHAOgalqUW78J3xwfg+JSK+BKDVk0"
    "QMV+Mk9abzmXtc282SPhdCIqomoZsujWgepa7qq6TWq5lBKgijRVKYescahyGsSIxu9aSYnBsVK3r40EuffVNmtQ"
    "+2lIJ0mkeO4a8zJ6M6A6lxIo7GI1WzhWOJuxpCKZ0IRcMkiqGF55qn4y29W5nU5wL8u/+h3UyGjSM5DYRNXWDlUt"
    "qa5ASIbijdpvx0dw6uqNUNDAuFSv5UtTNVD4+n5QVWQ1kSLJLlt4nPyJOkZptq5xkykqNb0dPvqz4lKI/z5AqiMl"
    "m4Dqziy5Uaom+K0uP6Lvby6LvnsmNVsgupmIG1T8NZUeXqTqXsG/L826gl2Xn9fBR/gXO/C5gwSoaM9fvIEXqn/D"
    "kyRV4FF1W/ixXqPaLt7elIM7Tb8TPQE+wJ+YOdJUE/nv805bKyM5Df+13GipKCJLAlStuu2pddVKOPVA/MFmqEcN"
    "PmrZuyq9tNp8tI1/BEf+X9HaoTNKZLS1jn2qEH/7Mvgy3H4vcHnBVEmqd6LKiSqXVKmkytw92LzEj3Umf9BVPSPJ"
    "bsdUlANY4O9whaOxDeQbvGem3wBvSdcdlwyw5FJY7Bffp6VoqOqsNVNXaemfcqoLRXUlP3i326Pa6fLG7kE4lx64"
    "Lik3oR3+Tr9sDX52AdN0Qe+ZnJmxupK3hcqj8sbqkqhEey+M4uPaSw+ZAQlVyVYJkNCCHPepNmCpne8G2SmpnmiU"
    "yvW6oqtDpddVfwZRvzr6Hj2+q9WecN1VofjTPLeoGdw6OkUVWZDCPLHV138UYefw1hlQCdLPDBVd/iq9B9P+aj8m"
    "/RPXuSjiIaoIV2tlrAkkvxWVPlD/NQhe25uAtu/iZ59UwTa7PCgdfSJiJWAtnEt1Sr/PiUqfS0aq4+Ojc5fq4kEe"
    "bPYOKX7Gz9FWm9fwXU5g1RweqmkNtX4gDS+KSv2n41QBDm8d6HP9HNmjgqS6FqKfZYstKpMTId4Iax9QJzp/pKaa"
    "yLXcHoh/OMSzM8Fny795o45Iq4taFRnVHMKVyzaIszd0KJZkeNe2n4hTvTsnqgcaK7OXiyA76ikdKDTghTFsjvYQ"
    "P8IxfJTYCu9WU8mPZKgCNW5VJFdHnJ+RAlElfKwittii6uxEmuMkVassO0H2xi4KpTij2YKo3ormEP944lJ1WiQQ"
    "Twd/oFT0HKnuRRW2YjrFv3pHenSdcsHwEZ1jiqr+DxeigzE6LYx9UK5YS1XJkz1U0i+GFYtUMQErqjPiiIVVz5Gq"
    "lHo8UMG+vS2R6l0Lf1XRiDbb/L71Oa7etGWSii4XJyVRnau7bpCYGZw2jIrGCn7fSeFWBEwzUFSd/HQor2iDN8Er"
    "0tuvSlxdSNW9IB3u4IA7QrZzRvVJER8hFc1pfm2pjBidtvYygVSfwWd38tAMxqmaILtRVCtEdU4qzjvYDK2k2m74"
    "WGW5OLNnWxHXSac4xeRoomRUzN+NPkyopRf8JOnIITNIJdQFK8iqIlV3HlxxkyD4uryYtdtElTo384z+wpiiYnnJ"
    "Jipxrqkih+qFOSTprdu0lc8p3buopkokVanwpMy5LoKvn6rrIhnfk4qbZrPrLrOaHNyQIr3/hbxA4KKIHDG6Js2L"
    "k1MSgqJ9Yaj4vV1dtuQWaByqmP44/4F6dIpU2k9oqHKjK4t35yK8UcJaG5rgyaFwD0JDVcBftdv7kqrg0lbaZDUV"
    "CISCUaWkU7TyJimpksqdwZZT0bVdvnUnqc7wCcJVGozcQKrucF/KXJdKXQELZVXI5AK7oRP2lM7BVp44MIOtv65y"
    "0d4ZKSoqFLSKqj3UwmeEqsN5wIF4pamEcoGwI6VUVK8k1Tt97tf4hDYn/R/fT+5B7drDSWdUERkk8C+eN1u0eN+a"
    "N3BmEHSeNm9JESGq2JyXba3kibCqTKcWuRTCLpW63h8wqpD7UUJRbeOfypupOl89qkZd2rIH/EO65regBSZvkCpj"
    "9xlDlWmquEcFrwnVQ61spxm8smozUuUoRckhVRmqKvKoSgTotnN52LUgKtLX+M7qQFa68RBVrf4Bl2EYw/y8DE+F"
    "ew6uKiphqertT3GwaKzKffo0cApXobuuIrqMddtiiyagO0D3FiBKEeVSFaiuynlPNF5E/gg8286r8PSEBITUGRTV"
    "Si7szSuBv3voxEVCVGdSG8LPy6imxarW+jKg0hPwaj0H29qRsBq7odL+EaXSGO3p82j7wGm4E3+u9StlPn6S421f"
    "UX2l7cR99zsX75AqgVMwnfTk1btChhGQGryvzQ3BwQZ+4Am7xCuqgN69NccB+v9C+nWo5Uf5bEXrosoj+PtkrFGD"
    "l8H6vYcjh7xDMN5d1qO6r1Rww/8oVYFAAmw0mTkC1KBoFRjffdJYKvw6EVpxBapzUveU3r5lqASnImtzoFVRqSuU"
    "drVXpbLQP1PzoewrcLu157GiUhYdsIG/qdH5LLjXQipBuJHCvuf99wW7+aSkvIKyW2nhLanq2FVFUXd/oV4o19Va"
    "bHa5pZKaC0jt7LXxUSqvBRq4YjR9gEo6YLD67WtGlaF6nZ2I45peCb+ISYJbj1VmqKR6sBscWheSmaPcaho13nzz"
    "wlC1equAqn4hclENBntEdNHSYwU+hFOgok1Jz0BFJSOqjt4qNVdJAj3ckzpdOELVkemkEUdDVPGpEKIe9HFndFcx"
    "Y1XmqaClqJ4RmRkku59I1Id5KanSfWXjnEXV3nlUJYqwOlgFC17+V4NjlQlnBquOpEul7vOtfJ8qOm6Zh40ubbTU"
    "Vl+pPYgT2kmqzlD9IYwzSO2HO3nQcCr8JBv5ZSteDQeK3DObSH5LNxzR1IYqxx/AlaqyB4ekkk6j7UB9qNyIidZQ"
    "5ah+SAlcuas9IVk7hWk6CIYydpDqwVB9BFQn4vJOW4DhaiKpgsCnCtCiZKms8KoZ1U2nqGpXXsVEdTPkLIl7Y/Xf"
    "wV9nx+LsoTZHWmYmWJ8XWrwg1URTkerxMkBDpbY2oLyqXt0XGjVg8ioiY8DdqAsn5VYtslVO4H+Voqq1KZ89U1FF"
    "91a1K7UfAs8C7XTANXuNl/2sT/UR7cGb+x7VhnaJtl32YKQGXLUnsAmnNN63ELsRCbVWtb5rqO7QgCqVc5TTDcoe"
    "tEc2ZqrAxNWC1pSB7fvv4PhjVOt0nbu5G6HaBMtvl97V+tZKY0WvfYaGARyExqMyeisq+JoqacGHK5VhO1apOL6F"
    "lZhe4g9X+bqi+Iv4vj9WTzUViPAHRfUitFTxGcRolHoQAnPG6TNUUlbaSNXtaSq16Ek1Pr5CVfCyszpDp6mUptsO"
    "hsRERsHEpQ8G98kxzNk1BUuUiU/VqSHely+8M1SfEXu5us5oKrTyJRO8pb7rUqNf/VJSgU0mWCPP3v5QoGnMrwjZ"
    "WX46SXHO4BddfhbTggksVWvHCof1Xp2QKAzgDhI4VHg6H5/gffCdOGlcKvCUlUR1P7AJtQg3VOfghErxlkAU5wUe"
    "7K2KDLRjWirzB16+FNXzvGRjZXSGixOUwGigKmwkwa6KNkpJ/e6GfMt0Oh9/R37/u3AG32Vdp6hEuR/ED52kSi2V"
    "jGOBQ85SgXVqOzPKcG4soqc4Vm1+L3pUlaJqB9OgUhD7x8p1v5PhLb4z9/BqGx8p3YVZjwqUibtOibVYlE9Tc/XL"
    "9Q/FD3B/bGRTwSJU5EdUxmX/yFGeuOTKBkBVG5kJYrFUpBxxKjWDsHk5FYTI9KnII/wCDpABqmyQSt1rbkAE1yoQ"
    "B6ha9DDdElWzu43/KXbNgVPbOBZFlViqRF0gA33HiU+kJEgzbU4xBgEBLkG884mHg+Ejp8nvhKZah9e/Quu8HCsQ"
    "q5GwIYOSqpDyNiR/j6aKcJ/WcqMqKlj7SFVQ7JMnr/AKLC2c3eHYQaipAhxVNFMqqusqtFTCGatV+AVRpVrBq8NK"
    "nZr0CR60ixfe/pLdBxUVrEF4Z6TKyqFY3o9Q+f0LLb++edqlnaZ6+zToU3Hxe6+oOpQTYbXHqOAbeNtUXILJEYzE"
    "f891IbDKpTCEyek5vHVWDVF9Dqm+ryOsLrMuNau9TOjNix7V1hDVm9JSdUIaoU/EGRr4/0BuE63NGsXgGPfxYLDZ"
    "cyF+oR2Ee8Fu3lqqKn6NNys2Vo2litETeC1SE3byptzV6ypvUjVjVxM4hatSPiRzAyoikGYyjqUf+rEBnu52z9gk"
    "yRXfSI2pjn/4cqVjrlO9KvAquUqOVqHWDlAdFy/1HlQOx8NcnF+IjeRdkd4bKq51XIxS4R1Ym4pgDMR3Mlz+RNXE"
    "k8KESVqqXX13vpUXRqICQV+oA8AEleBl7eK6Td5V6b1xotnFHUqqZjAlIrd/iuLpIDWfHgO9nhbcDtrZOJZn0hX8"
    "Rv51BObK1/4c4SEBukz67kH+MHadufAOD7Be2qFs0yRnw1rEJ0CV6YM/Ys9IjWSWYwUmppaiBJTe3om4cOcIvfhd"
    "fHMlqrdItRsknos5aVuUd8VAPZ0UTUX6OU1ycpB0mT5iKzbeqe+1zsV38Ce5vk20eamDBazsaEFnAU33MMMh9h8R"
    "NySF64Gx6jKrNn22fZG2oFiJe/jJJ2i3tVRqUdgSJvn1n+lYM0Vl3PJ650uLPdwuDyIcq1QLFzUiMQ62ssJ6X0il"
    "fwwOGYjP+5H0IW26VDGnwkubuD6SD1WrsMmrQPhUCI133m8EXEXToYEQfUQP6Ec+tiySO/4FnFkxLBW8BDzF6al9"
    "KnuVlJJBUcWOfVb9EVgK3wna+iuNoWpthGp4PKH4dlH27jkHuRUZ0XWQ/jyqURmDJ2GgVOcq+OzlyvzXMpd3yaj2"
    "5LY9hzetdYCQorKpfRCB1aYXfpAF3nM+7ixVeBskfxs2RrgHw1Qb8oOOUdEcy2QNWOw5+bXoOaspo9qgsIWLNpm4"
    "613FJXTWtBWC/bzUxk2w8wRMqw59qm/R0n640goeRjfIl66gUkQOUWn0okc5pm1tanwnVaG6l6mcsp9G10X8Q+0C"
    "xQ/IF6IXfxf+WIYwnVuqRgcDVFLf6g5zYxj3qNRhspuL+VRwwkQ/TpQTKiTrVeDEEBUsK09YKmWlVlTgjyUvdNTC"
    "UN3JXSDdasajYx6Si6PB4J1UMMmAbqsEtwVOAFEV3OnqUklXReLazsldSdHscincqfCiwjU26Ye8yiYjVNMJp8rN"
    "dTRHqrpH9VJ9L2OUurwXFKqcqPI/DYkGNzmAx4FmfvCOFGepeHfcGJlUbOaRoWoC/jkyb11N7R7UVGGfqpNUHQvm"
    "VMcK5ShtpgPhVyHN4FFr/c5beYj2D0WVs2jcjD7Ujr4ehfcOVW6pZPCS9vCS4LntzDau3Doo2XBQWMZGFahebYds"
    "BnOmmGR2qCO7rlpmdFSOQUlV79CgT9ocQpmnP3OoCo+q7oXa47V820iG6oBRdT2qygbAPpFALQuB1lSJ1rla0JBr"
    "jN+uV40grgZMjXUvB5YrahBNfLhhrm25sDIq1CEcJtMiktGkd8LuQRX6palQ276Ck7CE8M3OHqUhNzVmfSpLa3wT"
    "zGgO373mLzH4a2pnPAjp0Dd2UU2VmrWW3WI4WvBbkorvtw2mHw1QkZJnqU5VZBW97ym711ifo6RKpEPzSr5TzALS"
    "isxS4R98K/gSUq0F3Fq4xjSRAaoIX1qZ4TiByZja/Cy2FXL33qSorllIYac05IztS3rRl04pjsXekjYHTY2Bp5FY"
    "qn+AH9zLF8v8D0OlPumm1U3vtQu41HeNzASKG2cA/jo7NWPlinbXqDdCleYyRETSJx0PqwgdKrwa5DeW6lXLqISh"
    "eqAtUaenv3RHe1OnV4cDVGHhUp3CAfgs0jOdfItH8oXeAoCAKJzpU0VV5yZU9Y2l6tCTg5HxDacqfN2xG6aq7SR1"
    "lupYMI038hZAInUnRbVeZUNULa3R5mP5sdUu5knWgRhKwyblztwy8C9+FE1ZMIRFZjZkks3JQ8OoQkYV6xX8bvqf"
    "p0eXuPym5RhVOkwVI1XHqW70oDibMLYvl1Q3N8Kuq6iiq1JqqeBV0+l/vj16R1R/05tBffvyc0xWTWQFt+f9KGjN"
    "2/Mootj7UOnlJYuLHKQSd3diQgJN/Nizqq24m3CACh8hwVEVH6NK9MtXtMfgasqoSkaFTqMHOiQ+kRmeKHBcqmej"
    "VPLr19DzLqlCDOtu7JiGfarCVAHIjuxY1ZJKrasQ474fWiXbQTBP1DOYHH7mbsJioG6DyDqVf5M4VBGnMg5qNVZp"
    "esnijGJJJd/3k6kKqkV3/7U4ucbvnjhUK84lxadCO9rtRSbUlIKNobZUCafKhavLvsguWaRYVh2m+hwM/uiqIQPQ"
    "dgqypbw9Ie4nbAa3PP3OV5Ffwiq+neixwqPaBAma8OiWU5lqNs8yMUYF/uYTosKrQvEVoamyIapkUBmFn17ojByw"
    "vZ6qsSp9qoxTwY1ixaHKuSaTo+zstMXRSOVhqrh3PFMU+zvwTP2LveLVq8awknCqxF8AeY+qMafz1AY8Gcd9oH1P"
    "XtJ27yCkAYHlkf2LfSM1VtZ9yqUoo3qi4thYdFpjxgrVKrrfY8xUbqku8WFupeJ4ULij3p7PpOp8qsJs6RtNxcMM"
    "fSpKCpJU94tSoaExVyOY35nIQkYlBqnkR3CplPD5GmmDMpQUB+l3aLxDx/hhsswGqSJ6QmfHSlGVM6jYwOaKivIG"
    "VOpi8Tmh886kEeq3YUMVDtWqt66GqC7Ed+0blZYq4ZFgifrxEy5oFBXar9C+SUlSIvjoUlG1WaaoTpAqth+RqksU"
    "KLjjoSMHXVcX4sVMqnKY6mSM6rO43G4x8Ws7+zn85eW0S00ylKWiSO0xKiYvcmYlYEkmFaeyM3jsU9GNHqgSvJNd"
    "QQZRvU0zeMOoOpseTxFUTdin2lSGxHo+VSp8f0fiUtlYTPoA4J/druS6gj1EVIGi2jAn4LHet/5l4iS3sR853A3L"
    "pEdFv93wErIij8rYkDtwpsCau/i7YANiMGqZ8XeiOK5cKjh2/RudMoVmliqDb6p4mOoFo3qup36ISsgjEuojfLGU"
    "vqOWBWQ6M0i5vp5/jkQ7Up3oHNgMt3LvdBaNo/XxBdk4VCputSCqFN2V8nIjWMkNz/yrXfWFRwWr9ESYzX6qDXYB"
    "T/Ra0d8wuYJpazKvV4eGGvvVagKq+mkV7O5Kj9YQlQwkS3VYQ+HPIAuPzoyA7pjWx6qsdLawSngunUf49Y8qMiSi"
    "LL8qTkA0QCTs3paiur2911SHhioiFb8M0gEFKxTjVAFPOUv8s/3eUlWGir5bTUBnOC6D3RcpPUjc3E7J/Qlvte0s"
    "gVg7W0qvnqHIrXspv7cZdAHP9BqkuvWp8KXTS1ikSAVuWIwsI8N9jb4+aTw9NGY+va6igbHSOohUTu5MhD331agZ"
    "JM3cFgvBfJQ27VFdq7V/i8ddJmO2MUcULaomKYB7/cM5VLETLM+nUNu5GFWIqepdn0pcybX/j/gxv2RS0gJ+4kT8"
    "nXtUqO5+6dKsq4hvJIeq6F9yyczVp7oTV39B3+FtGQqU1UUQOWVvbOWTXNgoQJ/qt6w2H7El68ygqAajDXWYjEnU"
    "1SlpXxAyeQxs8jrylCVub6j3HqPCr48Z1ekYVd2/TkpJEZvQUE6FChapBRCBs6NrDxjJoEtc5bwCh1+RoTMWyDC1"
    "Ydq62kE+TpUzKnzlaSctyQ0lFT4xVPEDOC8Lig5zdrFghsrSq2SxfagDjZV5OuRCvEkXo8LxSFutFn0RfvNERSyU"
    "MnYFX/giN1Q7VjIMU+XJDKramp691e7OYEzWisieP92qyXCJcptAfdWaOMcRKrUTwMmVcarAuTbaG4+m2uX6tqE6"
    "UkvyAgMI4O3bZ4HOZ4xSS6UrKezOpRLuWAWOAdTqNf7prDMY5K9jvVGwHBbYitr/BRztyk+aXVsq4ekM5cBqj4ao"
    "8v5YFU6soHzphT0HS1mvyFChuRBTE5SfFgP4TGK+MfPpsRqX7YyqcX2LNlTbo5J/rKVopA52iDj+FN4I4p4xn+kL"
    "auvPoJp14lSDVC+4LS70rBShqSYnow1p14vuHhXbSNZP2k6xhASN8rUprWAi5B2qyvPE5XYZhfYeDFTrVMAlMsvJ"
    "p2p15T16dKeopvpoAyqIyJyqtz3nVMECVLdw+Dc+FXAcypBHdKIPUUV3lqrR8/tlYagaSiSa3tPI3Z4VAVdK6bAT"
    "LNugGrAz9MdKOuTaJ1g5i1k1GxsZTxkKdSrYYWbKDISm+NztPcaxgxejsOegpuJ1QSqvB1H+ICb5CBUcZjQkhop5"
    "TOJbVlpOM5MjrKH0v84oiqCZTWExPJX2H8/26EdlKecV5JdeuFSJNYZNgiefjFBhfIvW+tTxDEaQidp1VBzvmbq0"
    "TjRV6oR+ZE4KZN8b7q6rWCcym0EwntDGhjMQVeNQtSbuS0byPtMOX5jByvpqNZX643Gqf+EOJE5VrBoxlXpUF3a1"
    "dxo+MVSY8rJGAYn4w0vjXurs6kmZ6avyyuhmWP/mX9khoi8duQqVONVUF67Py7qYbbJLglc88na9OlyhFAT5wyP5"
    "tmrYCyd+MR+kQp/otHCprhlVplxiaeJQxazgHaPq8OIJeWdZt6avkDFP9Oqs8TFlvuqyP4MNxrNbqlRQDQ9pngc3"
    "bzpOZccqt1TwDt+gVMMYrwS/6FMV86lSiq7kM4gVG+ApWO7qHuKDNFV24p7O9DAjGaQNI7n6B4qx3cPwiwIjBMWf"
    "WjEZuhoapyq8ivspBfzx1U52JaDCLPHCGumxTpJPpQo4qD34jzA6HQY10WkE44zG3O+ya6j7/vOo1M6wN69jWLJI"
    "lTCqfEC/UmYlRQVyGlLz4JuoQ/2ojLpPxP2fS6NByQPL5GEn3/lg0OmFgu+6ZVSRosL8iWOiOh6lqh0qTDCW76Co"
    "xFdhDYD3N8f/BL7W6ZTj8By8TIraSTnW0o1iXo5b5xxkq12PVal+m7WdUi9zCuejQQrLhI2VF607SLXLQ0Iio8gd"
    "X2lzg53gzDsHHSp9hGKG0SYtoAuVUQ4UxzErOFqawy4eH6vIp+qoWNSlcgYA1bWwmUe170GT7PeF2iivIBYT88lg"
    "u2KG14U02KXR46jYjV7V9CmNmND50PnQWAWCnQd18FWYOrilBqeS6vcE+UNzlRjJA8tmUBXsButS/bURXjhU5ubV"
    "05B1REli6gPlrVTkUnJO5Cq/l1Pt9NdVx3tPeFQM/odau/wCqiEmK7t2/dWWKtWFRyixfB3vrC5VbQMWB6jaYPw2"
    "0adq0Gx1qVRljyrvUeHF/kIpJw1Cfp2kl0tla88yyVAPuOhnUh2g4l73b148vtBS3eoSCA+4MS+l9HKcqcGQvKqM"
    "4r3ao2Lr6rxH1QtBzW1sk6VC1275+0pcRJfk7Aocr0sxRtUfq7pHJff6j0CfhEuQLuLfNP7Ua9VN2ajSqV+o6Lhg"
    "lxhDRYfd06WppGSY/AR078y2FqgPfaoicfTX9OGeFcDDH6IRRJyXlqoc8qcPU5X+ujqjD/rmJzCRGDHYyGeU+RiV"
    "riXaMm80ZTXSIp9UNhW/mk+16USExLwSClUKbUlMi/NGlSjLfYW/iJ11pV7MqA5kKSR7H6xtOIOlKgfHqvAFSK2X"
    "MfzwHqus0vQWokcVuVS5qtYjUwByXV+WWbZr2w1pBhVTutIeVSMH8LgeoNLJB7b2JNiGUGE1Y0VFpNiV2RfEw1SF"
    "l6hmqeCE1VRfk141evugm0OFx59dV7bqLStbME4VDcf0MKpNdS8qoHLOpNveVM6gbW/qTVE+ZgWgUHuHCj1hSm+/"
    "4kfpjBlk13xL1T6Xbwd2O5QqB8qMmWwMUxnrkqW67oTUN+CVEE1+rzSZMy6Il6YKdmLuJVUUyZqnM/hULKLnB/Ke"
    "8AukMmXmH96MUq05njh2oU4YFWmZufaSqmcMUEU69kOXfDxRj3jRBd8E2dJJKlksNIdguNZbPMMRdGKQKmypeJIc"
    "hVzbZJyuUCZNVnt44f22cmm/BY10m6jOKYXmCjOIiIpyarQilc6hqj0p2kWdLLfTODaZIO9RBXaeZdW+Y0WV0xbQ"
    "VBc1p+opo4tRCSpx2Grr+88UVZH3dAYW+iWpZIB5rhbbVaM8iTU9n4qJP2Xlp12qXROX4Hst5dcReooabVD/mbn6"
    "eyKl44VtOmNnESd8C0QgwKaSilIY1720uqE9mPnhaFqTJs2ty0/1DKbYNcJ7oTHTBuxwgU9zcm/j6WS0Sm1d1+v9"
    "5V4NSoa2d2005W9PWbW9HlVtwvIUFb0EbJr35tBCqsOcU/XGRO4FZarZmUUlKORCBe7pDJHGn0FTGZpRXQHV1b22"
    "eJ6W0mM9QiUfc1T69eSJ6qEcojrRZd/1DD50PaqYWSDxKn8E4vtOyNI4ma7qkunVPpAjEQ8G/CZ+iNW1jLKGnAyV"
    "oqA+X+ZFurG0M2G++50Ygu7vhCyNo4tHYBEDFSd47lAl5CwbKlXEDA2S6uhMFcPuiAoFVztgk9EcObcUBVSR/0Fd"
    "vPBXU/A8PSiqCPO6Hao7tFS0fpOXJ05ofcJLnOp+KCS4xqhq4zNTl/WdzJzPMop12trbRCzWIlt4An/wMJwJ0Kcy"
    "bQY0VcRq1IjeHtS3XKVvbsG334XY2jutL0fGBoFU745cKjHWJk5fbKSZyfhFbe+YOj+phqhSRiWlALY1gUWFVDeU"
    "0Qsln6PGJl9TQea6/96F68PhVGVEakIX9Kmk6E09Ku2+dWrzJUAFBe/u3xHV8UMXlbY+DlFVfi7QuaHa61OBjU9T"
    "hYyqxVR4GzDqbZPKeBhUImxM9WUzNEuDpe247b7hUE1x9XuH8JtJMT6DUL8q4m5TSbUt7huV6jo0VqWhov2KTzsj"
    "nxNWLYKkzfbwDyvZo65Rr7j0yx6LaDJjXTW5zA/SLmYVsk6xxsHYuupRhViNBahCeSl7wLF5btKOUPL7VK06adz+"
    "XSFTqniQgKZqVxhV7X3OwpxYJ6fq5nBFkUbhg7r+3FZkzTLx8uc+VT3YVHMm1aTFwuntKJXVObA1Xkb1EWBFv5JZ"
    "5UpofL5hMeDnjXfclcHQFyto6lJhVRKgEvFVGwxJUU7VyJBUeilStQEvnYkhQJXaIJfOak90LMiTcaqQB1TIUkGo"
    "lp61wYgU7axHVJgb6bvu8OVzynDGhgxYsStjma8uVaRblz3x+neFbn8RQ4Xmj3vwSYuj8zYYqFGjHaMe1eHBJZWw"
    "pHLQVa7PCpO7fFnO6Eu35inuw1Swhy7F0WSUSths2wf12+1Pr8TfKiqpv0rNTL/qppjbntWjCrhkKKR1cwpb/WBw"
    "XaVsDxYYa9ziao8ebt/iJN1Jn2Knnmeovhos1gfc7kHt4VB+vC+j2jcVl91BEPRjirSWoIQr3BMOSH9OpQf0GzoD"
    "UZ5WzQIdfWdRVSZyhKjEtV4UM6haLB9igpfpt79fq0VbBGPN4RebwdajIjO1TvXvRTppPU9RYYuOlmcr6tDOZXF6"
    "VFq9dKhOFqPy/HSGqlsUo3Qr9nlUtVntSidTbueeFwA9KbUdq9xVUhJdYXmI4OUSY/XKuAAllawGpqn8HF4oXi90"
    "pyXA2Urcw2NmQ8P5VFaKrpuyAsK0tGjwmtoM5q5tQNZiY70gsYyxCt675btn+rdOEWH8L43gleAdqnWwG+3R6+Ul"
    "9roMPhyVvZoWeunouAP540tBA/7kdDANHwuRyrF876HqV5PgFn2TzSP1iNfdpsFvBntW0yCtvvnwVKhdG0sG1a9/"
    "LoNtEuiGuGemug5+dV/rfSrYca1DRfdDqHSYfzdg8XXvT7W6DJWsd+RRYdoDNiSoAluy+32/nizWpNUELDSOYxJf"
    "t4r2MDDIVvov76ulCGy1s2DZlqPMfuW74QNJZb9bfO8Xj6IKXSrjtTxxb9yTjlHF8+cvdEz5C6ksvS91vsEYlbpU"
    "Q+LeuGMnC245MflswVa6vR7IuhXxobE0J5duTLfsC7XkV8SoNhZ/Wax61jIVopXNVXpX2JOlqZ46M/h0eMmNU8VO"
    "dg218xqwTy5NxbukvxxTpMZvFLGTDVgMtuqOZo/V6hyqveWHmFNhctpgtd24eJyk5lQ7yxw4sRMd8q7uxlfu4lQv"
    "Z/duny/aY9FzFS16YsxTMysnVb73tTJDaKg9iHIoEotS8a/noyuaUUULPeolS0nVzdpZoVX+jm4zK6fWwyKSetGO"
    "8t721PHjKkG28xFyV8k78LSN2Yfy6iOGeIcLBdXCvvMQYk/17JaiShbskj7ylZiIfkeoXxWJVx1/aKHrFV2NSOq1"
    "xdfoRyOKu2sgvsOm0rN0ICYDkqYvfQr8GGvzFCm7Yr424DjsG6egl+76op9Ul34prYCHUYw3F9d7DobCdxyqpJN9"
    "yZqtxW0VBRIltaWCQ1WN4O4iVK/GoGy9wAvQbZLucHN94aUpziZ1xArKrkPRoyDdXKhn+oDG4/TztpYHuvBsPh2T"
    "SnHpLwLsLlBmXMNoyu0ljp21AaelpQpl3WVqmlSxF7J3CJsNty2fXppEtaZ/9Wl5EAzqIYpqbeZhKHhUQXgmLWk1"
    "asfVKqdyikO1nniXwYBddiaMsTErm5lGvv4RvTsY+l7JZsEYUonPiisjoeIfQeMVfWLJC3/MzqBN2RV48lfhtcj0"
    "8kzfFiNjNd+AlLlUOHTQHK3z1Jike5aIZ9T7U6XWraRV9LY1VGDkSmKBlS3zXFWXTorZ6t3gqdnfgiqGvqW3dqlS"
    "9B2mKeQ5flOl1q2lGLX0VIvAmLIl1tHiKAv9x/6OmPH1yr9B8S0oqZwj0lIlugJRo4PzsS7jq3V8//1XpH9EYJfL"
    "MUsBL9sRW1Hjt69Q9o/zb5uRT9UNKqIp74oYOoErQfYWhjesVINneFG7+ChFLbkuaBU3vS3Yqq6d7fbWQFMRufpO"
    "jTOfr0WQoNS3Bf9S3XAPk4WpYmlZLRx7wbYeBFmBpYnap8MrUDgB8s4OsZWX9amR/B/lsLAdMr1QT+Mr2XdNiTDZ"
    "3JhRmVGMMmirbG4FkUvFd0jTj8iJjOlGzLPh5Cri9OhNiOJSFvDW8aaKqrVUaVZhctuOWVatDkFr3R0ylGAwrdn8"
    "zLOqq+QZah7+1N2AlXy4XXEpJsIaqtxQ5TqfpEcV2zMw0q2JYGo3Z1lmEOBPEy80rE9lOoKksgkUUQk2gZnOJ+lR"
    "ZRQ1UvDLE87P4ZgS/UfKind84oXRMSq5rtRFOcV3JqpdT6KJEx2f7VKFFKQPTpZKLkN6zG+QI/T5oOqDBcGbzH1K"
    "bxGXikrNditj8cqgdlf6OUSbdEE2QEUBmW0TN6uWSm6KdLgpDwa95zOpKhXoUSd0QEZq7TxUUeOgpwH1Mcj7VDow"
    "KRHfLTWV2kmnQ/swaweeUnARCsWdt5WTP1U9ZlpsTtQBlTNWBRTqAW1lBhWdS4oq6l8HElZJfOApbvBcbaJGXwRZ"
    "LWPa4pPTBnLLKvb0E/qz8yGqRv/RtTTdY3O4Y3sqxbZBZaDbrlS9p3QOVbmjhTd0+YUXvkgoXu0UG9mXTC38lo5h"
    "mEElNNUa3xKZKduGp+UlNZSvs5lUbRkwqpT+nKiurokq0XMTLEgFAQsY3zbwhhQIoj5lk/XFyxqjYgWAX6hdj/L7"
    "dHL9vaCSEbZn2uaWdcNUnvZ/GKtwZLZksKuVqM0YtgNUz5QPza0e2qZq11OA+AWgXMoqZSZWO9vWiQfzqHoLOaWw"
    "BihvIatEDlHp8BC3emiblJbq+qKtVYMUe/IjlQpiO5tFlfaoDrKzsym4hdJ2G/d43qRjVOGtS9XEtabCtzmQYetV"
    "VrAzvstlRj9vrqwLuFgqfyAC6tJBGTHNeggxWDOoAq/SahNxqu7gUMajJfziB1SqyOQZZbCKS5+qDPorL7DZQ1Ko"
    "5vU4VZdd8YChNmxSk2faNRDl5XVzCKAGbV5qp6rMOTvzqaoBKlD4b1QklVwOWZ2MUh2mV2ct7/W0n5o80+5BZE63"
    "Avz6TZ2AV+jjnbItPaqotx1KFFX7gThrldKd4Vg9pINU0AqYUwmKSlA5bp0eeE71NUVl698vSkVDdGPUrRSpumSQ"
    "CrKyLh2qV7FgmXddjwolLKcCe9AAVV8tLOWOsQc1BYyJYarUqyscvIqEDUpVSotv5ihj17XpU7XjVKUyA4JWWQqf"
    "quFUHfc+b+ucXCx7AL/62FvtuUq093J5HSrdMUR9ybbrqX1Ki41Nk9cyZFCcy37pmPr7xA0lZlQ6J3dbbv90gKp2"
    "qdZ6VKXLiJSMCvoVIZWK5MjfyNk5ZlSfNVSZR5UdL0qVih5V5B024FDLpE4f4i/RCCrHCoL1lQb+hkUkJV5tRUZ1"
    "bgpoFF7BOrwqeVSdaxiIPLVXUskkxMtrUaxheyejfeLmyV8zKmwxbLv8cKr0KoObepV6q/1jrL05j6qOfB2GjveM"
    "EjcxaAvKeie13d5JVWdFZx0h2CvV5rHCPw95DYHLPlXWp0pM/GtP2ypMlXU0u2RUuaimuw3YOiwVqar7biMe1uha"
    "vG71HsQHT/tU2KmySpyotHSM6gTDgPVYCfzDMxCdXUTxJFFjhU7kxdpBY8NjW70EqBrdlUJ2JKbSiYVjQzkVe+ki"
    "VIUMlVI9hHAGE0Glykmog+Eq86xSqGqWSgDe8vbb4o2qISC0w/ALXmYY5smjXlF66yr0bzwdGWgcqtie1PDTxo+6"
    "MVRUeJNTRWXIA8RE6VNRW+tFqLTe3SpXO6NqUesL9geodCvdk6ngMxgVHtXXvBlMbxrR/Jbzs9SWpWRx8o1Htc2u"
    "cFWqqNzEDtv8KeVVcejipjajSv75LY8qu2toBguvm5RrjGBUKlARnQj2b4IBqtjWUO9Mur2hynhpzsLXGXJo8ATL"
    "9V3p97hyqEJ7R1HRyLjKQkc7mEWVu1RJZdpKgEko/0Hw9R4VFZypSj+50aF6balU+GTpUOFPx6mg+F07HaO6vYbI"
    "ndzbvtDKFlf7fTlYaIPFyWuqUoVwuFTw23qcCi4HU5mJTKPmjpUyIHW+frWf90o/9KkaHhsd+VQw/rXwqawuOpH1"
    "BAyVqpQtqa6pGWrrUp0KTDArvAIuLlXpUYEf7dCnuvFkDqOCek4nwo6VSLQUVVSVT5UA1b6YR1VpUZQbqs6n+o8e"
    "FQqxHaMzXEiqQ9UFqGA1mq5PKz+eIFG27HKw2A2zZ1Z8XYFWdegYDeFEO/NmENMd1ffpV+DE+UsawBO5pQvdRAUy"
    "iq+zHlXap8oHqHTTZmWwinwqOP1LP/qUUX3tSvciuJBbWhkR4OQ5EdcnVT5E5a72zNOopE9VU1VjVIUfPwz61Y7u"
    "DHzrdEh4LcrM1rOaTKpsiCqbS5XOoWqGqNp+t1FVf9aluupRncBxvu9RndhCZpZK3du1bK+3Par4TY+qc/xwBaPK"
    "1Qyq07lK+1TXdX+sqtifQY+qeeZ4uGtVE9h16biVAJnhNvOovtifwcs67zUOUVQXFfPVO1TtqkNVSap6nEp1EzyW"
    "Y6OpIDvjYpjqZurKqy9Zqh9rjWOQKuFUSa9NKgqxdU3VSWPkiio2afbgAZxGRNV6nrP7G5fq1yyV0ThydwZBFj1Z"
    "iMqG9/+vvNpCZqhkh+QBKvLeecEjZcy7NODxWaqhVXuwfu4VliKq0qd6bqh+GbAGq3K150SFpvov9s5BIbbiXipv"
    "mfhUlaJSUrR67nhg6wEqu67wYXe6Nzkpb2RRz6ji3RgVJAiKTZdqN+FtJ3Bd1Tz2PPSpmqGx6nR4mKWKlevKUl0j"
    "1bZDtUd20Xbq3lLBS/Iy4cVnRNCjqtc8qvjc073ZfRAKy16wQiRwVaFPm+HBhl2sS0eKfh7frv20ad37IFD9ZcJr"
    "G+NDdCERRYXyKu2dzsXgbSJIUrfQW0RWmMsr3UGpdPT2TDYnuBPeLbUT3054HehOut4dqtiNyCmjtz2qhvfxLBnV"
    "ERn5zi4tVe5QUeLXnfBuXl3uU+kKO5GZQZ8qfOfdCCKX6q85FdUOOLvUlxZvrLr8QQjhSVFwVOZ/Zyrim0qHagDk"
    "oMLx7VNV41Tx8S328jBUb6jU3vmNqSYLWlbnU927M4imh79LeoWtS04FLfFeOu6fIqw9Kowy0J1dj6/cvli16tLV"
    "8dtEpqK5s07NIXYvYrGuYpRKh1mkdVxwKljtQ1Qqti9Kz881FR6ExV6gy2NYqlDP2EeKqsuNZOik3jFOpayuXVK6"
    "xSiJqvBuE4pqNbs61poMUclVfieUnlViOFOiX68Wxp0wVGEnx+rbpqeB6SzgUGUvktLV28OmR9XpGVzLr0401RXZ"
    "ryLVkw6a1LLCwrZve4ZezFud+fV/Kqrn+nS2vSEKTpUjlXtL9akiu4DBKn3yCaN62xqqbSpbQ525XCqoInGm6/th"
    "pVXUO9Z1T4PQeOwDTiXSpLA+JyxCRZnIXrENE0SGE8I05LcmBECGXfSpTmWwhS07jRWl2/VVn0rHpMjwe3GKVHq5"
    "b6WKqhmn4nr7W2Noleuqiu8ZVep7tyksGDHWV3JG1flUMRZWJkVMLXXAOSDfc82pCm7/5bcJa/6VJV8jh6rTrf1a"
    "J34yb00FHkllbby5qjTUfrYwe7CjaD6K2+q2nVBmFd7ao9qLVJVfl8r6egaoGqyjl9sEW9F97FHBYR1ZydBSElft"
    "xYWEtjMe9R0ubchMuRcqp74uLOxT3XGqXEmKdnNNcKpX5u0yRVVHFafaC0JJda1jYwqiihTVx+0npekeIap92SZN"
    "U5VqrFrtLpE2Er0C5LDet/u7z/hq76ynLFNVmeqkNP0oX1HTvHdOHFGCjR0rFV4OVN2d/GYPJUO9r40rquyComr0"
    "hJE9aUUEnAqacezoBqHRCFWTFKZTrQzeu3TK6KaWKpLdsOQv9qhRw6EWKoWqHnrnUaHfdy2394gEDUqaSiuP1ieV"
    "6ltqXuhm3K/WTCgFW6HfCqzCnIhUU/0HMZfq6ypi9LvZn6gsowwDgTHAW5p0NFViqVQKfmuomqeS6soJb3IK0SUi"
    "cWr1WSp51hSyQJWmMrEvG4bqiMaqCCZCRV7pVj4mFk9SZYXbMzm+5FShRxXbaotY4WtbUzUqwOOBd+K9stUJ6Mmw"
    "gzHgatoUutCFbeUTMCopRZ1mn8kZl8duVy5GJVosSfRKS8ZOOTQ/5V2Lr+4U1YGiUp9AUbUzqKLSbW2bvpXhQp1p"
    "+WmpcMI1FfXo61F9zMbZjlXnnEBdWwa8LgCjStQMirB06+JJX2qbtHysVIAxTrgxrCLV9iyqr3tURrls5lMdlbJF"
    "h0t1p0rVxFMph0pNpa9uOQVcZZV6qzZl7hw1uF+/uhD9PtQodFyqLvKo4KdHdA6WhiqupLItv1+dSvefum9di4yH"
    "WVS5plKrPbhnVAje8RkV94LfuDSVsFSxpnpDq700ZkbSkA3Vyr08tQtN5UxHldcOVanOQeMFnnS3rbgzlLdSOwWq"
    "U071OutTlR5VI49QOVErdskBGVHp0AEMv8h0WFTjnM6mHvUE6u+BklBLv34XX9dS4kWydKe90ftUcg9WxvgpqZyG"
    "T5ZqwlS6CadqFdWUU7WqLKRodjTlDVBNm53oWNjS852linR/zDe02htjDopbfjq7VWEiTnWO8+ZS1eGtSyXrdKo0"
    "dvjTc+iwC0rDTnzBqDB++tyjOqrcFt+KSoUM/prg3fZCCodVVGdIpRuTaKorTtUpfUpkmurylp63E7Py10T1NzzS"
    "Hd4mllTXRnWRVJkuO55mtL737Pmj1hVRlboHvSwt51LRP6dws87s/RAHqd1RY6RPlUyfLJwq5aH1iuq0ZI0u0MPq"
    "UVGAHihnsUt1yySDfOzZDWkA/HbRSCqherGgH6fVAkCvdqJKrUK1zdeVObjlWN3jBV298BJq6cWGSoUfThkV1Ruf"
    "Xt607YE5cY7JBleEN/KTx9oTp6mUtVaOVWfjyTae8awEqVyqJfcSx+quM6OGVJFDFfA7DpmZp1TDT2V8IFVHVHcs"
    "JYtRpZoq8ajWZf8qrRVPmSZDd4cb23L39ueJppJx+m1w553GHdNsMEbrUlyD1aFQr1I7+J140DqmrhgmqUxIAYQ1"
    "5lxecSocq9szwW5eWeVRdS5VzkPwkArLromicF6Fx13nU6G86gI7VglNhmpvFjj6FfYYnhiqXPyJpdIVsXJWArjL"
    "ncDAjAJrYZduupF84JBtVWpJ1liqFdqc+hafnAqvvRnXr2CN2rGCpMDQo8qGqEzUXY2ByVAxKPEiaV0q6A9wXJLt"
    "OjVU6SlbC66GTP2YT7UdEZMCVTlAM4P5CadS73pRmXWmer18JDI3vrflVHCOH+Nt4gdBbqlyh+qcmTWtgh9dq1By"
    "pTV1moq1wI699hCpTi/6R2rtPZeKzBEmazV3ZvCcOeasFKXjFbRIo+epmTvwqS7dcu+kHf61Fw5dGCmaakUXimNF"
    "TWBXe7AtHCrZi29LU50oqkQnL82iuqcssZIXoT+j9sTZbCrs1kKZ4qNUwqW6UFQqpr/UV/pTSXU4MIMT48+4k77x"
    "v/aoAkOVGKqCdC1r593md+dYjdVzb0fGKoxM70GhVrnwqE6E0IEZMsxSENVJ68XYK6pQyyucQbAwjFBFiso2MZlI"
    "qpZMPpGJQD1h+VuM6piGURdbOpdm8LfheesVWVdSNNT1u88xH2Z7IzNUr+TfqsaH04kh5K1V4Op+B7p96FFFPtW5"
    "dImxnQN3tLfBmRimkkU8UlkYVrzYyMz2/9ih6idOnMmgXFwkXWhiAE5UjKVHBQWNPSrIhngtbSd8Bn0qDO7PN9Yt"
    "1SfuDJrei7p54mdUECQexKHWRSUNxHQ466rL7+6n4rR9qaiuZRbS6+ClEzseWE/ZgaZqsBiidkQHgVZGGlt4y6X6"
    "mIexVlqVe6tam7Em5jHqgjf3EDT70kn0O3rj7sFjRrWhqF7XLlUoM2GveBOjxkl9Ke2IFiYhhTIIFNWD8YtFmFPz"
    "o3bTobp9E6SCydGYUb3Q9YX3iCoxvhaZE3dVjVF1ep4bcVHYhBRL1e3LsoUrOIJgHyjbPTdV840sLmxDvqwCYKg2"
    "iSo2VPIOd1VZ+aypVgLPaHAc7BmqUxmpjhb9XJl6c1h7x1i6uXbTWv/YnUEZ4uBS1VsulXrFVc0kX6MrMunaytqU"
    "Eew7VDByR1b1eZLovcl1tQapnHOQBlFRpTpdGuz9W2WPymkKYsYKn5Zxqi1Hf3OpwnMFO/m5ump2svWaezp3PSp0"
    "9YB58JM2sFI05VRk87XhCKlJslVRG69cKuk2NKGMeuv/XO/7lAJUXCoZsq+TPnUOwhZ+cAhvrWtZlSfhOhF0z9VU"
    "6+p3x4yqZlTYc0RK0XuX6uKYt7q/VVS3DzaEwhsrRSUvua0sFRU6VOdm3NbVhE70qGE/8s2Y54ETVZ3dt5oKq9Xn"
    "LhW86gy1vtvGoeJ7EFMa9sjICV07OqneFA7V9TV3sceem82hItk+wcVlqN7AhGUXk9YNzDwr+B6UcSkFK/iCRWD2"
    "1Ohcd7LCrkvltlhJrFVtitux8VY7HnVdkj2U5n5dO+YTuUtcqoq3gzNUtVkA8JKjQpVUdxo+Vf2UqlxSvXJzWELI"
    "Qjn9jglY0lSNG2X0lqhOTK6lTwU871TfeZC2JenLIQUGm1hJp9NX5plerXtJR29dWTMT2ZzQoHBd+1SppWqcppqa"
    "6rKiRkfdv8tRlJyT5a+wmZcuVepSdcNUnXLU4nqeXru1/TVVy1LbBqhAXQqhbUv3QsfugvFzmOoJX1c5avAdOAhz"
    "Z+FSnFTDqa4gYmvPpTpDG8KXprZqyiBVJKbTH0ubJ9ZMuKXC7JLqlluN5B78lgpGPSZnqjNWtbScaqqpmqaiR4Ux"
    "P9M73v1WUR1aGzIplsrhiFTUF7hixU5KHsaqqM7PjYuXx5RNQDb8NK31H9Nu8WeQpOjRXaOnnVEdWKonuKSiOztW"
    "nQ0RGaNKr85hhxUuFSTunICMOo+Vm+9OXhOvhqiOL+9Mk8DOvMW+Q9Xmbxrt37xl0sCjio3qnN7ivi8bpfhoqizF"
    "w+tIVW2969dEIb2V3Bb1p0rZJ6qKNUwxMyjys5Z7XUeoEi8xFcIsrtzbym+kr3XrClPo5b5zqV7LMpKJTOlvKPDB"
    "ozqS/sGTaacaRCQzqFJujIJP+rb2qA4/wdZcVyoN4m6CD+UVdumBoYzVf6evtnE3HaE6vtFUjn5161JlnGpywkJS"
    "FNUBN50oC1LH47kkVdaQJeRElwa411Sbmkp5LaeDVG5Zt9KlOtZUD2b9cKpQXEC730gbTMw52Ckq8ce6DjVE2lW8"
    "linYabVvomVF2b1zUFPtZHa1i5PrY3+s2kCVUVDG/IvDV3CdvuBUCaOq02s5Ex+b6VD1kFpNdcIuHMI7BwsnJdH8"
    "6xrWlSsZQpcK5NWdVwVRUqkPKyU3p5JlzNCAocbqwlw4blgFgqmhipzC0bhvxIWiMjMYcSoYxuvjex7eonTyUGky"
    "QWDHquBlb+FBqqOcOLnTY/XOrnBJFThUjXEdnRDVxBy1XehSTZUwu3YaDzdAdQED/Q+qMgo1NSncnFOogBRPp/eX"
    "tyd3VwSQSquhorpzJoBRCUN1bezqIlQW9H/2qmCVXLY3AUa2YYxnombQ79EFsgwOr6vpTX1FKewdleIS3okzRnXx"
    "WuWwnHpU/+oWW2JVfsjBu/tHQHWtE+gpQcVr7aSoWmnn6IwUZVSdm6xMVJ8TF+Dp1PYrQyX9OeKW/vpTc88oPapv"
    "QFWM6zsdxYWN4bz6icdAdT29w4CE07lUplmaDtpGqltGpS3WXsXBko92HWweyK6xypqf3vv5buhLpVZfqQbgVKE3"
    "g5FtgmuppkasdIEVMIHqWOT17Ew01bnpLVtiAxQ3N1Cc/xTtMUxeOedg3oumcy7GcRVZmxpZa090PCHZ9PtU5Fzb"
    "zHCEWy0ZfCp45hnKq8ZMwiyq3VGqI6315ce0JRWVqaPlUHVERV5DCqUZoiobr/18yqhC/6He3OrVfqmpIBvzCsdd"
    "faSv9ircUkzM7teg4xBRXTpUhY1vdKga9xwcpJK+YRpbLRnuTO7a+QSrrOobx+fkz5/5VF+5uO/Q70tCuox1/l9h"
    "3qX6PlHd+FUb+WovHSqp/tIG0+egicyIqC7HkaZS4/6nPhWWCUHvm6qwca4+uKWq5VhdDVIFwr0PWqqQTJtvVIZp"
    "mxsqcn+xzktI/8MhKgi/i0apSiq1GV8LHgjvUbWOmeB76vHwfuCXojBHTtUaqum9uuX8tEeFb3Wgi48lx2rl2XVV"
    "IBUEZjVkcW2GpKhHpWMKJFXGqBqMVTRU0md94qdNIBWiXjWBDmc4Fu2ut9qpEMWxPPdb66rihrHOlPvNWARNTr0x"
    "OVWLVJ2Z5GmvII2lusGLkPReV7mmKi3VT6SDrROsv54bAsnzRswnf4XezUhV3VFUoILLW9735UBj4QQQhJPalNgm"
    "Hbt4CQn/eNRFylQPVHveWP1ICYPpJXeydX4bUqe9KP0LXhXqjp3m+Pv9O8B6+LaxbAsTjovRJjH9YfUy5QlVVX4u"
    "xypkVD8jqk9J2SuMIa3tU710Lzm4u14rRba2VG19IZpvu6dzrSO+SIMVtaaSXdWRqttldbSRCgy8fyBQCl9SOUJT"
    "Vm6Qyn532n4EL1YFmTjVwZXx12LKg7DtoYw57KXt/3qGVFdyPKKAy/bg9zH5HEXWa1PP1ZnBxtEZlDDCkm1Vj+qy"
    "Pby0F6RW6rK1TsPLORXt90tFVbpUhTRrnaGme3HW6bGaQaXiySA1R1S78keaqgjO27wWraH6dMo0Mh38oGK24dNN"
    "UA2q8qlLhdmdkgpffXLB9Ku5VJNJcw+m3oivdqCCScsVFZi4ZfihijMx9WV3PiMt6SHlW1Wm8gqjeqCUqhtZKEkM"
    "UtUDVFhJRfhUVXBuOmjjh6Ww2VPpl2VBFzufpcu6EjyVuFFUhc2jlEbcRukju468mkH1CVEplUtT1eS7UZUlYJui"
    "o64z2fGWKgGxMtU34reUksWbc0BApsBcTXOlqx3Z7lKt8OjuPRzfWhmgm9yhSr6n1hUEXZy2fSrISMlOp6p3MlA1"
    "iqqybQNyouryiwEqx3sCB05ih/EbeGWuf+5RUaamSExBsZJMMqXXTR6aQGCH+EIXC2xUhXpNBQHj4GbaQAkMgVXU"
    "cT2aoV8xqm+iuaxWmk9tXCawl0+73FC1qf8sXOzFswc8tRXVa6QKVPMkTQVupo0cqRo422z1vHEqa3CfAlV0yqga"
    "oOoyTYWL6q3IfaomKFZROsJzfoeiNoCqs1ZRQwW29lydAMHQuiq1wcunqtTQ1mYG35GmV7tBRKVTfLsNCrpFgrz4"
    "XRm8o6m2zKURqXRRGMoQGDidS93khK32/P5aTEuUDBfCVJWto3riUp2/vjPJgcZGglTTO31HKLIb9cxXlipjXdbS"
    "0nXqRsL1LrETJ72/Ii8A1IbF8HtLBVh5Y0NSms/5VG1YRObm8uwAqN71qXIdX6oar3CqeJQKDOtA9RbPwdMToYMt"
    "gIrCfXigzJsxqlpS5VhnvrM+SzNWMibJKRw/TBXa28R35M0LKuFDhKGhCus2ceZ/QsXafKrYpDu/OEgCqHPXWf8u"
    "URUA+Ot0LjhU7TiVjhWGhUxUqqqiBK4P0FPdmb1ygQEgbqODNpLPrWTsWxwIQ1UaKrhCrvHSDrxRUDKTKkaqRIUM"
    "KKq9/BrGpyt5+3hnrGDvKSoyXh+LCdRY1FSmR2D9DGsJvLuwRkAvtdTs7FVFpW/VECYcKr3dhLkDFSlq7OZ9m+Tu"
    "WEHFb/K87ASU9QXyXyeZ6h4wKZalhrjltxNvrGZQqbG6AJtHiBHzt6Y4BVA1uW8PqGNTa0QtvmeyFvCuihNEKrU9"
    "GkMFSyw9OT4W7rpyqIbsDAI3YYjhr1OHSuaD186clQ5VtUbv0dT6Rj/RycuhpUJ5dQI+SLeaNk+XH6IiS5UsG3HO"
    "qNCIDMngN4aqw2LpOw5VuRbErOTATZm+0Rc9RgVa33fTxCZ69fWrQSpp2wPT+TFfV0B14/mmcAXx/q9EdWOoakZl"
    "riFQfzL48neyk0Gq0NuDjEp6fTq4dp7YPWhcJu7JV/pUCV7z4AztKK07PetTpfQOp6YdfdrXrxqHSlsB8b6k0s8a"
    "nQAT7HMfi1v/3czgM2x+1xEVnd3xW/12hqpKZOL15ffcdVUM3CaKHtWrl5lNPiPJkDmlzinGt3PCGLE8GdgZOig7"
    "j6Eid0D1rkdVSqqH+vkAVeLe6Msgd9dMeSjPmvaLCj+sM69zKdwGFNUfcaoaw4AgkGICTjhMeCvd1V5KTaY92HQl"
    "wxCVDB6pWeB7Busck5ieagW/Tvzg+BvhnYMlXqpArl0XSIU5Hbqwmu71AZWnMulc2c7HqRq3fJt8R7j4QZkiSF45"
    "195//MSqE4UbyOeusgKpWukquaWDQZcEii1VTiPQ5m6nhD5VrH/JqMpXZWxjEvBFnCoapgp0+DlSYfmNpNIFIG1D"
    "AEnl92/gJcGUfVa/kW5W/un9abkRkIGCUX0yTtVqKnnSHFQQdtBhLFmtqbYsVTBIVfpUgUt1QnfLF1op0QKhehig"
    "UtKrvZP7swQrIAi5gxKpUmwdoyPGX5ki4WD2zjLhazIzqOQDJqpYmENVBiVdeIep9AzuRGRxyGHMTiHIrgsbnRm8"
    "rfcFtpzDR952A1TRONWV1GCwMMODqRlVhqW4AW10BlVOVBdCSgY8r7rw55rqUFNhZGbu9CTo3wcN1UtL9U2p7RUJ"
    "v3EXYZXdtLFrk5tyidwdZkA1BUto+AuimvAZdKiovsovF6BibbdzqTuVMTdxFlEF7rfU1a+njv4ByYSS6g/R+nGK"
    "ij0mnaqHGqoscFt6js9gxakyyu6Lq5jlCoPPtk4ffK3f3Hhk7Y6s3IkhE7qVnnfo3lDHhsroBJIqXZqKSus2yhVn"
    "qBIMLb+zVE3OGOW9H6poxDZKYXp9UCe1S4WViLOCCk8vQLUjqZjghtQXymKyVA2tfnMfpCoHNiU/V1QsLBoyuZGq"
    "8cYqKbj5wJVXwdAebDlVQfGFmqpMVNdSI1eMgZgagEDtHqSKVHGHeAp1zGEjV0Y0G6q0MN3cZ1KZjcTUFGi88FU+"
    "g2VMgTOZpeqiW1WuJ1AOu0xa4i6afYr8e4fnoEsVUIuUQarByEz5KfUHOtZUD+ZiEDcY5plpC7sqFeZI0VzZB+8q"
    "deUHoWciayxV8Viq5LqlmtZ3hqpCqkuRO6vSPZ3bvKL8VmxWH1HuXpW8NlQFo5KZfvOp1hkVFlGg1hnoO9BGnypp"
    "UDt58Kjkq8kFCSWeyucRKzSF2vBbE1mjRxVzAB2qaNyXuqG6Qao/uyKqHAWhlqoJFbO6GxyrazVWuoBNSVmSYNBJ"
    "Lg2Vdh90pszNOFVlu5o6Bpfrn0SowYE/wFChTnN341Jd8xns8vJpRC7WkjJKIfQ89amS2VTOzWvXWVcxRl39BJqY"
    "QYu08x+p96y/UEFSqfCoKnuOyNDp8LZLpfUDsm/varx5OVQRoyr668oZtz2HKkH9ClqrZdfQyutnmmq9inp6EBNw"
    "ORiYsUISpSfI953cVGBV00XuNVWb2HnuWYecu/OeUyM2u2qRqsJSa90faqovDlHJ7yiIrwG3Yr0STG9oR6AP/gSo"
    "Xg9QFUHspPezFR4NBN9oqkuikpkDU12/J62jgXTZytx+QRdGKgqBKFVtDFAdPaqQckudPASe+RId98NcdFWPd9KY"
    "mLN2BSBmmui2pzOoSEDD+ISo1F7MUTKc9qmCQapmcKxsqBOFuIBk+D2HKmmjKeZQDVHlQoYMYoI1BIph5d4HcQpU"
    "8dvMpyriwF1XfKx6liIaCV0B5R5TixPbpIpKWgCVLpEzQAVqPlgnYR3BWgIqrDDIqAJLlQSuZOBUPauarR4N3qgH"
    "1K8oNc9QxWjIblwN2fjoI5k9VVDoT2xKsVZoZ/CpssAtn8QjfjMnUGmDG0YpN52o7tpWU3VIdf/g3Oh5B0qZlUHP"
    "TbSyf00njqLSERx4d34U1SkI5iaqsObJQ6fG5RfR5A06bblNxmQWB+gghaUkqa61I+vIUoUm2qXMPNmesc/3eS8g"
    "hZlr4WBpcqJiq/06OkI3MQSoOlbjyjbNpBnEVXKrqY4rbKrUcZ0BqSp3tWc9Dbnz+vAaqrQJZRDArZqtSXD7RuYt"
    "MqprHr0TUSJShKdSJU+tE5BXE1eTidlYldLdNpMqYVRQBuifgl2KFJ/qlR0KCsP/Gz6D1zzsMplgqPFvXMhElLwm"
    "quBY66KFrkCccdm+78b1xTOpBFBVAacC8210fqFia61lu3A65sD//3uVSnRcY/WGtDz3qaAfkKaCE9H4Bx3J4HW3"
    "qczs/BQOR3F0CTOo+bNocuGt9lvhVpOWc9DBLksmcI+4LtPqSpvqCu3HsVSU3Fjw21bqUkVFyo41LJ8Eg5ufoTVP"
    "U72IfLuoG2Qs5SU+5nATqN4R1TvhUwWGqlaXckaVuzPIqSBV8BQDRKEHzp3Zg0TV5L7NsTdWmS6zfUv11t/2qdwS"
    "/KZ9YT1ClZsnnGNZhRwVrVuZHYwWhe2YqsTMpHoeoAPDGHKowJxz85JeS7dR6BjVihNKHqJmiWMFwh2tTHK7AVV7"
    "c+JSdTlb7RCkEGCt4+ZG1Lr/1ovAu3mhN7wYpKqs7FI2pGdeG9AW7TtEJbZMJDxQTYU/VoxqHexXu1hlBCp6aatL"
    "jyp7DFXDG5JA/Zm7bpOG9ScpzSAuFje1mM3gVj6FW/gr8SlSwcBdQExM+ubGpcqJym0z2SthxWYwcd1LUIYrSE50"
    "amKpqO5nUL2Cpt+YZZrVEIoB7WD+AXJhT4DKkVdAlQQLUhmxKg+QB/LJTylWT9683imqO9ei47RVyMmy/e8p9Acj"
    "YDqgmrwxbk5937Nan5q5sEfFPuuT/FpTHeaKqpFjdSkuwc+fRUK2eh6huoiR6pvSvATe/W6/WYaqGJCiuomFodoP"
    "pxgjge+bv5VFWCLRi4zhVL8HlvQddSEKcllUBDXF2r3RV7ErGaoBv7PXf8CaIPbDmzI7k4lYZ1L2hL07rjuD3ZNg"
    "M9Qx+rIqIemvrNY9xmxHxRBVN+DhxViyr/Bkq24/+J92spgiYfIjWXov6OX5iZ84Y10HT6mIIDo0rsz4elSNR1XH"
    "/XjRUaqD4HBnO6MUkfxilKp1qLpgRV7oGp3/8EJX/kl0btIYleO10lSFKszEqHSNdLkEJ3B+Hfp5fk59bOgPVTxV"
    "VY7kPUmAIMzmUVUJfxLbj6smH7XSHcQ6KISg6n7jEnwLVAcYYjabqqQqFx38GLylzQnKJmUcTGw/k3iQqu5Ryaa/"
    "mHlR41ySdgv3vyI30SVItS/9xTOoMJEpk1TKUZboNlCJsV/V/h5MXOuO1UtZc9JYzZhLdQWn8z72EHb8F25fG9BF"
    "6e58zahS3QZKO4AGqNIRKu4ySZVDEKjM6iYXFSqzParGofqz8inWsuusU/GFHavGzKBHxQMSgtyl2lROr0yFFLdJ"
    "x6kuuqDhMQ9ZnwonaQX8yzcYgKuo/pvAmJZ0BbPGp8r717DK9ktRVCrjpY0t1QVRCR7zkPUlA1XTgcSGp/l5q6qW"
    "Fys+FT7YbX42RFW6YwUpHI22K/yNjHWpZCVxaP5RsF7R6QAV1vuLYPUlcasqvBdrfarG0xlcqpR/UxiXSdap2Pzo"
    "j0NLVVKJ4NlU6bktrxpk5H+CZoO5T1UnTosjb13x+BIKXpaZ9LlpSSmpsH5QKvMbqqhH5az2W9uRAWzSKVqytgPj"
    "YtGxqHVaDFFVfLUzKlmN2fx19NcUmzexUZJzqDJ7VistkqjMsat99JlLVQ5IhsDOYOJU+erCXxDVmZUdVdxb7S5V"
    "G/hdmBagUhnSXLZ3Xuc3TtWGotev0JcMbZ8qZNYUmkH90kJTuW+lqJr5VFgCKKhDNphQGeRpENuX50MaMlElO9qk"
    "dSNotWs/n7IWQAVvtxVNn6odocIzFYtZdOv6l0XS8ArnA1TqV60uBbIFuemGKjDXUGxfJ/rriscqNV73Rf0Flwei"
    "sp3hz4StYxx1ZqvakmmKKlJtNnbo0D80VPlCVKF7um65VJCphdpud2Cb+JmcOjyuv5s5hdI1VRiEk5ZCQzH4/7lL"
    "1chksMajKmZTxW5VG3hot7WuMpvyY0uFLZ6EaUxji5Hhk1fhk1AZlVhHfJgEeSoJDsIJIzNHqSKX6rlHVaIZTv7l"
    "QfV8Hcqn7AYyhFAGIBqqfF/rAySD31KjNJAim4bK3FACjLcGqtqpn+NQxV7ggEdFxkF1SPx0K4f+JDvW5sH2xWuY"
    "ZAoIwQYm2ALpB6jsPE/U3j0MmaL/rSCh0pqNuwd5TlziBVm4VJ2NTcKyC7nb2oU99IpqPf40CP8ikCfDX2DB8Vep"
    "moWDkCmvp/TCJm2dJexEks+kIm9NxmKM2/42tUdTl581SauoTAkMSRV5KrUg9SPy69TZ6h7jkqGj2EBZToCyOY6/"
    "71rZnUMAmk1ctTAAcKmh1sRQ02UCZfChD0JS7cv74F7FqKLOWe66f8gI1ZpZLg0l9SBVLn6h+rO52UC8IsiXKXAH"
    "1tRNR3oL3AiPH9o71Huahlp0h7wRbh0Ih6roU9nbwCo0z1J/N1UHMN0NTlDQX1bjVDoJBaoE/SvpPNgh4RW+GgKg"
    "KV6ERAfLUT90Bn0m1ZNgRVHdXhoqlD4wJzKi6+lmNEgFpjaw7gry2KSdroYZQ2Rvm5NiC7eYJmFU+85BWEYzqNSP"
    "wKQQnSkVCm1yLY6YlD0be/Ew1ZU41zInabVRCN7rz8DUFPeESYtebkZVxKNU67rEHzr63io3AgQ0XreZsXxu14Nb"
    "8AYDf40980B+HFnzAEoMxye+MPGoqmAOFUnn37Zt9qqoOWqtVpAOU90DVWO0rXVjIDjFN2yik97ucGfQlecDMxhE"
    "N62qSS8r+Sd11KZWclQu1a3954OsW+K242ywzmqfqlOJqTIavHMLnXKql4GtDmyyIoPwAmRJE1lNtHS11XP27ykl"
    "XrpUtQm69qiwpgRa9FWMcThCtWs0c1azgFpEhOzGn1RQP+polKr1qNaH9G6ZVIB+ujRHydoF41Qvg8GvyHkXXFfH"
    "uuCGLGdtvi5lckc78JCsT4XSo0ryUtWutVSrg+vK/1p3voM9+MbUUwOmY/tO7+TSWoiqQR91EsQYitEEDlWyEJX7"
    "dbAHDaK7a9Pmy6zjI5TvQHWzEFWt3PUYgFR6VG+84pTRfCqo7RnIjje0Zp9ldoFV/dvhENUDyPF7TZU5gRT02lSN"
    "f7X4UIX1c2hG1gVOi0h3jc2jgnrLayBDc3YF4feaUD+nXJwKBVkYK92osUc1Vve7xmzU08HPuKHymm0VaB2S7FJN"
    "y8SvfbQ2h2iHxBUc4TEV7YhJiVcdfcD6cPk/U9hxnwoqcK2ndlfILD90puqBStshTURRPR1CeeKNFVXD+HvT+hV9"
    "TdWK1ET+2yAZpILxXY8t1TNTp/JQpehkuvue81XMGKDYfRNbjqLUVJWUaVh9Nvp5fHcxNFZbkZGj3apuYkrewogq"
    "P5VLUiU/CIuh7blvrBuFTPpWYkfXC2TyAawAm6gF/jJn0izs4jPqzNRKxSJeiipN3UEyWQOaqvIXbcX9k/SIA3kf"
    "qDImGyM8lkFtPsILyNFbcbIU1XZSzNyTrbeBI+06tC/b3lZGopS3AWkyWZsfTVGD6u2s9z3EXTe+PVeCncFTKmYP"
    "PcDhho45dH8qHakZUUhXO0g1S141pGqtBct9pdx61OjhxiTlwqG6It2nGLxilrNkeVgHy38l7IwO67jUIuJesL7g"
    "uVTlsdNYyLVHIeaeOBX8b3POKaRLenxnkArsu/oNdr7BmnRR3i1mmuPmja+WotqB/226WuEgVSWLx7DuzObXpdVs"
    "dxptFg4D2cJaG3CPllpXukbCDCo5ptsp6n2F7WRtvgqm2e6xOliySJRjHVLr/mbeHhwdHffrab2dsbTLxNfZht5C"
    "5WM4NqvQ+uVmI5QBLwUz8rVRb8tUdskV+6uCvTw200nsGat+0JpUlg9EtZ/xzpvJjFURM19kTc1tVSHqxNRXCyLX"
    "MD06Z/Nm+ZWkuu3mUj3hFybLilcAqjOBLmmoMDqfamXO72EjvEhxAm9vuz1J9XaRxcqO/Ai7DJY2gLo+nPvqZ+P6"
    "l6HKiAoDM2SfwBGq8VMi6sjamfNa/TO/VufrqmtqBitFdT4yhRvjj5Cb8X8IPuRXphqR7MtvzsvgV/u1PutqbcY/"
    "T/HmdVXuyoi1+P8Zqr05VBlZIX9WFnKsZlF9QODNuTOIhuZOG8J/+0NSVY9DXiOqK0j3lIdmtphkWPQS2gzeApk9"
    "a3RnQUkGoqL53v6DcgEZ9R5U1lE+cCizsXrxyfktUpH8ePWl6gNSxe3IL+bPx9o+hiMJKdtexc0H3OPDVKsLbYT9"
    "XLpOJFW3uGh/zqh2FqeK54h2SXUgVEcqKemH//TFAraMBdfV6kLGEdnyEvsdwtdXFh6rncev9kW008Pswd4uv7Lw"
    "g3asohQuIa/WFxGiYKvZ/3XeF7ueqfcM76ZwiWF46hRqG6fakzeBM546tTDVr+jAoR6w9+ZqkldLrOgnj2QqF9C/"
    "gKqz4cL1Eqr2YrupbxGqZuvuUlf930663MT1NONTPVMNX1/20A5nPzD8jLDRkVm9NNWv5iv8j7z7bb3kgbO57NtF"
    "c46d56oN8+Uty8KtZ0z1+G5aYnvKQZ93GO5Fn15emSzjEckw77L0AcdKl1f54uWlSUtud4LFzvmXix47j1lTwPJf"
    "pZYqbx8hecJiKeV3vmgnrfDjq0tz4Myg2pt9GC6mFa6wAkObM80Qn5IZUVI1y1H9Cu+E2amNW6vnyeX305kX2bBq"
    "DWM3c01VzJrqGbtpbWnRXs4xQ2RvHke1mHFkZKzmPXCFqISOY1mUai341X6ldqzSYsk9vpAtoy/a4/n6F6anKKqP"
    "iiXvgksfhpxqZRYVy4iMPtTacSI8xm5fM02RsRiJZnifPT7ssFlZ6OOVhqp5jKq9y44dn+pvx3f9BlNZRqmihcZq"
    "/OwavOfMcm5tzHlg6RV/fxTV8Aw2825fz+c8wM9FXFzfGL/nDFE9Z+fpzlz9K5tPVY05haKR3TQ+g3uLmAFBzczy"
    "eTMYVsu6G6KqfB+qlSDM87mrvRzmGNeZo7J6pEFNTTV1iVnWfLIyZ49Hb6vx83TeNW7LKYe9iN4zupteeqJ5LtXq"
    "zHMsXEiKzr2WeF+z7CgL3b7yR544M3XmITvK6pzLJT8xigUkw6Ad4SXbCEV/rNZHDuUXcwwTSivMFnBizxPtvZd3"
    "m83+LJvLPHNJsUg43taSezxq85Nu1ik/jyqcH1C5MzY60bh6dHssxo2Pu2MqXKinOrycuwmrpa0G8e3bPx/Ut7ec"
    "bh8j+zx2OqfNplrGhBXfvusGqbgRpxiPA1CioVnayD9TqYzFbw7toDmGiYSfY/kCwv3JnHuOT9X95pC0qeQZOfbA"
    "hJ1jm1hO4vm8KZmjxHkadJwNysDSUkVz7GTYonHumomDpb4SeGY+U1+M5i0JqCZbBMHjTPkjezyB8T8c3LDJHB3I"
    "nhjxvANnY04gVdmPeuvPYNRbO3OoukdQzYnFGzvFni30wB1WYv/DUaW2hd/ghl3E8htuLX1H3pl9zxmjerVQkIUS"
    "9OsLKFLl7HtO4Ae6XAxJ5q2lbl8L7LZymRmELXhx9dg74Xt9rc4OChoYq+oD2w2jJf3a4Tyq8XvO2uJOtHmXpecL"
    "XQZ2F799fRCqwbiudvigWdpZHXwwU37WM/Rw4+OzD2GTfzbnfBjYTWht7QbGahmqcpGwxWW8uOfJiFEsXsK1Vzxu"
    "s46/LIa8lYtuxPi4uWxg8nLRB+OBVHFyejlKtTV7SYaL2uTnRaT3DsNPKPNopkl09/3UzM1HhH7cUehGObyzNj90"
    "LEnvfrEyRgXB7rd/N3T8VYtYxp4+1ov7ZMZDQkqgvK0HdI+wWjDicAHr95KiPbzJB8wELxc/op8utFmL4ZeNHlD/"
    "+6eQxTmtlzY+vqfKMvvDRMcPQHVZ9ajiYqEgi9mi/ckcSfx8RPJgjb1C1z9wjDiFveesLRJ79F4R6QN+tPJhWvX2"
    "1zLO6jL4wOFdeAretsxUt7qMmW+RY2dcZRm3sMhyhMxi+4SZROcEWfCpfs+I9CGqq54deW0hKvqzqFp/XzP2MJV/"
    "4rgHzcvZGcdB+2qJ99tY6NLmlb1/yrJP6wVW8tYaUj1dnxOtah+yPbQ9nw5Q3fXMH5uWKpxPJTafbiwQeyS3Rb6o"
    "ZKgB69vLOast1fOg0DH3C+mqi1Fh1Z7GNcoscuCEhirEfn5rC5tE84WEBlLtD1GVMxU6NbGbW5vgRRDVs/la4dpo"
    "btIwVTNkwOK3r4GNotvF7lOdmfrZ/LFaW8aSFcqyCIX7iNV5+mKiy09RRZd67UOHfhDVrWemmGvm093ZsjqF4s03"
    "j4pW3RmXPNh4t28YfTZPzdTG7KzG+ijT6j0j0oMhDflBDKrkXyxmUdGHTOHl8f11t/SdMJxPBRKHC1m9YWdI0Iz1"
    "oYnvH5N5O9MTF4p+mIs2PmIRhREzX3YgZx2p3swIsni5iK46EPohJj1L0TqjqoYNArlaWJS5v1iQxTIxtJLq7wd/"
    "dW7GqvdAKJdEVCSt0rZ9VJDFjHsOK7vi3rfCGUOA/TR1/S0odPbQzNIK55hqno/YkDsn3UEbHyMtXAes9N/EIhSV"
    "prqY6R1cMPbb/fYPsXVTM/AxYSFPx25fGY7VglSPCv3I9NW58Mw2+Yz8f+OWj8SyZXw8ETayx7FL2FXtCrd4HpWx"
    "AqhehPWcQ3l9jkm0t5vSibi4rAZ0D7Ws1sccGoSSyAoGzaz4rF9fziQqqY6wO140OEuzqCZElVITg5ke+ih9XSx9"
    "lcRSQpkTXycP5Y9mBb+YGYRVCb0fBqisqhCJt+VMoTHmiXMjwCXV14hqdzbVE+x38W58ASLVlyFHe6bBeOjY6VPJ"
    "r69QotuIOd3sQaw/+m724fwlsUTox3qvuZFrtsE9P1ZBwFCh/M9rTtUvFvLvsmqmzjwur6q+0zwySYGzqaiTSDHr"
    "UIYK+suGfiDVfX9dYLWlifi/UJw8mUc1p2DOd6G024KpG7tmqnOUgmVfyGKT9Z8GIw/kVBdzisAkOJJPlvRY5JiU"
    "WDo6UCQfdiZ+OKavmWNGlTmsxtTMFXzQnyzvG8C9bT+rfWAmzs7+ZKa8Ki1VOUNVAKqNRVxmofcGqXg7tN7eQm+G"
    "kY1iwrQXKTuGHQIWif3mDuocy9qd9RUprNibzdyDrJjtLNtPMnR2z9OZcyydc9Y3zWId8WxMic0FL3k5cJlgu36Q"
    "al7eWT45d9fFmm7QBcWnX67PpoJBOwdNaHuWpE7lKbkzW1f1NPn8+HhotVJRthdS0u+Me9BhmLEJ33gEAHXfHXzI"
    "uMfiJY5VKqlcgwBF0q+OheSnikoVLD4uhxwhu4HTq2Ap30AGlesefKrdgKZoJa5GbXFEpWpn2g4QT/uXpQgLV8+h"
    "6pnXskbc3xWDu6xY/Y1yRDNT6+oZne0XFzNuEwU1Lg0WCf1gHwY+7fSm7AlZ2Zu1LsbP9M6M1YUr2z2ZGA2eR3M8"
    "FvBp70Fv94VsJhtzB7Op4laKhh+O+ClXaV0Vc8xaO0ML99becQqHqk5nUckik/Lq/U+9KFp7WYrFn8+5m+72L9rp"
    "cMQ1VaZPullxd4W5Dt614zG0sR6rp8sEcVuqqLf3w78ZpTohcRJRz+Q7VuEr8l1m8XkzM4tzeDelDy7VqqXq6ExY"
    "GbN7ERV1Vrjzl461YD5L/nURR/mTsRv9QBBiQa0oipGVVZoZrM02c/54najaxUM/rPB6qSKu1wa8TuUMKtlpCeNG"
    "hNi81VS/W3hqZpK2i0c+sgoSimrD1e1/TWqb4P06GqNqJBVYRTNTIozKo/HwyYuxe/XskCU9g55mJjOS9jdHqWJJ"
    "RV/5f9JU1HuBx4+Itprvvl/vnZ5IFVabA2dKJ1qswnc05ixrNdWpVTp6Ek605bgVflyTlyfaXm9J5rJ9z2hYAKNi"
    "1wkoR+JeS4SYkXc2mqwK5eNvhBuuU6gxbGRbm80xtaFjRZav1DQLTaXi9UPxy0HT9VovkMoRrNFFXrfFgMgFqgN0"
    "koejVEJ1DKUDWk9Y7d6+XlAtlxcL1Ap1NHloRNLeDAlZ6JGyT1T1cAwY1CQsbEeL/8IKT3I1cwOpPmO1hjlFr0JT"
    "qDRT9iVPyEI/uvabpXZf9qlCKkipS2beOFTWT/lF9B337Ft786rVrIKNuhiiCqHhxmVBL3OWRWp3147pB5v9sylL"
    "64YGptDLd8xw79/W2aUNqJphXwpQlfJl3FccZrYZqepogfa+zpTwdVd0Ip4vUjU08uIcY9Vjpy9k89eqy1sonFPZ"
    "LrzvGSr9tpFuhqG37orsdHHXN0OMBlIh1apqOtkP14FqEPTK+A3TCKJIWIH1F3K1501mqTo3MOafZLOzZmYWZ/+e"
    "80RR9UsrvVBFs+NzppaH/wkGUJec/Q7FdZI7vXNqldux+oXsPNMuEJnFh/gJmZeG/KVPI9NPreVqVaUKj5Nw/wO1"
    "B58aKtcI+nuVuQ/NMz7yIX5CZW23huJ+VO5P6CxWOLK/ovuew49/W/UHCFwqExqYqsLxz8cP5ZcDh2GU/GKMSpXh"
    "pY5AFWu4awo4dfYgHKPKFNX3x02iQxmBuGvKQW+Y7hlC/XxKK1xvDBUQeKai0JlBoMoL03dhgYBg82GQajguNGRU"
    "F2X98qX6FPfa8bYB7wUYpw8+FSvL0bj1G57OMT5aqiaohrPyDphaeNbs7ymqC6CiJ64JajlwBnfCPbvsGkfN/L9Z"
    "e7veSrrrTKyKRbOoiGbRUBBT8DGLAwcYBAlgOgZiCj5iMRggk4sA/gNBhjMCRjfJmIaAEQ1TrOp0MD0BFNPAXMQX"
    "hun5BXHufKGI1dOGOBfGSwG50QDCy2rREQ1EEIvhwCyaxarstdb+WPujDtlvQkB6u5vkOc/Ztffa6+NZz9oJqUrs"
    "LKYsCYOWPNacucVRzblebtcxH/WxUbroMQ18qS1UidVFMKVWchC+dvDXkuuX2Kq5HYgaJw8SUyDWNzDP7nbsVx3R"
    "hdxBFUg+xq4nn7x7ia2amYER+6p6qgeOunSI3xl7l8dSIvdzwaUcCCWTFzm0aiSEkvkvDKoza6KazJM7xEn8FF78"
    "HHtEqlXvtt5clHhTqM56xsalP1ziA70fj/UPH9ksBPXrl92COGdlgirk8UI5fy7hcwklw0KOvLiQBReDqi3djU15"
    "t+++KHq1OoGK9finQVSVmtuhUF3KE2r2VVNcj6HD8t0voKGz6XblrUUhVDV9fz1XA0evAFWpfT78zfd2ai8mVJ+/"
    "ICjnRxSNXy9dDuwrc22oEZHllSzFDlZzQcVPfOLXCTZfUMOsGVu14Ub2F7rgKFV5R2d/KB/OVeVbbh59pJd6SNCi"
    "JxMk4jJUapeni1HpUdMVWdUptzy/bMqptTqcVCOojJGN7SixXoRKyyB8rAlVP0GNK6wJnpPUDz/O4WzV5aBlyCbn"
    "ZqQwK/tpgUKKPe30hSa6hF07CWvdWA/nXIup2TXJk0D1B9PeUzYG1uqFLs6V1/YK5mbKm5sbbRaKM4zj5BOsw3HO"
    "ZoAJP0mBf55C1X4iqlD/m889OmRNErsvtAv4HzjuWjAPU09QmqqOtePyJzMd5xx5qA4WbQ8P1THyt576aMG13njt"
    "uOkLbSw7eETXFqNK9bTByluMBol2fbCVuGRzifvF1A/PZ36xKy9+N15NouoFquIuiEo+wM9xrbvXiF5x3cmjF/rf"
    "QMXmMmivMNmSh2cPpk2ufiezz8MLXZyxt1Zh4vF/qMdYNn6eWQxwSbsutBnP1F7M7M+zGnYVAhfiQlQ7k6hgxrXY"
    "QM+H00bujwnVBC9023VgUvYsX9DHLM0ASPcbmHk82Z4ciDjQGR6CEnKTcU7ELpzsC6B6YOFs6HcGnqgJyoonAZP6"
    "ql5Bz+3Tb010+41JVHVHge0rU6K8aqPM2Ur00tU/+HykF0jXO7aqe7VYQYIfz5e68pLJgXfFtJ4aX1tD7PNTou36"
    "TtiTX38BVTyJKpf86SlUdbCDlz+zX2zzHXcLbCCytZfa+ctpVHf1IlRV9GKzag9HiF87zWu78iZRicrlwYJ2jOEV"
    "YiHsfE6gmpK2/NYUKpGwPfxiqHYVDs80N6582hQqXCucG1h5791Nt9r9+gLpRP3MCpmi8+nScbVYKIPOUxFgFU6i"
    "MvQm2/R6FJTi4W8m+gN5RLEYVTPR7hVA1ahF63xULFov7n+2MZF1eaFFfdRP0L1ysstJVPUCThhzBQSq3fARjV+F"
    "KnTl5DdhVPGprmtM2wd41/x8/OlmKKJQkmBJ9OKN4z2vKVTJFWHJA76iJXr1u+PZWRXqxMtejHOKYSp6zh8+X7jZ"
    "SeTzcFrA+4ajij4JVdaXExM6s4nrWf17iYnLw+mUqGAqjn+2Olm1WCSUkQ2/OYEqmUClxrnSXvz9alJkGEKCZqpi"
    "cbQwzskGNNVngT0yheqqN7QWa62c3tLSTIbemEDVTgbPMTjup4HzNOHKFFdYwHkkVAfTjlT5IM1NaEU4qiqA6g3M"
    "Xg2hKsLnvjzrWLfV9uRluNXLgx17763TNs1kV/tbiDlDpP/iqQrbEkB1j5+kWtDQm/cyUUBTsrjPHL+gj0nhQBGM"
    "vYrHBaiqEvowudfnJh+zuTSzU6jSBS3qUIP/lWCUU3TBG72Hx5KK3+shv+z6IgzV5kjDC92JYql1XadTuSJIc1z5"
    "qMKMUmJ7AKrx+WdTxwgch+wZUcW4r3icw5OPqwuEVMJ62nm3En7kgKpWs7kDGjoswj6XK+ejyhe2qP864skCqLb6"
    "pTCqDkbIZoGdaAl4F77LusZi6IzFORvh8LwCspWHCmo5oYxXBboEKxKVFeTw6CuD2lQ/qey8jsH2bFHXVRf9YuAJ"
    "Bh2VdPyrCvecRJXVE/1vYmt87NoJFYDFpl2OwBmrqPRRXYR44uSJFi3o7MKf8maCjylQNV9rJzqajl+IvlYLcq5S"
    "z+3LLkOoaHZx2R7KkN8UYBzqh3iCP5+Yl7ZvyUTX0xFh7U9cy4J9S/lIEuyHcnGTYYJDC02xOIDIE4PWkmAHUbQ4"
    "VzREX+m8Z/WhCa0VoWol5niYqJfOLscz1gLOjmfcLJY+1j6yaETYdR2wpfFNM7lWnah4VZxG4iUfc2gy64KMw+bl"
    "6GukyfaD7xWOv9+EXGp6y0pO37SvHO7eXQlU/ZRoz8oLsmVo1vNAaSQeQuWS4z3ZdiYfHUdlbcP9bCjVWvljOl6S"
    "BJucyz6B6kS1M/qoLD7mPtxlfx5NDLrLFk81xSsQb7XOxxtA1csn2MpB1z4qtYvTRfmkbPF0gq8jquCshDIgcZSQ"
    "XkMpqEZ9eFaKcqQ2U3HjNGHHYI7GbWdaxaHArqkCApLKQ+WvVUqogAAlv9lNaDWsp+M1GQ+ug3LgkSz2p+7BS+CF"
    "vvVd5BAq2S93oZP+XUDAG0mu7+4/8A+6MYGqmaqmXg5wE3uRVh7IFaWyt9Dw9bsJPmb+9u5deF8dWLXCZrJu2QtU"
    "TTmE2ieCqGKG6i8m2gHy993v3NYhrQaV5tueViZIFao2fw2qTKK6cGIbJ/mIw9KEnlATaAsNkSzCqMS+6j39+Cxg"
    "minXxlGtTgh4l4IS7HqrPqqJ6CvVCaxkjF7ONJC5nkLF3bv/bvWfZZON5enC7iZeea7HZc/ARhOWdfxBIOfhOCaf"
    "l9FQs5oXj01cksUko0GUtnsPlfvYY2kY2SKkU7Li/3dZzadaaHklbjaBCjMZ49Ot13DjRzFSM4VZMrNhD+w455fu"
    "6vWwSv/qq1A1E9W44N1Ia/Xnk1qsOrkexz/J5SOeh0aN707pDMp9RWNwRk+SqByPouAtFPuoAvrJZgcc2wdh68U5"
    "ACCAWJOX7JVIAjXCEtfKMiLVFClHozJz3j8FVSWZv5vRizVC+herfbSa6obT2cKs903//sLpBJkkLoRIHP4Qky/T"
    "D1lvU00pgcfjZ8rw+VWbZqESZS4d5FAdK/H8vnwC1XKIrRoL4R+rxlK7I+wm21epoXdCIMI7hJkUN+uCErUO9SMZ"
    "pV5QSDChCZPJmd+uUDX+93r3fsIOuax9UdX5ANaq2pdaw63H/9mHi2a61Rfm0/1W2F5F7lMVgvDIAw9Gcb5+cil/"
    "7Mow48lEUfIxW0C9BVTfCpdy4HvW+2f5iHOc0hemB0obJtWIlsfz3qZLc5LF+lRE3x2GqWFRcWajSv903J1MZm57"
    "1A9JUF8bbNdtPTAzYTUgCbddhjeWoNBZZzcfyp1Fl31sXzsJHU8wPqvehTN7cWyeosnWvtlwUE3JrMUL3KVUo9r0"
    "TPvuAlRtGTYNbrKomBZ/q9xk9ZqTdnZpMjzOOQgbrIl9lY0PVUhOM3rFTEMWgQbHlmwu7t8pDaqX1qpciGpqtyUl"
    "fV5+2bUvDZkrpN8eRtXYgwYWTawK7+JYd2McuKjiZnqwAChqTOz2zLkInxf2e4apQkmddf52PFyMijbWxJXjoioX"
    "6HpumDin4fslac9a55V18rGeHiyAqM6CqBLnFiof2hdGNjZemibtC0AV+xT3apFMz2JUve+JLkKFApJWsUzsqge9"
    "5CsTFPfVoIclUVUvXM/fXEC72nBRxRULODsrAqteHlqfybpzCFV5ax26m/E1QrGyICip5fAongjVKoLnab6Nyfv0"
    "Vtbog6isXFs8fQRrtovtffXtUZeZNj1U04NnbscpOjkWGOqXKQ4OVQi3vN7F3xQ5u/vzweyeFQ/V4cKY3keVXvb7"
    "fOP+bfRaIWS9i795MRT3Z6OVpXVGo3rMrdhCVfuoOLsvW7hWWbjvrLwRpJeLURqv8YevoH7ABysWoEos3drXoJq5"
    "yeoBWjPuxPbcRlSNxzisp+uWE6hsdl928fKFM3P3C95mfVnLndng0dhx45x4mpwZcAgsM5rdDC+qprsNJZInCxzc"
    "OlpBwaxQ8jF2i3mvR1Xcdy+Ydj8+l+SgsxaWJvVQpS/T1cbmwF/I3k0/LkJ15MU5iOoKUzkHIgcP5i+up/1WlyA9"
    "5KHFejWqKNwSkcQ3N4pZcoCht6p/xQvFg1RnI/ru0SJU8fTw24PAaSLjlTxcKFTznYzaHl4xd+2b0hHFj1Q1ARqN"
    "wV/UC1E1fpyTvJNNLOJ786FwUE3StpNvdmy7VwG/rzKo8oWxhL+L16Lkg+HnHeH1sTRhRqzLMD2l3AfSGsb3rR/L"
    "1QZhFi0ciBHaxYl87UYe9kAUuOOiiqv0M1LvoHvnpluIKl4QMYc6AtdgNi15JEJaSutevjSEVKDq0bq/n+CypsxB"
    "zccfvDg8ZMvaL79eHYhwG1+8mUeGuLT7kkwPcDdEBi+bcBt4a0uxcEZAGtgvv/uhg2fwEeCcRsoHb6xaYQhV/A76"
    "BHXGPdSFprfaSfmSudq1tER3IrEjsvLsAQTauht9e7w8dy0BoezsrCknLh12PcfDi6jsrIH4RLd9dnt1/QBb405v"
    "EC/5uBScrrSSqfTH6PL0mLZLMoyvQ6X2i0D11Bc3I46P75Fa3AQHtq6Ez082lZSxUH3+4owAexenMK9kfLi59a//"
    "FevtJ+Kc5OOUixwbqMlnrxkeovctNReKE3itIigWcKavmruWTqRrtSw+PsEhesVYJbNf8M4vhfrtu9HtcUtfNYUt"
    "RaHotAnmkb4AKoiLqUOmEBfshelxaxZLK/lzhN8Pi6blgJU+iV4ePaHjnPiNRCUvfkJVT6VEg51VfX76fqr6JLdo"
    "9qcvj8bicc6tRgWJBv4E568d97mTpe3Us5Wo0rPxxU3O45zRoLpXnmXrOTAHC+fZrCTNVKdSbdE+Fm0nH9XjccbW"
    "qvdX50WR1GiS1B3RaIIFqLImcgu5VMzuTBD8TKja/y/TFr2LcJGmVCJ+aIlXR+OG4oGnhoWbT30wJZp8OirtrE94"
    "7aLg/Q963H1LPIUeN9IE1gxV1S1oOV7+JFhqiRLP8mOVMJeL0bdLnCZjoVKWodkNDkBPFg0GnKxd9GFUKdSMUrVt"
    "HsefcAclqXONKr8198169PrRqNHCoRV9+Ahm0Fql9/ITfVtFFKkyBqL+f8qs1XrkSivNPnmYNk/EUCdV8n784fq7"
    "On/bZRkq6TmaFoTqG6fmijE/0B6SgV2bbND8dFQZohJr8125f82dezkOV4gK4xzxEO8MqtLcN83OzqRewsYnolLd"
    "ZrlSy7u8sVE93eZE4BLIK/RZl470gxUNkxfGudqdSInuf/K+UqhGaA0QHsT5lUbVE/fnlKIRhSoZUvZYAdX3lJu0"
    "M+EqNJ8GqcFOAzkb6rPkPWZ9bu21ehRRaC8V6gjVhgZ1jrEgdU0e7U+mZplJfenaibttwXnPYTlm5IHdywgbcJYw"
    "Q84siaqtxE3xtj/WscmZ+ZFup3lNSjR+8a5ppd4IPMMCR0PJxpEe9v578443VxpVPX74u6EwqB5oehN8kNpTcXj9"
    "tOlDpgRs/G084E9DwaTdG3Pr/uAf/UNzBXyQ7ss4dII3r9yF9iAwzPEFkVSWV+lUC8/Ik4CKCyX8HfV4WvOUahFf"
    "yVgvH28e5IMbfs+4e+O9R2eIAnFO+DJM4vHzeRSLlhtuHwUC/PSCjMNUk1q9ox+q/IHWKhZsTBHUSFQ74/8q8rQF"
    "Q5V55enXXMpbOBQAJLkSC5V8Js/839TzvTwXacX78YpIbGLrXY9XlEk7Lv9P8fecxVzrHqqp4Z/8gc9R4qe8vHu0"
    "EWhSaeDrM0F2j+/vxxV4FmLwCXR+XsLRoH1+zmUZl71k0nLYZxadBglmgKqNaO9IDuR4VA9ttJ8Yrk9u//sVsKjv"
    "74csSt+Ic7kH374lVPAnzALTUdidjAI3vVUao/wa/7B3gDfHSIrD1y6qe7WXftlBBdnOXxNgI2C0jycKNL3WZZ/q"
    "4GbXe2Yb4TgHZBSqsaznKY1WKMhaFzyIY18Y+X/w/30NG/7UTUOn9BZN7hk1CTdmRXgyaSPMkToSG/ROvIxYfwB0"
    "ksGSNGNonfR/r61v3cJz3UMRHnVCCvyxCzyJXxvfyLTHweREXE9nsFOCnSl6uuU7eONuEtXDpYfqYny8HwaSBqJV"
    "uhVLKg7tpUTVymQPVw18YdS4QnWS0eHHK3fwnpBeq0vvW7dAGFaojCkp0bw+jL9PJ0SfLY/XFopzepz5+dRv5eqT"
    "C5MwlBNGYLw/1Rc0h3xBA3+ZjRv6ns7qd2x6ZTwRdfM4Zy0aEdV9lxOQh4ueUF2FMD2DCLBaC+MOiKTLv4Pnyg2/"
    "EMMV2+Cylk7pwN87rhdPaJoJmmIynj/dAmMUntLDTT+5TqNmd6OlPbOW6404srxW3D8+4hWVkzFufFTTdIY1QvWM"
    "PFbcxLf9SfkCqicyRiaBN57AFCCBqjABT3+P/5Ed4jpVEYWllWauDwWzk8ScQeHcXVhXXvCLJVjOTs1FJFC132So"
    "+ifY5x8FqqoczLjB1WiRrjvzmQUXF1F14p7IXkZVGlSnl971aFBp70dlzFvz3i+lRHewi4xQ7Ro9weJZrcrEOSRU"
    "3Aa4qEop5vfcjwtRhZOPkHDBSezdrtmpZS8khkOogudSo7oyqB7OZfvfs5XjW325AKtRpRAK9NwP+N44HIe3/BD6"
    "U6lc0qiwPwM7pa192e1MDjmpVCMLouKm5k+KgC+Fz62/H62HhN8opD84WKiuzhCVoccyztwkH5O1QYwQVd6yjy4c"
    "0iHkLdyPzw8qm8h+QBr7M4bq2fFhx9oiBPspUduT/5qoJHun7iz08N6rW/nB/Q7++EUhBgs5ryPsQ+5WYmov+eiR"
    "cteio6KK0ZzfvbSpa0T1fe13GQda9OoOpUA1uKjur/TG4INLvNSsAPMlq7tcoEquu9I4BZNflWMSng2svhxKcPEY"
    "qkvx3ed7ciWMcU8rV9wXcaTrlnFfjjqBCpkMN+GjxpJTzvPtLWeGZngUbugx5BYquXvcGdhCg3nP8t27ogZfdCzH"
    "F1D1MbzRhfhZD1UnUMGgxROD6hIetTgGZsdWtjm3okBRkD+2TKqQiYvFkxmKsxfMZY8KtxfjR/9b3YjBso0KXu/8"
    "SaManIhr3amcdlZ6TViGuL9xo6mr0TOiysw+Gltw5Xg3pUFFFvRmHH5X6pfWQVSy9z5uY1vEpwBUwNUvnnznwFoQ"
    "herWWChjX4V/N5RXlf6tz0sZdbyTqKqFBdhOrBYjN8Tn8AQBVXm3GFW7XuqQxrf6QNwbT13LcH11+06ejkpWCJpg"
    "avY4rS2TijfO7ah8uekvk4rxjMi9jBE9e3V9emuO4JzR2l3qx15WebwAF0AmNsRzABX82/nleH7fB1B9vOGohP0X"
    "bSs/TMbr4YC8GktTY9MRa80dVlCBqOx1yoXSfj+B6uwSylgBV1AsOEN1j/ZNGJ16l6r/3RHs6Woi+Zid2548NKV7"
    "zyT/6KNq6Qme8RSR433ZqKhGUB8dlpT2Oyw6WUP0qR9pb7evwnACeeEaY3De5oNrFLr10kun2emaU2tfwQu0Xxof"
    "O3qCIldb9j4quTquvhKhEpGNfezO+B+Rn9Xn06HPJWwBsePc3d78PuStKMHbHBaDL9MjOVJIp17j+wpRXQi3oWR+"
    "yiVPWbepvNHgf48BVLfyg9ioPgz1E4Snp2TbD3l/5oq1wWitmCePqG7Gy5OSrOSDzmzkqlJc9BCowz5pM8u2e16W"
    "jertEOOkQfIxKolqw0QUSR/cVwrVtXFQrlVuqk71XV/WGJLDbJo35Bm7qK7lXVdyB/V6yOCTxXQx1e0UKpDp+b7t"
    "yY+0VvqhvQdUH96KNvnko8qlpC15Mh3qh30tnGsrx8ufR6VzocPfVS66MqhWrRUCmZ7cSom+x+P7MDINcDEDMNJz"
    "S7oTrJxQtnUDb9UvBZK2H6/74v7dZx6qnKGqAcQhT82a5yZsO6O4x2Jl6oTvb/g0a4bIoZkMF22QTa1MuXiE99cC"
    "VWHcafH1X+Smw1u8TxdChatzfMGtF6CqUmMLXsPOiaJgWH073v/coHprrF+l4olYx4SSX4cnD1E9frD1vYSyzyoO"
    "BDobF8yWcGxcyDrcjE+ASt4S73oMKa+p7iydUTdtpW1n3CJN1SST0lGr6Zc+WXSijHngx2biNZ5+GpX5vbp9Tsav"
    "UsZZsSwcVA2zV5YvmhAqWKtLNJEf2lehivaLEKpHOIM6WBwOY7r12zAqnhIV3pUtfZ5eVGsntNez8dUV1jwUMj5e"
    "sXOQQ2az1Uq9E96onI8rvKs9q2P6t99Uy1MSsYvK9oGvPmfnIIccouWkvePVJY//OrNoBL9dwRl8HF+Y9zYxRMpJ"
    "BIpmWoVLtH0khjVvUG151I81DArtJNJvkxRCuF99uvbrp74fHkSMkypU59e9QHXGUf2P3lqtTJIsfok1Cfn55uUp"
    "DtJe0K0Ra6hyWfdAMzoXVkyT5yuMQJdfQf1opFFsJ/bjalaF+ymDG8tUl0ZgZABEQQopLwyqo0nRq40AKkyd3Pth"
    "7WYuUZ3IGPwr6jvngTTgYMAKVGupOH23hvZgUM088aDGTx39iry3fipjxsw4i7vQng8vpQ6uXrvQfh/Mv36/HPK0"
    "TTkZwx2kPUH9UAz+5Jn8uV6hqmi0IPwH1grurnnioEoWP0Ewys0R/vX0Qt37zQuVOEuNAFDd1WyiV6RRIYo2+rNo"
    "ljnTkeIgKoP1ui+beQZ3YaoW0mKDN1NjE5W2V/pMKRd13azH+NBjtTYHAtdGDq7PcrTInbFQ3XfDwTyHLGJKxrS3"
    "16pZPKEp1Vu00ahqMGoxnFl6YgJvAZ90jVVcioDvXvHdNuxvZjc9Mo9cNngcUATgZmJG0pjiDJ8Zc6XorLNEGmGx"
    "38u3jS3OkgdSurVBdQtM6vSaZVArl2SxNDlYYI5E3jMsy1TKywf3DP4wS+tEHZcS6NycjBCyWDXf7b3on//AEpse"
    "qmky+YzGMsL5/UyrhMDjhsO3k9b6It9L5BNMF5iGJmV5uQ4mDt3+NITKFw+aeQcSZvD8pHj7A+JTymsSdUSAxbst"
    "7QWgmqnLazl8CBmqM1EfquLxpwPvEtmcHA8/86o6GXlt/4ZOxcxBJVXHtwHVKs+1BlC1qbFWAhW0R1tDNuYejo3J"
    "WlNm3c17tKzzGOcrCVSypTppnU1ZLkI1kgAhQ9VHIVTT7c4pJRylaS9gKxb07AFVo3z+drqbNYAK6kNx9d+f5Hz8"
    "zuaETM9hoGCfWJ7oXipRSUtQp91ykBhRLNxXJN51aGqbnWVEDwON8xyVJlrJtdh1UFW/2KT0wXblglVeR3kQVWXv"
    "vc5a7Mm+M40qljx06egAKljqdgVXuFqtsmqNUO2I19lXqJLF9gpQtVau8GBR+6ptShN1xu9r1imzuSQtyS7qxdWI"
    "ah530YFYwmryfrZQUaJCB0AtU2+vg11Fdt9/ABXef3vqjAhjCkfgWGR2DswrxoueoCBwi19pS72tnlqPZFFNTfth"
    "qB5UD+s6PFXINGtUGdn8YxBfNa+VLEJ1TxSUUucM7/88jCpE/ZixD63aDZYVKl2GWiOB+TmgShehaq21Ei+R3dp9"
    "OKk3zcpHpbxTRvrJpJYWoBKXM9neZYnqF/RazcJPsOW3c1KL6/mWd53NPOcg9LdD6SB4qGBJ7F/LxK22CY8RXaP/"
    "5CwKXjmtvdtFz+tHHtXNPJmezakLh6PapzfNfT5N2kiZdrBc8W3fBo27hUoonaV5zdsEZl4lbrrvTJaNeqdXy9VP"
    "lpWWdVLdgJ/2iRhtyorkQhWuuKplnq23zfnOxIgKfhAsVI1Ete6YFESVoLeQ3CKqf1ouWKv8TqDaG/+yzG1UL5As"
    "5Iyh2kEFHsKSh0oJ7WPGS9Se8K4NPEFzLkVLabVdCFT2WsUTc8ZiX0WrZAkZ8ltqhyUlfgxRoSMx3j+PdRiVOZei"
    "t0LczWMvXZl+kvrhazWsE0Yb1UFA0UAsKe12RCUqAVXQaWCobi+hSPakHKxnT1NeXzRV2JNXUxQkvf3Aa/mowOVL"
    "QWEeHnh6Pj4O0YuoTkW+9fZxOA6QLCaV7rkaAVsrsZf3G3h62zbzQNyAyZtmGVFl5+M/6C1XRhM8OKqzWoyTMrWV"
    "Cf39kCIAR9WqBRJsxaTSEqxfa9BbwDEq/xGhEhLFNqofJ/paYSTOOhFV59tTg2rZWhlfpsfRqyq5/yP6/viuKkEJ"
    "9SQGS13v4UutZUNqoYIMgo/q332WAGvg3YV2dCdJFlamQKOSF5Vcq1b0pxpRJrxXTyJAFZ0wmQImJNTpiISj+pf/"
    "VSEM++27DxrV1oRMz0ZY28tOiu5AVyDNt/jnEd32A/19UC9E6qJ5YXK8Ca9NE4yk/Hg2/jx9u2Ct/DhHZeEP5eXf"
    "sAlfchfmmNNvYK2OwdCUaR3/KX4Dl3KvMDFxLFHpvdYnBCd5J1Hxrq5dK87xBqDjFrJQtbASG7QLc7VPT4QxhtLQ"
    "pkT1dUKVs1yLpKqac5m8oe/mckG5OZ9PxjkuqloLF6ftrn4noWJQoWuDhZbNOkGVSZr7uZeyMpmLaoyoAqfUgydR"
    "Nf7sLDpuCtWG2pJz9k6gPV6sEiqREulhL5A+U/GB3Z+5i6qKkM/cqG3GGyQ2w3FOzBIkG3qk58xMODB2DEoK+aao"
    "p4pPkMtcgUQVmzshyQhVVhg3D3PyHdMySLyJXk6cE0S1p1PHDBWclrU5OQ25hE6o1hPmkF8QqnWWginKQdB0sTT3"
    "0LH28RfiHIkqtlDFhr8Fj4Omm8zJ7cvlaR6Rl5Sl5pTk7wjhkkbVrG7NBf9j+Ab+ZSEqWxWBgmODymw1fIR4ioZ9"
    "WQSIBLF0XdoTgapReTV6p+J/I1RfNkzpaHlGAvqA6shRbw/EOY4UamKjapT/kwh6WkkHH2cmV/U62fykbHCt2O9R"
    "lqPTeUnwKpaRsYvfgFPNzXk6GedoVKmDamaGauLBX0rqkVZxmZJYmVi2bWXOZGwoUakzeAePLL27VJHXio0qqxZ3"
    "Vvmo6t5MUMCm4tWiGsFpEKtIEg4lyRynBlUBHXkOqrjKmgsVSa9sslaE1UCidsfSpNuxXh1VtCSqwxzKOwNmI09g"
    "uJLIsVH6dtwx+Vo1tvFBPkG5r+4bPLVqJPmwxNUrbNGrVQ9V43xmeDBJuyX5rVCxGDCWPkiHqBZrJRKwjdjsDRsJ"
    "IW/BJ2klVEQP/kkWybx221vmfI9FFNvW83NRMZmyGstvv020GeTGwACepMGtHjdaCNAYhkSy3Rod5kMCYE1jbDsL"
    "1cyLvqwepiAqmT8ujFEWmb/kTqiQt/tSUaeh1JfxfCWrqNYpkcZFxa9grnR/4ApuKinU1K2EF5XJbbSEKq4FqqND"
    "6fNt00HWhySRzXt18s44xDMXFb9kQhOUk4oP3PNQpRUTpoMfmVHuXaFSnRnMMJCxrBNHROsFVCFx30lUvEwjsESb"
    "W+Rb7/5zul0a855KI6GPLVQDTwfejm07gar2e5iW5MA9hUpy7TasvDVK8xbytU7wR7Q6HkPV2ajoZFYJW/DUXo86"
    "HOds6dF2CV+rREpzGFQNoMrw4822uIC9QSWIHtTlaaNqOCpuzkOjVVZCqBr5c3FzbFUeargDy0ocAFGjWJslDqpe"
    "DWljqArp3iRHKUv0cXPOh5jwKVU0m3cfzYiZablm7kfTZj4g3bBGbuAunN6SJZF7PaTNZGsHNdbuuxnRpk9r8W6L"
    "UW1aKtcbeiRbZDmi7AiewLBBIY6RKIWabsNFVSpU8T1palSshlgfx8qc73pxn3cpG+FpG9XMQSWeaHEnWM7xSAmH"
    "GKadbMsnT9ux7BUquPj+UA8yROtVb0QhVPNA8vFwGpVlGGi4b343ilfE5wJ1+G736CDmqMa/kTr+MfK4NCrTSzWb"
    "QHUYSGQ1lJwJ2KuCoRIX4/UgVhePQSHAiL6+OrVQNQzVkOkRGRhOHKqJXzZ/bjOcXjODKAKoSn161sQPfuldL155"
    "TomIRMxR+JFCJV0GiaqOhZc3GMkq+GztjkRlmfOArJOFqiJUvZ3cNcn7rBZhhPBBhUdXbZLGpkht1Cu02zul54QI"
    "avqnuOaTDXcqC1XtSg7bMrrmeDJU2/LHDKq8EahSuHiW0u+RROPl+Ccy5r7o9Ti5YpRKPOzeHfs9UT6oYfckrBoo"
    "/te6samStoxxy6XycYmzvbGqmSrK0RUD1bI22z8Qe1Cc2mwXN+3F+/F7FZ1BQlVaqNhH/1Y3j1p6nikjVgg0+/g2"
    "lSttmbODUMq1CqCqANV7WTNe353T+M9yqMh60MR6XJ9CZiB7dg3viEU65Kh4zSudHHew56FatWvKUMFJP8I3N2bR"
    "8vZA6b+DVNk0+odzNbXCQQU7ZDupzX5JGe3LV7rfRUN/KNeqkKgybWRZd1bWpXeUMoa4EIPo3ljuQU8FLahDbeht"
    "l44u5S17ZGIVjnOOLN9do6rU90tz96fd0vtReajdsYpZUVRQTqbPGareXavK2S8r0eSYzSMzzlCiGpSjs8QNA33w"
    "eMjlWrUnKr5Hn7SUA6t6jeq5699Z15uHap2ROZzLcBeXka/VyA9DzFGJ26QvNghVM7BEUprKX8M0Ke2r5zvR7cWv"
    "lRTXgElLZT6qAyvNdyjjnILHzmnFird4+DagTZRepxrda0kzwktCJRhznFbqz3LO6Prj6WOefDQH1qBKKiqKcFTR"
    "j2BPpeIdNph3rFa0Ui+FqGAQxBK7IvakMAW7ZFIzCjPAx3RR1TT0EaMyGxVoAFeFOLWbMGza1B1T/WH21ZSdaKQp"
    "vUfGMYgbW9c+4zvaiXNSfPc1QgVaOYRqi9BalBs4cr+Kj+6YDfhTWZPamv2j1N6PrGhmB/cLrcwPsqCeemLNm03w"
    "Sdzfws2KMPFYF5ae68kSZCkJ1cnBmk3cbqw5SZGcTshQyeRSo28Nb2qhi2pPxZgXEDXVPompiVYPo6Ovi3/6O0A1"
    "twLf9NFF1UbXwyGswY47eY1QpfCBrWh0JZASlaiex8tTQZJXlD7GVGhgq+78qnQajzfZx/yySJpxH5bGC4/DgWXa"
    "U0jiCBuVtxpVxVGlVppvhZmRRPSmiO6EZF895YSjGqQNXDEnS5qcFH5ug/vUAlXwwskR1YysScUneq14ycdOHg2s"
    "uAzM0mZcvXiQL52ZXNMKQ2V5+kKI7v6tdeI5qi01F3qCZMFQiceOiZSB0e4yzqESLJz0bR26uBDVto0qv7UnyBGZ"
    "K8d9tRXJThvHkWLRl9hAChUGJqO6dWechQZXoqCyvmuCqN7y3U6oxFBn72wdi3XOGmnOkxGrDFte9KVM+6GKc24h"
    "UyfDex9VVscXXRDVB9de9VDO97I/mDWoOq0UAzt6jU30irwLR1aXrhHALhhpjgoW70pUStJuBf69Mu+h7VXFRWr7"
    "6PPAkzlmu7jB9OVxgFS576LCxm54sPDXVWZEAdXvQDAhErhUdI5rEEsXP1e5VpSuAh9Vixhqg6q1UVkRBZkRheqS"
    "DpNc/YJfOGVxLcKUPcgWiXzUtSAQrnxDhA11GNXgohL7dlftF5q73qLpV3EOR6UObIzeRKr8qxWHCQq/d1LcCC4B"
    "oCrkrQ0NDVNr9TOd6bFMe6JHPqiR0UkdGHfAjucOjHG7+imhqixU+FrfumnhFsiFC4o4np/kre2jIqXH1uzipOKo"
    "4F1zC5Ud56S4t3M1DTcfT/+SQtfaugZrONm/ddmSI6oaEKSKYZQFUDm7OEVXQTx6vVZFABWXdTpGF/pQfLA0ezxt"
    "WKRm2iRFJ3K1AsmMHG7HpdjiDmaWJzOFivZLRaYlrmQ6Uh7jJJh8hJcQsVp2dympObjWzLSvCV5tLrrys0hkPtNI"
    "Ke5UHipV7RXvdmBcAZPLkO+qcuUB0auZZUbWYINc1vIl0pahkhXUNq3TN3U8pJWSKam8faVSvok1chT+NuOoco5q"
    "y1NFaAAVHs91+NCgRIA+UNbYqMQiZiL/kYgyTpdi4yv0+htUrTV9PKoTbxDqnoxz1iWqJjg3SqX5dmScg6jgZ4HN"
    "Dv8Uc1Q37dEy3BLiybZL1e9ILoAB0tmoqoRZnoQ5cfRkDuSUxRXEsRpOPiaEW6KKpINlofr2j8BbrwgynoM0iCpj"
    "JQmVME7wyXBULZtIGWAcMlQpKtO2JhRK+IVzsjlfhQx72klUZuKQVa/OGao968LZQz9wChVLtaUVETBxEyQVSKTs"
    "mDOd8laH4/j7cwjI0haDvh5FHQeD6rxh90Hvo+rMtSMew0Gq2D61T/1IVfAHByHB1d/xujvozTeT/hi2QdJgfqRv"
    "N6FqE3F2k/mlnl5ky0VFcU5Sm8lESePzMeWFo1HdSf972249oEl1cwB3mFwPSrsgGc2a3lg8md64LMooowkzqAr1"
    "9Btf9CpBvos0IytRdj/e/rG09Pwa/Gt0qb4qBq6Il13STLVfZqgu1F7CTm4XVYK8B8HaQgZjQqVWipGbMB9zD43G"
    "EaICwhuCPLIuHFGHqA+i3yBUunyjZ1umjkU9V0/QnicjmaaZ+jE0HHFtJnotMZN6og7COq7+v8XN1lqoRMvyG0GN"
    "FIXwpF0VGZBNIzQRzTSq2jz1HtylbRMXc1S5hWqKj6mTOCukDIuP/dBK9J2IUchwAaUtsAny6ljdeFgyVKha89R7"
    "6eim0iGIMTZKscMrU2fCvhgtckNr0iWE6kaZCZZSO4Fc7UYlmM5Cp1VnfGJcnrlG1au72UxJ45dygWfr2EIF/7IR"
    "YBx2coF3FCqh81EtE+uEK+pn9WN1UghUZVTHPVurIwtVQRp4vTxNNiqzX36PJRWPIl9HkJmRFZzDeyEWfI1YJ5p2"
    "PaDCuGgvFjw10QYhuKsNn9WRSg0X8Udw5wXvt1eZHjrj+G45Q/UHDNVxoMOrhVuKNuMKbKTna7Gg64gq42sVwx2Y"
    "98kbgSrpsiCqGlWCQYqw9woMlMtoJYYpVIpkcYDHE80Ionq8Ezc45dQMqnOScIYccSLal5O2kKVIfJVtQiVkvQTQ"
    "ew8VSz6Knqdd3MW/plDFzRT1Q5mRlWgoru7hYa6nVWKIXUKwDVFt4818UjRJhe90KhqKlrHPUTVVRtjxqZ/gOisw"
    "HElUtIuTB4UqMGaTo8rFiwi397rF+VlVcqQvnFN6gfI/3k8+Cm8sx0jnv4Rz1BCdWfkWXaIaGXvmKmyqMy76cjSq"
    "DxaqxCJZxOjbZxVNn92Dj3rz/+hTUxidIvjrkWgQAgUTcJ3n0T8Dg1lTwikZXeEzIy/M0rHiQLYyvYb5EtjXFvG+"
    "4mm+VMY5gpB9P96s2hll0m+qov8g2oa2pY7GyW3CWbJQdYiqmzuoIh4FNvoDJzmhqmEnpYFErfEQERUtPkd1hU9w"
    "C5SJNiPkz23SCT8fWQNhT6jKAKpUrZVBFRcKlTeJlviYBtWAmk69Vwj/gBoCb/ZzoVU0Lglm3ef4YZJxnGxrHCKP"
    "DEOu5ZZEVXqotqz5oVu45eaIDEQKO93BwVHl45s26wRuKA+MVJjRFkcTiKSsxr2Niucy9mS0rvq/9MXop0Tl8RTJ"
    "zHPezFpqywAqW2+66JdGseVrIX2FApM0a2WVpZp7jWrk7fE8lyGfTGrWcx7orGKohHtZ4qjq2kF1BooZbf7HeJUB"
    "52qsCVUvt4FBdc3JYKqubXIZh5Oojiw6wxFLl/yMUMW6j18yPvMSUGWrWK/M6i3kRK9iUuUXGig2qZ8c9OiQwaDa"
    "Y7mMDv8mjFdmZmfNvTinMekScVD+SparlF8h30sIbwvxlS7/42VBZK/AgBTVAfp3omOo/gVwTUtXse7SrcGprMEm"
    "xcUaFSWT7MnFjeUDrcGrqyGMWyqev0HHJBV7XfgUH4SBGaOtLzcSleQ7meYlqZl06lbbj+39khpUXs3LoX6swTw3"
    "INwkdIfpQbNCPiets16gOq1FkiiaYdkD5OGwAiXTxmYsrYWK1mDXxDkKVeeg4hFFjqhmcDxn0S3lyVKOCn6/h2i/"
    "W49+FTgpcBCxYV/OHViRaWPeGXcWBePzQxXnFNOorAO7AqhGg2qFoeqPJaqdAlyoN10mYorYSWaLnrf/QzdYDtFE"
    "1kC6AiVP4lS+/j4zIzPFKUqFK7Bi3PZ7QU3IqkyQGXaKRlDzP3RZGzEjKlENo9n2gzcgaMlCNXqo1i0+Zm7SJTOV"
    "pkurLZ5leBRv8qU6fT/GVf5RGNm0T9tt8HPs6XRDWen1HQJNECbOWYSKjsaainOi/RkyrjFNt8Vvt658hLFqb8ak"
    "yq+BbtEngojMBysb01lMopIRBXnyJjk4C6h+8APbzOOxRFQRMvBMJbxoq682qUg8RhkkGcQl0FTW0Ft8cEgryl5C"
    "RfvFoNqzZmcFUB2zthqx3KnSV3gSDf8iEhRau8JbEznR5I93Ynvan9R3NJfP4Kn98xT6FKpDY0YSVYm77qMAKmon"
    "rbJ2HegoG8lQ1MnbXmVbd8kosx6TMohqLtdgS+4X9fM7lgNjJx8PcMtd9OzGSRRDvZOo+v82HgpxXQlUkRy5jDWr"
    "Oac4voBKxTmbGlWHPkfjJGp5DSPtZWkPDIeHavxx3BUCxYlodsmIq1rD++zp/GnPnLLB6XKbm/2CnrxK4XQB2jYl"
    "kxQq9GRG4R/EpOmRGvcKUPVxW4JahECVIld1QJdsL7FRpYF5ucqAmzjHRtW6DQDKb4W/9ZLXF9tZ0ZRQDdHBmAIV"
    "uUFeLdGMRHNGqp5gG7kaDy6qHfTdW1bmPMTko52odVI18+g7tPjWp8a2nzq7GbAvCVCtRr2cvKl6Y8iRrphFDaBq"
    "WUTBcs6KZBFXLqo9G9Xc02qqly+GJCqvENUaQW5xrQySq9psrMGVJYsjyhoEUHkRhUqXqL+VLb1g7KKqNtI+rwSq"
    "VKDaM3NmO4ZKprazoBWlOEc7KN5a2ajIO51J46VQJZV+gk/0JqtJI1RLIR39j5GNL+/mI4aKuCbyw0y0ZlQxssrS"
    "QqFaR2du1RrLblM/xNN5pKOU1vvq5Z/Gd1eI6qOYcZoN4rU+tmaY5G5RaZ9BErQXo5L7JVeoeDJpV9IIPFRy8bO6"
    "Nk/wLaES8daOUHdsKPCWyaCNQpN8hnwa1Qx/aTcieT2JKpDictIlmF5b0RzI/H1jUKEe+2oZicbUpJePSaES4c62"
    "RNXn/OiGmLKUEu0sVOsBVKY2AITgLcoNwSu/aQ0qUKOOVvei8rSKe0NcpZX5RnMofZ4+G9wGuQD1Q14yKQfe4rVT"
    "+6jweG4Z5gA8VYmqbJ9EA8BXBwglJCMUn1OLdi+uO1U+zVipaQEqSe6Wep6u715b6ZI6sqklHXPbn+5H4PLmp03Z"
    "pBpVQxF71aqOmXQ0xj2Iaq7UcmPYwEsTqMiI1qZQLlGBW3FUKbfyFt8k+2mUZx/FW7d2scT0s9bJS6joyUAmvD4a"
    "x2UdQxwGUPFCuUG1oVHdUMXkdthNroUii5iSLI65GUAN3FFEVSWjuXImUdG1U4vgcdUZxF7JupPYZJmdLiEKAHJ3"
    "Kq7m8XPMYicXAhUsa94kFtOfUMXS7ws0qhgWqNwvYq3+wh0Pbwx8isyszEaF5fmK67H8IIp/7apJTsd+HV44bwOo"
    "akUhnRa+JeoHXDtf1f61j0olJpYVIVjeT2CUao7qJ2Jn592SMAcCVTsre3kN9hYqmaKYXiv1ZMR05fG548nHcEpU"
    "GniFquEk8gfcV/ieYyeKIBC6U322kO9OT5A496ahYBoV/MbQ+Zfyii4L73NU0l5hPSRmoy0GIG0KXTwxgkyHiXI2"
    "9qbYnRJVPhpXJryvKhXnpNgqEHIV0MjKorkslEtUacOD1HvRGC5+ohBPr+i1numwgeK7eKVKMydZjdOolvTVdy9R"
    "rYRdBas2UClUtZUYruGA1UWP3JB1K2EMqJYVO1q2P+evkH9/Gn90Ejl0hl3Dr7PjnIRQJRzV6fj+UaBqziFIHcc/"
    "TewM9tygil6NKn48q7dsVDyZVJGelDqeCfcRNarmI/V1nonCYPl9O7ku8pFLmulUti+gkjUIsSKZEUYLX8qQLqmI"
    "4p7oApkJvEQp6ztgjPBSEW1BiTVbC6uQClXRMhbrNCqIc/JKT6naMXFO0oS4WtpnyPn03a6ksR3wgIQQyz1XLqxK"
    "Fhzk2rwML6ASe5haHOzkI+dj2qio3SeuYz76CrR0WkIV19fVlw2qgqEiN2cRqkjHOVVZT13KpizsoNpLuNLQePMj"
    "cBJKMUV+PLYFr6CnV6MiX+bF3Z4gmVmiqsOugqIzrGlU4if3UjZY6HS8+StEJe6uHq3KXnitYjwp+aS9Ys9xj9qS"
    "KyNUNpN1ytzrlJFrJdoRDCoU7AAN9hZMeTuntVKzg1Hd1qCq1d+ilyZVJLXWjVERxRJef7lbFlaosKkr1uMjrpAQ"
    "AqiGuJHzYTqlcbvKcRBVbzGqDYyLC9Yy6F/KKs7Z5agKjkpMiTgpBxqzPlAbu1CwkSXmN4aZqVGli1Gt4bWyxXq6"
    "1sOugj4IqeIuMFRdMcwlqpshQ0c1p7ZFyYarDSrcwenLT7BnWi0qzTdT/Lq4clCZQx1rvTYxUnCvF0dAVJYvRM1y"
    "J1J5PsXLq00QUlavReVGPi2jdddE/QigsvQ5i3bAhFUiUB0miKo2rLd907s0i6ZQ/dcuKt0/tRtOJqWmA2UC1XiH"
    "qDrBtK/r5I8kqmiidymI6sj9W1pbvVSYXvNRZdwAwuLFtm8AE15jYTPrFDXTKmfW6qegOjCXnaXYh+SGjHfDESrV"
    "AQqgYz6CXqBqxBSuqHhf5xaqRDcTtQtRceo6WxELVW2SSdR3tmmjwgXlqH4sXiUfE5EWqQv0HyppAxFVbKHKFs7z"
    "y5ChmltPMPFYonuRo1TWwzbetlGVfyJCG/Fu0fp/2pxgnKHus4WoQsonipRjOuEymZxJ8VKeRlV5KsczKPEKLEfF"
    "x5Gy2sCy7WQ3pY0qNw2b9TQqt/+NJ5OOLE9eooKPkVcMVTmI0Aam9MZdft1RVlugEg3QtI9fg2qdUYV2J1Gd8I4d"
    "2VnFUBUV84Q7EZDErZg4kHe54GfFqBIIa5Wx7Mff+E+Qo7KpQrl+75kV55x4cY4sB0PsB21iDFUD4ffjxRtRwIcM"
    "UQLmKn/TpHXOUHWL99VEXKydgzXGx+xsT57yogk2hSV86lQHMegbSJ2hMBK0EqYNbY8N1zLY/tUSk24jVPusnmMl"
    "H2N0FSiZRH1nHBXdAjyWAU6TaHd8FKg+VJR9XE8b3X8QW1ZUocpY28hcYpvhex+b+h8Xm4o7nkwy9FeVrV11UJ1R"
    "ZNwWHUU/4hc3oSKeSQvkoRomEvu8s6pjhO4dxcdMLVSZDsb5PXgmR/5ejRDziNozosrI5WxzWggXFX+RQ2tAUOde"
    "wdQSrg287iNatzz50kElxxgWJLP1v9dpM0eR0wp7UIpqSVogr7N4DDYfHGrqRwCVXB3sa86lJ5/ij/AXBFQ3F6Oc"
    "/IhOVL2eUPt+FP0CMJIVt9tOWVH0OpuMi/WKzPAOSezoq/ZrAy6q+0TpqpI9WIt7iSrvCNURa4PjxDVpAQ/D3ZM5"
    "0trnkeNIOUZWmREX1RNJnSA0SDrOQK0vgocsOA0ViIvueqiM6J+Oi/fBQPiNGvPITz4SrXvdohFoVHEtRWKUNoxA"
    "JShrR0D7TVDYQvxvdsBRtVbfb8XLHpy3plsidoOoHJ8ZGGSEqjKNS8glqJSIDUSp4zKZq1Q09K0JH2hj2U3QKlRL"
    "kyl0aonocS220Mxu4urscCPLagMaVVTVhKqUk50UquMNMle6+XCmjl3tPEFKoa87tCpz2SlUPM23p4ys5ckbVDEp"
    "oyHvJJe+YCn8hQMq4RhUcyMzYKOyCwxEFdpC/5grSHhMtkTFOQf6eHqoqkwKTcIu//rbXpVwTPZ1FjcR5wPqJ5ix"
    "/WJX2ugK7tmFM/f6iBqmBUeoVg2qGh6XCkI3xazsmujHksoLqICWzFGpDHPqXYP2ihwxdtaG4telXvuqpbAR1ao4"
    "0+hwbzOGUqoSCzgWwkMQoCedrTntMwcOLZPauTN2NI5t5Ne1uu9MocpZICAlRkbZ3IioRlJHopOkyBiNxbIIoGot"
    "fQ1cY2vyj82vq02XTkLLLFGtcFSVRtXFj/DW5SDH59AzTELcj2FClZO3ROQRFypLcPJVxrvh1MOXO2hdf+iKOonp"
    "+XQxOKWJoumgK1M5avScM9NMViWxz53emyeMKR6bW4SUEyelCW+1hBtWo6oxvfaMb7qWdeqVZUbSQRU3rnSbcwVX"
    "riNF8diJpH6s87XqFXW6hHwVWiX5fI5Ek/Jg0kJsrQqnn1cH4LaYVCbjHBP5KSPLjduJa0Y05XVXzkhEKU/F7oRx"
    "bA81onrT0TaPOarv8j6vxJqWZ192iY5ztjx+XctRSQ9RoTqkA9ln6AwVhGoG70mogAqZ1Ueq/7E09KZSahSk1iQ6"
    "/wo+waqk10cUE63bphHIo5TI/GaLe6chLZZo/dcFf4dQjTiP/EiZHzZqbQyg8qlCB3JFctdViDtp+reZJ6/ENmV+"
    "s0ENzEZut5WTqPwyRwXpwm7FoKpfQKWpQvoKXkeEM4dfZ/lAWaX07DKZ3xStxsLGNzJdKqSQc+zzZajESAODqtF0"
    "zs6a3RCq/+1O8+scn1miEpN/sFcP9enFTYhioZDEFTmZRDVTKlQ7mS3qN3rDaY8sqhCL/KLITRgTvy6rbFTw9n8W"
    "UasooBJ7VzyxWpXCRnD0pLx/Ule05hyVLh10Xpqv9eOcgCAzI1BTxWJLomrwJ5aJ+IV1klpdz2V0vKRQxULw5hiz"
    "N3zEUTqFKr5DVg3rrMoqcwUljF+3xptqMV2S6Ksf12qAftiSdjvqTr7pca1uceM0ZJjz0OCljmlGyDCoquzIL69c"
    "l4VSonvRmmNGEjOPDdcqRlRUHQFv4XKA3Q5PtEcLp+R9/FnKtpKFWBEU6bDiHFeoTKZECzRku6yzKpEa4kxxWaDq"
    "c4kqgylYaSMbUlvaB7O4Cgyp8vQ1IM5VDkqNEQWsneVI5YzWrTzEGbTK8xiYNLoAlR6bczvQ53z7Aaenyt1ZBQZ6"
    "VZa0AaB6XzlxTqUKCVuSX0c5usL1W3cjL0MNtIHejE7pU2smQ9LYIqTjGJrFjKszXtSpdwXHlUv96PGZHZh0SRJ1"
    "kbNWbFw7ejhAGuW7Ja6OXoFKNoP/lHIZ66yzKvbiHIrHDo0ZSd8iqk6NqUms0faUKBtKa+CYeq1XoRq5776n/Q2e"
    "MK5l5HPIDsKHLuKjYhI+fkSWu62iQ9rw7IePasaHDBc0NZp1ViWVy8dMMB5LbU/+olOC2VtxYK0qnP/EU9IvoFpj"
    "7fpiPNoHtyE9ctiqMiW6LDtl6IpJP6MLQzgRW4m/r0a6seU7wUUJqHbTOojKpYUJetS/cCK/RHflaVStn4VPP6f6"
    "qbBdq0sGlfXxBXcP3bzo40/gzlgWg5Vfh0qI4nyuXAEkw4iknonHKurKo+QjRyWSfrOjGJ/gIeWj5VSgkUsSxeN7"
    "GmElWlTFCcpgQs56GBVvjK+32LRp3sNkU1BMPMbSJbMNysNYUsi9dbeJdqoWzEl9NJd2uGi2wqi41mIjxThfQKUH"
    "JMg8PXrys5bWalsGAaV/twnhJEEOO4xalEuhjtC94FhEB9WpeqqqsyrTVUs7YVxUtmeWjAxV3HvTWTFQ7MWkleo3"
    "QLYWZ7wuhVH1gvO0zVGVcFH80OyXgnnQKplEyUeOioj0bWKi1MGfGYsOUtIVIiGKqA6iIq2y2kM1CKU86zQldZFq"
    "rawoYvMFfGWC3PHMGKoj1D1wUf17TNX0RZRfiwkNqWCb51mF/XOOb5VZZxCeTCZ1BtUonkJrH2z4egmWHOkFoerJ"
    "shWB+bo4b0hoM+QfBCoxxC7ayivXip7RyBBHchh0BsFzm1ut31yojJokenfkg5jS2Soh9hbditxp66SQ/aCIfvHt"
    "vSidvBG559wpu+pwomaWR0hz/+dfGZV0Ceus8kkWx2bkn43qTg+Cy4GOgl2NHBUOM0FZ7W3lqMWcLql/dMu06/dH"
    "ALY+8CtcTnPvLpM/rdGTv9aopPuTyi6vTr3Vj/A94Lq/7ghVVk0M4q24XmRMjmPdstZv6qxq3JZjW5Q1A3mJVkcT"
    "exIVLlPH7ajgNAin+EPP74U46CEzRZ0bjorFOQLHhhZkrij5yFEBvfDshxrV3BLO4HY0qv6e6PYiVIl8CY6qvbt2"
    "c31xc4uoPnqRX+zVnXKLbCCO51KBU06byJ362zmqCxpVLjyNmT6DNMMZy1AOqvayBVQ/OVCoVsKoIhsVefLjD1Nr"
    "pJ6RErC3u2jboLazojLiexCLPZxlcl7PYDcAZHhqfs7Hy9RmUqyhfqxaqORsELVWCX0KPSHl2Z6CLBI1ElUjzwWl"
    "3eK/RYJ04vJk4jYbVCVBoTLle63rzqgfQVQrtM6JaXhW+FKp0p4Maj7OEqvjbKPsa2LzZIS4VZMPmYPKV5uno585"
    "baO1QbUMqDYMqjvb882GdercSDmqRj14B9XKPnwOWisl25SzeVBOwtijlj6rlNCeWKx6LvpKJmKXboVQJWJfzNzq"
    "0qaDClanHAnVlqUgwfUOtxDniTuHSaD6DqI6FxmgdVy/+HTC893YkF0usXRpOapjWT7IGCp5cbVehcvRdZ+rA8lQ"
    "pVgTFEpJ8xVWFHC9OemnUjCgmBYgKqiUdWPZqMIZhTK95Fa4Djiq2KvwpBaqnSX6ydxHpcbCj9UPpL0R+yIG50U0"
    "EB1hjve9j+okM1mthpEsDuWOnkCFWnDpH6kRWEt0y/kTkrWLMr7HU9guIypoOmmzRpDZBCo5ZozfHCepQcVI/xIN"
    "qztllY0KfnRHRalLjk66H1KVb9TQ80z2OzdiBvU1cB+u3Yhe7JfE3FjMnBOqpOW1lMTxFzciQPU4mLC2GCc3VnYh"
    "R8+IOQGE6laoltxe11KQpLbqf3IKZCdJ/yuywoXOQ6DuFLGKxTGO27wbjCzjIlRww0AzNuz62LA3P/pRqiFUtrpq"
    "Q9Ks1MCv9Q51SjSyagMaFecsOV/PFUeF5cN9UwUo/67QqGTrhtZEAVS8yXo34kJlJGLko+rxmuWoknFyu4NucAwE"
    "UuO3P8Ij2ij1knINneycwpFkAlXOTCoX1SWvEG4X+pBp2JszVUBAlUlrrfMkg/okrUMVOjee0EymGjc1GSQUj0XG"
    "kyfLACoCbVZNoDoTd1GEue2oziwZ8lLcdn9RS2fLThhnp+YTqYL9pq7KzVkCsPUlXyQqOK35FCqRv43fqyqUpFAR"
    "KtA6e5RDlFsVGyfYJJG9Nah45Ffg4WMJ43gRqrjN3Sf4UZ/CMr2Wp2ydtgf1O6egkdyhXB9DJfdLombmWtEXdh1Y"
    "EUXCRUmlJ2/GG2LviHZGMW7KVeNeaWU+j1WDbAbKO215BuJwLirjoLIKFzkwaWcuxthCpbPw8ndleUajyogGotoJ"
    "bVQz+XP5eNZ9pStynKS3scSaD/bYyK/WiDDLFRlYwriOPW1uYvkOVFfPGKouJxqIbyFSaPDXP3f6eGHpFB2bhHFi"
    "yyXxaspYs4jCfGdZjV1QqNCFjM3IF0TFhD1lZLFB9qPQeYbT+0vrCuD7hUy7VeGivUPjTXmqLbImemUaFZwr0L9T"
    "IqvFqCgDHNWc7OFcozoT1bAhN6h4wvh+7GtTtamViRKsYTD5+HhU31lkEZNJxmlAvUlhsj7Xxh0ivS6IKvVyMt+L"
    "flGikjMNFVWo7KJALSmtoeU2s+Mxhy6txhvuA4Nu0BsL0pqd+wRrVjrmqheK/2vv27gpusxDJaJV4WR0q7zudMC6"
    "iVAF26BKcco7R9X6qHasCUcC1RDDAO4AKqRttZkl0JrL1RHvuMZRHdqeGR8FKT0NiapCsXXvCVqohgRof+8b03FC"
    "O3pbUYWyhsdYFOcAh1b86hanfhx6pj3mzZsbesPUWL/J3Ft6w0Jl92Q3doGhtvsU1fHMyeHd0i3qJNZqkwpsVMbv"
    "a5BzVXjuXyK9KEKVXlVhVIUkxqww6odBJV424ySLDVYWJobXBKpWtF97V7UcuAbPWh7dQ6ur3nVQPKpQXONTJMW6"
    "mvrOONFBZ+EZqkPmjXaokB4oeCPbbTOKOdX77hoShLWed0b75cCnCiVGOKHScU4XkK9NDKrOQsUFzVgySwik5G++"
    "Z+WGPqBK81gzYsy61gqtw6ieKk16b62yMHny8rYC3/QoMeTPPuDEf4TgT6xo9rZnH+b3mrdP+pa0qUIbrMJFVCGU"
    "2YLffax5AtDpSakU/2qmrUdm7lqOSgRXdXFRUbl6kKgEyt1xfKdQHXpSXG6FC1A18mzovrMtvyclZZkEhmqsHQ/w"
    "Gt0tIt1nhOrpx3n9PzyBHLL8DUb9oITxUqDClcppxo2W4ipeQFVZqBLHL62we2J7pcplBNE7lt+THM5Y5CcrFmqt"
    "SPCn4hGFUZBoFCpY3IytVeNsdpiDRB5IXheD9EWVD30Gmmd1gCrEeI6UTBNVXrGvhlL2pFRunCOz8IrXB4u8xA5e"
    "6x3Bjhp25T6XK1hwVIcmLrZRmYhCTjjMSVGBUz8sVMpj1E53qq8X+whetaQwIMdmSIrheul4qmp1jOSwhypFVKOO"
    "MUxFo1JmJHZRJfoqtu6bEubV5I1OgRKa7wpUMHdT3zg2jpRVuPZYcvL8XNQIqrlbiSOle/CZFao4+kplx/TvLANa"
    "wFrkyOZ+7vUl/ocZOtO9zEeuhSSHWeTXRERUPIcYqmbUjziyzEgdmfHRFX62ZGRCdOayQY2WrAVR3O1dbTWybLwQ"
    "2Q+Fakv2CmRcctitJUUysmuYiFFcOcYNUcFExAdofIiNlUrtsjISjLqj8u8aIy5VnGZ98gQH9AlRcQ0dalGneLRi"
    "qCj+X81YREEjwjLuyeORAt/0Dp56NoFKhvP90ciecy9QjR/OhYQ/hIxNFFydXVbhavAplqOyfb5yuWpf5Z5MGo8m"
    "Tjj1yn/Raf+bY8RRieTovy7Amt7LJxis//GWCJF8LEQWqIZCSyoz0qnXKWOjSoZwuk9G/RcDiu3sqycIqf7d4qpH"
    "I9tEbleeM9GrlinRHFCBdFbGFP2Wg6iAc3KwBKiyICjMUn6gk6E89eFoLIquuOSJSrslwlzBywaVeIOHGuJn24ws"
    "6QlNrUKF90SDGYClSVRCwG9sGCpMNXR5GJXjKmzJpF+MMcp1nQz/TUBfQz98sgwSVfRvgnQhuZ4C1QCH6EB1919l"
    "Z2/a/Oc0WrEzcwACrkJuKQOI2LPjzb2HAVStjC2a6Zy7QtWrnnhElYtXBCpPyVDpYTNaAdJFhfOX4tZWLp/LvjNp"
    "RuRdsW1i2OB274Ca8hHeGrllhGpJvPL+nA0Tcloi+CgeUwMk/dtuz/UQuVKe8a9URSyU3cbsSlIDqt1IKU2hEYA6"
    "w1LBUK0GWiL4jOBjdGO6Y50wjgOyThzVahQKIqS/hT3b1LWwxmbqxS1TLpApUS/O4ai+A9Yt7ua+GWl8VMD1Y7Ip"
    "WoHYDP5rqOwc+ZP+4nNm9fh+cSZ64eqUhGqNN/ce2BO9UFa+VUyxIzNLQvzz5xKdRAX3gh7xbE/6i8cAKiU5rFq/"
    "Fcni63hTeC3HnEw+i0rpMwCqwxz6EmO2Tnq9ahwbUtSO7kdaOaha2TBy7Nb/yHePWzm9/sDW11izZGPnESfM7xR4"
    "B/D9lOtrEF6wbOTmUahQu24/PtOv0vHRKsQq5q3fMSlzfuRmxEgOb+o4x8ozFDjXsNRMi0IPIxC/8/fEnqiXtZdL"
    "qABuE+tpc04zuI5z1tlaCbHYpnOoH4UzudhCtWVMg4RzZS5n8TxGQJWY4X4onp50SoHAPuMp68TTJAt4ZmeC1bO+"
    "rlYnQHGn3i7NEN4y1r34v7ykdk/TxpYiNaAJahKClzeouX9JowfPaIlqT18jFR9YXIZnKmGMq5M7RfOC5lFVERti"
    "DZS14m/YERxkTDwSd0VnAYVT0u//siFFHWjH24xWqWlysfpaFUNHIVtrG9ktnXykdAmhyiOOCpbgWx2LjluZShoQ"
    "VdIY+3/f13/f3JTbblcen+hFxM29AtW1Zv6EJtagKVHpa+qETvrz8C1RkrzqHcX4jnota3YrPWNPWKZ351ZgFx+z"
    "9NpeOf5P8NPcyPbuhRPRMJ2ZInqTBywmIH4Lhvc820QLKPBCXr7id2Wz5aKqTJxTeDooe4clCCp2nOKujaxGVRqS"
    "UqqUo+BNhSd+dsof4JFGZd/gytBKq6dWZ0XFObrvjEgWeweFQuXoa6BRpjgnIokPKp5rUnCCqHKL0XBMDf5yGJAR"
    "3gWrBqMwukizVU1LxKod52CDf/7mGrlbFW85dhITMJygUk+9VqRgQCXYZuVYalQnhEp2UqpdJeKIgaE6knGOxxKV"
    "Twbv/+RO1p1aMx7e8VsH+QQ36UHnsZbR7tQsUrJWJ0Yama/Vx7EszBM8Zlqh6KCkdQBVCx9Ur06t0iUzkxAYz29G"
    "Pk81bYyXfCuzDfizJcTOK1LbjqHq/j4+Q0I1D4xWaY3EFXx2qDspz8ilESwpLbjy7KOFKkPfr1CornQFuESRDfkI"
    "Naqze5EC6zmq2IoCRafFvj2gUTQqNDC4hs/p5bJOUkrxbtRUfESFEvKX3lCsArIfsMQWqqtmlaPateMcO722petO"
    "Ivth6Wt4cQ5saSbkE2UHclrlrSaOSl2FpM4ahSpnsY9ANWd3vB/n8NbvdUAltpq9OusqmSQFWoVMb3lX8alXon1D"
    "n7Kbzmg3rSUNdYlAriRnSZH0vj9kF8BU6zdpB+LqxP2UtFIs/eIcCgUWz4FQJWZ6UUSKQalCta6G3OZ4PNM3HSjm"
    "jzI9baGq3HoOmLNVgWqdmRE3mYSoelGMrzY5Knuu+SCJNeIJ1irXLDv5cpztJXR3NapExjlGcvjQQ+WKXnnpEoFK"
    "XMFVXO0ZmsM/eqvGoAoGzj8chwNFm0BU2NxDlqPV40EMKjuiyL3W7xxXJyTFdWAmeglUlyS/zHh1MnsiuB3z4gLP"
    "1g6uFUi8YtAmFbm3rb7DIQpO9IpVSnRHkZli5Sp0RkfQFtUV4E/RSkqOaw6jFOg0Lwl67P/8lXd4IomkhOFgHbmi"
    "S+IXbqy/HjKVGFn/4yVpbey1kU2tZBKiKhCVrLIWBlW0dQeb4C8kwQZ+o7BUnAZdX09sVCRRTfF+I1u/WyNkG6g7"
    "vXujzQjFOQWTeBRjeaNGCzZmb46VXFdH7XA6HNSKV5n8f4u0bUcUnbqCNaXATSZtZWcVHoRYxzllYbatZG7rcVvq"
    "pSZRzcR/E+UDTqBy4mLY0fs6HsPVKS8lKhNRfFs2A+n6wHKUvHXE2GHNQccCe/R2GSp4kBdi86LnV7HblEtxzWxU"
    "DTx2bmSFz3zmxjnftMvhCZDDVo5cVMLoHRzTa3UOKvHbJyUjbSdyRfaVFFfBUCW4Ov/WSiYVyFa245xv2IdatI1V"
    "0bKDKurE7x9AR9aBRIW7vW4VV6vgat2uGmYhPfkVMrI1dJRxKS6BatXyEMXD/U3wJg0DSig8V7aeK56zHAnRJfzx"
    "SHmFz3e6xlPYBPe1YLRu2p153Unk32861VmlURVw2fGh1AXMY1p3CIDis4ktXyw1G4F2nEve+GFNLq5M/c9GxS/l"
    "X7kZtKJfq1HdGlSZ/GhW63VMfAyhAfzTBBNvhw6qD+7gJV6J6/EFW4VKD5U0cwDEi7210muA6lKMIKxY7LUnE1kW"
    "KvHZE1HhTGrKN9v8i2ukR/dGq9WKi9M1ZyIwk+LCdAnMqnPla8tLtvhUSFuNLAI9oiIlqrja52kGT6BBGjcjxSXq"
    "f/AwYz42UsVbOypdMo6/j749R5WzXCL1KXSOXaiPlY+jjGs5THcyJL3VEtGLT1MbVCqZxKPAcTyGC6dicc7BnqDt"
    "1naTlunzjaz2lJHc3DoapwnnaoqVluKKP6RKhLlWjhRJcalkUonrzH3m6BuDQNVQVNQwhpXYG79RG1IIHp7R4W+G"
    "UR07rd/jO6ZeQTs6q2OWMAY2+KqNCuZwFAbVFkNVKFTgateR8RkWonKluDKJKqvci1EYWVx84ETOzYQmezjeTDdq"
    "L5GRgOEmG7BIqfT21AimeKoq5hKp8BXHd1ixSCujem+nuFbFj5/ICU0U5yDjV1XRGrmdEuqbwgEJ8OGAH9nMTI9K"
    "4ueYbQ855aJXOLhtT8ZQRIxx4jHxyU9s+Ru4cMxcRPZRE0pbgwcj0IhpkzSp284yDGkAVWZLcZ01Zr8wft0Jqzuh"
    "Jx/XJr1W3BsLWO0qQ7gK/7cBIukpFdZh2mSV/K1bf+rjex9VzqS4RETxrlUjRyOeTLIjCjahKWqd0XO7qkq4qVNk"
    "4HBFOC9U6CMPbq2OGDOUBddDb3JL9CoXxPFOq1xgizqT4uLJx5Y8+ahxUG2r+/NQVwXiep0yHpsir27XNS8RVUm0"
    "c4Fqy5mZLlck6bQIs04YUzymSO9x64rqipEND2eDWZ74z0wOk3JsW9L6xJ0j29IcZlRjkKhydscfmv2ibou4cUZd"
    "yjiHd1Yta1SlyLVKFvCuDN4V7ayoJSp82S52UKmsVGqjoo+1plu/B4bqgFTvfclhNaFJ5l2L7wyZbAIlVLBosgkv"
    "fi9NGKUX3bWy1XGq3CdSYero5+TJ4xM8xPwqJgCV3mFa+zWMMf/OgMzdhKNqpIShahfEfbZLdAgbVa2tKo7y3ZGt"
    "5zzO+Wum8HiIRAev7jRzUJ0gfUo+sV14HRygDagqFohB9L6ZkoZAzFDFJmGJ4zF25LNird88HpVjlazkY6xFjI41"
    "quOCGqNkh2knL2gojFSwAzfJ3OOVC7br2KAa6BLK95jy5qE1B4CJMOu1ghi5cVdH+a2S+gEv+KDN6GbSLrGRKKs1"
    "oIpjzEPsUEy4yi4cGo+N+q1UblXCw9tunJOrXC1GJmmt+s52AwoSrS0HKINUlfUTN8B2dDCjmwhPd9baFw4OnP3I"
    "StO14aqvW63fPAIlV6FgksOHvJ6DqH6HSlsys5i43WBIKQYvKDZlZ3PhWN5DbfF3c0UjYJHfPDLN4J4UV8LjnAxz"
    "sl3HVIYiZ06YvrVL98K5sxlaNirT+n0sPfk5XUHIGy5crlaikn6wKc+oD7C35RXYV+UMs5gg0iCqGs/KQuoH4ox7"
    "Jjlc8c4q+cGEi6S8hqXoVV/JOIUqwacVa8nhQxXnWKjIt9/UcY7srEp4DUPwPe9fMwpouku0szyZPU+EubEEq08w"
    "1YbXTtJxuSDYuBTn4FoVntTX4i/3AbYM1SFHZUV+SNtaiigBiFJctT+0XgfHOCd84cQP98sLI5hxUUQqX4S5jpRO"
    "GhjjI7U65LeuS59Zoyo/dbG8UEKNieKXsm6JUFewQZVKRzuz6pTUpMRRhVW1XvsA1acafSLVth35ESpypHIHlTEj"
    "q9abtK8DtTdOfWnHO7BfmMJ2XlMCkMc5uevJl6HIyZVyWLCrGKpUTu0z4mRrFirJd6nJy03xdjUKEuTJ1y4qIfvQ"
    "6hvnN1qn5ZA300xwN1Nvah+nERCqFUS1K+vbJ5ZWw4miEXBUH6tiyD4kBOz3kEOjmH61eJH0oZoKm0OoKt5ZZUSc"
    "1vE7PaJScQ5nkLWWhDC1RowwmRFf9R57bjpqVipJugm2TTKJqpfROqzOqkUV4iSLDJ/ZwOpOcq5zzLhayFWyTtXP"
    "cJfG9wPx+0CrvZDK/H3aH6ULUEWswGBaIqwKF+6w/WgwqxOrBoCOK0iYsXTUQ/zvk/ZQGLWHpyh/FGf+fJBb6Y1l"
    "mxag4hfOloqLtXZggf8yaIknQyZvlRmhW63POaoOmOF1+fAErkThpmSHcSEqu8Bgkyy20Xvbw70DFw7WnVKrU8Zk"
    "93LkbugtSy5ThzQZ6zsvfvUekarzOqtU4vRI1Z0yyThMG1urYcvaVf0gCR+EqvwEVIPtSCmqEOV6CdUKjR3t2LVT"
    "m06ZQnryaHC/rbl7stAA7Z/Pi57V1Fod+EQqFeegky3pDHjhVIBqyzKypfTk8Woqx8t76zODlGc/jp+O6lBO7Wun"
    "R44aR4qemVGQ2JH+N6FaGcbTO9uJE8ft+IugYo6URxVK1IrQpUzuXcE6ZTp5PI+Vv2v3bdyBwE/5xVDx1anUfsE4"
    "J9WoyJGia8fiau2pOIcyF5fuNTt+kS9EtRJoANiDXZ4eafKOcqR6BxVXkLCNdQ6BWEVj1r/AbtdEKq/vTFO3Erpw"
    "Khnn6ObeHptDO4/fhbcgURPKW15ie91X5/edMapQ3us4rtVxzio7sJ06CAFUxE37fkkkmdsvjIp3ViHJIj9iRWwd"
    "59jUj6xhqCzlx8viSmVfb+7HT0R1HG5jQfW3NT3pGlGlrRvnLMvjKVGdlE+8UfDqSbLuHz51X0lH6ohp6Giq0Lry"
    "G8G07yKqzhBjKPmYNVpRORfW/Mmq1z6On76pCNULVCFApZKPqc3HrJQnL/PyuXAZLFQ3z7f//6DyO6tQHQFQ5TDB"
    "U6bXjHxtavg6RX/lvv7lF7JXQyRrtkcBqlCqtOAydKRyvAyLyvQRkSd/oFGN3g66vfuCqPgoHrvvLD9tNCpxTec4"
    "hU3MYayMGSkqeTwlqge2OI8sLTV82r0TBfrOVEtEdtYaQsoeXjhK3JeJ6kpPHlE9P5w6UfD4RVGF+s4K0p3qVnSN"
    "rsRrZ0BUhxbFXataFPeP90wYdzw327cvP/UJZpXpLZ1ZqDgXp8TvDLK8oM1I0kSaXbj1rcd77SKc3WsH4mpsj78A"
    "KiuFbjz5zAiud+hINTrO0VJcOn8pAvCtgj2qswcYRq/iw09z/f7auZRV8hFT6PiAa3n9leiyDOGeFEp0AqrPS/ME"
    "9V7/eP38KaBalTDeiQItEZiyaSSqPbx2BhVRkBlJdaVWdleMf8lfnh5hNV5/0o2TN6QwZHpL94wIc/yIClHU56Qc"
    "KXpmWhEgrziqUmzv9z6qN59orJI64lmDyOk7y88kqoMYL2UZ51jytSYvPscqgGs1xT67+TQn+fs+S5TX/w6yfCTG"
    "4Q6sXtYkncHBKyuqCJwqFSQ9v/VCfHJh7stXbaYUjVyvdlIscxkuGSbJZd51h9jqMmHc2POrDjQDJrNdu8sbEaAS"
    "H2DqCA45T/wPJ9Ea6yRsuYYOi3NKjQqSRTJ+J35dpCsWtUaV29fgpZJxm0bV8OpS2ka+sF1i9Z2hJz8aVAWiOlFJ"
    "P1axqKVa0hzuwRuWDkZUf5gvMFdnqBXSX0tye2XVfPzpBJKUM47LyhYVlYlzjphxqyUq2VF1w+L5S3Ekb64Mt93x"
    "gkW2S7x1V3aHSaCekXl9ZxsGVaR0o8iRKmXST6dEVVE77nTV0qzEOU6jGYPB15PoOsKNPScN5PDU6yzUEqEpEyr5"
    "WFokC0Z3wU2Qj3/A3bz8XO6t09ugKqv2+GOvnLFlobI7q2ZCuKoxqJDlafrOOlU+1mSM3JZiML7MrV0ElLJNWp0t"
    "9soZhWwAoK48OyVa5L2MqlRK9ESl1yQ52DLt6Iu6KsjnsFwaVb2XRzQJJorYoPTCLWeo5OMyS6GrOIejAtJ7j7GG"
    "IsY4orqrhOrMlkkCOdrTxxvq45Ll+yNICrqVk4ZVzgODihhVSNw4BlWKEapLsjCiunuE6sqW/kFvr/sN0vBklRTb"
    "NFlrlTW9nN0wD8Y58FKaJkMpUUqvrVvUjw2GymxssVDXA5jPoZMbp5ishWWy9JNgIrfpZcJ4V88B4J1VZmG3WZzT"
    "MJme2hCsTkh6jR2354euFOrtNWXiUVVq4iuVqLDPdKztrMGO7jvDy26ZPe4MT9uaNO2K+Uj+4qYqwBb6uN1oS9nh"
    "mc/fKYbRVPm5J4L8pUQVu+oj+7qzCh+3rHmhq1Co5l5L1mlTxTm53le3MokhMvAHi2pxTHiuir4mboLLglDRaQpJ"
    "ceW/2hWqwFogKopzlJEtjJIGGS+N6v2pqrTbUnleLbVDQRWJKpZGrt5Bl2Vf9Za6+hqdcFb3sEZYVCZhfCL7zvZM"
    "b4xBRdGcHgeaTJdVN0woyVBJg+pr6OxJinsuUkWESpEsSsvIzlTycYW6l4nIcT/SGJruNXVnOXgiISxyR7ZOLkO5"
    "AksU5ySQ7piz5CMljE9cUV1Zz4EP+yAc93oaVWLzZqUFlGuFn+rm6ra3ONdEjNnmcU7aSSO6zuKcY02XlinRVE3U"
    "gfsY25yLCVQp569rCxjFTDTs7LS3sgbHbL9Qem2VolKMAhsd5+yw+VWgWYAHYQtQbSXjTF0h3SKuR2eVzGqp53UC"
    "i5Vf9n5vaWxThR4M9SPqzepo6gey4mShHFhyg77YWma5Nb2rNKjIAspBw/JwCGUJKP5YnGs/zmmif6K+QynRTNUp"
    "dUp0VfvMiblQI4vTIG+asTaV5ta2gEpJuaC6p9VbeuzpazTGIqetG+dokgWrWCjz7aiegIBk7ChHqPJLViu9ic2o"
    "2AL+1rjrX8qdaXc2EWiGjpSOc5ReAplUVrFgTIVK3dsoHR018TVHNdMvkmhdgM2lvfXyTrgZexP6GhSt0xUsSRat"
    "SRjbvLXMUcqT71IBNiVrWMNx4ahUWFIYako1S//lCmTGhQfME8ZLoTiHUz8qemamj0gNKet9VofD0xMfP/dQKQtI"
    "U7zXsmYFUhWnjM5QGzVMfgXvWdQPorinLPl4pI5nXNlrZdEVxK//apVZqFYY51qOfckxPBTejEOyMH1nx9bxNCnR"
    "Q4tMTsZLVSzstSJUCOWZ/B4Twe6c2GEJoSoI+DvKuaz5KVF9BW/pftxeJh9PWDKpYxT3RpIJaRSD0vgHoYH7wUE1"
    "sLAEbU1BqFYxJyA05WhHG33M3QD1gyrig6G4JzL5aNGlG01YJVSSfS1kFP+xj2rOikId2XyhFrkmGsMfxnysOVtV"
    "953FFlVIspUGa3WObE9eEYK1iVIq5O9HUQ06wYJiaefT01Y63g1ZD9H5PCs7dLFqfwLcTE26VsdT4tDUj9gY2QNM"
    "0jSGEEzGAlHlUp8Cc/UkzXNvUFHQtq5sEaH6E2iiF3dOpaJAy1XgjMO0tpKPneFjpo3x5KliodIQMar7yOgLj3Vn"
    "8+U6bQFpiVOSw8d0Ftm6XsqKz9Wx0GQYHfkllXakDoyRNfeYYhyW0sNIyGenAEw0H/xYotK0lE4ucSGXOMXdTmkJ"
    "hYp3eJn9UpnW7wxdhczprEp0xcImBEtUimPcqI7y0aAa9BLTyUplwCiCyM8EqjeKc227Co1eEYVK3/K2kS0lM0sT"
    "ghM4KIRKq3/LD3M+GAqPDEuKipgaJPxfQlb18wK7OLWGDrkKKxZVSJEszMXIL2WzOuTuzuQGlII4OQ5x/aleYn4I"
    "efllL6JB6AUyakSp5UPrjxzlVCFD/Vi1bvkT/A4zI5IQTJ48iL3CvV3Ht2jlZRGtcEpt5Hh3cmJBSzI5oxiE8cHX"
    "0GFX8DGjftDesTqrYrzH9PE0vmpGz+OUDKq8T5PIQkU0M3XeqQN/vD3HFOGH1us7Y/uFPPkqMjg701nFPPkNVSiX"
    "5AbU3FdsVnPLW2Y0URlMFUqKZjlEleNul1EgT6Ef8lSjvN7sW97x5BkhuKb3kA2n8gV3HFQ/ti2gfOYxJOHAZv0R"
    "+zBLmvpBVCFFJo+8vjNGI8ikGUm1V7iKqNQ48EFyj+xh6g2zgNtq3qRA9ZNMuvVzy5E6QdV/RhWSKnRsdRLJx9Sr"
    "0xhCMG1A2CV6cElvnHCGKrUsIBmzKH766aVEdcwkhw/0LibjtaFiLHkxtlJyWK9OpisWkfbMHFRjCFVrl1+knxg/"
    "355KJ3GwRvEcqzNuOSi1E48ZGgErlDNCMEelnHCRkTLJ+E4ucaVF10vuU/9kzaN+pIwqJAvlAUdK0QjM8ezN8Sxd"
    "VCRhcmehgrDElF/gV+LzC0o736O8tB3ntDJab5SyYqwcKc3H3MIX3NQJpIx58g6qnt3yOuPWGb7+rkZVx2fIb/1X"
    "41PR6zplZWq2duQXk/BUHeu60wm7x1rtKqgNyBxkXY4luRZVYu1oAxrHm/IlVGD5V8LJeqwcPqY8TSzyi3nfWeXQ"
    "CHRtwBCCY2v0jLzHklqI88CSPKMgIb4IWcA1g+pPyX0lGVmrOmpI/yeyUJ40dt/Ztl6ddebJ6+w3d6/EA2OtfQWM"
    "8utPNlECF19Etf1IVFhDaMb7Z7nEqrfUJv2vkLBDbdiquSI3yHus0mZEE4IBVeuhEttwbw/mJPXDUblhl18oD9dH"
    "94W4cW674iMucW3xMeV+UVShlnWLqdEqe+qZ6TgHhy9Im5iwociPlzpft7l3sgvq0+PR8YZjAeWV8238GH3eqiKY"
    "bhjRgXbH4hy6lKW+huysYveY7RUCKi2k2JpbvtsTYjG34n44Ov7NWi+xtDWI6rfQLvRFB1xhn/qRK3MuC+W9pa/R"
    "q9VhnjzLSNmoWJkIFGxuxIscHX+74Xx9jUpsLniGDQ0TlTXbQ0myGNw4h9xMzq+TnnyVsp6UQlnqlI1NaE1rH1Jo"
    "ku4k7gQqs8SZQgUDJMfzq75sYrqnjvF4evtFLbHDx8T0WtKG4hz0CnF4kIol1vQS48CKRFTBuuGbKiOl02soxQqS"
    "mbeiEh3TGtsNIz2Lc1pd87L7zixP3olzMq07hHZHSZicgFGPsRnvnSf4kMoQ8uqzXtxH8Djd7skdVeGSLREb5mLM"
    "GB9zbqVEyaT2NF6dDQ9SjWyg0XJzU0cfFCp7iROZBLj8LH8Gx2/Q+pj6ClYOSlbryU6qPI1mRJMbdHrtkMc5IAmi"
    "LpzzWkuYiHEElzRFZ6SMVKYVXzuTmvhfrj4OQnawS/h+YWfcaomw+s7I9A8sX2cRggs2v4vd8un4Xsh2JFfoc9mC"
    "D725O9/9/KuwVt2b1k2hF2oXV6rzpGB1px2ZXhuxWK3iHE0IJlSZRqX3TgqOMT1aKyyhfSuTlkXarglUD71xpNZk"
    "XKxyGam2NQVTLj+Wq8NoBJwQTFnanKFaVaha8TfIBvUmlNQWELGO417arv6THAZya+rHXsRpJ6Ylwu47QyObsHvM"
    "JgQTKhX7mda+nRTmlACFEQJrFWhrC4ioRIIkbeNtgeq6cSSHWYVLHs9juaNZMklICB3b6ZJcxjkRWhuFikuYjN1W"
    "2cKjfZT53YQ1I5U0G0agSv415L0aR6J68JqbVUqUJZNA2EjVMCxCsERVslhCLfHYzHJEdc+WODGS9JCVGT80kciB"
    "PHxsrL6zlle4GMnC8DGPFLlB0wgsT95FZXZ0+bFOu5xQHanyC7mZG1EhUdEEiratdWpWx8Xi4faGRoDPzNLXUCRu"
    "k69jcQ66V6Zp30iYlB/ExArkY7Vc8TUmdxIAfX286oTMlXjGbeTExccu6d/UKeWcA9AxaOw4h9JrWHAUpqoxahA0"
    "IgxvjPGmjoetskRUduetRPW1UejYCFTCiqq+M5sqhJdMRBH6rooCU5ZMKqx8HfPkwenTsQQPJcXMkXj8nqhNfmhM"
    "KEnp9Dm5Ml+DM9uLj3T72EnJYScuVnHOWhRIJnEagTYjsvGRr9XIQ0nYOacDTTgyoaSUN8joehZpPlC6IdVP3ado"
    "SP+FzGWsRZMp0cp4iMaTxzEeBpW55XG8R0pzl1wLiKjgIgRUouNPoVJe4b5d4dpDVJyPuWnRCAaUoOlNnIPvbp4g"
    "/zBIv6Q8gspgKlRLeEWJhw/76ktAIOB8TB0XmwrXsmar7snmXjKybHV0eu3IRfXAHSnhnihUrPMWM1IGVYcvcDs6"
    "ksMnFun/BHdWXrl8TDT9CU+X6M4qyNspVNes8TEvBxgGO5ZnjdV5C8ZrhcoTyV1CqHpGcVcFBk36J7r0ulX4PLFI"
    "3CxdQoRgyvSl7AEWKptZzmFGwlCeSUY6i3PWoiWsKd4lNBNNoLIlqkuruXlOTdg6XxdYHbtQTnmi9Ao2r2h55jLs"
    "pdBsSWACLiuZySou8aQEKnSk0NDtTcTF0njJUbw9Sya18sLRvASeLoF7Nj3D+dY4s0/f8ojqAVHxjBQczy2Z9Hqq"
    "iKMrEDLqR9zJ/cKam1Httebtqzol2prEhPTkK1mgB9db4GsidssLnN21DhKtztvTfZmKq4jPLH6GkyzUfumNfC2c"
    "Ql40p5RoJhPGXpwTjzrwglVRH2YDyVi/10tUdiiZv8ObGcdNYQ3vw9jtmVE8dCnr5uZWfRguVEam304mqXRJho7M"
    "ow4He6acFUPo06upJRUXfMjfkr+Q4OJmV2UtxkgYPqa1X5gF9KW4ROmaxzmm8TFhQwUJlVIILjqZ7nMUX0Wc8wZR"
    "CYPyUbxMdin81cGRHOakf7KAtlCZTibVgXRJ3GBGJmKdy9qRKsjvGUZHYQgyUujpixP6XogspWf90tOo+85UCp3v"
    "YvgwWW2IMRFLPm7z4SEq+rJQ4XWmXJY9Wp0f5BUvKEpGOhZ/kvFNtI+Xx3hXcWKMpp2wuJjVvyQ7HqV1Y4tGoEKD"
    "5MFGpSoW2ZuB/J6lXLoKrIGfpqsJVG/lypc3lbVfGOlfWUCGqufz3nmco1yWJrn+aPYVxBWy8TF7N0a7qwV+cFv2"
    "bxODE7qo/gX98/Zv1o64b6bjYrXEpir3S5oOvYRkg7lNboBHnXxsBCegMKgqKZ2fjm/FfJaiTYboxGWkE6rtpfJN"
    "l8Jb7C5FTIoLSP9LKJXKqUImX/crChXUhA5m3JNXhOD0Y91wrpy+5eHSnWX5kA3G79HyBoRK7CtEhctkJIcVvX7k"
    "+V1WlcuTdiWt2xyzAEeRSZfosnCV3lW1QUW3PIUoAtV/lp6PWHgwKVGKcxDVAaASb3FEjZ744VdUzTZhFS494+hY"
    "oTpJ616g2k6a4yiULkmH2EKlHSlIBm2LBTsfXDqccKR+LsaL961EJd6igie3rFdky21uNl15MGJHo5qnjSwf1v9v"
    "c1ezWzeSnYumIWohiEI2EQJBFJB9oOzuQhAV5DWyUJAXUHZaKCLVWjiLAfoRJo+QBwgwVHvhZT/C0OgAziqmgQDN"
    "RtOXqfNX5xTvvW73jNQ1d+GW3brkx2JVnVPn5/tiTz5fZ63OdnWk8kc4Ss+EqoyG2H+tamm2Cyr/Otp8T98TnouP"
    "xEEJsogUr3OPgqr2qMrWigFzTN5d5jZDuS9WHlE9zMQvbesS0JEC0Uywg9+M+uBFoaj4XGyam7M2hLjOpvJhrPP+"
    "ft+guovCJe6yjFHxpvEAqN74bv/pXcyBi44USrGDz1D0dIuP8ODurnzq0GvZPBdnmpULqMoOHuqmAAboy7gc7vTS"
    "ogI6uSs651C+8uOYbymHQ/fV5Z+doKJbPA6XtzUH9UzRf4EleSFet0DlF4unxDw0BcGA6syi+tAVn4g+KaMM2B/7"
    "x9ocJYXeoMs/z7BBLFHBHPNvq4zOOUqNiw+mqJ4A1V3RjbSEu3DOwZVjs7nvsBGiJF/evyRPrYQ7oDAEo1fo7zd9"
    "3oFqPMp6Wk1VeBhCdRyjuiNUMC09quONc44tNfwRm0bKjjSKSzRCGxy4/n53c7uBSme+iWVURMob8k7n8GsLVH4J"
    "r6KC4CXZxk/eRQDfA/Yrzz75/dRuVqQDKl8Nlvt4fPVqC6rennMOTZEFUnHRr+EsLD6Er6yic86S1mK9f4+j41F9"
    "/j/njWF/qpl3cbwvrxxUGQ6ZGZ+/30Cl+ZzWDrdFFYb6ZhWFSzbINk5mRPXpBwhLzVckMWwq0sGROr1y+Ueo+g5I"
    "zC2qB0mbUx0LdwcOFlW5RFV2hgtutYnqv2Z8Z+MHT0Sfe1QdV2pYcei/uaLH+YdtqPp7qTwMRf/OZuV2oDJccHeb"
    "nHefkfE1g1a4yUu9gzBAt9Rn+atr6QvZ+jqkBczyTmpWrtLdLUKlFYf3m0Ruax4d6ND1NQF+TlCRBXeUU/p++ApU"
    "cXOzideRCdyCKi4I1kBRI9yqiGrdTG7BSEeSQQ2j2sPLftqC6l5LhbifRuN1wTDjzvCvMq/itLBo72QQFh793zq4"
    "IBwYGFXROkOXbfhGGVW4xYmimuP8H32H6usWqHgJn8cFwe4852oiv/OCxPv772h5Zh7VKAv73EgoCSovPuVRbbkF"
    "fLeNSj9s++rVTlRt9Krhpd1iNwxe6Z/EV51ULeBK1d7kb17V+nQXqhoHXFyBI+ZdRFR5txOViydgHT+NcBcMEuHR"
    "XtioLH44Lbbe4t8hObRvi/61udcHcU62oTpboGoNcW255KwttR21u16i6rN3W1H9DqIQ+7aSz/IdBlv+6clsd2fL"
    "1jvtFbw+2OxkJgUSqlaOCIoxEM63OIlQYUvI7aKSL8Tr6o39aj9CtWQadoNReJi4+BR0FCba/2FSrPAt31yBoXwf"
    "OXx4iw+ACmrYfL2mxDLcZPgOt6HCoW63t5uO1H4QWs8ozunTXm22lgaAwvMnwxb6b3im/2ETFf3DjAUato6Fis3R"
    "yi+/QhPg7YgW8yJ6iT2sOEjYNX7pHOImNsKbrT0q1JCno3WFvJAtvL1qJ6q7kn7Z1rFwGBAJvreieiQ6kDsARJKc"
    "voxhBOKXBnO3fV9LZLL222ppGBBaYvbt/xm7WLejKhSVqeRTVBm84+/DV2SxvIFn9i975AGBqB5yHMAPJAJKXnt/"
    "0XSNTxEOy7Z6KfnrYXJf70DVO22JENnEgEqW7Wn4GegD/NyYxjM/N7CRhVoBJvgfNCzv3/LN+y/SbfT2tPmdeR0c"
    "uLy2bJgSEo1QhaH+Xwg9eTSfp5tzj+oaaxPqcKI3PKiGiPkrUD2JO3fGqM40vmvlRIqtqAZi0YCt2XcF/YSVMMHD"
    "6n8VQcoGKrrFN/ho7ZlW8jmnLermK3ZaVhx9wfrGn/4M+sBfQOW0jkUJmb07cHWwExWkQrS7//FZUNVbUOkpQjt2"
    "6NfO4pNkqaj+zA+4dXDZPyxQsfaYVPLdu0V9nQ98uGCfvrGopvn5UMmx+ecYVdzcXAUSIzBr9syGQ13Oz/UhU3kX"
    "UMktKOGUmc4qJtSXc86e/+fS3VhU3z4bKj8e/r6r6DAfodJM3MKh8z9m7siievN8qOhsXHb9NlRaxyL9d4oqe4Af"
    "XwgV96Y9tcU2VKaV1zT3omHMv8PkvEH1+LyoWuY69nNaLI7q/3G9vlv2nQEtl2/lHy9wsfwMnsz8zB+IrZ5A/OiV"
    "o1hnzXYw5GzdUlqlhl6bIfufVd7f5rhY8udG1eKtfP7MzxTdGUypEElIktiKoKLuspU7u3Hd+NePw98+P6pKpjSi"
    "agWVrWPJo74zcNsgjk4m8j99sPtfnhsV2FTQqPM3uc/DWI3HIf2yF7h7pO+sNjoJGIp6flRcj+RloEc/5Vc8VuNJ"
    "FMsoosRnrTsLbRfn/zi/2Gf8O+/rK6oqyEY61gGQAs/gz/ngOQLbf0lUcPuPPK9OsVRIDI5mcQcpN7DL+Ln3qxhV"
    "uc57pxpRkcExfWdLVOvizcuhAg9bSF2wxJTrWDh2oXUJS1Rz9oKoaGHRhgipYKljUV53NowbqL4pXhaV1ON1i+3c"
    "9p1toupeGJX6E+V2VLFW0gYX4Mt+hlDJp6hKaeDfRFX/VmMVmptDfimcc5o50adbUFxp4rNJiKqNKUyoJJdzy/mc"
    "DlXpYpYYbe5NiSowSARUoSsvKaq49MMoetXpZrtp7dOuC2rgT4zqNuS8TOKzSI0qbOcxUVk6VDGFSUadlExUlhCV"
    "FFn0KtguJiglKhQPkUycKfBMjGqRidM+oiopKqljcUFCkvoKymSobBH3ork3ISplkBhN6QeVqCRD1Vs5laXUZbJ5"
    "Neh2PmEK8l77ztKhGqOWCI/qQmtoE6NSEubjqIG/TIcqMywxeDpsue8sIarBGJkTRGWIyoqkOwOcH7B/QKUusVo1"
    "KSohcVq5QLhJDfx5SlRCX7tykpXj7vKkqMTIHLtFA3+RFhVt5/vLBv6EqAbbEsEc4Vx/nQxVb/lYgoQkNfCnQzUE"
    "BolbEU2VoveEqEbb3Oxc3MCfDNWkpR97tvqQSK/S2cFB+VhMM3haVIMRD2lNl1XHDZrJ9itLYaJEZVmXcKxa2c7p"
    "nFNHil7JxsopdVvltIG/oqL3ZJNdM1yvNxv4k03244jCpG6toleZDNVFyHDBOacSaRVs7k2Haoq4A08jRa+kqDjD"
    "hScKDD4KFVeZbLYblhjYOAvT2LKfDhVSVOs5x7aoH6dag9OSWdG/xUGouFZlul3UkjCXouuMLeopUUmGq+zEVZDm"
    "3vOEdjB03rYxp+k6oXV2EUV1hRzhDTbwz+lQrZ0ySEDtdaeKXmlRlYHCZFi2HCdEpRTVA+bg1tpyXCVEZSlMPPEU"
    "kpoQFVedEFVuGOSF7xAq+8uHOSGqoBMzBGkVOuekRhXOOcXInZSJUZWGX4MkhSqg4oLm3vbHOZV11gxXaJFqAVUD"
    "/ychKmXKo5ZIUfSqXFpUR6ac4SLwHR4mi9ZOQqobyHTX5pzTpENl6GudUfRKi2oh02E5TZPVfkxxJV+mfIcXUeP+"
    "b47KssSwrrOcKNKiujWoAgtj2acLQObtovTjPGcqriohKsufTAUpVVBJSBdCtmIztA6Z79AzXSSbV4NlVqSuYDrn"
    "NG3CseqtFA/1UoHa9ArOOenWYF8asRk6gek5Jx2qQsRmuJyBUKExfJUlLLJwlneStBvonJMSVWbFZvYD3+F+1qVE"
    "Ffg1JqSObPSc8yqZz9DFFNUHcIYu0BiWQ5YWVRCbgRaKvC2Q7xBQ1clQWSkeQCXsof5E0SZENWjYCtWBEBWfc9KW"
    "fghFNfyMIdG6K/p0vmjvYimeGrrk4ZzT5V06VIMTsRkyMg2HRGv4l5QesiVhBleB+A6BhCJLF2e4sSTMHhXxHaJh"
    "TIZqjimqNfgIJihdL0BMUa3BRzhRpEP1EFFUR6Uf6Yp3EJWIzSC+Ts85Rcp5ZSiqhcq2TFtkMe8o/eiSolpzu3Mr"
    "Bido1CVGVUdiM0zx5M85x+lQTVrJdxxaw+Wck7J4R8RDjgNDivC6V3M6T4bandeBpPWcNeoSomqdleJhvjcxQUnH"
    "ytDX0rmw4fBaOlSv2OBcGFSpSz+ohddU8hF7KPO6J0XFPIK4nReG132/Sum3W1Jd0QHA0o+E+5VW8sEazA2v+yqh"
    "dSZ+/Us2OMoeepIYlRoZEr6U0o90bxC2UVUnb7EPlCoO1+lKivjwTBmua1QhFj2bOaXX1+l2PiAqKbJoXLpmDtwa"
    "MuFy75xymv42qBZRH8opfwshSM5weVRXwmmaC2X9i6dG7GsTOcoClPpiiuq18rq//Lwyx6hv/XaAxVXTPuhYSIaL"
    "USmve1c992TBQkL/R6lK2fTf9+8GH2GsJpTj83H+dWRkiF5WTNCvD6r9jE/PT/NhRtV544zjTtTMv1MNMC/9UkHa"
    "BhOBgApUVyAyKxTVym4o55yAat18IREU/Q20Rtcc93oLpMgz3BaYOf5IsUP/Bwp0Ds2ElPdAD9wjO9IRdefBDuqh"
    "2Eo+ZuwjXve2EUgTL5VR0Y3NR05u4H/+gIRrP3jGzIDqx7eIec2qX3CDBtmA4QTj1ziEfFCFpw7DcR6K5pzk3QIq"
    "FpX0yigIwkMaLxucjyqgNzOfoMyM37+ho8kpcA47L1z3YX56B/pHJMfZeqVERDWwvuwABFPNzOTNhsc5EKn5k1+D"
    "RmZ2KhwLJuiuHv29/WIdT+r5+3Uh+sS/n0mjcarmB0yMfVojVRCqJLi3Xt3IUxrPrnii/HHGVV7+oh1rOwEyz0tx"
    "uo1pVimAQiVfyMoBr/ttNRTwBvyTnTbvfOCIUPWlf6m+abUasYLMz27Mj41zq0y7tZ8m4RbNGOpKfuGjrMCYSxIj"
    "E4RjG2RLH/KZqRvKd35NU6eqL/eBsHdZ9apI7cENy1u8Cs3mwxZC6y+guhdUqMXSLIosBp+fmHkq5o84lv5tljLS"
    "rFxBga9s7nbfq1+8p375Gxnqfpgq0WzwqE6wku/eZOWgJrITAVJ5E/5rTwNf5Vd8it5F1MDlxrCSIzUoKlvJR6NH"
    "WbmszZYsw5fwMN0Xbr9z3mQRDlj1wrpdt1YH4BTf2X3IcCGSIyL161VsJfqcWMLsmy03nzbQ9IojZnttWNUsbokI"
    "J7+Q4Rqxg3el55xtD/06/DRGfw/pWBWiwPv/hxLpB1JqjPc07V7QbtdzcTDBhWS4+kMMy+RBv8qiOTAs55mpQ5oM"
    "3cu5Wvm6KyeWw+kPnGPt9iCoBG5mK6VCqvVxh6MzYS4pZLhqpLopQ+mH8q17T965wJuXiwctysWU+HTGygdUob/0"
    "PCQbQnmXHZ2gA4BF/zbD1SCqUEzeKxkPTclr3oGCvJL1gehhUEdmOAiocnm5TPighVRBu0FESLUYBjNcLWS4aAIe"
    "uKU0qi3ilvl9mfdUECwlr/aCkpwqe/n1WcV+KfNewF60Q9OwoOrLHosXeAK+5hL3le2sok02w0XxGv4GOCYOl1yb"
    "1r4gKee9yq56PwZUh6H+etw+xMKPWYdiGEZFE5CJzCatOMRy6cDot0ctAoiKot8qoIYadZgy86PTVT8NAZWdgG73"
    "ENP5/RaL/s/sELMpMtKosWyiX7BT4RdKHsIlQXAvCFGMeMH5U68WoTDKxTg6V5VoN5iWiHueLw1nuA5wRC7DPiDb"
    "CAUA1yoPX/CCzXpQ++GDdh9NQEqZeeXwNiyWWPGxU4fuciGNyqPTwqDOOgHZOsg2coSjc6vy8FFBMI9ObuK7ZOUR"
    "VWscgbADhgRDszHElKe8Cq6CmYAclpniTdYEk+CCnaIyB220YwfiexSzYc0xE/AAh1jczCbSNMT5wsvTr/G8lQlo"
    "+TU41GZkE6uOEuWlF++Rxse61YCAWHlPclysLSqSpdDeUtlrGtZusGrTdjWN8jB5GxaKbrIiD9+ZBcv99sHK57Ky"
    "0GIUU4SqM4yvUkgVa7dnUhgzxahoAnL1IXdWwSa7H8qlA6p8Wlj5I0l8ih0rRouKaq6jQqpWL2K120d3XbCrYJeF"
    "ZOUKE16rW7Vjs7lgZOVJt9NfcICHse5m/M7IzTxFN3ND07AIRvkS3lO34iFe6DrHsokZeMmnBagdXi6sPAvu8ULo"
    "84VaixXcM26mqVYdzA5ozU7Y2i8ijTqx8oQDgm2AikcHhjuagLjqK+sFeTvGy5P7TKWQKmi3q6ZhFor+ZyypEFRF"
    "4NcwPpCxY3TB9dJiVGzHcL0vUPHobDhSqlHX2tZvf5H2FiQkW0UVbbKCw2Qs7oq2HNkzIx9oWNSxwA75ZA8hOgFH"
    "cRXIzTSj00WriYxyzhNwwSN4uZRNJPPnRUt6GB30eMgzaxdupvWSUW7qLhaHFjcTBvV40frNq6nlE0XgezPnnMgz"
    "EzdzjC3GLbf2GVR2Yyg7K4JFazwM8UK7HfN/7ortA88X3s6MNKr6QGJda1y+FhX5QDQBwcrX/iBpN1Ejq3vIfo84"
    "v4s1LssTQqIF3GcyqFYLH8jYsUsf1wGZy0YcKWPl78WOlfF2xaisy1KHh9l2zjE7Me01xHSP55yzhZvJiXIfbfJ3"
    "bjhcsmjtIzvmcUSoyJHKAq24mdG8xnefc9AVyETdK4zOaXAzKZhUCSpr5bGOJQyxD5r8dxxluA9ivwtPXqRR9ZxT"
    "wuiMewEVNqzHm6yZ0aRcDJvbwHYstvIyAa8rQDVsoGqVwNsPsbiZm6uJzR+u8UuegK631YebbmbjXhcQtrrM2Y5F"
    "rX1sT6sh69rI4MyR4z3vPOeE0aGdWM45LjhSK/ZbA4NEyFiM0TnHt/btRRQmTbuMuYwcRZzQK9w+xLQ8uwPdAYPZ"
    "mTCMVBu16TGSTZwsKprDvFD4nIM2vV2EKPLIkYLMe+Z41TNLTD7Eus5oH7obnoBrF/FrxG5mjhwJuI2sC7ig2zYB"
    "J3jYhyg4Y71CPufARa5L9eT7aL7QakJX4BD9HhsQODXFDXfiSB3BNnLtcbTshJsLWq8wDmsdLB1vdTNVGpVav4Or"
    "wMcS3Cb8OzuLOquIQWJfLuh9RZySh2jJYUreqa9q7NhGcJjaRcSRKtrtR0nwVXsbEi2QSIljPzdLN/MVy2MAqtf+"
    "nLMf3Ezb2od2LOs3UYmEUtGR452jUY7OOdEOeOzO+JwzYqTsTtkEQ78XWn54Sz554NWeacGqm0nnHCcTkLzCnSHr"
    "yM2UatVbnS+0PHGs6FVfa/zMnnM08ktRtTmgEivvgsXYgSoOzVYdHwf4KCk+D+2ArUYOaQJGHw6vCargiltU1is0"
    "duwXUJUdax7yEY5jpJkw7vcytN5Eb8SbNVzijNrimM3sp7nYyufBzfQSRF9AReKsezo6KoITxFQCqrxfBqY1mGRD"
    "xOBTn5odMgQEvLdmvMKvisMTRfXuD03A5WfFbqYzodkLN0e6Q+cYXtNuaQpDfA2qbMimL/9GvhXVpO8qoDqwqOCt"
    "klFGVcwW3czh5OtQuaNs/GXoG6gygyrrQ/ZkbQTc9sXKy5zxUcSH6StRiTzoFzCN0RiEm5ikx6DimfaX2AcSh07s"
    "2LN8crcFlU0r3riAxbzW4GaavegZUblt8+rQToLtX6ojVCXk52BvfHg2WHd/ypcOI1QFT8Hz7NnGylV/0rdKty2d"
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
ART_WCOVER = (
    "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"
    "sQg="
)
ART_WMAST = (
    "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"
    "uU/Vig=="
)


if __name__ == "__main__":
    main()
