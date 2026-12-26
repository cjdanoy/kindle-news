#!/usr/bin/env python3
"""kindle-news 1.10 - a personal daily newspaper for Kindle.

  python3 kindle-news.py setup     first-time setup (asks a few questions)
  python3 kindle-news.py web       turn on the control panel, show its address and PIN
  python3 kindle-news.py run       build an issue and send it now
  python3 kindle-news.py run --all same, including stories already sent
  python3 kindle-news.py preview   build an issue, don't send it
  python3 kindle-news.py weekly    send any waiting Sunday papers now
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
import unicodedata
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

VERSION = "1.10"
HOME = os.path.join(os.path.expanduser("~"), ".kindle-news")
CONFIG = os.path.join(HOME, "config.json")
FEEDS = os.path.join(HOME, "feeds.txt")
STATE = os.path.join(HOME, "state.json")
WEEKLY = os.path.join(HOME, "weekly.json")
PHOTOS = os.path.join(HOME, "photos")
PHOTO_W, PHOTO_H, PHOTO_AT = 520, 560, (340, 761)  # its frame on the cover
LOG = os.path.join(HOME, "log.txt")
AGENT = "Mozilla/5.0 (compatible; kindle-news/%s; personal reader)" % VERSION
MAX_BYTES = 5 * 1024 * 1024
PICS_PER_STORY = 3
MAX_PIC = 700 * 1024            # one picture, as stored in the issue
MAX_PICS = 13 * 1024 * 1024     # all pictures; Gmail refuses mail over 25 MB

DEFAULT_FEEDS = """\
# One feed per line:  Section | Name | Feed address | Max stories per issue
# Put a # in front of a line to switch it off. Sections print in this order.
# List version 2

Weather and science | NPR Science | https://feeds.npr.org/1007/rss.xml | 3
Weather and science | ScienceDaily | https://www.sciencedaily.com/rss/top.xml | 3
New Zealand and Australia | RNZ (NZ) | https://www.rnz.co.nz/rss/national.xml | 4
New Zealand and Australia | ABC (AU) | https://www.abc.net.au/news/feed/51120/rss.xml | 3
New Zealand and Australia | SBS (AU) | https://www.sbs.com.au/news/topic/latest/feed | 3
Cybersecurity | BleepingComputer | https://www.bleepingcomputer.com/feed/ | 4
Cybersecurity | The Hacker News | https://feeds.feedburner.com/TheHackersNews | 3
Cybersecurity | Krebs on Security | https://krebsonsecurity.com/feed/ | 2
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

# YouTube channels show up as a list of new uploads (Shorts are skipped).
YouTube | Atrioc | https://www.youtube.com/feeds/videos.xml?channel_id=UCgv4dPk_qZNAbUW9WkuLPSA | 3
YouTube | Everything is Science | https://www.youtube.com/feeds/videos.xml?channel_id=UCA4OPrTS5RjKXugNAEcHXEw | 3
YouTube | Game Maker's Toolkit | https://www.youtube.com/feeds/videos.xml?channel_id=UCqJ-Xo29CKyLTjn6z2XwYAw | 3
YouTube | Andrew Huang | https://www.youtube.com/feeds/videos.xml?channel_id=UCdcemy56JtVTrsFIOoqvV8g | 3
YouTube | Kurzgesagt | https://www.youtube.com/feeds/videos.xml?channel_id=UCsXVk37bltHxD1rDPwtNM8Q | 3
"""

# Feed lists shipped by earlier versions. One that was never edited is upgraded.
OLD_DEFAULTS = {
    "d64ffc1623ebc7e94144f0c9f88bc86b36c9416dda59227e325d6c964dbf4fbb",
    "8be2ceaa80c9331789cf31821ef06aa02584393facc9d48bacc4d19f26065618"}

BRAND = "Last Night's Internet"  # the name the artwork was drawn for

# The Weekly Brief arrives as an email from you to yourself with this subject.
BRIEF_SUBJECT = "Weekly Brief for Kindle"
# A satirical biography, "Life and Times for Kindle - Your Name - date".
LIFE_SUBJECT = "Life and Times for Kindle"
# Claude's pages for the daily paper arrive the same way, one <h2> per page.
DAILY_SUBJECT = "Morning Edition for Kindle"
CLAUDE_PAGES = [  # setting, words to look for in the heading, page title, intro
    ("eli5", "eli5", "ELI5", "The big stories, explained like you're five."),
    ("chain", "signal chain", "Signal Chain", "One story, run through the pedalboard. "
     "Follow it from the first noise to what comes out of your amp."),
    ("autopsy", "autopsy", "The Autopsy", "One story, opened up on the table to see "
     "what was really inside."),
    ("legend", "legend", "The Local Legend", "Satire. Continued from yesterday. Any "
     "resemblance to dignity is accidental.")]
WX = "Weather and science"  # the forecast page opens this section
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
    """Bring an older feeds.txt up to date without losing anyone's changes."""
    with open(FEEDS, encoding="utf-8") as f:
        current = f.read()
    if hashlib.sha256(current.encode("utf-8")).hexdigest() in OLD_DEFAULTS:
        with open(FEEDS, "w", encoding="utf-8") as f:
            f.write(DEFAULT_FEEDS)
    elif "# List version 2" not in current:
        rows = feed_rows()
        for row in rows:
            if row[1] == "Security":
                row[1] = "Cybersecurity"
        have, order = {row[3] for row in rows}, []
        for line in DEFAULT_FEEDS.splitlines():
            parts = [p.strip() for p in line.split("|")]
            if line.startswith("#") or len(parts) != 4:
                continue
            if parts[0] not in order:
                order.append(parts[0])
            if parts[0] in (WX, "New Zealand and Australia", "Cybersecurity") \
                    and parts[2] not in have:
                rows.append([True] + parts[:3] + [int(parts[3])])
        rows.sort(key=lambda row: order.index(row[1]) if row[1] in order else 99)
        save_feeds(rows)
    else:
        return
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
    for p in data["properties"]["periods"]:
        text = "%s\u00b0%s, %s" % (p["temperature"],
                                  p.get("temperatureUnit") or "F",
                                  p["shortForecast"])
        rain = (p.get("probabilityOfPrecipitation") or {}).get("value")
        if rain:
            text += " (%d%% chance of rain)" % rain
        lines.append((p["name"], text, p.get("detailedForecast") or ""))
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
            if subject.startswith((BRIEF_SUBJECT, LIFE_SUBJECT, DAILY_SUBJECT)):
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


def find_own(cfg, wanted, days):
    """Your newest email to yourself titled `wanted`: (message id, date, html, subject).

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
        _, found = box.uid("SEARCH", "X-GM-RAW", '"in:sent from:me newer_than:%dd '
                           'subject:(%s)"' % (days, wanted))
        for uid in reversed((found[0] or b"").split()):
            _, data = box.uid("FETCH", uid.decode(), "(BODY.PEEK[]<0.2000000>)")
            raw = next((d[1] for d in data if isinstance(d, tuple)), None)
            if not raw:
                continue
            msg = email.message_from_bytes(raw, policy=email.policy.default)
            sender = email.utils.parseaddr(str(msg["from"] or ""))[1].lower()
            if (sender != cfg["gmail"].lower() or not
                    clean(str(msg["subject"])).startswith(wanted)):
                continue
            part = msg.get_body(preferencelist=("html", "plain"))
            if part is None:
                continue
            source = part.get_content()
            if part.get_content_type() != "text/html":
                source = "".join("<p>%s</p>" % html.escape(x)
                                 for x in re.split(r"\n\s*\n", source))
            key = clean(str(msg["message-id"] or "")) or uid.decode()
            return key, when(str(msg["date"] or "")), source, clean(str(msg["subject"]))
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
    raw, step = zlib.decompress(base64.b64decode(packed)), width // 4
    return [raw[i:i + step] for i in range(0, len(raw), step)]


def png_art(rows, width):
    """Write a black, bone-white and red PNG using only the standard library."""
    def chunk(kind, data):
        return (struct.pack(">I", len(data)) + kind + data +
                struct.pack(">I", zlib.crc32(kind + data) & 0xffffffff))
    return (b"\x89PNG\r\n\x1a\n" +
            chunk(b"IHDR", struct.pack(">IIBBBBB", width, len(rows), 2, 3, 0, 0, 0)) +
            chunk(b"PLTE", bytes((10, 9, 9, 233, 226, 209, 168, 14, 20))) +
            chunk(b"IDAT", zlib.compress(b"".join(b"\0" + r for r in rows), 9)) +
            chunk(b"IEND", b""))


def stamp_text(rows, text, top, width=1200):
    """Stamp black letters, centred, onto unpacked artwork rows."""
    glyphs = json.loads(zlib.decompress(base64.b64decode(ART_GLYPHS)).decode())
    plain_text = unicodedata.normalize("NFKD", text).upper()
    text = [c for c in plain_text if c in glyphs or c == " "]
    size = lambda c: 34 if c == " " else glyphs[c][0]
    while text and sum(size(c) for c in text) > 1060:
        text.pop()
    x = (width - sum(size(c) for c in text)) // 2 + 2
    for n, c in enumerate(text):
        if c != " ":
            y = top + (n * 5) % 7  # a slightly drunk rubber stamp
            for i, row in enumerate(glyphs[c][1]):
                rows[y + i] &= ~(int(row, 16) << 2 * (width - x - size(c)))
        x += size(c)


def make_cover(now, art=None, name="", photo=None):
    """A cover with the date, and maybe a name and a portrait, printed on it."""
    width = 1200
    rows = [int.from_bytes(r, "big") for r in art_rows(art or ART_COVER, width)]
    stamp_text(rows, "%s %s %d %d" % (now.strftime("%a"), now.strftime("%b"),
                                      now.day, now.year), 1424)
    if name:
        stamp_text(rows, name, 485)
    if photo:
        left, top = PHOTO_AT
        shift = 2 * (width - left - PHOTO_W)
        hole = ~(((1 << 2 * PHOTO_W) - 1) << shift)
        for n, r in enumerate(photo_rows(photo)):
            rows[top + n] = rows[top + n] & hole | int.from_bytes(r, "big") << shift
    return png_art([r.to_bytes(width // 4, "big") for r in rows], width)


def photo_ids():
    try:
        return sorted(f[:-4] for f in os.listdir(PHOTOS) if re.match(r"^\d+\.bin$", f))
    except FileNotFoundError:
        return []


def read_photo(i):
    with open(os.path.join(PHOTOS, i + ".bin"), "rb") as f:
        return f.read()


def photo_rows(bits):
    """Turn a 1-bit portrait into 2-bit artwork rows (0 black, 1 bone)."""
    wide = [int("".join("0" + b for b in "{:08b}".format(n)), 2).to_bytes(2, "big")
            for n in range(256)]
    step = PHOTO_W // 8
    return [b"".join(wide[b] for b in bits[n:n + step])
            for n in range(0, step * PHOTO_H, step)]


# ---------- making the EPUB ----------

# Follows Amazon's Kindle Publishing Guidelines: body text keeps the reader's own
# font, size, line height and margins; paragraphs are separated by space, not
# indents; headings are left-aligned and stay with their text; sizes are in em.
CSS = """body{margin:0;padding:0}
h1,h2,h3{text-align:left;text-indent:0;page-break-after:avoid;break-after:avoid;
page-break-inside:avoid;break-inside:avoid;font-family:serif;font-weight:bold}
h1{font-size:1.5em;line-height:1.2;margin:0 0 .4em}
h2{font-size:1.2em;line-height:1.25;margin:1.5em 0 .5em}
h3{font-size:1.05em;line-height:1.25;margin:1.1em 0 .3em}
p{margin:0 0 .75em;text-indent:0}
ul,ol{margin:0 0 .75em;padding:0 0 0 1.2em}li{margin:0 0 .5em}
blockquote{margin:0 0 .75em 5%;font-style:italic}
pre{white-space:pre-wrap;font-size:.8em;margin:0 0 .75em}
.by{font-family:sans-serif;font-size:.8em;margin:0 0 1em}
.kick{font-size:.8em;margin:0 0 .6em}
.tag{background:#000;color:#fff;font-family:serif;font-weight:bold;
text-transform:uppercase;letter-spacing:.06em;padding:.15em .5em}
.alert{color:#a80e14;font-weight:bold}
.box{border:3px solid #000;margin:0 0 1em;padding:0 .6em .3em}
.box h2{background:#000;color:#fff;font-size:1em;border:0;margin:0 -.6em .6em;
padding:.3em .6em}.box h2 .tag{padding:0}
.tag a{color:#fff;text-decoration:none}
.pic{margin:0 0 1em;text-align:center;page-break-inside:avoid;break-inside:avoid}
.pic img{max-width:100%;height:auto}
.more{border-top:1px solid;margin:1.5em 0 0;padding:.6em 0 0;font-family:sans-serif;
font-size:.8em}
.intro{margin:0 0 1.2em}
.card{border-bottom:1px solid;margin:0 0 1em;padding:0 0 .3em}
.card h2{margin:0 0 .2em;font-size:1.05em}.card .by{margin:0 0 .5em}
.short a,.item a,.lead a{text-decoration:none;color:inherit}
.mast{margin:0;text-align:center}.mast img,.cover img{width:100%;height:auto}
.cover{text-align:center;margin:0}
.dateline{font-family:monospace;font-size:.9em;font-weight:bold;text-align:center;
border-bottom:3px solid;margin:.2em 0 .8em;padding-bottom:.5em}
.front{font-size:.85em}
.item{margin:0 0 .45em;line-height:1.3}.item .by{font-size:.8em}
.lead{border:5px double #000;padding:.6em;margin:0 0 1em}
.lead h3{font-size:1.6em;line-height:1.1;margin:0 0 .3em}
.lead p{margin:0}.lead .pic{margin:0 0 .6em}
.pedal{border:3px solid #000;padding:0 .6em .1em;margin:0 6%;page-break-inside:avoid;
break-inside:avoid}.pedal p{margin:0 0 .5em}
.pedal .knob{background:#000;color:#fff;margin:0 -.6em .5em;padding:.25em .6em;
font-weight:bold;text-transform:uppercase;letter-spacing:.06em}
.wire{text-align:center;margin:.1em 0;font-size:1.2em}
.form{border-collapse:collapse;width:100%;margin:0 0 1em}
.form th,.form td{border:2px solid #000;padding:.4em .5em;text-align:left;vertical-align:top}
.form th{width:32%;text-transform:uppercase;font-size:.8em;letter-spacing:.04em}
.jump{border-collapse:collapse;width:100%;margin:0 0 1em;page-break-inside:avoid;
break-inside:avoid}
.jump td{border:2px solid #000;width:50%;padding:.55em .5em;font-weight:bold;
font-size:.85em;text-align:left;vertical-align:middle}
.jump a,.bar a{text-decoration:none;color:inherit}
.bar{font-family:sans-serif;font-size:.8em;font-weight:bold;margin:0 0 1em;
padding:0 0 .5em;border-bottom:1px solid}
.end{text-align:center;font-family:monospace;margin:1.8em 0 0}
.end img{width:28%;height:auto}
nav ol{margin:0;padding-left:1.2em;list-style:none}nav li{margin:0 0 .3em}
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


def pic_tag(pics, url, about="Picture"):
    if url not in pics:
        return ""
    return '<div class="pic"><img src="%s" alt="%s"/></div>' % (
        pics[url][0], esc(about))


def jump(links):
    """A two-column grid of big links, for hopping between sections."""
    cells = ['<td><a href="%s">%s</a></td>' % (to, esc(label)) for label, to in links]
    if len(cells) % 2:
        cells.append("<td></td>")
    return '<table class="jump">%s</table>' % "".join(
        "<tr>%s%s</tr>" % tuple(cells[n:n + 2]) for n in range(0, len(cells), 2))


def boxed(parts):
    """Give every headed section of a page its own thick ruled box."""
    out, inside = [], False
    for x in parts:
        if x.startswith(("<h2", '<div class="end"')):
            if inside:
                out.append("</div>")
            inside = x.startswith("<h2")
            if inside:
                x = '<div class="box">' + x
        out.append(x)
    return "".join(out) + ("</div>" if inside else "")


def gist(it):
    """One plain sentence on a story, or '' when there isn't a useful one."""
    text = plain(it["summary"])
    if len(text) < 40 or text.startswith("Article URL"):
        text = next((x for t, x in it["blocks"] if t == "p" and len(x) > 40), "")
    text = re.sub(r"(\[?\u2026\]?|\.\.\.|Read more.*|Continue reading.*)$", "", text).strip()
    first = ""
    for part in re.split(r"(?<=[.!?])[\"\u201d']?\s+(?=[A-Z\"\u201c])", text):
        first = (first + " " + part).strip()
        if len(first) > 45:
            break
    if first.rstrip(".").lower() == it["title"].rstrip(".").lower():
        return ""
    return shorten(first, 190)


def tag(text):
    return '<span class="tag">%s</span>' % esc(text)


def story_page(it, pics, section=""):
    words = sum(len(x.split()) for t, x in it["blocks"] if t != "img")
    by = [it["source"], stamp(it["date"])]
    if words > 150:
        by.append("%d min read" % max(1, round(words / 230)))
    out = ['<p class="kick">%s</p>' % tag(section)] if section else []
    out.append('<h1>%s</h1><p class="by">%s</p>' % (
        esc(it["title"]), esc(" \u00b7 ".join(x for x in by if x))))
    items = []
    for t, x in it["blocks"] + [("end", "")]:
        if t == "li":
            items.append("<li>%s</li>" % esc(x))
            continue
        if items:  # keep neighbouring list items in one real list
            out.append("<ul>%s</ul>" % "".join(items))
            items = []
        if t == "img":
            out.append(pic_tag(pics, x, "Photo: " + shorten(it["title"], 90)))
        elif t != "end":
            t = {"h4": "h3", "blockquote": "blockquote"}.get(t, t)
            body = "<p>%s</p>" % esc(x) if t == "blockquote" else esc(x)
            out.append("<%s>%s</%s>" % (t, body, t))
    links = [("Original story", it["link"]), ("Comments", it["comments"])]
    links = ['<a href="%s">%s</a>' % (esc(u), n) for n, u in links
             if u.startswith("http")]
    out.append('<p class="more">%s%s</p>' % (
        "Only a summary was available. " if it["short"] else "",
        " \u00b7 ".join(links)))
    return page(it["title"], "".join(out))


def weather_page(weather):
    out = ['<p class="kick">%s</p><h1>The week\'s forecast</h1><p class="by">National '
           'Weather Service</p>' % tag(WX)]
    out += ["<p class=\"alert\">\u25a0 ALERT: %s</p>" % esc(a) for a in weather["alerts"]]
    for n, (name, text, detail) in enumerate(weather["lines"]):
        if n < 2 and detail:
            out.append("<h2>%s</h2>" % tag(name))
            out.append("<p>%s</p>" % esc(detail))
        else:
            if n == 2:
                out.append("<h2>%s</h2>" % tag("Coming up"))
            out.append("<p><b>%s:</b> %s</p>" % (esc(name), esc(text)))
    return page("The week's forecast", boxed(out))


def build_epub(path, name, now, sections, mails, held, problems,
               weather=None, pics=None, notes=None, tldr=True):
    pics = pics or {}
    title = "%s - %s %d, %d" % (name, now.strftime("%b"), now.day, now.year)
    files, toc = [], []          # (filename, xhtml), (label, file, children)
    branded, art = name == BRAND, []
    today = "%s %d, %d" % (now.strftime("%A, %B"), now.day, now.year)
    if branded:
        art = [("cover.png", make_cover(now)),
               ("mast.png", png_art(art_rows(ART_MAST, 1200), 1200)),
               ("icon.png", png_art(art_rows(ART_ICON, 480), 480))]
        front = ['<h1 class="mast"><img src="mast.png" alt="%s"/></h1>'
                 '<p class="dateline">%s</p>'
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

    if weather and not any(name == WX for name, _ in sections):
        sections = [(WX, [])] + sections

    count, lists, short = 0, 0, []
    marks, home, brief = [], {}, {}   # sections; where each page is listed

    def head(label, first, text=None):
        """Start a section on the front page and remember where it is."""
        marks.append((label, "sec%d" % len(marks), first))
        front.append('<h2 id="%s">%s</h2>' % (marks[-1][1], text or tag(label)))

    for section, items in sections:
        videos = [i for i in items if is_video(i)]
        items = [i for i in items if not is_video(i)]
        if videos:
            lists += 1
            fn = "v%03d.xhtml" % lists
            body = ['<p class="kick">%s</p><h1>New videos</h1>' % tag(section)]
            head(section, fn, '<span class="tag"><a href="%s">%s: new videos (%d)'
                 '</a></span>' % (fn, esc(section), len(videos)))
            home[fn] = marks[-1][1]
            for v in videos:
                about = v["blocks"][0][1]
                body.append('<div class="card"><h2>%s</h2><p class="by">%s</p>'
                            '%s%s<p class="by"><a href="%s">Watch on YouTube</a>'
                            '</p></div>' % (
                                esc(v["title"]),
                                esc(" \u00b7 ".join(x for x in (
                                    v["source"], stamp(v["date"])) if x)),
                                pic_tag(pics, v["image"], "Video: " + v["title"]),
                                "<p>%s</p>" % esc(about) if about else "",
                                esc(v["link"])))
                front.append('<p class="item"><b>%s</b>: %s</p>'
                             % (esc(v["source"]), esc(v["title"])))
            files.append((fn, page("New videos", "".join(body))))
            toc.append((section + ": new videos", fn, []))
        kids = []
        if section == WX and weather:
            files.append(("weather.xhtml", weather_page(weather)))
            kids.append(("Forecast", "weather.xhtml", []))
        if not items and not kids:
            continue
        if kids or items != [lead]:
            head(section, kids[0][1] if kids else "s%03d.xhtml" % (count + 1))
        else:
            marks.append((section, "f-s%03d" % (count + 1), "s%03d.xhtml" % (count + 1)))
        if kids:
            front += ['<p class="item alert">\u25a0 ALERT: %s</p>' % esc(a)
                      for a in weather["alerts"]]
            front += ['<p class="item"><b>%s</b>: %s</p>' % (esc(n), esc(t))
                      for n, t, _ in weather["lines"][:3]]
            home["weather.xhtml"] = brief["weather.xhtml"] = marks[-1][1]
            front.append('<p class="item"><a href="weather.xhtml">The week\'s forecast'
                         '</a> <span class="by">National Weather Service</span></p>')
        digest = []
        for it in items:
            count += 1
            fn = "s%03d.xhtml" % count
            home[fn], brief[fn] = "f-" + fn[:-6], marks[-1][1]
            files.append((fn, story_page(it, pics, section)))
            kids.append((shorten(it["title"], 60), fn, []))
            if len(digest) < 3:
                digest.append('<li id="t-%s"><a href="%s"><b>%s</b></a> %s</li>'
                              % (fn[:-6], fn, esc(it["title"]), esc(gist(it))))
                brief[fn] = "t-" + fn[:-6]
            if it is lead:
                front[front.index(None)] = (
                    '<div class="lead" id="f-%s">%s<h3><a href="%s">%s</a></h3><p>%s '
                    '<span class="by">%s</span></p></div>' % (
                        fn[:-6], pic_tag(pics, photo, "Photo: " + it["title"]), fn, esc(it["title"]),
                        esc(shorten(words, 180)), esc(it["source"])))
                continue
            front.append('<p class="item" id="f-%s"><a href="%s">%s</a> <span class="by">'
                         '%s</span></p>' % (fn[:-6], fn, esc(it["title"]), esc(it["source"])))
        toc.append((section, kids[0][1], kids))
        if digest:
            short.append('<h2 id="%s">%s</h2><ul>%s</ul><p class="by"><a href="front.xhtml'
                         '#%s">All %d stories</a> \u00b7 <a href="tldr.xhtml#top">Back to '
                         'sections</a></p>' % (marks[-1][1], tag(section), "".join(digest),
                                               marks[-1][1], len(items)))

    if mails or held:
        body = ["<h1>Your email</h1>"]
        head("Your email", "mail.xhtml", '<span class="tag"><a href="mail.xhtml">Your '
             'email (%d)</a></span>' % len(mails))
        home["mail.xhtml"] = marks[-1][1]
        for m in mails:
            body.append('<div class="card"><h2>%s</h2><p class="by">%s</p>'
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
    if problems:
        front.append("<h2>%s</h2>" % tag("Didn't load today") + "".join(
            '<p class="by">%s</p>' % esc(p) for p in problems))
    if branded:
        front.append('<div class="end"><img src="icon.png" alt="Sleepy TV"/>'
                     "<p>That's all of it. Go outside.</p></div>")
    # Right after the front page: the short version, then the simple version.
    openers = []
    notes = notes or {}
    if tldr and (short or notes.get("tldr")):
        openers.append(("TL;DR", "tldr.xhtml", (
            '<h1 id="top">TL;DR</h1><p class="by">The day in a few minutes. Tap a headline '
            'for the full story.</p>%s%s%s' % (
                notes.get("tldr", ""), jump([
                    (label, "tldr.xhtml#" + at) for label, at, _ in marks
                    if any('id="%s"' % at in x for x in short)]), boxed(short)))))
    layout = {"chain": signal_chain, "autopsy": autopsy}
    for key, _, label, intro in CLAUDE_PAGES:
        if notes.get(key):
            openers.append((label, key + ".xhtml", '<h1>%s</h1><p class="by">%s</p>%s' % (
                esc(label), esc(intro), layout.get(key, str)(notes[key]))))
    for n, (label, fn, body) in enumerate(openers):
        files.insert(n, (fn, page(label, '<div class="short">%s</div>' % body)))
        toc.insert(n, (label, fn, []))
    # Every page gets links back to the spot it was opened from, and onwards.
    have_brief = any(fn == "tldr.xhtml" for _, fn, _ in openers)
    listed = "".join(short)
    brief = {fn: at for fn, at in brief.items() if 'id="%s"' % at in listed}
    for n, (fn, text) in enumerate(files):
        back = [("Back to TL;DR", "tldr.xhtml" + ("#" + brief[fn] if fn in brief else ""))] \
            if have_brief and fn != "tldr.xhtml" else []
        back.append(("Front page", "front.xhtml" + ("#" + home[fn] if fn in home else "")))
        onward = [("\u2039 Previous", files[n - 1][0])] if n else []
        if n + 1 < len(files):
            onward.append(("Next \u203a", files[n + 1][0]))
        later = [(label, first) for label, _, first in marks
                 if first in [f for f, _ in files[n + 1:]]]
        if later and fn != "tldr.xhtml":
            onward.append(("Skip to %s \u203a" % later[0][0], later[0][1]))
        top = '<p class="bar">%s</p>' % " \u00b7 ".join(
            '<a href="%s">%s%s</a>' % (to, "\u2039 " if k == 0 else "", esc(label))
            for k, (label, to) in enumerate(back))
        text = text.replace("<body>", "<body>" + top, 1)
        at = text.rindex("</body>")
        files[n] = (fn, text[:at] + jump(back + onward) + text[at:])
    front.insert(1, jump([(label, "front.xhtml#" + at) for label, at, _ in marks]))
    if openers:
        front.insert(1, '<p class="item"><span class="tag">Start here</span> %s</p>'
                     % " \u00b7 ".join('<a href="%s"><b>%s</b></a>' % (fn, esc(label))
                                       for label, fn, _ in openers))
    files.insert(0, ("front.xhtml", page(title, '<div class="front">%s</div>' % boxed(front))))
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


def build_weekly(path, now, sections, kind="weekly", name="", photo=None):
    """A Sunday paper: one long front page, every section in its own box."""
    look = SUNDAY[kind]
    heading = look["title"] + (" of " + name if name else "")
    title = "%s - %s %d, %d" % (heading, now.strftime("%b"), now.day, now.year)
    start = now - dt.timedelta(days=6)
    span = "%s %d \u2013 %s %d, %d" % (start.strftime("%B"), start.day,
                                      now.strftime("%B"), now.day, now.year)
    art = [("cover.png", make_cover(now, look["cover"], name, photo)),
           ("mast.png", png_art(art_rows(look["mast"], 1200), 1200)),
           ("icon.png", png_art(art_rows(look["icon"], 480), 480))]
    if photo:
        art.append(("portrait.png", png_art(photo_rows(photo), PHOTO_W)))
    out = ['<h1 class="mast"><img src="mast.png" alt="%s"/></h1>'
           '<p class="dateline">%s%s</p>' % (
               esc(heading), esc("OF " + name.upper()) + "<br/>" if name else "",
               esc(span.upper()))]
    toc = [("Front page", "front.xhtml", [])]
    if len(sections) > 2:
        out.append(jump([(label or "The week", "front.xhtml#p%d" % n)
                         for n, (label, _) in enumerate(sections)]))
    for n, (label, body) in enumerate(sections):
        label = label or "The week"
        toc.append((label, "front.xhtml#p%d" % n, []))
        if "fact check" in label.lower():
            body = autopsy(body)
        if n == 0 and photo:
            body = ('<div class="pic"><img src="portrait.png" alt="Portrait of %s"/>'
                    '</div>' % esc(name or "our subject")) + body
        out.append('<div class="box" id="p%d"><h2>%s</h2>%s</div>' % (n, tag(label), body))
    out.append('<div class="end"><img src="icon.png" alt="%s"/><p>%s</p></div>'
               % (esc(look["title"]), esc(look["bye"])))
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


def claude_notes(cfg, now):
    """Today's pages from Claude as {setting: xhtml}, plus 'tldr'."""
    found = find_own(cfg, DAILY_SUBJECT, 1)
    if not found or not found[1] or now - found[1] > dt.timedelta(hours=16):
        return {}
    notes = {}
    for heading, body in tidy_sections(found[2]):
        name = heading.lower()
        if "tl;dr" in name:
            notes["tldr"] = body
        for key, words, _, _ in CLAUDE_PAGES:
            if words in name and cfg.get(key, True):
                notes[key] = body
    return notes


def labelled(body):
    """Split '<li><b>Label:</b> text</li>' lists out of a page body.

    Yields ('html', xhtml) and ('list', [(label, xhtml), ...]).
    """
    for piece in re.split(r"(<ul>.*?</ul>)", body, flags=re.S):
        rows = re.findall(r"<li>\s*<b>(.*?)</b>(.*?)</li>", piece, re.S)
        if piece.startswith("<ul>") and rows and len(rows) == piece.count("<li>"):
            yield "list", [(re.sub(r"[:\s]+$", "", re.sub(r"<[^>]+>", "", a)),
                            b.strip().lstrip(":").strip()) for a, b in rows]
        elif piece.strip():
            yield "html", piece


def signal_chain(body):
    """Each list item becomes a pedal, wired to the next one."""
    out = []
    for kind, part in labelled(body):
        if kind == "html":
            out.append(part)
            continue
        for n, (name, text) in enumerate(part):
            out.append('%s<div class="pedal"><p class="knob">%s</p><p>%s</p></div>' % (
                '<p class="wire">\u25bc</p>' if n else "", name, text))
    return "".join(out)


def autopsy(body):
    """Each list becomes a ruled form, label on the left."""
    out = []
    for kind, part in labelled(body):
        out.append(part if kind == "html" else '<table class="form">%s</table>' % "".join(
            "<tr><th>%s</th><td>%s</td></tr>" % row for row in part))
    return "".join(out)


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
    notes = {}
    if cfg.get("tldr", True) or any(cfg.get(p[0], True) for p in CLAUDE_PAGES):
        try:
            notes = claude_notes(cfg, now)
        except Exception as e:
            problems.append("Claude's pages: %s" % shorten(str(e), 120))
    pics = collect_pictures(sections) if cfg.get("pictures", True) else {}
    path = os.path.join(HOME, "news-%s.epub" % now.strftime("%Y-%m-%d-%H%M"))
    title, count = build_epub(path, cfg["name"], now, sections, mails, held, problems,
                              weather, pics, notes, cfg.get("tldr", True))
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
    """Send each Sunday paper that is waiting, once."""
    cfg = load(CONFIG, None)
    if cfg is None:
        sys.exit("Not set up yet. Run: python3 kindle-news.py setup")
    now = dt.datetime.now().astimezone()
    if scheduled and paused_until(cfg, now):
        return
    failed = None
    for kind, look in SUNDAY.items():
        if scheduled and not cfg.get(kind, True):
            continue
        try:
            send_sunday(cfg, kind, look, now, scheduled, again)
        except Exception as e:  # one bad paper shouldn't stop the other
            failed = e
            print("  problem - %s: %s" % (look["title"], shorten(str(e), 160)))
    if failed is not None:
        raise failed


def send_sunday(cfg, kind, look, now, scheduled, again):
    found, sent = find_own(cfg, look["subject"], 7), load(WEEKLY, {})
    if not found or (not again and sent.get(look["memo"]) == found[0]):
        print("  no new %s waiting." % look["title"])
        return
    key, date, source, subject = found
    if scheduled and date and not brief_ready(cfg, date, now):
        print("  %s is waiting for its delivery day." % look["title"])
        return
    skip = {s.lower() for s in cfg.get("weekly_skip", [])} if kind == "weekly" else set()
    sections = [s for s in tidy_sections(source) if "bible" not in s[0].lower()]
    sections = [s for s in sections if s[0].lower() not in skip] or sections
    if not sections:
        print("  the %s email was empty, so nothing sent." % look["title"])
        return
    name, photo = "", None
    if kind == "life":
        parts = subject.split(" - ")
        name = parts[1].strip() if len(parts) > 2 else ""
        ids = photo_ids()
        if ids:  # a different portrait each week
            photo = read_photo(ids[now.isocalendar()[1] % len(ids)])
    path = os.path.join(HOME, kind + ".epub")
    title = build_weekly(path, (date or now).astimezone(), sections, kind, name, photo)
    os.chmod(path, 0o600)
    send(cfg, path, title)
    sent[look["memo"]] = key
    save(WEEKLY, sent)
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

PANEL_CSS = """*{box-sizing:border-box;border-radius:0}
body{margin:0;background:#0a0909;color:#0a0909;font:17px/1.4 "Courier New",monospace}
main{max-width:640px;margin:0 auto;background:#e9e2d1;min-height:100vh;padding-bottom:2em}
main>img{display:block;width:100%}form,.pad{padding:0 14px}
h1,h2,.tag,.big,button,summary{font-family:"Times New Roman",Times,serif;font-weight:bold}
section{border:5px solid #0a0909;margin:18px 0 0;padding:0 12px 8px}
h2{margin:0 -12px 6px;background:#0a0909;color:#e9e2d1;padding:8px 12px 9px;font-size:1.5em;
line-height:1;overflow:hidden}
.tag{display:inline-block;text-transform:uppercase;letter-spacing:.02em;
transform:scaleY(1.35);transform-origin:50% 55%}
label.row{display:flex;justify-content:space-between;align-items:center;gap:14px;
min-height:50px;border-bottom:2px solid #0a0909;padding:6px 0;cursor:pointer}
label.row:last-of-type{border-bottom:0}label.row small,.note{font-size:.82em}
label.row span{flex:1}.note{margin:.5em 0}
input,select,button{font:inherit;color:#0a0909}
select,input[type=time],input[type=number],input[type=text],input[type=url],
input[type=password]{border:3px solid #0a0909;background:#e9e2d1;padding:8px;
min-height:46px;max-width:100%;appearance:none;-webkit-appearance:none}
input[type=number]{width:3.6em}.wide{width:100%;margin:.3em 0}
input.sw{appearance:none;-webkit-appearance:none;width:58px;height:34px;flex:none;margin:0;
border:4px solid #0a0909;background:#e9e2d1;position:relative;cursor:pointer}
input.sw:before{content:"";position:absolute;left:3px;top:3px;width:20px;height:20px;
background:#0a0909}input.sw:checked{background:#0a0909}
input.sw:checked:before{left:27px;background:#e9e2d1}
input[type=radio],.days input{appearance:none;-webkit-appearance:none;width:26px;height:26px;
border:4px solid #0a0909;background:#e9e2d1;flex:none;margin:0;vertical-align:-7px}
input[type=radio]:checked,.days input:checked{background:#0a0909;
box-shadow:inset 0 0 0 4px #e9e2d1}
.days{display:flex;flex-wrap:wrap;border:3px solid #0a0909;margin:10px 0}
.days label{flex:1 0 24%;padding:10px 8px;cursor:pointer;min-height:48px;
outline:1.5px solid #0a0909}
button{border:4px solid #0a0909;background:#e9e2d1;padding:12px 14px;min-height:50px;
cursor:pointer;margin:6px 6px 6px 0;text-transform:uppercase}
button.go{background:#0a0909;color:#e9e2d1;width:100%;font-size:1.2em;margin:14px 0 0}
:focus-visible{outline:4px dashed #0a0909;outline-offset:3px}
button.go:focus-visible,h2 :focus-visible{outline-color:#0a0909}
.msg{background:#0a0909;color:#e9e2d1;padding:14px;margin:0;font-weight:bold}
.msg.bad{background:#a80e14}.rec{color:#a80e14;font-weight:bold;float:right}
.status p{margin:.3em 0}.big{font-size:1.7em;line-height:1.05}
pre{white-space:pre-wrap;overflow-wrap:anywhere;font-size:.75em;border:3px solid;padding:10px}
canvas{width:100%;border:4px solid #0a0909;margin:8px 0;image-rendering:pixelated}
input[type=range]{flex:1.4;accent-color:#0a0909;min-height:44px;min-width:0}
input[type=file]{border:3px solid #0a0909;padding:12px}[hidden]{display:none}
.shots{display:flex;flex-wrap:wrap;gap:10px}.shots form{padding:0;width:calc(50% - 5px)}
.shots img{width:100%;border:4px solid #0a0909;display:block}
summary{cursor:pointer;min-height:46px;padding:12px 0;text-transform:uppercase}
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
        good = message in MESSAGES.values()
        out.append('<p class="msg%s" role="status">%s</p>'
                   % ("" if good else " bad", esc(message)))
    live = coming and not until
    out.append('<div class="pad"><section class="status">%s<p class="big">%s</p>'
               '<p>Last sent: %s</p></section></div>' % (
                   '<span class="rec">\u25a0 REC</span>' if live else "",
                   esc(head), esc(last)))
    out.append('<form method="post" action="/save"><section><h2>%s</h2>' % tag("Too much?"))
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
    out.append("</section><section><h2>%s</h2>" % tag("Daily paper"))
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
    out.append(switch("tldr", "TL;DR page", cfg.get("tldr", True)))
    for key, _, label, _ in CLAUDE_PAGES:
        out.append(switch(key, label, cfg.get(key, True), "Written by Claude"))
    out.append(switch("include_email", "Email previews", cfg.get("include_email", True)))
    out.append(switch("pictures", "Pictures", cfg.get("pictures", True)))
    out.append(switch("weather", "Weather", bool(cfg.get("weather", WEATHER))))
    out.append("</section><section><h2>%s</h2>" % tag("Sunday papers"))
    out.append(switch("weekly", "Send the Weekly Brief", cfg.get("weekly", True)))
    out.append(switch("life", "Send The Life and Times", cfg.get("life", True),
                      "Arrives alongside it"))
    out.append('<label class="row"><span>Deliver on</span><select name="weekly_day">%s'
               '</select></label>' % "".join(option(n, d, cfg.get("weekly_day", 0))
                                             for n, d in enumerate(DAYS)))
    out.append('<label class="row"><span>From</span><select name="weekly_hour">%s'
               '</select></label>' % "".join(option(h, clock(h), cfg.get("weekly_hour", 18))
                                             for h in range(5, 23)))
    out.append('<p class="note">Claude writes them on Sundays before 6 PM. Pick an '
               'earlier Sunday time and they go out as soon as they are ready.</p><p><b>Weekly Brief sections</b></p>')
    for s in BRIEF_SECTIONS:
        out.append(switch("sec:" + s, s, s not in skip))
    out.append('</section><button class="go">Save settings</button></form>')

    out.append('<form method="post" action="/send"><section><h2>%s</h2>'
               '<button name="what" value="run">Send what\'s new</button>'
               '<button name="what" value="full">Send a full issue</button>'
               '<button name="what" value="weekly">Send the latest Sunday papers</button>'
               '<p class="note">These work even while paused.</p></section></form>' % tag("Send now"))

    out.append(PHOTO_FORM % (tag("Portraits"), "".join(
        '<form method="post" action="/photodel"><img src="/photo/%s.png" alt="Saved '
        'portrait"><button name="id" value="%s">Remove</button></form>' % (i, i)
        for i in photo_ids())))
    out.append('<form method="post" action="/feeds"><section><h2>%s</h2>' % tag("Sources"))
    for on, section, name, url, limit in feed_rows():
        i = feed_id(url)
        out.append('<label class="row"><span>%s<br><small>%s</small></span>'
                   '<input type="number" name="max:%s" value="%d" min="1" max="30" '
                   'aria-label="Most stories from %s"><input type="checkbox" class="sw" '
                   'name="on:%s" value="1"%s></label>' % (
                       esc(name), esc(section), i, limit, esc(name), i,
                       " checked" if on else ""))
    out.append('<p class="note">The number is the most stories you get from that source.'
               '</p></section><button class="go">Save sources</button></form>')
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


PHOTO_FORM = """<div class="pad"><section id="portraits"><h2>%s</h2>
<p class="note">For the cover of The Life and Times. Photos are dithered in your browser,
then kept on this Pi. With more than one, they take turns.</p>
<input class="wide" type="file" id="pic" accept="image/*" aria-label="Choose a photo">
<div id="tune" hidden><canvas id="cv" width="520" height="560"></canvas>
<label class="row"><span>Light</span><input type="range" id="lt" min="-60" max="60" value="0"></label>
<label class="row"><span>Zoom</span><input type="range" id="zm" min="100" max="400" value="100"></label>
<label class="row"><span>Left, right</span><input type="range" id="px" min="0" max="100" value="50"></label>
<label class="row"><span>Up, down</span><input type="range" id="py" min="0" max="100" value="40"></label>
<label class="row"><span>Fine dots</span><input type="checkbox" class="sw" id="fn"></label>
<form method="post" action="/photo" style="padding:0"><input type="hidden" name="bits" id="bits">
<button class="go">Hang this portrait</button></form></div>
<div class="shots">%s</div></section></div>
<script nonce="@NONCE@">
(function(){
var $=function(i){return document.getElementById(i)},W=520,H=560,im=null,
B=[0,8,2,10,12,4,14,6,3,11,1,9,15,7,13,5];
function draw(){
 if(!im)return;
 var k=$("fn").checked?2:4,w=W/k,h=H/k,c=document.createElement("canvas");c.width=w;c.height=h;
 var x=c.getContext("2d"),s=Math.min(im.width/W,im.height/H)*100/$("zm").value,sw=W*s,sh=H*s;
 x.imageSmoothingQuality="high";
 x.fillStyle="#fff";x.fillRect(0,0,w,h);
 x.drawImage(im,(im.width-sw)*$("px").value/100,(im.height-sh)*$("py").value/100,sw,sh,0,0,w,h);
 var d=x.getImageData(0,0,w,h).data,g=[],i,j;
 for(i=0;i<w*h;i++)g[i]=.299*d[4*i]+.587*d[4*i+1]+.114*d[4*i+2];
 var o=g.slice().sort(function(a,b){return a-b}),lo=o[Math.floor(o.length*.03)],hi=o[Math.floor(o.length*.97)];
 if(hi-lo<1)hi=lo+1;
 var on=[];
 for(j=0;j<h;j++)for(i=0;i<w;i++){
  var v=(g[j*w+i]-lo)/(hi-lo);
  v=Math.max(0,Math.min(1,v+$("lt").value/150));
  v=v<.5?2*v*v*.35+v*.65:1-(2*(1-v)*(1-v)*.35+(1-v)*.65);
  on[j*w+i]=v>(B[(j%%4)*4+i%%4]+.5)/16;
 }
 var q=$("cv").getContext("2d"),bytes=new Uint8Array(W/8*H);
 q.fillStyle="#0a0909";q.fillRect(0,0,W,H);q.fillStyle="#e9e2d1";
 for(j=0;j<H;j++)for(i=0;i<W;i++)if(on[(j/k|0)*w+(i/k|0)])bytes[j*W/8+(i>>3)]|=128>>(i&7);
 for(j=0;j<h;j++)for(i=0;i<w;i++)if(on[j*w+i])q.fillRect(i*k,j*k,k,k);
 var t="";for(i=0;i<bytes.length;i++)t+=String.fromCharCode(bytes[i]);
 $("bits").value=btoa(t);
}
$("pic").addEventListener("change",function(){
 var f=this.files[0];if(!f)return;
 var u=URL.createObjectURL(f),n=new Image();
 n.onload=function(){im=n;$("tune").hidden=false;draw();URL.revokeObjectURL(u)};
 n.onerror=function(){alert("That photo won't open here. Try a JPEG or PNG.")};
 n.src=u;
});
["lt","zm","px","py","fn"].forEach(function(i){$(i).addEventListener("input",draw)});
})();
</script>"""


def login_page(message=""):
    return ('<img src="/mast.png" alt="Last Night\'s Internet">%s<form method="post" '
            'action="/login"><section><h2>%s</h2><input class="wide" type="password" name="pin" '
            'inputmode="numeric" autocomplete="current-password" aria-label="PIN" '
            'placeholder="PIN" autofocus required><button class="go">Let me in</button>'
            '<p class="note">Forgot it? Run <b>python3 ~/kindle-news.py web</b> on the '
            'Pi.</p></section></form>' % (
                '<p class="msg bad" role="alert">%s</p>' % esc(message) if message else "",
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
    for key in ["daily", "tldr", "include_email", "pictures", "weekly", "life"] + [
            page[0] for page in CLAUDE_PAGES]:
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
        nonce = secrets.token_urlsafe(16)
        if isinstance(body, str):
            body = ('<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><meta '
                    'name="viewport" content="width=device-width,initial-scale=1">'
                    '<title>Last Night\'s Internet</title><link rel="icon" '
                    'href="/icon.png"><style>%s</style></head><body><main>%s</main>'
                    '</body></html>' % (PANEL_CSS, body.replace("@NONCE@", nonce, 1))).encode("utf-8")
        self.send_response(code)
        for k, v in (("Content-Type", kind), ("Content-Length", str(len(body))),
                     ("X-Frame-Options", "DENY"), ("Referrer-Policy", "same-origin"),
                     ("X-Content-Type-Options", "nosniff"),
                     ("Content-Security-Policy", "default-src 'none'; img-src 'self' blob:; "
                      "script-src 'nonce-" + nonce + "'; "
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
                              "/icon.png": (ART_ICON, 480)}[path]
                self.images[path] = png_art(art_rows(art, width), width)
            return self.reply(self.images[path], kind="image/png")
        cfg = load(CONFIG, {})
        photo = re.match(r"^/photo/(\d+)\.png$", path)
        if photo and self.signed_in(cfg) and photo.group(1) in photo_ids():
            return self.reply(png_art(photo_rows(read_photo(photo.group(1))), PHOTO_W),
                              kind="image/png", extra=(("Cache-Control", "no-store"),))
        if path != "/":
            return self.reply("<p class='pad'>Nothing here.</p>", 404)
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
            if self.path == "/photo":
                try:
                    bits = base64.b64decode(one("bits"), validate=True)
                except ValueError:
                    bits = b""
                if len(bits) != PHOTO_W * PHOTO_H // 8 or len(photo_ids()) >= 24:
                    return self.reply(panel_page(cfg, "That photo didn't come through."))
                os.makedirs(PHOTOS, mode=0o700, exist_ok=True)
                with open(os.path.join(PHOTOS, "%d.bin" % (time.time() * 1000)), "wb") as f:
                    f.write(bits)
                return self.go_home("photo")
            if self.path == "/photodel":
                if one("id") in photo_ids():
                    os.remove(os.path.join(PHOTOS, one("id") + ".bin"))
                return self.go_home("nophoto")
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
    "weekly": "Sending the latest Sunday papers, if there are any from this week.",
    "photo": "Portrait hung. Very handsome.", "nophoto": "Portrait taken down."}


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


# ---------- artwork (3 colors, 2 bits a pixel, packed) ----------

ART_COVER = (
    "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"
    "fhH83n5vv7ffW9vb/wFR0uVn"
)
ART_MAST = (
    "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"
)
ART_ICON = (
    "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"
)
ART_WCOVER = (
    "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"
    "Hp//+D/qs3Fx"
)
ART_WMAST = (
    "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"
)
ART_WICON = (
    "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"
)
ART_GLYPHS = (
    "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"
    "PvLaVvIS/u//AYjNDHo="
)
ART_LCOVER = (
    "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"
)
ART_LMAST = (
    "eNrtncuuKzmupqWCOcmRDxCa9KjH9RQKoDyXAel98lESDTSQvZ+yQ3dSohQK22vl3lm5zq6T62KHHZ8liqLIn0Is"
    "fBnxwpf5wDVe+Nqmf5W6/ebTX/+wil/w6RsyJy9jPk/g2tfrQ+ofVn/dF4hf9+uMonL8F7iVr/NHGffVX1Z9yyXs"
    "wcqsoTCXOX4Rtu6+9u67/fQi+9rD/mH1OquPzgfziWn79nRbeth+9bX/YfUaKxjcNbif/Wu/bOL364T/YfUiq9UZ"
    "Bi/zg49OSqvcl3gfg+v+w+ptVm/POvvtzubnwbGsbLMxgU8HHuDzQYx2c+JvImwbQdvyDz2g/LL/TdnYxB/dgzwx"
    "X7Cyqu/b/JobOecKBWn8P3EP/5/+Ev8mPoA8xnaPqU9U/7C6xuru7MsBl78a7Naw2ggWykru5oQew/Pvzsoik4XM"
    "zj6yV5PfoF/29mrx/mFiss1fEdLCc3DASi+z2jVldVz7H1Zvs1pZ9M307/D9BxCY1XFLxz+pVRPTDM9S9Df9j80v"
    "/bXjL/9h9Qqrv9xVMGuh7+18Dg5uWQ3gjFlt5Pd/S1aWdd3Tb6xFD9PYXvVWbjtdB4WBn+Io9mXbrmestB3ZdnZF"
    "iA+7if9mVnEz/CarlznB8u/NF7Oae+DxwfnL+/N63W//b2Mlm5Dc66xWPIRXyZnvmYPxBtXgrm9tnEuL/2ZWM3v1"
    "6GOCemKv6i/HfrsCfNf+f8Y0NwzmO6y7dK+y8gZZb/SX7sEFPF9hFb5R5ALHL83xsPBbrfz7iXd9fBce7W9lS56I"
    "9j6Rcj4M1HlH6ONQ3UfjrUYZiv6dqvzs44WNFfUPww9glRXBI2tw+CqrNuSu/dCRgVX5ksdvw0tY6ReRMILTC/pZ"
    "nQLf/neajKXjwXnhCWC63JODsvE3LP1fj/+FDwfc8zgOseEtHn/ctgP0cSfOhIuEt695e6V5L10hNuiezYK3T+xV"
    "O4+feTpDO7vDf/PDTWYMpnwbbAJlZdP1jUJjtv+EAuXjBe/QngtAuOyTHkZYdY1VQ6q8vl5mdYOWFT5p15JlFQYJ"
    "YhWmqkQ3Q99RuFnuTz2ruJIzrPAb29NxqOljfePdn4druJwqu30Rq/LzMQ+hsooTzPCslAW3xmp0Npeen68zZ5WM"
    "jKTroB+Id8EmoAUTOzn9aeyVGpwKUlbaX7QeAsLxZO5gECgQA8zCE62zs82AY0/S/bFcfH2Vfr1jU3OwagN0vc/A"
    "TMD6cTEbxnVW5faOadFOn0pPB4PhigXbHc9KIuKGrGQW0bHtSMOs4gW0e4sVG7yAcJ0rrIC+v2IxNGZjmolTXyyM"
    "D/+tVswcDJ+F6SHSVcU0n0Rwh1T+iyzj1qi8VDRzsPPAkRMuW1QbgRUfHMzZxl1HdawOlLIMJ1PWiHb2UM8k3QWk"
    "Nw5zVob9XLEHnT4zE81xYVWZIsLrrLoZuNFZeJWVrRy0uGV8fjA20ye5FRq/FqS3K02w9O1uB9IaqYes0Dg7Hprc"
    "WZlfWBbnxZI7XGQFzMdXuMjMarAZ5FgZzCp9G/czio6VuPIVG6EwK3E4Rwwr5fjxVl7R0kdKTNJiVtTOcKwYJ9w5"
    "Z8Zx1uD6jp32ZK8MZuUfaDIrk1eI/m7iOlvgxHet6ttl56AZszIMKzLfLfcuZPUBTlkNhhUxZpTVNmcVvim3ZBLu"
    "OucaVpJ8wof7Qv48YGVXWVly8UpNba+wGgwr/I7tKSs8Bw16q2ismcaQFv+NjKsb2hQDY5dmrPq51XwwdRtm1W0T"
    "3bxqWbVOuHSjk72tXmvitDf7Qcgvp6oJlhNWxlDrjFlJhhWY1rtaZSXpp2hfYKUGrlVlFYbKBVZ4jdP5+7ivDE4g"
    "ZYVs9/FcsIru3zWwREyJpeSrAWfbrRqzYt7FCSs5REXe8gVWtmcFhRVd7tUjPzqzoqNcDVnpBVbehiLrJ5ZYNXMs"
    "2hkd/XBYYHU85sEnPARnvonJmD6mI4kbqIm90uR1TMeK23ax71k2ztux0Q7hMfRMzbIqJlbuA1Zpz+JW8qbSUvgy"
    "KzFhRe2VqRFM/oOUl1gBjci9xwpOFsH6+S6xMokKNKwUZkXXwd3gN20NZiXfYtUumKpaT/Iu0qjfwnf7U4vBsZdy"
    "bi1mb9g0v+PfNmWlCSvXsbLHJlsTD1pTVoOdjB4ERboNFGFl+Fm8xkouDauAdIkVGglkvsnCyrSsHg5ttvThmloa"
    "CL3KCnv9itxeYiVj5EfXpR7v3vfBVm7mMHRuw9OMNpVyhZXmWbW7jeOHOSu1zOoZQjcDVg6zUjjS8dC8vZJnlh37"
    "awN7tcQKsM8wZeXKa3oXSl1hFcMu5S8meCBk6TC8xQPEis+JVWF7osXSFxDglFUzB9GnbIuryQSLyt1RVhpFOw28"
    "weoeAo5DVv0f5qzYXTMLkG43Vlm5hhUsjCvy4musDDOS+w8mG00RD9NsnTpA/HY+6ZF1GCQf8cCWLbjrsmwSP8zK"
    "TFnBMivoWSUXsGUlF1ipAZQBQvMGK4v2IVaMPvpwymmmeQgwCl/xrIBhBXtzCUliMvxujrXs5KOW2Me2g/RRzArm"
    "4+rJscIe9P4Gq2anGH0DZlXtWAnEqjmCKYkxHCs6xhEr4NJmbM/Kcqxkse2PdteKoygP/yOMWIXwzQqrOqMluUPF"
    "752razJmxQ4r5fr4kNR4m/4KK4F9hikr4W7kk7vMClsNS1mB4Y1+SbqZsdKjF6QUI6uCYcTKEFZqyOo2WtTU3r40"
    "DOagEcP9IH4kDkJvzbg6HOmjPlK2rHwZV97mbMXx5j+dcOPcn7a89+xOgjArOWClllhh0694VvICK5RNoxCrklHh"
    "WaX3dcrKsqw0ttCUlZmywmtNPpvgWJW0sXZCUVZ64jPYwRk5ZYUONxyag/idQTgGa1j1W0J2CqY5NPtbx2pTKH7V"
    "2Cs9sVc9K4F+DIPgCqt276IsOjRbZsWmpo+moCEROy6bsj0JoqwMZ2mNY28UaGoCYRVPry1yOIGNtAzjV8exR72a"
    "raxky4rMwREr3ZeuJJsErEVIL9CyonHR66xsneYdK/MGq6etP/as7Dorn6XFsCrpPgOLcMoKn2ajoWtH0Vv88x0f"
    "4Q+CkLDAyjSxvi29vhyystRvV7r1o3gfZcJK8imRNL+dZyVWWJHnDFjJoX/VsPI/AiRW0acdsoI5q1Fymo1DY5S6"
    "Zk9ZiQus1IwVX7Oywip9aId3UraArntnFgfWRMOKTLbBsWC4dvjfzin23eLEjleT11m5r2TV7BTMEY9WopwuDR7X"
    "sWqy8o6btsC/nI9OhFCBYlkF099lnHaszOgc74RV5WBGI3tyjtOeTfhcEJ2uIoesrJiy8qZW8WcSKibH6/RBbG3m"
    "mv97l0X5MVZAWJk3WSm/c1YMK0XG1SmrUX7oGSs/HM9ZcdEkllXjMwBJvDWkdMlcZ2Wlc+M5qPs/VL9dGiYaz89B"
    "01yDnN12KZRfxEqzrNbPB8GEM/8zVvqMlRqO8BNWKhyqrrC6t/dkShBjtIWDmKWue6NLRjac2nZTWanGLG2YldQL"
    "rEbnNzLW+4xZQawuQlfzr/cqK9myMlDTj4anuqustDfuqqkKO2PVVWnJ0cm8pPaKNa3N1UasxnNwwgqVAI1ZrfkM"
    "PlTsF8K+go5mhp2xgtHJ/ISVLBua9mpj/8o4Pb3RF1jBMqsj6+V5xO97Z+0aq+ERavWvRqzgnBUUDG+wAscX9WJW"
    "cMYKJUCTx+3lcc4J3m9XZ1MQ+e3jR7iuTGzIyr3DSs9Y6Z6VZFnZfvMbWVkmYYJhBeMshvl+MI3JESsz9RlNzwpY"
    "X3S6DrbXhcJM5jrYkhRp86necXo6+MROWalxIhGJM2wDr+FlVjCPM1B7pZfiDBNWoYbOplN5fgcvHbfHkcjTnmR8"
    "nLOCVBrQsXLneZ1rrE68mpM4Q3maPwJJ6VTODeIM4Oxold8mwSmSJ0gWSnSgKkPt7QVW4kVWwwweWGYFvpxzN316"
    "MRpX7owVTHL5uHh7w0oNWNkPsbLTYo4RK9OzMjkHg54aozWgnvvJ7JrupskR1ZM8K5vGzvgh9k5Pha6yOt7m/YQV"
    "vMCq3Sn6LOTdTlmpM1Zylk4rQxgepg+x6k1WvlwpnYSwrIAkc5sBK2g1hdszL2/oXVTGcGxMpkufCvtBibaEMMt7"
    "jFN7XvnVJqCyrOSEVVMt3tor+RDuI6xcyNXVbW1dKV8FhpWNCqJB7mPqMQzyGfpj/NtbrEynPN3U9MKwAHti26HP"
    "Q/blP7bbmBoinzGy7YHVPEdUxcJuM80dpSdoLCsYn02cshqHqF5gZWJGiR5pOcxYyXn2P0RWel4Z8CIrVroBxqzg"
    "MitDawG8I+4aVtINPxLqtyvsMchhdNFOmy81C+lsDuq/kpVfCY+Q2PNlVuhG5TjzecqqcdBY7Wg5PptouwbYEp1b"
    "mINc/MpQh6SyMl5URbXZoUustpheIcRJ7c35Q+wpK7HOynyUVbVXh0yI6qrmz1gl+dDDb/cpH/Y87V+Lsxq5Vf/K"
    "kIlUJFGoLmC7TMIFVjD2GfSx0kXNhBkrM7DtR+3DYrGSOCll0m+wMmFfC0X9qmXF1ARMMtIm/tVxlhlZKSYuapmX"
    "6Vjp91lRg3XCavK7gd8uzlnBQq7a4e3amKVGJ9NOeq909qrucZwTn+v3cZWVWt07yxNWdo0VWK6MeSeaRWLISl5q"
    "dbBmsGas9BVWcoGVbH0aM2a1x0AAKqZs3oUas9qkAfcReU5isN5l5RgOxzNfZIVeTGWnWQ1YgWNiyCIvhR8xV8Rg"
    "jfRFv4IVcL4ylHzhlhUSbjKyNvvBsT4zYqUtXDZXvAA6mspfw0p9itUtfbQ8KzVlZT/TU3bCCs5YmYW4KIzmoDjL"
    "F6VJTbEqCYzhSy9qRarukjyl+5CasHLNIPscq3Q2Yd44m8is9sRKPk0jJuRyjeqYFXyOlR6xEuus1IyVePMcB42r"
    "NES27l1IzraHihQ1DbW/7I2ur4N8Xp9h86/M/QOsZIpKjlkxPoPIBc7iU+rdVSrZDWMyZomV4+LDc1YoH8CMPh2v"
    "vSNMYLWFSiXuEzKuP22ICfz7ZzxR5I2qF1i5ESuJWME8X3SZlYqsRMfKDvL6KquPCcWnFxmyippDJ7kfqs0cxlps"
    "5mLdRMsKgliNqgV2S6x06QjAJ7Xrlw3WUWo36AvwLiv5EVY5B3LrrzGsBUisBknt+mWDRViZU92XS6ws3wDtGqvc"
    "YurOs9qGrOTnzFUyWERf1LBHzOc1JobjIB88K7lcGw5YcaUJ5DqVV0bH91CAh/tgXwsf8mB7KJgzVmaZlbjMypCz"
    "VKsYVjIqcw5qAfRycPjCnPRJwxNWkmMFc1Z42ElnX/GvDLnawerOsqpKgnbIakUVLB7ULjyyYXWbKu4iVrplBRyr"
    "rGlpFljJga5aKfzcRj4rGDwyUEXXublSTMweXWxrts+0L8A5K7XCylHdEnO9fjANpdpHQsDQvx+wOjPtXd8BM2fl"
    "OM3MF1jxCsYLvmibhwyoJim2hdDJ+5ft1MkYb4adg3Ju2iXfH2dsvA7jvp2yMi+w0qRwGsa7PqAjv2NlDjG4ISuT"
    "mzGj/1ZWU9M+6MNuxqz8UrHN94Nn5zgwY6WRWkCbnkvvRGpe2/BIZWi6aKQy0wOWMsToQ6MKNzHYcty4fuqN2q9j"
    "BZpR3+FZgR7pQLYb4MrKTVlNzJVyY1bDiTtntRSTWWCVHSBjJvuBIaskYrcxPoOdsRrH+Qbz7wyWSrWEr8ev5MS2"
    "A3WAjBlr0N0nrFzvnpPHWSz3JPmywjOrfp6FESL+r7Byc1YWsYKuxxnHSrOebmEVkoVHuweLV11ZS5rWRhVDb7R8"
    "21NW4mVWMrJqX5thJRdYKU0vkZfZIolFWA3MlRxYcrlg4VOmhFtnpRZYmbbwbMIKsOtgVJt/5bM++MHRbG46Vmac"
    "SsGMn02RlkWaT7L9BKviETE6YHCBle1Z7UP1xt1i7005co4DA9XQ0eDZwl/32dCCq6zshFU/iYBjBVxN1D29IunJ"
    "4IUNYciKKs1tiqpqYgVgDpU5M2XdTkfG3grrOdvtuAIu1kfqELsEc65+LOtamYaVT/5+ju5qxiq9xW2Ukni+RNqe"
    "lZ2ygqmeTJl047yOwKpROcM7GbrPjb3DyuMV6b0zZ1UkL1w4yu/75K45nEPnQWoxYQUcK/gYKy1Y6WdFWTm1yMoR"
    "VqMF5WwjQ/sGGsrqKHkZ2asnG2cKetLIb7dqPAcN5MypeQ0nkTNGf4miB7sYTCdi2xGrdEGpeVRmLai1M3GDx5us"
    "gM9Vu8RKJ7202DpHs6vLNtLeIbO4sNJUsXdhUDXvb2dW9MKqzfPhY3LhZm7owoo/S+36tNSnQPsY0FkDzGfi5Q3d"
    "pGqAH5lbZYWdsg3bKjOpBUApSzufD1789hdZuTkrucYqO9sdq8caK0VZ4SdtMBxUdNFDDel3zsD7sTvY4wzqvHbC"
    "Cl5g1T9Gi+xIShwFhFh2N9cCBjJ6ZUq5tVL3K6BZdk3RrNUkjnyFVVDxNbex9g7DSp/5V/m+pHW6ZSWGSuL0I3eW"
    "sKoRTuBpyJM4n2Rghdpnt87KC7jrkzwZ2yhPwpiVIVtno7RqzlItrLAKMg5bYQVUq/usVsa58ZEVdbwvsdpAnLMy"
    "jes0UfeI5du55D1kxjg9caMG66CjrKpTplhSwxgW779W5S5zhVXo8oq0aJ9dh1OGlZizklmLKDZmBTOJWvCsZJEh"
    "lamheRMunm6i7anxN23641L9YJgkWLc3vtJ4DroRqzoHYc7KXmZVglfAooJu6qlhVLRtDHypFkDQF7+DFSh1GJjy"
    "NSOGLw9pXmuHdbqvsRKIVZAIqDscxfpUfbw9tQKcPdqUfOQL9Tjht/+prI7/Uy0rK5jOgFxoNQavrNyLtLfoWbmL"
    "rOxxjKqHqLnC2nmZtsMJ4ppjxQfuvCzco7YR7sSGMyszbDwdbwGIxB9iJbEe8jIr2LHPAI/aaNn1ATvFnEZMTyck"
    "0n2Zs7JdcJCwiiIN+jIri4Qxq1+wxkqesIpP4WLBij0WNO28bJxWXduDm+EchO5WH4GsRA4zYgX88aGYHm/4hoxV"
    "Bn0/2s6Z3rJt00wLIP039xiiV/uw7VrvVwW9yeOfHMUi/O+2MSvJsTrW92N/S1jBmJV0S6xQbotvQm7PWKXEJsvk"
    "OQVW4Q20vfVGDmg2WJGVUQMlEBXa/jorZrm1plPLhyMdsOibNA086AuxnxFlFeMwdZd7ZDDcaGPt/kNOhjSn2uCw"
    "dmVFQ8DbQC6hGqzMCsZHOduQVWp9Y/tkQH9WF1mFbF9AzZkSK80mthFHsLQ1KrJMQXpV1769Kicd8Kye2Ww2rCw5"
    "DdmYwMzYYFmonqlmm5u0rMxEl8Zv4VGfcP8qj/Iok0Lp0rLtuciinW1xtXdKR62dWrfbvGtaavkMGhrSkPb2Haul"
    "LAZbPuVwsKWGuX4DVpJz+5X2PjFZ8LGIbGAlc8pnagXUsEIE7rF5XSmbTC+p7CCWsgncyDV2sATjelZ6dIi6TwxW"
    "ZbU1QwvHd9g5qNCF0ObRD6rywHvaIMQEn/wCxyeuY4GIg/4Umn7FiR5PI4o2RkxPU/wuDcI49jVx/taPfRHpCOr3"
    "OD2rdvjULxlslD/NiN8k1UcYiD2BYzR+1QNZPtJY7GClkmZDeMMiTIcisBR1LkyaUdCf6vTGIrI6wqVYc4We1WER"
    "PZQ9taNHjlmV19yGrEzDSgy2PIlVDPgBFXimaac2pD8c70SHFJgj0gqRU/AgZdJNCayUCT1p+qMpxlikgaSMK+IY"
    "jtzVnmfDhvKsY+nE4UWJZg7qLuM9fj216j+qwmqjrBDhxmXqWQFhpVET4bBU53Pi9JhHyyp4Fous8mcRBmJehVpW"
    "omcV3Al1eAj9OsgNKuOt29DChxHpHFbIVMzQktwcBC4EFs43rA35LBqxMq6yigMtpHGvs4r9Qp7JDD1bVqyYDETR"
    "Gpk/1J6V1MjwROmwWYKarKxu6OyTmPieFaSJ2fiNMvhs4ZGm1L3FYyqb9jq2Oiwbf5RuQqiiGLewMun6OT6SBQ5b"
    "6vBkllWYCMEYHmtv6KRpWVZltThjVYIkiFUbVWVZxYTYtPrJ0jWihPi8bVek1xNKsQsWQ5e1szG06pEySFWUyNTN"
    "wh7bLlSvIX5CpI49hKhSLzyD+4XFm6nWrd6rQF0Iy8oQHPX8L4fPop3Pz5fPLoo80LrvvvTwqFb0KgyDL0CVFN2x"
    "g1uuYgOu9Khh1ewQpKkTu2dlWFb1KXNWID74tXYxs/aMSWmWZ/V0lgsgY1axiBP9iy3kZWRFO9E7qt+vOH2GX5VV"
    "il91aal188L4LUmzxwJqM1d0tLIAWpS+P5+Dpv/efBGx5a+NLQHDxzJ4vZ+xMumApWGV6itVXYaObYrdfllWMGNl"
    "SRfCsXulYx9yybMCnGWEWJlrM+Wv+Nom/KMO5Pi4b+889vAvWXWQpAtA7S8AQd3WORpvN+cf/6/CyrbN1k9ZqREr"
    "H2ZN8Fnb/taX+fy87Cz68YuNZ5V3PWoSRMasxBmrrWZqhWDy34WVtzAhtkX7Bvpj7alpT2Mx2SvaJnWrEm4fZmVe"
    "tujw0jykERusHU3bH8ipaUd7544VenMfnoPfygq+jdVM0+nKjZhvtP9SN6yYPnFyb/t9U1bEaVcif1P99nt4rh20"
    "sD8dV788Kxiw2uTHWJmv3tpc9xZwo0456j+4zOoOhZWlrEx/M/M5+HOzEi2r6GxrxmTBbBm06TgyGivBGCuoHVVU"
    "0/vsy72Fz+hZAoFXWFHzLjVhtfc75/jNhlml7h7d6Rmdg39TVmrAyokXWJk3h5V5aQLCJ4SE2hTxDXdSSDRLGgzd"
    "4IR1sPPb1eB9svpX/02s7iusRv4ViF/li9kPppZQm6CNCCesxJSV1FO//ddhJXhWqQUhWQrV+X4wnw8aiRbBzIqp"
    "d6amHT7lC8B7nsLG/9HGSPmxMd7IHEyIJGY10kWpC2FhZWW/u5mzsj89q5JkmWovXmPlxKus0Ie2BsGGE8J0qDdY"
    "H1BqkUYdB4my00DjcqvJXqIv/Uy5h0rnGlxNTmGw967YzWCQgNhUs8fp38eT1ZMpqlT0yFj7O1ZNLlZo/mDQKRqb"
    "JxbrkG++UMZneB+4lK4GFOLVodMuCnn9evO5AcaqfBpt+lSCd1np91mRJAovKq/Ce8Jtg3I1teFyQ00TjNT5veYX"
    "s1lBLp7Ga5oAuPvufOg83z37DAubWpko3ZXgNaxkibzojpUBd8rKR+PHrKBjtYWJMGbVZFmauvrQ2FFSbTgsgE+t"
    "gqb2B5qatLGYkJcsH7IS1HuX2g2z+0yqEYjnOMFMUGN1Q30ZLHeOQ+r9cwatYdsGTarUVTMkUsqQiefA9oB/YzWx"
    "SracHLKS5UPSNb99xGqm5mRxbi3HyidG2gkrWnd05AiR6HU6AegKzJayWg9TKGNSkAmsFNuZq1vQOVZPUkXxIitU"
    "Hjdm9Zysg0DTtLTy59XihiEEwaUzqa2cL0XTqeARpR2O93WTbsaqfLvXEWBKhpQmmjacpGHy3nXx26vHLhsHXrZd"
    "wrPD79e0+1gHkml+S1nlWj9qes2gF0dIorC1gPOYWr522nsE0rIqAvV3I1ZJDFL91axMwypUXxxpyEBVqEjGuuIm"
    "IaCkRlsT90Ph9PGdHioukF7RaSGxpMbLxWLqNVaCYYX++YjoNmKF/zHrYMdKxoxypdtxJ8vEYjvKAkqXtrVER4qw"
    "wslx8S9O5SHi9qjXxL2vXWpev7QjtOf2ynZdwlujN7JXss31fATfRHf2jDTAZutvkOR60Qk5Mu5l0fDtWVEJXGqS"
    "iiBYzAOcsyrbHEmydUfHX2NWj8hKb4x/1bGSSHqe6giihmdcXZdFrMoO7rDoslTD9amlSpJ8Op9Kih6rU9kg0uf+"
    "qViF+l3Kqi3nUjwrg1iFxOE8hcyY1SZperHDauN5aqYs870IcrPSvnWPY07+9X478vxnfnvPiupYlHJ1hQqC2Xrh"
    "WgqdOqcHqYEgiWJGpc09q6euP1RWKUPafT0r2kOBxk1kWwlz7MwsVgtVHSvBV6JrzKrcqvbxSX3CSqOhqyv9Rs/A"
    "iZlkNM/q6QasNqLbssYKelaK5A6jQZENzyGv53rtVVqjqoquZcOKyGPe1ZBVvaKpshFzee21dTD18K2s+iOhQZ84"
    "YIpRjgOlO8sKzKhfssKeBe4EIWtVJsPqMO7gqICHJlfcZG18e0RUthNWdltlpQcOwyP1fyQ5RY2vidgc40obXASR"
    "+09aWVlZLXiVVFfGQ2L1sHIsxeAAOXiEFSRWprA6Njtfz0qfsNJ4WoZaOCy8Y4q+UNJNMYKrIzMwYHX4DBNW4cQc"
    "75PK2VW6TjDosMXgjuhifcxWJVmkezBEjeuefkllOJl/Q90PwgpkqDDqbDuU0lLDeA2QKpjDVk5X8U8pwx5nIpxl"
    "3ZyVKKyOnd0VVmnTRlklKzlmdT9lhW76Fqt/unaPsFdxilA2SmPBKbJczXNlVSxUL4pEw2H0r6OOFhudgxvPqkOX"
    "SlPJseAm2EG1zEoCbUUM1ftRRBrItEcXwmB3UnGsHk05V6yMNazQQ3zajWdly5nK1p6OOVLZxMfdkt++9SvgbB1s"
    "WHlQUZi7ZRVidjfR7jdOWN3AVTG+xAq/HFBWVrWsSHxNauQ/W+44yErHCuY1IY68x7nKSjWs/MuZqk8FaCwZPJna"
    "ksHIyqrSgDj9RyJ71bC6EeosKyJzIc0pK16VpK0auMgKy6dTB+vQ57U8Kztk1QYjCqskVwSIVbm0CayedA5quqhs"
    "qvgM5b2UvD4muzsYKIe6bSqU2tdCZzz2eb9U6AUDcBAeDKqqM0NWunUBAIUICyuqExvjrQ96VY2PKo9P/jVWeCPS"
    "1Fq+w6q819o5TvrS/Y5Vo2hMA6ymKk9hVqorpcai1F5EpH5WyHZtZbHS+B7LvmFvWG10HaRYPsUK37WpgdDavKv6"
    "olaoBVZ13LhObYZlZRtWOt97lDwYsIqGRUtU8lDKXoHzS1qVT53sW3MMNKsFkIzkhi8XFz2rIw4+ZqUGrNJCaxhW"
    "yJx0PT8LmMPpfxq21rJP4085kBaaeCI61azirZGVbbJHyKHpCitLWZWGJVXuq3+Wsp0zwbHSjWhiFLcYsLKjViXX"
    "WAGWHKCsoGcFHCt27cky66j3Sg21QYlr9axq68Zar95dP7FCDkn81NEnsCMnOLIKGTRcnZdoM/pImTzWHco1cWJw"
    "djPKgTSDtoyo84YO4z8fERq8WyM7N936onRcBeUB6dB2KLNqRaUs+7nJxKrpmBj1mgMryd0sdGHP91nV3AvdslL+"
    "iE5Rq300qj5cocusSMAZIqun5lmJltU9OG7u0aXAvcRKLLHCth0GrEjEwCtslGZ5qYh180cDllGPp6zsw1moJkHK"
    "Iaso+UBZGZotlOZlYXVn7FVObtlyICncEM5r5pIwcBH9cFw1rDbVpxgcMQ+/NTGU1ZEFAoXV/3RrcHaqGlaAN5wy"
    "sTJo9cSWr2Gla9w+sbrdXmHFKdsusWJ1aztWSDKpSosgcdX/aY179RmK6CCYdnMeTmKIZi09QAvJEmWClk60Zutn"
    "umb3cYWVwS5q2i7oJVaT2iXVs3r6e6qnE4XV7lQTtdM8K0f9owkrSEt8/7mZpNYyYtXXecX0xRwLpaxCjt84PLjI"
    "KupxNe3c/HYmvEH/knfTCzH2ysAK7XFc6m9i+vPRmKJkUA8K4FkJxCqepW4nNXFlh9LZ9pT6qJcq9if1gwwrcyTb"
    "+SzUa6w0TpeJ0VvT3n/YUhJWIrDqY8g3wure3NJFVjLVpb7BCvg0n5TRY0pyi32NVfoVYWVTn6f8Uje6W6rfo/yv"
    "594lmjD1zvVfEHs1Iz3/vnkfrUzU8AIrn7NG4lcnrEQ7BzGruhGSDStoWcXtkKqqW2Sbcz9npS+yElw/SX4OdskJ"
    "0lCd/MLKoKhlx+qOWAGuMWBY1Ziy5lltUVoCIit8VN6z2roC1dtFVmLRZ0gdlUxzSJ80QVtWk3GFfw+sLHopF+iF"
    "vWwTxd/CHNy2fIhmuNql6HJv3RHMnUvtyAkM77Bqo7qVFWTx1DxjFB4BoPgMW+lM022JstISryXppapLsXNJcDvX"
    "qEgPzqoOwu+xGvsMKunD0uhKYmUnrNwnWMXWDNSt77HsXfecr2Q1tlddRCmwIsJuF1lZNWVF1kVHrwqVlclruYx1"
    "Ap1/xVr1aLX84sT0QbdvjCtIxTiOtKNiWFmGlRyycu51ViFVVec4YWWlGyX8N1i94bdL2lMksZEjViXjRba9IETv"
    "M6C+mejEj7DSxBOBm8KskL1XbuhfeT6KrIle9/qpL7Oa1fDmd48RZDYK6UGz/lX78oSV7fqx8qyko1eF2h+gDtkk"
    "LsxqpORtoKWu+2GdGlZBI+UNVpAmXDdrwqPq9h+4PU7zE64scB0r7F9hVk+gcxD58EqTDau9WexhB1abHG1z7lQS"
    "U5/scZZ9hp6VtDT5BwxjeUasFDeuKitDYwkgGv/qmSXwFR1X9uZ+GlYP3DDHUk93iRXgskjCCh+WhjQ4OgepJPSx"
    "CXWhnLdtIyddrycj8L+biN/Ih25KQUZ9A2u5NNkfPYb5DBA3NPUoiLDSZ6x0b6/aOciyMoUVydkGX8vqWUnC6shm"
    "uzWdor+O1Tj3wwdxrXRS06wzXK2nVliJIat2DiqGla2pBxqiyHjThlH0rGwmk//J8v3rrCw/riCzMrLpHkl7Hl1k"
    "dWavkDH3I5ZkcoFOHZsZVrb127c+noIObvqTnZPCrvO8Pl+TrUXHCku607Y4ebYNOizOxxUY8oiOVamwgLrsySzZ"
    "gVP3Z/miX8UqyKYbhhXKGCZ5j1bMAw2dL0pZWeoY2JbVzrOywpAT9q9kNcytDXr0R+SepkqQuj7gWc3G1ZgVNebH"
    "fwzpt166o4ndMFW+k7a/3ZvQYnrmdZvbK8nYK3Axcq9bVtW4z1jt5nQ/2LESE1ZV80OaPt9Tv8qKOUsds9IcqzwL"
    "WlaQ+pfny18eV+C6vRi+NGJlcE1ldIOjxbpDO9nbDpdnrAxTf96dRyA45/mi0eHZcS04YeVaVuZNVviwQjrT1td5"
    "RZaQpNuyciQacmqvcGporfzSXGlYFEXRw/pBg5togAmlXaJGPDUpcejrB89sO4xYSYeLbmQpYEW5qbewD2JYGWWB"
    "0Qpjz6/oTvnO5ECOEiBnrLy98qkebsBKX2Sl2ng7ZWXxdRhW0t7uOtT2NDnXJrsNq6wU0QZ4g1Xd6oYU30NVSraa"
    "KWes3ISVW2MVk+KIFdQqWjS8MiNWmp+DUlNstGRPDntg6/HBmeNZHUUcehMDVqaycgwrzStavMpK6uSBaXWj+I1v"
    "fIBLEU5ZUctquY92nRVkh0biUvDMyvGs7PusoGoX6DaK782Bz3LCbyjKzQqnsN2b2nbZv1PdjN/L4yqxcnSNIKzE"
    "l7JqndeQILeFnitNC2xFYs/zmriUyJcfi7vpTZ5yqvuhoodjsNgZoB7TDmppWtU9yT8p1EK9jV/hII0hPgNU255/"
    "yv5dWI/9QbOg2bdWJbWoU1ZSF1Ylw/d+idV9xCp5g5qyopIoG8sKRqyyMSKsNMvKtqxsyF4IfY8M9UMMWUvWWG09"
    "q4Hi68q4kpGVTxe4N6xqudSmuCiMdE2B2Cgu2uRsI8srbWtbjgMYCBkWZCdRtcJQYF5PglFeWy0c8SCfWqJm0fY8"
    "iuUGrB72cEs2npVDdakdK/cmK9Oy8o0cjWlZia5W8oSVSKyKdKBLZyJ9w4WeFYr1Nft1XVbylpXiWYkFVmaUj6oc"
    "zrKCjpVXGjM6uJIGuZZIKJCyIlNq61ipV1jpIauyh4XGtldnVDkuhCD5sGyXdSOaPBn0m8qq+E2h9/NhIY00xA1v"
    "RBV7VsT3FtFAxcSG7LHfZ/KP3UWYXo3ljF9VET/lNDLuldWTifWJ0xgyYpWFXPNNq45VjqYoIy3fAnmk+8GxUuus"
    "Ulhxpr1TWUHHSrRzcJ1Vt8exJ6x0qf9Pf3GNQGwZV2aFle5YaUEdiQmr0bgCW1WbdKuhmU/pleW8YeBTBLqpSQg7"
    "gzdLrmGVZFSjM99kif3HnetAqmqOLGn9luO74LhWOKwKVu+3p11XK3WmiWCze4sVceSdRTZNumYOelZB8lG0SYxQ"
    "ZL9eZBWjGm+xcjml00jNs/IlqmwdnBqknrA5RZaMY5U1/RKrsIfesAiZbHQ8JXIapJ7pi+5LrEZNCGb+VcnfMui9"
    "UVbuMqtnz8pwrMpeKkT0X2WloroZ0szsxVJU+XGhYcMgp8h77Fm50/aaKA0rWGPVxEVpLI9lFTSBBGK1CexGpHK8"
    "uo/oWUVpULnTArcxqxdyP2Tq4qscqx/jiAbxPP+K2CsYHq46wkpMWJHOBlveD34Dq0H+lcQCFILTrogRyWH+1ci2"
    "m5G9wjIE0tXNHrnoRqTyIy9Tur6e1QJEur56ou5xdKgZa+QfN2AL4oas9DkrLVlWg3UQrrISA1am8X4uspJRg6qw"
    "At2xshdYlS0OMGXGJcamkY/axfqMuHhG/4Rq+J5MXUU9DzPceD3StzlWGq+DaFErrHKW3JDVdpqznVlZUjHWsFLC"
    "XmI1PXfe56wcrfDtdQMqqz01O2iKvGjiTOk86FnJ0E6o141sO9JNWT0tOSOSqDrmCLIpPc6tXRhXCUx85M1PjTyO"
    "wXYsBxftxJJHNXHdXljlrNqQZsK0Vr/gM0RWtBKxmIookqkcy0rZC6wsYZXsP5huIA6S5otO1husvH1fYsXMQUBd"
    "ObTasYYT6p9gUYUtsw6a8z1OKFexdIuazpF1d1XEamsbrOAA1si215DUbYu91FHDpZz9ntvLcL1Wp6y8z2u1twOW"
    "ppAEgTgXlHHccB28zMqssgrnhJaxWIuswkta4KQyr7PKanP6FkpQQdjc4AtnDcTKbc2Y7Smrtt7fUlOYW8KcsKJW"
    "BKf7LrDSlVVtydE+prDaFuzVMaj8jlKFLKvMCp0tH6zkhNXIv9KjhVHxrHqNFCXaYd6wiuc1XZO48jIbJy6qBsc3"
    "C6yCrn3My0K/blgVq7bIquiLDliVVGTUDGDCCupGn2GFcDHKJ+usVvx2lhXyoUxoIXGBVZeeTOtQXWAFiBV0mpma"
    "1E3AjTnp/kpWQ3sVm8WE3FWGlWoPT9q8vr5Z1YQVFG88CF48UVifqmptmNV2o+PKnPYNT4bItB15dd8OgLvCloLZ"
    "DSvIlm/ASu4dK/O9rCRiBW62H+wJtD19MCtNWe3oCv8zZBXrSENhnO5YiVBTgZsanO5xutTIyMIwG1C0ce/tVTKa"
    "Vtw2Jvvl06yCgM88fqWCiKF3CwTSdcKsvBAWaUJixNzFhgusxIRV8sRs0T8iIcnGbx80CMAZfSpny8xS+zhWUFp3"
    "pcMUT6oJ9GZ9KmlAD3PV9LnP0Nl2FMnn94M6Zbr6CBNpFq+KXAquicPb4SErO2PFdVrveii43DnP+fYEDCubMm97"
    "VoNj51Gc4TKrWByutGgbzeuvZjXyGXRhAqY8VmFWSIhQuakgcs/K1Lhntu2o001SH5KD/WB48pOwkiN7JThj5R/2"
    "wI3hkN9e7NvWL4UDX7S8yv1QW+NYKZSGscqqxhkmrPY1VnVbBKhf0deyGvhXpFAWNX2oYn4h1SRr0HWs2KapbD6D"
    "pgo90zmIr3okSBdWITFk7/eDashK8Memcn900dETVqhQVnYJ+0mo1UIqU4NmtzxmxeWLmvGjOk0nEqw/WLnKSgWZ"
    "Q+q3N/HfkR9OWdFcYs6B78YVz0rg1HBwQPwrwkqz1R1M/aCpso+YFbReGyeqFVc+IC1XCCvKge6FozRsaGgQ9IUh"
    "VVspWj6wwEqxq9eGe3npRpronNVT9QK7pmn5O2DVHphJonv6TawGtp1npQCrsksqi2LY0oTxHASgyiodwBkr6Fjt"
    "NH5lRxl6+QRwTzVikFmlhmTcgU7T1L4ZVxvP6oFLfGUpmZKdnowQp/F2YM4HSXEXjDV+48MtFgq6xEp+Cau+IFJ0"
    "qiXxQf9pO8QvxfpYVo9TVrFSwfQy03UdbJIpHojV7ahY2UMH8vdZJd2yOSs0KYhkGkzH1ZBVf6kpK01ZAWK1m2HC"
    "Z/7+OBCUPKvuEKcTKW3HldJrrCzDSg1ZAT+uDPZ3wLGa7T2rzefZClx/sM5KR1aqY7XNWJXGfM24mm7aOhtFT/KA"
    "F0kCd1P93rllJZEY94yVK6xo+8bvZ8Ws7NCwwtVVZImzkj8g5vMZah2XJp1o8VWl7oIXUVXDImEz3KdPiOkieISk"
    "vG1nWMUH7+mRWzojq0G/cS+hKOSCWEF7vMewCv2GhuVogzzkykpeZkVbcH4lK157B4r3QgRXymLV2PCgH5ZNIxLm"
    "7ViZMavYnIleNf19E0vjas7qJior8EDGrCJVGf9HBxUzrlC+0JCV5FmBG7LyNVnDOno7ZdX5VyYM+b4V9bRvePWz"
    "B/YKPz6xKv3ZSU3cHYXMNZtZjerjDLYs2H9QSMpdiJatw/ObW2KhWTEa2y6rfLJ3ZvXrrCY76HYDyNTE3TvHsB1X"
    "qmXF3NWdcRkA+VfAG7DbrY3azVjFXd/Dde3ePziupqzqHLx3rDT0CpzNXeW40sC9GsXbmwN3aVuNvtIvwZFhpH3u"
    "kqHt3n00nu9HTyJXsc5LVVY7YZUfX2PDpaM9Y6/WWCnqNTbt56+e0d86/wqzakBDrJwi57ffywrGrEw7B3tWphtu"
    "Hau7w5OYsCp9ShMSQ8cd0LYQKrHCNdbDfvQ8q2Yd3HtWgyrChhVcZEV80dpcrpuDhrAiz7or2ud6yko6xAr3cZ/W"
    "eeEfVWuvdqB9H8ed1rv9IG4CiFgBz6qulUaIwRRkenbgn+/3PNrAkn5iOinPNX3DXdDe83Hjm8YzN7LazlgNbHte"
    "Opptjp6wUoiVWmUVh0OnJj/Ok6Gs8ivKCStDTCLE84ibxjvub2d1f7S3aLs5CMm2GupXeCVzfYGVpazwzgWvfbH0"
    "jS4l4EhCBeszYFMTQSTDdeN9hhhgSTV0/HX2dh3ULCsqCa0Uw8qLEA7zd9WY1dazwvNOYVb5uPVB6H2ElbvOytKZ"
    "VpXhmrMF285BKUgY/HxcufbwtmO1dUk2uTjkP7kuP5yM6ubpHSvSZjftB/eGVVJpiI0a2+vYjdsPWrIOmqLgNWP1"
    "yEofA1aOrcdBPV9yb6cxq7hXlqmEAkqMRz5QKpidHvDF7yGf4+ysvRonmvZ+uyE6Za4qLZX1nG7pXVEzbGoa+8Tq"
    "5pzqUWdRO66wQC5un+IrNm2RbtXIbd+6OZh2wS2rKDrJ2fYS1WzSwod7HDB9b22DRBTrcoQP0/egNT0IXhXmlq8N"
    "kZtqJxEgPugTi958IwmsSuxmhRUMNWfKXy6wehhypFyUlgzxB+ryGGZFTqWYFc042+ubxOKtEjSgRjDSULX4tD6p"
    "rg2SnE7asbES0TjvvrEeU+Go88w5AlYyZT/SnU5nr6RnZZtOtSFeRDuRxCegdELbtTSgcT2FjTtRgtlNmYTkA6je"
    "QfOl8dqgLrGKnVeHrMw6K5Pa9LlGVsNCp3sKDatGyYtnZVpUx4A6FvBDsjA5G8oYqqpjEDfKKh1RSsdr0LWsgtq2"
    "T9bxb3Kzo+FvUNU8s6Q2rEKriVVWucVXVAd3U8vuP9JmzfCsIEgbpJF1v5vmlaesbN7y9KzahE+pY5OtkDOyjT0b"
    "Oyr1YveDWQKHY2VE4zZmCMdgtGNHNIwrSw/gsz8SP6t0nHq/t5+SyC9AWUFaUmQj/NOxkrsZ1Vwz7zQ6vYustuIG"
    "E1aSYeXodBLOiTkrRRI7Ys8Wm8xEYqVS227FsrJYutpfdjdkyZiyUiNle5KC5VLj1qVxFRr3FHfAhLmmbO4jRYxQ"
    "ue84yO7DT8sERRifA67SNjwpzqrwArrOCoVW4CBVYWWU3E8LevH/wVQzaHpWXVae6owIOxHLpzjIoqTrIPjojqHt"
    "GHNiLnQa5Tkbaq5VaeJxQg2rpOV5g+wu00am5RjL9y/KFze1awiSxydHtENWqtHkvvWsdCfffc6qPU8VqFRE6kbj"
    "nX9Y93X37p1GQtTH5xEeeJ8QxqpgW6e0BLpoOtkpq90SD4T2otWjvM9UV4gfNDp3hgUIF1jxD1p64JQV9DZUt562"
    "1IzQO6T6ixqoVcyy3QJNfjs0+QxwfhdysWnYgq7NFPnkiTL0D+n6AvhnVFaUFCeR3/0SeKHk11ld/PoKVt2A61nJ"
    "hkzF8iyJiUZ1AIFpvz7qY/Lel7n06Hc+FyA4Iyvssddb3vDhGykNV9RzS1dLhYHNqdA4T+aTrMbDAz42ZjtWex0s"
    "V1klbQW3wMpcHBwfn4NnXam5V+hYdYqKZCdeKe1kDiL0dBryPao+z+qdr2us6k4w7BYGe9PDXm2l3plnxRR3qI/P"
    "QW6evTOuJtfdck9QXXsoZFbQdM/RxH161trwTQ06BAhyiKu/wrZ/hU0aD7kRK9m2xXqBlaAdut8fV7Dy668YVxsz"
    "B3HugbPDcDb52t2Q1dYeE/xtWYn3Wckm/XI2B817HpR5i9Xpk6DzRQsrrohq41m5MatQI2L/pqyyx86mVhBWx/KX"
    "7NWUldgUzmf6+nVwftvm1ZfemmmoKis3Sx5PrOQSq3DisX0nq5XBd50VTFjpD7EKccZtZQ6y8818wjW481cyr/sZ"
    "qN551A+ct1d7ZbUxC0edzr8yKxiz0p9jBUi982QOmm/xQD+wpwqbmrwT5E2knDgM45ML1BnjxG//CKvTJe0zrHwT"
    "aDNpGNfbKymfp6ygnsR/rW2Hj/qi2+jT2LD2zvhsi7HtT8f0Xm2PwhbH1U+1F1xiBeMj05dYaVVSDC3un2Lce1/t"
    "84EJqZ09hzMl01+Wv41fRresmAvl4oN0le4R5ntYXXrOMivzF7HiX968DGD2Beegxl+zIYr/Rh+nUUXt8Nltz4+W"
    "d8PK/dKs9Dqrsb16ldWnvuyrr7DPrmfaR+r1OThjNXhdPwfleA7+5V/7MvtXWbkPsYK/dlydPcusP0Fjuc/BR2H7"
    "wx7yODOdg/+wmrEyS8v5ZR9gkZV584Xoy+yzOThbB0cvt7IOvs/qy5/JWbf9DXs1ZGVO9oOwulmRpg+GmFf2gye9"
    "mkcxmbFXr5s8dI4VroZiRs/eshJfw+qVmMELz/kGVgI+tHd+4RbNh8bVFuNXy6y4ObZkr/5htcyKs1fwykQa3qKc"
    "T03AP0Obf60vxEVP1rjLrPYJK/E1rE7G04us+vPBdVaHpbJjezVmJZo8pbX4HLw1rk7iqKtzEF2YsmqGWDcHbbbt"
    "9YFG6jX/6mtZXY45r17or2D1IdtuLo4reMu2X7BXrG0nD98zg5v6O7KC91iJL2EFi8v9s71F8+oZ2aus7KbYPSLD"
    "SrfHhXOfIXd8+0VZMX67PesOW24992DqWI0SVVXri8JbB54fsO0vjKuqIkZYbcydI1b3U1ZMM+Ffl5XoWZk5K8AO"
    "l2lY6bMx+dFz58Etmg/HGf71x8BepdJrGfvehBhPasPRJ7gfZZ5acvZfOFfbd6Q+C273D/3sOjhi9ZEL/euH+O13"
    "IX78/u8f4ecf/3fAal9hFdK1RqziopdZucSKrzGBV1mB/kjdxIDV7z+OEfXj+PrTo/rxR5cHu85Kh/SXfZWVY1iJ"
    "n5rV8SXEvyOrf73FykStbs3ZqyVWx40C86YNVzqoR7doao/50vkktBwGzZRoVlGHG560mNWPHz8KnR8/fs+sfmtY"
    "hTn49IXs+ykrnXrJC3OFlSKsrECij853ElKh79atTcsMdc6o3hIMYXVPTBQkhRWbNNeZBkz52S73uxmyCt/9kVkd"
    "/+nt1b7CKteLX2WFapc8mN3oSsOP1CjPTlKgo6JC0OSoW10q16WCu2xyC5LAKne+bZvM6kgxiGjonJ05ZfWnH13+"
    "h56VPJmDkkRntOhK4tINWsmwkpRVbN6mXBHCi6wklUFwMcfJzViVZ/u612RKe1apB31gpdO2Q09ZHXPwj9/CD3/8"
    "9sdFVq5rA/YaK9yfLn3ARc9FAJXXCL+xyPjwrIrqmozjSkOTEibDrejMSkVWYsTq8BlEYOX9K/9DN67slFWjB2jb"
    "88JuDm6KsBINK5FZ+b95e2WTlkTTBIeygpaVAcrqmcaVkU1VdvQIMyuTrzRk9e/fRTTpfmx1vqiZs3riLmuu2+Oc"
    "slLUtgdVGFs/4FiPkuUX0yulCvbCqtSWA5ZnDKZ8j6x2r5+q2+RECH/TyV7paANNU+ddWf3mB9Xv/4qs/s2x0lNW"
    "sbUVkS67ZNs5VjKyyr8SxfBCHsmxwTMSu7U9q5ztnFkBx8oEYRSXVViMdAusfg+j7Y9XWLU7ZcJKXGLlAiuweXHK"
    "rLwzUVn5mRmmVJ2W1ja+aGWl/EW9/lQy4q33EXbwJu44ShY/Owf/l18E32CFE9kOXUeZxIKXx5XE/pWM80oFRa2G"
    "lcysILF6GFWVRYybsRJx7LeqlkWUxrOKDwXcm2vM6jDu77OCN1npyMoTUmgOBtuja4cAL7a0V1YisjJY0sVBumP/"
    "Jz8HwwdBB1YBE5fJga4qsu0HooPVjz8Pw9447bHZ48FqH7GS5EDsaEKh0iu+NgdlFKDzf0vGxH/0qddsDbHq0LV4"
    "t4SVpqyU7zYVKmQCq7i9CY6vHLGK5dx6zOr4LrgN0SNlxtUJK+mVZGqj8Hh/8CIr/6jwtmUKRvvvVVqonKlGJqz9"
    "lVVRicSsNFqcAyvb6m3LVG1WWEncYlvnaB3xRf/ErLr6hjIHrRj47RNWNu/yF8eVM8ELTat4CvCYhpXIrExtczdm"
    "5ZXNwjrIslL6VrZAWI/ylNVvr7PaspF9k5WrrGTepVRWZshK2RGrtNGO62DLKri/kO1VjWUP9zi/x5jM740v6rXD"
    "9zPb7tkXgcd4r+TU56LP4MAWViKyOvQ4WVa7U6iZAMsqK2cEvz2wshNWjcrvkNWPPzMrcZFVvx98nVXAEPUE4/Jn"
    "k/lVpvpGkZVPmEe+aLBzPCuLWRlSTBlZhf1ShD1n9a8f/yfMwT9/+zHY4wRWVk33g7Ia0mhi9vz/qigDw8rft9oR"
    "K5tcdMTKtqyCV2F8K17p0E6sYQWJVVhYw3PBCboZDKzucIVViLQf3/7vl1hBsOoyn0gESVUFr7IKt1QFehRiBXj3"
    "ctfCSdpg1tK4aGJlU/utZ/LfdeeLSsxKnLHy25wwHZs5mLWjj4mY5uDuNU/v1BeNrPJpdNzjqHYObotzMHyLWCXD"
    "FVmhVrCmYWVVy0om2x6gpThDJxiJWWVx1zNWf4RdczuuVlnJeuJuW1b2OquwJ6vjKrPKAWMIgYHICnV6Q7YdMqsU"
    "jLBpj+SIcc2D7x1WgpuDe7btltnj7M3emQv1rbNyQSL8+C7OiyQMbgxiFQyVQ20VgjnjWemkpRqr0cP3hsQZdhdD"
    "Ze58DoYNzp/JC32bVbd31tfjDCE8qYK8cVgHvfrpcUkUVPDa9sKhg7IwPOgtxp7sJrx7E+1WcAysbNp3JoQpXINZ"
    "6TmrHwNWsZnHyd7ZuRwuq4lIdszqwbIKSsOx7aLvI+PXxEdMl8Nx0cBKYlZiwMqEkamSLHabYpFYVZn/M1YisvJ+"
    "+8HqX9dYHXreeI+jvAOv1MusXFq5wAI6XdCtUr2NERaDetU3RwqRVYrY547Qku3RIVBv9rM56I3Vjz8Oz114y/Xb"
    "tZhMtx9UgVVbGr6t+u3pKEvgzlkHK4MOQTtWcf4xrJL8tMtqbmGCN70Y8hGBIZ71yLYHVuH4+bd4CP2XsUpN2IhG"
    "tD980fdO2sGzsp2GLbpFR7o1+ZOHDNDQ7qC1JYOojTTGrH4kVv9KY+2M1dNhVqJ2YM8C3r3kQAGccbGsoiK2IWqt"
    "nZpvL2rPsQLyF3wRvaAYPMr9yKxiuOH/LSTp4EwKZaiWN10H7akgxMdyisyX56pRVv/mxtXZRasclEus9jMpi1+X"
    "1bH8/Tttc37EQ4p1VlhwKC0ySFz0O1kFGdHUMtR8UYJgTekLHhYsstoIK+y5G+XWWMUWxr8WK/x1lZVyTjY52piV"
    "+U5W+O2a9yScXsxv14sJ20X5n0lv7xnl5WH7lVmJt1mpz7MCsVYe8IE6rzfG1X6Zlcbr4HkG8K/MSlxjVYS14437"
    "b+7qs6zgQheK764F2C75Vz0rMbHt/ef7K7OCn47VBafhck3cIJ/5KvRt7TnK0W4UWoNzn7ZXX8jqI7Z9kVUVID0e"
    "GFipv4yVD9MssbpUBLXAWerF/SBq8uVFoRlW9NXoT9/D6p2CsU+yInUWvmOb+mJW8JPVD17cO5dGJVf2ON/I6lv8"
    "qwuswhC7v8jqi2WZmqLtj2mQfa2EWf/nX5eV+SlYrSperv7lZR3IT2nQneqL5Uan+5n02i/Kyv30rOgHC0vUvprV"
    "/k1P/A5Wzv3NWJlVg2lmeOCb5+D+BqkLQt3/sHqZ1Svm3HxkupkPzUCtvngl+A5WJ2/rV2L1EzRIgK9r43h5x/Ul"
    "3RL/YfXdHRffvNPtOs/tqz+Tf1h9wRD7WaB+ydf/Byrd3Y0="
)
ART_LICON = (
    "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"
)

SUNDAY = {  # setting: how each Sunday paper looks and which email it comes from
    "weekly": {"subject": BRIEF_SUBJECT, "title": "Weekly Brief", "memo": "sent",
               "cover": ART_WCOVER, "mast": ART_WMAST, "icon": ART_WICON,
               "bye": "See you next Sunday. Hydrate."},
    "life": {"subject": LIFE_SUBJECT, "title": "The Life and Times", "memo": "sent_life",
             "cover": ART_LCOVER, "mast": ART_LMAST, "icon": ART_LICON,
             "bye": "To be continued, against all advice."}}


if __name__ == "__main__":
    main()
