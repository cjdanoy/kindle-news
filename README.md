# kindle-news

A personal daily newspaper for Kindle. It gathers RSS feeds and (optionally) new Gmail, builds an ebook, and emails it to your Send-to-Kindle address. Needs only Python 3.7+.

```
curl -fLO https://raw.githubusercontent.com/cjdanoy/kindle-news/main/kindle-news.py && python3 kindle-news.py setup
```

Current version: 1.10

- `python3 kindle-news.py run` sends an issue now
- `python3 kindle-news.py preview` builds one without sending
- `python3 kindle-news.py times 06:30` changes the daily delivery time
- `python3 kindle-news.py weekly` sends a waiting Weekly Brief (an email to yourself titled "Weekly Brief for Kindle")
- `python3 kindle-news.py web` turns on a PIN-protected control panel on your home network
- Feeds are in `~/.kindle-news/feeds.txt`

Your addresses and app password are stored only on your own machine, in `~/.kindle-news/`.
