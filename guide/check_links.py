"""Check local Markdown links in the guide and the two project front pages."""
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urlsplit

here = Path(__file__).resolve().parent
root = here.parent
tracked = {root / f for f in subprocess.check_output(
    ['git', 'ls-files', '-z'], cwd=root).decode().split('\0') if f}
pages = sorted(here.rglob('*.md')) + [root/'README.md', root/'README.zh.md']
links = set()
failed = []
count = 0
for page in pages:
    for href in re.findall(r'\]\(([^)\s]+)\)', page.read_text()):
        parsed = urlsplit(href)
        if parsed.scheme or parsed.netloc:
            continue
        count += 1
        target = (page.parent/unquote(parsed.path)).resolve() if parsed.path else page
        links.add(target)
        if target not in tracked and not (target.is_dir() and any(target in p.parents for p in tracked)):
            failed.append((page.relative_to(root), href))
            continue
        if parsed.fragment and target.suffix == '.md':
            headings = re.findall(r'^#+ (.*)$', target.read_text(), re.M)
            ids = {re.sub(r'[^\w -]', '', h.lower()).replace(' ', '-') for h in headings}
            if unquote(parsed.fragment) not in ids:
                failed.append((page.relative_to(root), href))
for file, href in failed:
    print('Broken link', file, href)
missing = sorted(p.relative_to(root) for p in tracked - links
                 if p.suffix in {'.lean', '.md'} and here not in p.parents)
for file in missing:
    print('Missing from guide', file)
if failed or missing:
    raise SystemExit(1)
print(f'PASS: {len(pages)} pages, {count} local links, {len(links)} distinct targets')
