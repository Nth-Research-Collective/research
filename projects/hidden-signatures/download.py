"""Download the eBL data that search.py and counts.py read. Run: python3 download.py <empty folder>   (about 0.3 GB, several hours)

Uses the public interface of the electronic Babylonian Library (LMU Munich, CC BY-NC-SA 4.0), one request at a time with a pause.
Writes <folder>/tablets/*.json (all transliterated tablets) and <folder>/chapters/*.json (the poems of the corpus, genre L, categories 1 to 4).
A second run continues where the first one stopped. The library grows, so the counts will differ a little from those in the paper.
"""
import json
import subprocess
import sys
import time
from pathlib import Path
from urllib.parse import quote

API = "https://www.ebl.lmu.de/api/"


def get(path, file):
    """The JSON at this address, from the file if it is already there."""
    if not file.exists():
        body = subprocess.run(["curl", "-sSfL", "-m", "900", "--retry", "20", "--retry-all-errors", "--retry-delay", "30", API + path], capture_output=True, check=True).stdout
        json.loads(body)
        file.write_bytes(body)
        print(file.name, len(body), "bytes", flush=True)
        time.sleep(5)
    return json.loads(file.read_bytes())


if len(sys.argv) != 2:
    sys.exit(__doc__)
tablets, chapters = Path(sys.argv[1]) / "tablets", Path(sys.argv[1]) / "chapters"
tablets.mkdir(parents=True, exist_ok=True)
chapters.mkdir(exist_ok=True)
for text in get("texts", Path(sys.argv[1]) / "texts.json"):
    if text["genre"] == "L" and 1 <= text["category"] <= 4:
        for c in text["chapters"]:
            place = f"{text['category']}/{text['index']}"
            name = ".".join([place, c["stage"], c["name"]]).replace("/", ".").replace(" ", "_")
            get(f"texts/L/{place}/chapters/{quote(c['stage'])}/{quote(c['name'])}", chapters / (name + ".json"))
skip, total = 0, 1
while skip < total:
    page = get(f"fragments/retrieve-all?skip={skip}", tablets / f"{skip:06d}.json")
    skip, total = skip + len(page["fragments"]), page["totalCount"]
