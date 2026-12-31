"""Two counts in the transliterated tablets of the eBL. Run: python3 counts.py <folder of eBL fragment pages>   (a few seconds)

1. Does "all" (gabbu) stand before or after "gods" in running text? Lines in which gab-bi or gab-bu stands as a separate word directly before
   or directly after "gods" (or "god"). Not covered: other words for "all".
2. On how many tablets is kullat, "the whole of", written kul-lat, and on how many ku-ul-lat, ku-ul-la-at or ku-ul-la-tu₄? Restored signs count too.
"""
import json
import re
import sys
from pathlib import Path

GODS = r"(?:DINGIR(?:[-.]MEŠ)?|i-la-ni|i₃-li₂)(?:-ni|-šu₂?)?"
PATTERNS = {"all gods": rf"gab-b[iu] {GODS}", "gods all": rf"{GODS} gab-b[iu]", "kul-lat": "kul-lat", "ku-ul-lat": "ku-ul-lat", "ku-ul-la-at": "ku-ul-la-at",
            "ku-ul-la-tu₄": "ku-ul-la-tu₄"}
found = {name: [] for name in PATTERNS}
for f in sorted(Path(sys.argv[1]).glob("*.json")):
    for x in json.loads(f.read_text())["fragments"]:
        for line in (x.get("atf") or "").split("\n"):
            text = re.sub(r"[\[\]#?!*°()<>⸢⸣]", "", line)
            for name, pattern in PATTERNS.items():
                if re.search(rf"(?:^| ){pattern}(?: |$)", text):
                    found[name].append((x["_id"], line))
for name, lines in found.items():
    print(name + ":", len(lines), "lines on", len({i for i, _ in lines}), "tablets")
    if len(lines) < 10:
        for i, line in lines:
            print("  ", i, line[:90])
