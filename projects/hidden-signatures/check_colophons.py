"""How do the colophons spell the name Gabbu-ilani-eresh? Run: python3 check_colophons.py   (needs internet, about one minute)

colophons.csv lists every tablet of the electronic Babylonian Library that named him in a closing note on 30 December 2026.
The program reads each live record again and finds the sign after "gab-": bi or bu, and whether it is preserved or restored in brackets.
Not covered: tablets that the eBL has not transliterated.
"""
import csv
import json
import re
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def spelling(number):
    """(bi or bu, preserved or restored) in the live record"""
    url = "https://www.ebl.lmu.de/api/fragments/" + number.replace(",", "%2C")
    out = subprocess.run(["curl", "-sSf", "-m", "60", "--retry", "2", url], capture_output=True, text=True)
    if out.returncode:
        raise SystemExit(f"could not read {url}: {out.stderr}")
    for line in json.loads(out.stdout)["atf"].split("\n"):
        text, lost, inside = "", [], False
        for ch in line:
            if ch in "[]":
                inside = ch == "["
            elif ch not in "#?!*":
                text += ch
                lost.append(inside)
        m = re.search(r"gab-(bi|bu)-DINGIR(?!\S*LUGAL)", text)
        if m and re.search(r"BAL|DUB|A\.BA", text):          # "descendant" or "chief scribe" in the same line
            return m[1], "restored" if any(lost[m.start(1):m.end(1)]) else "preserved"
    raise SystemExit(f"{number}: the formula is not there")


table = list(csv.DictReader(open(Path(__file__).parent / "colophons.csv")))
with ThreadPoolExecutor(4) as pool:
    live = list(pool.map(spelling, [row["tablet"] for row in table]))
for row, now in zip(table, live):
    assert now == (row["sign"], row["state"]), (row, now)
print(len(table), "tablets")
for (sign, state), n in sorted(Counter(live).items()):
    print(f"gab-{sign}, {state}: {n}", ", ".join(r["tablet"] for r, x in zip(table, live) if x == (sign, state)) if sign == "bu" else "")
