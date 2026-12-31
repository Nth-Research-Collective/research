"""Do the first signs in signs.csv stand in the editions? Run: python3 check_signs.py   (needs internet, about 30 seconds)

Reads the live records of the electronic Babylonian Library: tablet SU-1951.173, column 4, and manuscript K.232 of corpus text L III.12.
For each line it compares three things with signs.csv: the first reading of the line, the number of its sign in Borger's list (ABZ),
and whether the sign list of the eBL gives that sign the value that the downward row needs.
Not covered: the clay itself. The program compares with the editions, not with the tablets.
"""
import csv
import json
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

API = "https://www.ebl.lmu.de/api/"


def get(path):
    out = subprocess.run(["curl", "-sSf", "-m", "60", API + path], capture_output=True, text=True)
    if out.returncode:
        raise SystemExit(f"could not read {API + path}: {out.stderr}")
    return json.loads(out.stdout)


def nisaba():
    """{line: (first reading, sign number)} for column 4 of SU-1951.173"""
    d, column, found, k = get("fragments/SU-1951.173"), "", {}, 0
    signs = d["signs"].split("\n")
    for line in d["atf"].split("\n"):
        if line.startswith("@"):
            column = line
        elif m := re.match(r"^(\d+)(['′]?)\.\s(\S+)", line):
            if column == "@column 4":
                found[int(m[1])] = (re.split(r"[-.]", m[3])[0], signs[k].split()[0])
            k += 1
    return found


def gula():
    """{verse: (first reading, sign number)} for K.232"""
    d = get("texts/L/3/12/chapters/Standard%20Babylonian/-")
    ids = [m["id"] for m in d["manuscripts"]]
    signs, found, k = d["signs"][0].split("\n"), {}, 0
    for line in d["lines"]:
        for m in (m for v in line["variants"] for m in v["manuscripts"]):
            if m["manuscriptId"] == ids[0] and m["atf"].strip():
                if line["number"].isdigit():
                    found[int(line["number"])] = (re.split(r"[-.]", m["atf"])[0], signs[k].split()[0])
                k += 1
    return found


def values(number):
    """The common syllables (index 1) of the sign with this number in Borger's list"""
    return {v["value"] for s in get(f"signs?listsName=ABZ&listsNumber={number}") for v in s["values"] if v.get("subIndex") == 1}


table = list(csv.DictReader(open(Path(__file__).parent / "signs.csv")))
numbers = sorted({row["list_number"] for row in table})
with ThreadPoolExecutor(4) as pool:
    poems = [pool.submit(nisaba), pool.submit(gula)]
    common = dict(zip(numbers, pool.map(values, numbers)))
edition, down = {"Nisaba": poems[0].result(), "Gula": poems[1].result()}, {"Nisaba": [], "Gula": []}
for row in table:
    reading, sign = edition[row["poem"]][int(row["line"])]
    number = row["list_number"]
    assert re.sub(r"[#?!*\[\]]", "", reading) == row["value_in_line"], (row, reading)
    assert sign == "ABZ" + number, (row, sign)
    assert row["value_in_row"] in common[number], (row, "is not a common value of this sign")
    damage = " (damaged)" if "#" in reading else ""
    print(f"{row['poem']} {row['line']:>2}  {row['sign']:<4}{row['first_word']:<16} in the line: {reading.rstrip('#')}{damage}; in the row: {row['value_in_row']}")
    down[row["poem"]].append(row["value_in_row"])
for poem, row in down.items():
    print(poem + ":", "-".join(row))
