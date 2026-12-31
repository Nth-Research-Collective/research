"""Which line edges spell a personal name, and how often does chance do the same?

Run:  python3 search.py tablets <folder of eBL fragment pages> [seed]
      python3 search.py verses  <folder of eBL fragment pages> <folder of eBL chapters> [seed]
      python3 search.py blocks  <folder of eBL fragment pages> <folder of eBL chapters> [seed]
      python3 search.py pairs   <folder of eBL fragment pages> <folder of eBL chapters> [seed]
      python3 search.py known   <folder of eBL fragment pages>
With the word "exact" at the end, a name may not carry an extra vowel. The data are not in this folder. README.md says how to download them from the electronic Babylonian Library.

tablets  An edge is a run of 6 or more consecutive lines of one face whose first (or last) sign is preserved.
verses   The same for the poems of the eBL corpus (genre L), with the first sign that most copies have. Read verse by verse,
         every second verse, and one sign per ruled stanza.
blocks   A block is a stretch of 8 or more lines between two rulings (or breaks, section breaks, ends of a column) with every first sign
         preserved. Which blocks spell a name (6 or more signs) and then a title of TITLES (2 to 5 signs), with no sign left over? Written
         when the find was known.
pairs    Where does a form of "descendant" (DESCENT, with or without "ša", of) stand directly before a name of 6 or more signs, and where
         does a title (2 to 5 signs) stand directly after one? On the edges of tablets, and for titles also in the poems. Written when the
         finds were known. DESCENT has liblibbu, libbilibbu, liplippu and lipilipu (CAD L 179) with b or p in either place, and all of them
         also with e, as in the row (li-ip-li-e-pi). The dictionary has no form with e, and without e the row is not found.
known    The three acrostics that name an author (Helle 2020, nos. 4.1 to 4.3), with lost signs marked "-", and with them restored.
A sign may stand for every syllable that the eBL editors read with it in at least 1 % of its uses (and at least 3 times).
A row spells a name of names.txt when its syllables, one per line, give all the letters of the name. Doubled letters and vowel length
do not count, Marduk may also be Maruduk, a name that ends in a consonant may carry one more vowel, and equal signs in a row count once.
Only names that take up 6 or more signs count, in every search.
Score of a hit: log10 of the chance that the same number of random edge signs spells this name at one given place, in any division into syllables
(the chances of all divisions are added, so this is an upper bound, and lines are treated as independent). The lower, the rarer.
Chance level: the same search on the same rows, with the signs of each row in random order (25 orders for tablets, 250 for verses).
For blocks, the first signs are put in random order in two ways: over a whole poem or tablet face, and inside each block (1000 and 100 orders).
Not covered: rows with a lost sign in the middle, and names that are not in names.txt. A low score does not prove a purpose.
"""
import json
import math
import random
import re
import sys
import unicodedata
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path

SHORTEST = 6
EXTRA = "" if sys.argv[-1] == "exact" else "aiu"
BLOCK = 8
TITLES = "āšip mašmašš ṭupšarr kal bar as ummân šang šāpir mahh nār apkall".split()     # exorcist (2), scribe, lamenter, diviner, physician,
DESCENT = ["li" + b + i + "l" + e + p + v + of for b in "bp" for i in ("", "i") for e in "ie" for p in "bp" for v in "uia" for of in ("", "ša")]    # see "pairs"
TEXT_LINE = re.compile(r"^[\w'’+]+[′']*\.\s")                                 # scholar, priest, overseer, prophet, singer, sage; with -u, -i or -a


def letters(s):
    """gab-bu, Gabbu and gābu all become gabu; sh, emphatic s and emphatic t become single letters."""
    s = s.lower().replace("ʾ", "").replace("-", "").replace("ḫ", "h").replace("š", "$").replace("ṣ", "&").replace("ṭ", "%")
    s = "".join(c for c in unicodedata.normalize("NFD", s) if not unicodedata.combining(c))
    return re.sub(r"(.)\1", r"\1", s)


def readings(line):
    """The readings of one transliterated line, one per sign."""
    line = re.sub(r"^\S*\.\s", "", line)
    line = re.sub(r"\([^)]*\)", "", line)
    line = re.sub(r"\{(\+)?([^}]*)\}", r" \2 ", line)
    line = re.sub(r"%\w+|\$\w+|[\[\]⸢⸣<>«»⌈⌉#?!*°/()]", "", line).replace("...", " X ")
    return [t for t in re.sub(r"[-.+:]", " ", line).split() if t not in ("|", "||", "&", ";", ",")]


def sign_names(line):
    return [re.sub(r"v\d+$", "", s) for s in line.split()]


def load_tablets(folder):
    """{museum number: (transliteration, sign names)}"""
    out = {}
    for f in sorted(Path(folder).glob("*.json")):
        for x in json.loads(f.read_text())["fragments"]:
            if x.get("atf") and x.get("signs"):
                out[x["_id"]] = (x["atf"], x["signs"])
    if not out:
        sys.exit(f"no transliterated tablets in {folder}")
    return out


def learn(tablets):
    """Count how the editors read each sign. Returns {(reading, sign): uses}."""
    uses = Counter()
    for atf, signs in tablets.values():
        lines = [l for l in atf.split("\n") if TEXT_LINE.match(l)]
        if len(lines) == len(signs.split("\n")):
            for a, s in zip(lines, signs.split("\n")):
                a, s = readings(a), sign_names(s)
                if len(a) == len(s):
                    uses.update(zip(a, s))
    return uses


def syllables(uses):
    """{sign: its syllables}"""
    count = defaultdict(Counter)
    for (reading, sign), n in uses.items():
        r = re.sub(r"[₀-₉\d]+$", "", reading)
        if r != "x" and re.fullmatch(r"[a-zšṣṭḫʾ]{1,4}", r):
            count[sign][letters(r)] += n
    return {s: [r for r, n in c.items() if r and n >= max(3, sum(c.values()) / 100)] for s, c in count.items()}


def rows_of(starts):
    """Unbroken rows of signs from a column in which None marks a lost sign; equal neighbours count once."""
    row = []
    for s in list(starts) + [None]:
        if s is None:
            if len(row) >= SHORTEST:
                yield row
            row = []
        elif not row or row[-1] != s:
            row.append(s)


def tablet_faces(tablets):
    """(museum number, [stretches of lines between rulings, gaps and column ends]); a line is (first sign, last sign), None if lost"""
    for number, (atf, signs) in tablets.items():
        lines, signs = atf.split("\n"), signs.split("\n")
        if sum(bool(TEXT_LINE.match(l)) for l in lines) != len(signs):
            continue
        k, faces = 0, [[]]
        for l in lines:
            if l.startswith(("@", "$")):          # new face or column, ruling, or gap
                faces.append([])
            elif TEXT_LINE.match(l):
                s, text, k = sign_names(signs[k]), l.split(None, 1)[1], k + 1
                left = s and s[0] != "X" and "/" not in s[0] and not re.match(r"[\[x(.…]", text)
                right = s and s[-1] != "X" and "/" not in s[-1] and not re.search(r"[\]x)…]\W*$", text)
                faces[-1].append((s[0] if left else None, s[-1] if right else None))
        yield number, faces


def tablet_rows(tablets):
    """[(museum number and edge, signs)]"""
    return [(f"{number}, {edge}", r) for number, faces in tablet_faces(tablets) for side, edge in enumerate(("first signs", "last signs"))
            for f in faces for r in rows_of(line[side] for line in f)]


def poem_blocks(folder, uses):
    """(chapter, [first signs of the verses between two rulings or section breaks of any copy])"""
    best = {reading: sign for (reading, sign), n in sorted(uses.items(), key=lambda x: x[1])}
    for f in sorted(Path(folder).glob("*.json")):
        blocks = [[]]
        for line in json.loads(f.read_text())["lines"]:
            if line["isBeginningOfSection"]:
                blocks.append([])
            seen = first_signs(line, best)
            blocks[-1].append(seen.most_common(1)[0][0] if seen else None)
            if any(re.search(r"^\$.*ruling", m["atf"], re.M) for v in line["variants"] for m in v["manuscripts"]):
                blocks.append([])
        yield f.stem, blocks


def first_signs(line, best):
    """How many copies of this verse begin with which sign"""
    seen = Counter()
    for m in (m for v in line["variants"] for m in v["manuscripts"]):
        if m["atf"].strip() and not re.match(r"[\[x(.…<$&|!%]", m["atf"]):
            r = readings(m["atf"])
            if r and r[0] in best:
                seen[best[r[0]]] += 1
    return seen


def verse_rows(folder, uses):
    """[(chapter and way of reading, signs)], the number of verses and the number of chapters that have verses"""
    best = {}
    for (reading, sign), n in sorted(uses.items(), key=lambda x: x[1]):
        best[reading] = sign
    out, total, chapters = [], 0, 0
    for f in sorted(Path(folder).glob("*.json")):
        starts, stanzas = [], []
        lines = json.loads(f.read_text())["lines"]
        chapters += bool(lines)
        for line in lines:
            seen = first_signs(line, best)
            starts.append(seen.most_common(1)[0][0] if seen else None)
            if line["isBeginningOfSection"] or not stanzas:
                stanzas.append([])
            stanzas[-1].append(seen)
        common = [sum(s, Counter()) for s in stanzas if len(s) > 1]
        one = [c.most_common(1)[0][0] if c and c.most_common(1)[0][1] >= 0.8 * sum(c.values()) else None for c in common]
        total += len(starts)
        for way, column in (("every verse", starts), ("odd verses", starts[::2]), ("even verses", starts[1::2]), ("one sign per stanza", one)):
            out += [(f"{f.stem}, {way}", r) for r in rows_of(column)]
    return out, total, chapters


def spellings(name):
    """The letter sequences that count as this name."""
    plain = {letters(name), letters(name).replace("marduk", "maruduk")}
    return plain | {p + v for p in plain for v in EXTRA if p and p[-1] not in "aeiu"}


def name_tree(names):
    """Letters as nested dictionaries; the key "name" marks the end of a name."""
    root = {}
    for name in names:
        for form in spellings(name):
            node = root
            for ch in form:
                node = node.setdefault(ch, {})
            node["name"] = name
    return root


KNOWN = {
    "Nabu-ushebshi, first prayer": "ša₂ na bu u₂ u₂ - eb ši a ši pi",
    "Nabu-ushebshi, first prayer, restored": "ša₂ na bu u₂ u₂ še eb ši a ši pi",
    "Nabu-ushebshi, second prayer": "ša₂ na bu u₂ u₂ šeb ši - - -",
    "Ashurbanipal": "a na ku aš - - - ap li ša₂ il su ka",
    "Ashurbanipal, restored": "a na ku aš šur ba ni ap li ša₂ il su ka",
    "Theodicy, restored": "a na ku sa ag gi il ki i na am ub bi ib ma aš₂ ma šu ka ri bu",
}


class Search:
    def __init__(self, tablets, names):
        self.uses = learn(tablets)
        self.syllables = syllables(self.uses)
        self.trees = {"name": name_tree(names), "title": name_tree(t + v for t in TITLES for v in "uia"), "descent": name_tree(DESCENT)}
        self.rows = tablet_rows(tablets)
        total, share = 0, Counter()
        for _, row in self.rows:
            total += len(row)
            for s in row:
                share.update(self.syllables.get(s, ()))
        self.share = {v: n / total for v, n in share.items()}        # how often an edge sign can be read as this syllable
        self.spell = lru_cache(maxsize=200_000)(self._spell)
        self.spells = lru_cache(maxsize=200_000)(self._spells)
        self.chance = lru_cache(maxsize=None)(self._chance)

    def _spell(self, signs, kind="name"):
        """The places in the tree of names (or titles, or words for descendant) that these signs can reach: {(place, last letter, did the last sign add a letter): node}"""
        if not signs:
            tree = self.trees[kind]
            return {(id(tree), "", True): tree}
        out = {}
        for (_, last, added), node in self.spell(signs[:-1], kind).items():
            for syllable in self.syllables.get(signs[-1], ()):
                n, l = node, last
                for ch in syllable:
                    if ch != l:
                        n = n.get(ch)
                        if n is None:
                            break
                    l = ch
                if n is not None and (n is not node or (added and syllable in "aeiu")):     # only a vowel sign may repeat a sound
                    out[id(n), l, n is not node] = n
        return out

    def _chance(self, name, n):
        """log10 of the summed chance of all ways to write the name with n signs, by the same rules as _spell"""
        total = 0
        for form in spellings(name):
            ways = {(0, "", True): 1.0}                              # (letters done, last letter, did the last sign add a letter): chance
            for _ in range(n):
                new = defaultdict(float)
                for (at, last, added), p in ways.items():
                    for syllable, share in self.share.items():
                        i, l = at, last
                        for ch in syllable:
                            if ch != l:
                                if form[i:i + 1] != ch:
                                    break
                                i += 1
                            l = ch
                        else:
                            if i > at or (added and syllable in "aeiu"):
                                new[i, l, i > at] += p * share
                ways = new
            total += sum(p for (at, _, added), p in ways.items() if at == len(form) and added)
        return math.log10(total)

    def hits(self, row, only_first=False):
        """Every name in this row, or at its first sign: (score, name, number of signs)"""
        out = set()
        for i in range(1 if only_first else len(row) - SHORTEST + 1):
            for j in range(i + 1, len(row) + 1):
                now = self.spell(tuple(row[i:j]))
                if not now:
                    break
                if j - i >= SHORTEST:
                    out |= {(round(self.chance(n["name"], j - i), 1), n["name"], j - i) for (_, _, added), n in now.items() if added and "name" in n}
        return sorted(out)

    def _spells(self, signs, kind):
        """Do these signs spell a title, or a word for descendant?"""
        return any(added and "name" in n for (_, _, added), n in self.spell(signs, kind).items())

    def after_descent(self, row):
        """The rarest name in this row that has a word for descendant directly before it: (score, name, signs of the word, signs of the name)"""
        return min(((h[0], h[1], j - i, h[2]) for i in range(len(row)) for j in range(i + 3, min(i + 9, len(row) - SHORTEST) + 1)
                    if self.spells(tuple(row[i:j]), "descent") for h in self.hits(row[j:], only_first=True)), default=None)

    def before_title(self, row):
        """The rarest name in this row that has a title directly after it: (score, name, signs of the name)"""
        return min((h for i in range(len(row) - SHORTEST - 1) for h in self.hits(row[i:], only_first=True)
                    if any(self.spells(tuple(row[i + h[2]:k]), "title") for k in range(i + h[2] + 2, min(i + h[2] + 5, len(row)) + 1))), default=None)

    def report_pairs(self, kind, rows, test, orders, seed):
        real = sorted((h, where) for where, r in rows if (h := test(r)))
        rng = random.Random(seed)
        found = sorted(h[0] for _ in range(orders) if (h := min((h for _, r in rows if (h := test(rng.sample(r, len(r))))), default=None)))
        print(f"{kind}: {real[:3] or 'none'}")
        print(f"  {len(found)} of {orders} searches on random orders have such a row. The best score of each:", *found)
        sys.stdout.flush()

    def whole(self, block):
        """The rarest name in this block if a title follows it and no sign is left over: (score, name, number of signs in the block)"""
        if len(block) < BLOCK or None in block:
            return None
        row = tuple(s for k, s in enumerate(block) if k == 0 or block[k - 1] != s)
        return min(((round(self.chance(n["name"], j), 1), n["name"], len(row)) for j in range(SHORTEST, len(row) - 1)
                    if len(row) - j <= 5 and self.spells(row[j:], "title")
                    for (_, _, added), n in self.spell(row[:j]).items() if added and "name" in n), default=None)

    def report_blocks(self, kind, texts, orders, seed):
        texts = [(where, blocks) for where, blocks in texts if any(len(b) >= BLOCK and None not in b for b in blocks)]
        full = [(where, b) for where, blocks in texts for b in blocks if len(b) >= BLOCK and None not in b]
        print(f"{kind}: {len(full)} whole blocks. Name and title fill:", *[(where, h) for where, b in full if (h := self.whole(b))] or ["none"])
        sys.stdout.flush()
        for way in ("over the whole text", "inside each block"):
            rng, rounds = random.Random(seed), []
            for _ in range(orders):
                found = []
                for _, blocks in texts:
                    signs = [s for b in blocks for s in b if s]
                    rng.shuffle(signs)
                    for b in blocks:
                        if len(b) >= BLOCK and None not in b:
                            new = [signs.pop() for _ in b] if way == "over the whole text" else rng.sample(b, len(b))
                            found += [h] if (h := self.whole(new)) else []
                rounds.append(min(found, default=None))
            found = sorted(h for h in rounds if h)
            print(f"  random orders {way}: {len(found)} of {orders} searches have such a block. The best:", *found[:5])
            sys.stdout.flush()

    def report(self, rows, orders, seed):
        real = sorted((h[0], where, h) for where, r in rows if (h := self.hits(r)))
        print("best rows (place, then every name in the row as score, name, signs):")
        for _, where, h in real[:6]:
            print("  ", where, *h[:4])
        sys.stdout.flush()
        rng = random.Random(seed)
        rounds = sorted(min((h[0] for _, r in rows if (h := self.hits(rng.sample(r, len(r))))), default=(0,)) for _ in range(orders))
        first = real[0][0][0]
        print(f"{sum(h[0] <= first for h in rounds)} of {orders} searches on random orders have a name at {first} or lower. The best score of each search:")
        print(" ", *(h[0] for h in rounds))


if __name__ == "__main__":
    if len(sys.argv) < 3 or sys.argv[1] not in ("tablets", "verses", "blocks", "pairs", "known"):
        sys.exit(__doc__)
    names = (Path(__file__).parent / "names.txt").read_text().split("\n")
    names = [n for n in names if n.strip()]
    sys.argv = [a for a in sys.argv if a != "exact"]
    s = Search(load_tablets(sys.argv[2]), names)
    print(len(names), "names;", len(s.rows), "tablet edges of", SHORTEST, "or more signs")
    if sys.argv[1] == "tablets":
        s.report(s.rows, 25, int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    elif sys.argv[1] == "pairs":
        seed, poems = int(sys.argv[4]) if len(sys.argv) > 4 else 1, verse_rows(sys.argv[3], s.uses)[0]
        s.report_pairs("descendant and name, tablets", s.rows, s.after_descent, 25, seed)
        s.report_pairs("name and title, tablets", s.rows, s.before_title, 25, seed)
        s.report_pairs("name and title, poems", poems, s.before_title, 250, seed)
    elif sys.argv[1] == "known":
        sign = {reading: number for (reading, number), n in sorted(s.uses.items(), key=lambda x: x[1])}
        for title, text in KNOWN.items():
            print(title + ":", [s.hits(r) for r in rows_of(None if x == "-" else sign[x] for x in text.split())])
    elif sys.argv[1] == "blocks":
        seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
        s.report_blocks("poems", poem_blocks(sys.argv[3], s.uses), 1000, seed)
        faces = tablet_faces(load_tablets(sys.argv[2]))
        s.report_blocks("tablets", ((n, [[first for first, _ in f] for f in fs]) for n, fs in faces), 100, seed)
    else:
        rows, verses, chapters = verse_rows(sys.argv[3], s.uses)
        print(verses, "verses,", chapters, "chapters,", len(rows), "rows")
        s.report(rows, 250, int(sys.argv[4]) if len(sys.argv) > 4 else 1)
