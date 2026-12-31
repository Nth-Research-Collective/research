# Two hidden names in Babylonian poems

Tables and programs for the paper "Two hidden names in Babylonian poems: Izkur-Marduk the exorcist, and a descendant of Gabbu-ilāni-ēreš".

In two Babylonian poems the first signs of consecutive lines spell a name when they are read downward:

- *Nisaba and Wheat*, closing hymn (SU 1951,173 + 1952,100 + 1952,142, last column, lines 8 to 22):
  li-ip-li-e-pi ša ga-ab-bu-i-la-ni-e-re-š(a), "descendant of Gabbu-ilāni-ēreš"
- *Syncretistic Hymn to Gula* (K.232 + K.3371 + K.13776, verses 7 to 16):
  iz-ku-ur-mar-ru-du-uk a-ši-pu, "Izkur-Marduk, exorcist"

## Result

In two Babylonian poems without a known author, the first signs of consecutive lines spell a name when they are read downward. In the hymn that closes *Nisaba and Wheat*, fifteen lines give "descendant of Gabbu-ilāni-ēreš". In the *Syncretistic Hymn to Gula*, ten verses give "Izkur-Marduk, exorcist". I take both as signatures. This is an inference. The first names a family, and the second names a man who may be the poet, a patron or a reviser.

The research system Beyond, developed by Nth Research Collective, assisted with the search, the comparison with the sources, the programs and the drafting. The author is responsible for the content.

## Paper and archive

- Publication and permanent archive: [doi:10.5281/zenodo.25826144](https://doi.org/10.5281/zenodo.25826144)
- All versions: [doi:10.5281/zenodo.25826143](https://doi.org/10.5281/zenodo.25826143)
- [PDF](paper/paper.pdf), LaTeX source ([paper.tex](paper/paper.tex), build with XeTeX) and [figure1.pdf](paper/figure1.pdf)

The `paper/` folder matches the Zenodo archive. The source file has no email address, and its name in the archive is `hidden-signatures.tex`.

## Check the files

From the repository root, run:

```sh
(cd projects/hidden-signatures/paper && shasum -a 256 -c SHA256SUMS.txt)
```

This checks that the files match the published checksums. It does not check the readings.

## Check the two readings (half a minute)

    python3 check_signs.py

This needs Python 3.9 or later, `curl` (7.71 or later) and an internet connection. It reads the two editions from the electronic Babylonian Library (eBL),
compares the first sign of each line with `signs.csv`, and prints the two rows. It compares with the editions, not with the clay.

## The other programs

| Command | What it repeats | Time |
|---|---|---|
| `python3 check_colophons.py` | the count of gab-bi and gab-bu in the closing notes of 97 tablets (Section 2.3) | 1 minute, needs internet |
| `python3 download.py DATA` | downloads the eBL texts for the programs below, about 0.3 GB | several hours (the server is slow; a second start continues where the first one stopped) |
| `python3 counts.py DATA/tablets` | the counts of "gods all" and "all gods" (Section 2.5) and of kul-lat, ku-ul-lat, ku-ul-la-at and ku-ul-la-tu₄ (Section 3.1) | 10 seconds |
| `python3 search.py tablets DATA/tablets 1` | the search on tablet edges (Section 5), 25 random rounds; the paper used the numbers 1 to 6 as the last word, 150 rounds together | 1.5 minutes each |
| `python3 search.py verses DATA/tablets DATA/chapters 1` | the search on the poems (Section 5), 250 random rounds; the paper used 1 and 2, 500 rounds together | 1 minute each |
| `python3 search.py blocks DATA/tablets DATA/chapters 1` | the test of whole blocks (Section 5): a name of six or more signs and then a title of two to five signs. The signs are shuffled in two ways, over the whole text and inside each block, with 1,000 random rounds for poems and 100 for tablets in each way; the paper used 1 to 4, 4,000 and 400 rounds in each way | 1 minute each |
| `python3 search.py pairs DATA/tablets DATA/chapters 1` | the tests of "descendant" directly before a name, and of a title directly after a name, for names of six or more signs (Section 5), 250 random rounds for poems and 25 for tablets; the paper used 1 to 4, 1,000 and 100 rounds together | 4.5 minutes each |
| `python3 search.py tablets DATA/tablets 1 exact` | the search on tablet edges without the added vowel (Section 5); the word `exact` also works with `verses` | 1.5 minutes |
| `python3 search.py known DATA/tablets` | the search on the known acrostics (Section 5) | 15 seconds |

The paper uses the eBL as it was on 30 December 2026. The library grows, so later counts can differ a little.

Limits: `search.py` leaves out 286 of the 39,897 tablets with text, because their lines and their sign lists in the eBL do not have the same length.
Two sets of numbers in the paper are not computed here: that the name stands directly after the word for "descendant" on 94 of the 97 tablets
(counted from the same records), and the numbers of texts in ORACC (counted in its public JSON files, December 2026).

## Files

- `signs.csv`: the 25 signs, with their number in Borger's sign list (ABZ), the opening word of the line, its meaning, the value in the row and the state of the sign
- `colophons.csv`: the 97 tablets that name Gabbu-ilāni-ēreš in a closing note, the sign after gab-, and whether it is preserved or restored
- `names.txt`: 18,019 personal names from the ORACC glossaries

## Credits and licences

- Transliterations: electronic Babylonian Library, LMU Munich, CC BY-NC-SA 4.0. *Nisaba and Wheat* was transliterated there by Enrique Jiménez,
  the *Syncretistic Hymn to Gula* was edited there by Elizabeth Bennett. The earlier editions and drawings are by O. R. Gurney, F. W. Geers and W. G. Lambert.
- `names.txt`: from the glossaries of ORACC (oracc.museum.upenn.edu), CC BY-SA 3.0, and shared under the same licence.
- `signs.csv` and `colophons.csv` contain readings of the eBL and are shared under CC BY-NC-SA 4.0.
