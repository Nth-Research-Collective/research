# Finite checks

`check_linial_lifts.py` uses Python 3.10 or later and the standard library only. It reads no datasets and makes no network requests. Run it without `-O`. A passing run ends with `All finite checks passed.` It takes about 12 seconds on an M1 Max. A failed assertion returns a nonzero exit code.

The script compares full undirected Hamilton cycle searches with directed completion over distinct routes. The comparison covers all normalized lifts of the 12-vertex base at lift sizes 2 and 3, and both small simple bases at lift size 2. Other checks cover the permutation constraints, the exact rational bounds, the base graph properties, and finite directed moment identities.

These finite checks do not establish the limit. The paper proves the asymptotic statements.
