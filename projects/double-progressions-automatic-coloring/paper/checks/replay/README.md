# Replay the finite certificates

Run with Python 3.8 or later from this directory:

```sh
python3 verify.py
python3 verify.py --index 352
```

The script uses only the Python standard library. It checks every finite
certificate for the two explicit colorings. It also rejects four deliberately
corrupted tables. The digit tests at selected indices are controls only.
The proof of infinite avoidance requires the paper argument or the Lean build.

Expected output for the first command:

```text
Seed: 2108 digits and 4556 residue tests
Addresses: 11 translates, 10912 nonconstant residue tests
Binary: 1296 signatures, survivors by step residue [18, 0, 0, 0, 0, 0, 0, 0, 0]
Controls: 10912 local ranks, digit and descent checks, four corruptions rejected
```

`tables.json` contains the input. Its arrays `G` and `T` reproduce the
arrays of Chunqing Liu and Chuyu Liu, [Hexagon 2612.04047v1](https://hexagonmath.org/abs/2612.04047v1),
under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
The values are unchanged. The JSON grouping is new. This construction uses
the arrays for every seed letter from 0 through 30.

To check the copied values, download
[the upstream `tables.tex`](https://hexagonmath.org/api/v1/works/2612.04047v1/source?path=tables.tex).
Then run `python3 verify.py --liu-tables path/to/tables.tex`.
