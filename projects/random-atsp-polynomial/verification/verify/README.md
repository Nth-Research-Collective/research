# Two finite permutation checks

Run in this directory with Python 3.8 or later. The script uses only the standard library. It has no inputs, randomness or network calls.

```sh
python3 -B check.py
```

Expected output

```text
PASS hook formula, 434 ordered profile pairs through n=7
PASS compression, 647773 triples through n=6
```

A permutation is a tuple of images on zero-based labels. The product `p q` applies `q` first. A profile is the list of cycle lengths, including fixed points.

- **Hook formula.** For every ordered pair of profiles through size 7, fix a representative `q` of the second profile and enumerate every `p` of the first. Compare the fraction for which `p q` is one cycle with the exact sum of the signed products of hook characters divided by the corresponding binomial coefficients and by the permutation size. Character values come from polynomial coefficients. One representative of the second profile suffices because simultaneous conjugation preserves cycle lengths and permutes the first class.
- **Compression.** For every size through 6, enumerate each `p`, each nonempty prefix of marked labels and every permutation `q` of that prefix extended by the identity elsewhere. Check that `p q` is one cycle exactly when the prefix meets every cycle of `p` and the first-return permutation of `p` on the prefix composed with `q` is one cycle. Any marked subset can be relabeled to a prefix.

A mismatch raises an exception with the inputs. These checks concern finite identities only. They do not test asymptotic probabilities or running-time bounds.
