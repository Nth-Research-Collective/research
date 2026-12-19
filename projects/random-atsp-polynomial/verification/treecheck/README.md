# Rectangular assignment tree and path encoding

Run in this directory with Python 3.9 or newer. The program uses only the standard library.

```sh
python3 check_tree.py
```

The default run uses seed 20261218, five full matrices at each size from 2 through 8 and independent pseudorandom 60-bit unsigned integer entries. Integer arithmetic gives exact costs. The checks require distinct minor values and unique optima. An unexpected tie stops execution and identifies the trial. The program never resamples an instance.

The following final line reproduces the reference run under Python 3.12.16.

```text
PASS matrices=35 rerootings=175 full_assignments=231160
```

For another small run, use `python3 check_tree.py --seed 19 --trials 3 --max-n 7`. Both time and memory grow at least factorially.

## What is checked

1. Enumerate the rectangular assignments obtained by removing the last row and leaving each possible column free. Compute the column potentials from the resulting minima.
2. Build the graph on columns from tight pairs in each remaining row. Verify that the graph is a tree and that rerooting at every column recovers the corresponding brute-force optimum. Check the last row's choice, the total optimum, and all tight arcs.
3. Generate every unordered family of vertex-disjoint paths directed toward the selected root, including singleton paths and the empty family. Try every bijection from path ends to starts that uses only nontight arcs. Keep untouched columns fixed.
4. Separately enumerate every full assignment. Check that its path encoding occurs exactly once, that it has the correct number of reconnecting arcs, and that the sum of their slacks equals its excess cost. Reject duplicate encodings, missing assignments and spurious outputs.

The printed array for each size counts assignments by number of reconnecting arcs, starting at zero. These finite checks exercise deterministic identities only. They do not test an asymptotic probability estimate, the conditional distribution of the tree or ATSP running time.
