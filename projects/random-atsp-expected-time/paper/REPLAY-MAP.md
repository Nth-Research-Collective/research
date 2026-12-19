# Finite replay map for the article

## Reference and limits

The reference is `main.tex`, SHA-256
`b2051b4d0b9f3bca8df71d40ecc654f4474ce16cbbf71be47fae5fe57c28a58f`.
The compiled `main.pdf` has SHA-256
`6445545f8268db70d47a1c75ac1bd20a77a567a7b37f956ba96e6537ecab05cf`.
The table retains the section and equation numbers from revision `4e3e982d`.
The source index below uses the article line numbers.

The replay reproduced all 35 checks against 11 saved outputs after the edits.
Both damaged-reference controls detected the error.
The checks cover finite examples, not the asymptotic claims or the full algorithm.
Some scripts belong to earlier arguments. Their nearest related passage is not an
assertion that the paper uses the same algorithm or proves the same identity.
`No direct statement` means that this map does not identify an exact statement in
the reference. Each script keeps its existing inputs, seeds, and pass conditions.

## Checks

Paths are relative to `replay/`. Each row is one program in `run.py`.

| Program | Finite calculation | Reference statement and limit |
|---|---|---|
| `prices/check_palette.py` | Counts reservoir hits, path deletions, and loads with overlapping layers. | Lemma 30 `lem:survive`, Section 13.1, and (10.6) `eq:walkdelete`. These are finite models of the bounds. |
| `prices/check_prices.py` | Compares exact weighted forward wiring counts with upper bounds and integrates a discrete price tail. | Section 15.2, the weighted forward count before (15.4). This does not test its asymptotic bound. |
| `prices/check_probes.py` | Enumerates injection and wiring completions, disclosure transitions, and rejection witnesses. | (17.1) `eq:pairlaw`, Section 17.2, and Lemma 34 `lem:completed`. It does not test the full domination proof. |
| `prices/check_skeleton.py` | Reconstructs exposed tables, persistent cycles, common paths, and forced closures in finite histories. | (14.1) `eq:stable` and Lemma 32 `lem:pieces`. No random-price estimate is tested. |
| `prices/check_terminal.py` | Decodes switch descriptions, checks two-link updates, and compares finite reserve and image distributions. | Lemma 31 `lem:prescribed` and Lemma 27 `lem:probe`, including (10.8) `eq:reserve`. This is not the joint error estimate. |
| `stages/check_bigscale.py` | Checks splice inversion, spaced repairs, length sums, and seeded epoch updates. | Proposition 5 `prop:last`, especially Sections 18.1 and 18.4. It does not test the moment bound. |
| `stages/check_exponents.py` | Checks rational coefficient inequalities for finitely many parameter values. | Lemma 8 `lem:mainphase`, Sections 4.3 and 11.5, and Proposition 5 `prop:last`. It does not bound lower-order terms. |
| `stages/check_inverse.py` | Checks single-hit failure witnesses, return traces with collisions, and rational exponent comparisons. | Lemma 29 `lem:failedlist`, Section 11.3. It does not establish conditional probabilities. |
| `stages/check_lowrank.py` | Checks finite combinatorial eighth-moment expansions and sampling bounds. | Lemma 7 `lem:initial`, Section 12.2 and (12.3) `eq:rankcharge`. It does not establish the uniform moment estimate. |
| `stages/check_smallscale.py` | Lifts chain cycles, checks parity and support, and decodes retained path unions. | Lemma 21 `lem:preparation`, Sections 8.4–8.5. It does not test the preparation probability. |
| `stages/check_tiny.py` | Erases repeated closed-walk segments, checks spare-tail hits, and counts partially exposed labelings. | Lemma 27 `lem:probe`, (10.6) `eq:walkdelete`, and Section 10.3. It does not prove the probe bound. |
| `stages/check_windows.py` | Compares finite split-tree tour minima, inverse wiring, changed rows, and cycle persistence. | Lemma 6 `lem:reverse` and Lemma 32 `lem:pieces`, Sections 11.4 and 14.2. The finite tie rule differs from the almost-sure assumptions. |
| `assignment/check_bridge.py` | Checks alternating cuts, cycle joining, and endpoint rotations on finite paths. | Lemma 35 `lem:fewcycles`, Section 18.2. It does not test the random graph tail. |
| `assignment/check_conflicts.py` | Reconstructs sequential deletion conflicts and compares them with simultaneous deletions. | No direct statement identified. The earlier conflict-reduction argument is not a stated premise of the reference. |
| `assignment/check_cuts.py` | Checks cycle exchanges, path rotations, and failed-search forest certificates. | Lemma 35 `lem:fewcycles`, Section 18.2. The examples do not test its probability bound. |
| `assignment/check_dynamic.py` | Enumerates inverse pins, changed-cycle persistence, and finite priority-order bounds. | Lemma 6 `lem:reverse` and Sections 11.4 and 15.3, including (15.5) `eq:pinorder`. |
| `assignment/check_girth.py` | Checks short-gap cycle bounds, odd-cycle joining, and a finite layer-incidence inequality. | Lemma 22 `lem:onetest`, Lemma 23 `lem:layers`, and Section 9.3. It does not test their asymptotic estimates. |
| `assignment/check_hazard.py` | Computes rational uniform-tree weights, cofactors, path sums, and finite support averages. | Section 5.2, the general cofactor identity before (5.2) `eq:treeweight`. The script does not test the specialized exponential formula (5.2). |
| `assignment/check_rowtransfer.py` | Checks row-deletion reconstruction, coordinate slopes, and endpoint inequalities on seeded integer costs. | No direct statement identified. The grouped weighted transfer is not the reverse-count identity (4.1). |
| `assignment/check_stages.py` | Compares forward and reverse split trajectories and finite cut counts for discrete costs. | Lemma 6 `lem:reverse` and (4.1) `eq:reverse`. It does not test the continuous Jacobian. |
| `assignment/check_twosided.py` | Enumerates an earlier two-sided branching rule, certificates, and optimal tours. | No direct statement identified. Lemma 3 `lem:coverage` concerns the reference's different split rule. |
| `mean/check_blocks.py` | Checks a block-pinning solver, contraction, and label exposure counts, including shortest-choice bias. | No direct statement identified. Lemma 3 `lem:coverage` uses one-arc splitting, not this block rule. |
| `mean/check_forcing.py` | Checks forced-tour prefix weights, telescoping increments, price restoration, and forest counts. | No direct statement identified. Lemma 6 `lem:reverse` reconstructs assignment splits, not this forced-tour process. |
| `mean/check_prices.py` | Checks marked price restoration, deletion reflections, and finite wiring-mass bounds. | No direct statement identified. These earlier price transformations are not the exact insertion formula in Lemma 6 `lem:reverse`. |
| `mean/check_spectral.py` | Checks finite permutation-fiber cancellation and conjugation-average identities. | No direct statement identified. Section 7.3 uses exterior powers, not this spectral comparison. |
| `mean/check_support.py` | Checks a four-city obstruction, swap selections, support graphs, and binary-prefix coupling. | Proposition 36 `prop:old` uses a related obstruction. Section 3.2 `sec:data` uses binary-prefix coupling. The swap and support checks have no direct statement identified. |
| `tworound/check_solver.py` | Compares the earlier two-round solver and its cutoffs with exhaustive and seeded tour minima. | Proposition 36 `prop:old`, Section 19. This does not run the new staged algorithm. |
| `tworound/check_anchored.py` | Compares a rational exterior-minor expression with direct conjugator averages. | Lemma 18 `lem:marked`, identity (7.2) `eq:marked`. It does not test the asymptotic error. |
| `tworound/check_reverse.py` | Restores deleted costs from increments along finite earlier-search paths. | No direct statement identified. The reference's reverse count is for exit pinning, not this clause search. |
| `repair/check_solver.py` | Compares the separate repair solver with brute-force minima at two test cutoffs. | No direct statement identified. Proposition 5 `prop:last` describes a different last search. |
| `verify/check.py` | Checks a finite conjugacy-class hook formula and first-return compression. | Section 7.3 uses the determinant identity in Lemma 18 `lem:marked`, and Section 7.4 uses first return. The hook formula is not stated there. |
| `treecheck/check_tree.py` | Checks rectangular-tree coordinates, assignment slack sums, and unique path encodings. | (5.1) `eq:slacks` and Section 6.2. The finite enumeration does not test list moments. |
| `auditcheck/check_overlap.py` | Checks private-interval factorization, conditional permutation counts, finite inclusion-exclusion, and category coefficients. | Lemma 15 `lem:joining`, especially Sections 7.3–7.4. Its early-randomization control shows why those finite operations cannot be interchanged. |
| `shared/check_shared_slot.py` | Counts common-wiring completions and forced returns, and contrasts actual acceptance with an unrestricted branch. | (17.1) `eq:pairlaw` and Lemma 34 `lem:completed`. The finite control does not establish the general bound. |
| `prescribed/check_return.py` | Checks that a direct switch from a moved row returns its current column, not its original column. | Lemma 27 `lem:probe` and Lemma 31 `lem:prescribed`, Sections 10.3 and 13.2. |

## Source index

Use these lines in `main.tex` to locate the related argument. A dash means that
the program tests a different rule or has no direct counterpart. A comparison
with a different rule does not check the current rule.

| Program | Source lines |
| --- | --- |
| `prices/check_palette.py` | 3144, 4169–4182 |
| `prices/check_prices.py` | 4590, 4602–4630 |
| `prices/check_probes.py` | 4938–4965, 4982–5006, 5054 |
| `prices/check_skeleton.py` | 4385, 4414–4452 |
| `prices/check_terminal.py` | 3003, 3282, 4272 |
| `stages/check_bigscale.py` | 380, 5333, 5688 |
| `stages/check_exponents.py` | 380, 658, 675, 3924 |
| `stages/check_inverse.py` | 3619–3621 |
| `stages/check_lowrank.py` | 639, 4065–4079 |
| `stages/check_smallscale.py` | 1957, 2116–2122 |
| `stages/check_tiny.py` | 2982–3003, 3144 |
| `stages/check_windows.py` | 568, 3792, 4414–4445 |
| `assignment/check_bridge.py` | 5427–5434, 5490–5514 |
| `assignment/check_conflicts.py` | – |
| `assignment/check_cuts.py` | 5427–5434, 5472–5483, 5502–5514 |
| `assignment/check_dynamic.py` | 568, 3792, 4665–4676 |
| `assignment/check_girth.py` | 2325, 2519–2549 |
| `assignment/check_hazard.py` | 830–847, special case 855–857 |
| `assignment/check_rowtransfer.py` | – |
| `assignment/check_stages.py` | 568–574 |
| `assignment/check_twosided.py` | – Compare the coverage rule at 323. |
| `mean/check_blocks.py` | – Compare the coverage rule at 323. |
| `mean/check_forcing.py` | – Compare the reverse count at 568. |
| `mean/check_prices.py` | – Compare the reverse count at 568. |
| `mean/check_spectral.py` | – Compare the exterior powers at 1438. |
| `mean/check_support.py` | 445–456, 5814–5823. No direct reference for swaps or support. |
| `tworound/check_solver.py` | 5814–5823, 5836–5847 |
| `tworound/check_anchored.py` | 1445, 1496–1500 |
| `tworound/check_reverse.py` | – Compare the reverse count at 568. |
| `repair/check_solver.py` | – Compare the last search at 380 and 5333. |
| `verify/check.py` | 1438–1466, 1590 onward. These lines do not state the hook formula. |
| `treecheck/check_tree.py` | 785–788, 1038–1053 |
| `auditcheck/check_overlap.py` | 1258, 1438, 1590 onward |
| `shared/check_shared_slot.py` | 4944–4948, 5054 |
| `prescribed/check_return.py` | 3003, 4272, 4317–4319 |

## File changes and checksums

Only the first docstring line changed in each script below. The first hash
identifies the previous file. The replay manifest uses the second hash.

| File under `replay/` | Before SHA-256 | After SHA-256 |
|---|---|---|
| `prices/check_probes.py` | `4036e3b0c66d1598d4ed6881c82c119a5f331e970155252a586351083845237e` | `44b50f7ca54a7cbf9fb55a9f91f31658e51f561cfdfb251719f7381fd363f7ba` |
| `assignment/check_bridge.py` | `132764113d667ed762cf305249c74de3a45df7255b27698073b22cbcb51b633c` | `760b5e888e72c29d76f98053ac49281d70f5c11863158cc68006e74592c13c5f` |
| `tworound/check_anchored.py` | `d9d6b8ca9cf24d972852e7164a9f854253ff361af519a445a08bf3eee08a574f` | `4d4f5e1ac08bc3a2f375744e5d82932546f6fc9dc0041396c69b00caacf079f0` |

The original manifest rejected exactly these three files. Replacing only those
three hashes gives the checked `replay/SHA256SUMS.txt` digest
`69740a64780e151964aa748cbccf2e137d11aed6c6e35aded88468e57d002aa1`.
All 49 entries match. No output reference changed.

Static verification reconstructed each original file by replacing its new first
line with its old first line. All three reconstructed SHA-256 values matched the
before values. Their Python ASTs also matched after removing the module
docstring. Reading the module docstring returns the new text. The replay
used the edited files and the updated manifest.

Repeat the static check from the initiative directory:

```sh
python3 - <<'PY'
import ast, hashlib
from pathlib import Path

root = Path('paper-expected/replay')
cases = [
    ('prices/check_probes.py', 'Exact finite checks for the probe and rejection rules in Section 17.',
     'Exact finite checks for the probe and rejection rules of probe.tex.',
     '4036e3b0c66d1598d4ed6881c82c119a5f331e970155252a586351083845237e'),
    ('assignment/check_bridge.py', 'Finite replay for the alternating cut construction in Section 18.2.',
     'Finite replay for the alternating cut construction in bridge.tex.',
     '132764113d667ed762cf305249c74de3a45df7255b27698073b22cbcb51b633c'),
    ('tworound/check_anchored.py', 'Finite check of the conjugation identity (7.2) using exterior minors.',
     'Exact check of equation (H), using exterior minors in a rational basis.',
     'd9d6b8ca9cf24d972852e7164a9f854253ff361af519a445a08bf3eee08a574f'),
]
for name, new, old, original_hash in cases:
    current = (root / name).read_text()
    assert current.count(new) == 1
    original = current.replace(new, old, 1)
    assert hashlib.sha256(original.encode()).hexdigest() == original_hash
    before, after = ast.parse(original), ast.parse(current)
    before.body.pop(0)
    after.body.pop(0)
    assert ast.dump(before) == ast.dump(after)
    print('PASS header-only and AST:', name)
PY
```

To check the package alone, run `python3.12 -I -B replay/run.py` from this directory.
