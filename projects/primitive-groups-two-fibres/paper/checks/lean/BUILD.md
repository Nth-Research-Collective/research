# Lean build record

## 2026-12-20: seed replay and independent claim freeze

Working directory: `research_initiatives/primitive-two-fibres-lean/candidate`.
Use `export PATH="$HOME/.elan/bin:$PATH"`. `lake update` exited 0 and unpacked the pinned Mathlib cache.
Lean: `leanprover/lean4:v4.34.1`, commit `5045d0056413266e57c625dcd7c365b10e377c52`.
Mathlib HEAD: `d13f23b723b8a846827a245b89c10fc7d3f11612`.

| SHA-256 | File |
|---|---|
| `a52017586bee68636f9138d16b122878afc0395e84605db2bb7eef7665053e5e` | `candidate/Primitive.lean` |
| `145e4b5eec8f55cd64b748828b8ebd99273adbc60f5a2e80b644c670ca1f33eb` | `candidate/TwoFibres.tex` |
| `98d274d10d574097dab8465e2ee1d7155085adfc966edeec508156a56998539b` | `candidate/lake-manifest.json` |
| `80d53347a32ab6d601572e9e48c3da0b0c9e26e63e71e851344d9effbc1c0b85` | `lean/Challenge.lean` |
| `20bc10f86a7d2a7ba21ef8271f839a92c2dbe6ee9be63e00c65648cc04998b76` | `claim.md` |

`nice -n 10 lake env lean -DwarningAsError=true Primitive.lean` exited 0 on the seed and after each edit to `Challenge.lean`. This seeds the axiom baseline:

```text
'TwoClasses.synchronization' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`nice -n 10 lake env lean -DwarningAsError=true ../lean/Challenge.lean` exited 0 on the final frozen reference. It imports Mathlib only. Earlier drafts exited 1 because the subgroup import was missing and the permutation coercion needed an explicit function. The seed proof built in both trials. The first command attempt also exited 1 because this Lean version does not recognize `--wfail`. Its replacement uses `-DwarningAsError=true`.

The seed source scan found no `sorry`, `admit`, `native_decide`, axiom declarations, or overrides. The transitive axiom report contains no `sorryAx` or compiler-trust axiom. No seed paper or proof source changed. A proof of `Challenge.frozen`, rebuilt with a fresh type match in a separate file, is still pending.

## 2026-12-21: exact subgroup theorem

From the repository root:

```sh
nice -n 10 bash research_initiatives/primitive-two-fibres-lean/lean/build.sh
```

Exit: **0**. The pinned version and revision are unchanged. The script checks the seed hash before generating the core. The only changes to the core are a universe declaration and three `Type u` binders. It compiles `Challenge.lean` first. It then compiles the core and `Solution.lean`. A new Lean process checks `Match.lean` against the separately compiled reference.

```text
'TwoClasses.synchronization' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.answer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

| SHA-256 | File |
|---|---|
| `80d53347a32ab6d601572e9e48c3da0b0c9e26e63e71e851344d9effbc1c0b85` | `lean/Challenge.lean` |
| `24fa26fed2f69740723a1668533b306738ac331f1ee6367a9176d072fe86c057` | `lean/Solution.lean` |
| `9780492425b38c2fab3bc4103cbf542a58513b209de91baf8b58252279350381` | `lean/Match.lean` |
| `b1a7459b82ca898d2e8e3dcc3fce60a73b5d9dcbb2d9b33f238e014cd702ca54` | `lean/build.sh` |
| `ff476e880173f28d575af22de8a8ad3fa280bf8a66004ecf995c08470cf01f20` | generated `TwoFibresCore.lean` |

The first invocation exited 1. Lean rejected the coercion from `Submonoid (Function.End X)` to `Set (X → X)`. The error-recovery axiom report on that invocation included `sorryAx`. The corrected solution uses explicit set membership. The second invocation produced the clean report above. No manuscript source changed. The local sources contain no placeholders, compiler-trust tactics, axiom declarations, new notation, macros, elaborators, instances, or runtime overrides. Their other imports are from the pinned Mathlib and Lean toolchain.

## 2026-12-21: clean rebuild after final manuscript freeze

From the repository root (after wiping `candidate/.lake/two-fibres-proof` for a clean rebuild following the final `paper/main.tex` edit):

```sh
rm -rf research_initiatives/primitive-two-fibres-lean/candidate/.lake/two-fibres-proof && nice -n 10 bash research_initiatives/primitive-two-fibres-lean/lean/build.sh
```

Exit: **0**. Toolchain `leanprover/lean4:v4.34.1` (commit `5045d0056413266e57c625dcd7c365b10e377c52`), Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

```text
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
'TwoClasses.synchronization' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.answer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

| SHA-256 | File |
|---|---|
| `d848500b59d451da8df97f477959e964422d2ff4898974803d936e4bb002d9dc` | `paper/main.tex` |
| `0854820ffec9f1b40690b1174e088bbd9fa8b7afa7d8cd588ce275869822faf6` | `paper/main.pdf` |
| `a52017586bee68636f9138d16b122878afc0395e84605db2bb7eef7665053e5e` | `candidate/Primitive.lean` |
| `80d53347a32ab6d601572e9e48c3da0b0c9e26e63e71e851344d9effbc1c0b85` | `lean/Challenge.lean` |
| `24fa26fed2f69740723a1668533b306738ac331f1ee6367a9176d072fe86c057` | `lean/Solution.lean` |
| `9780492425b38c2fab3bc4103cbf542a58513b209de91baf8b58252279350381` | `lean/Match.lean` |
| `b1a7459b82ca898d2e8e3dcc3fce60a73b5d9dcbb2d9b33f238e014cd702ca54` | `lean/build.sh` |
| `2617ff4ec88cf9434e29e5df3819716c62a5450c736891f4cbd6706c53069ced` | `replay/verify.py` |

All Lean sources and hashes are unchanged from the exact subgroup build above. No `sorry`, `admit`, `native_decide`, or nonstandard axioms appear anywhere in the dependency chain.
