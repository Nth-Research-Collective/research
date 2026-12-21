# Lean build

Run from `research_initiatives/double-ap-automatic-lean`:

```sh
nice -n 10 bash lean/build.sh
```

The script uses Elan and Lean `leanprover/lean4:v4.34.1`. It builds
`Challenge.lean` before it imports the solution. It then compiles the unchanged
`candidate/DoubleAP.lean`, `Solution.lean`, and the fresh `Audit.lean`.
The only external Lean import is `Std`. The script uses a fresh temporary
module directory and does not use Mathlib. `Audit.lean` checks
`example : Challenge.frozen := @Solution.answer` and prints its axioms.

## 2026-12-21, baseline and formal statement bridge

- Candidate baseline: `nice -n 10 "$HOME/.elan/bin/lean" +leanprover/lean4:v4.34.1 -s65536 -j1 candidate/DoubleAP.lean`, exit 0. Its two axioms lines are the first two lines below.
- Standalone `lean/Challenge.lean` check exposed two missing `Decidable` instances in the example tests, exit 1. Unfolding `Triple` and `Quadruple` in the tests fixed this without changing their predicates. The standalone reference and candidate both then exited 0.
- First full `nice -n 10 bash lean/build.sh`: exit 0 with the axioms below. It warned about two deprecated rewrite lemmas. The second full build followed the warning fix. Exit 0, no warnings.

```text
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
'DoubleAP.brown_jungic_poelstra_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'DoubleAP.Binary.binary_clause' depends on axioms: [propext, Quot.sound]
'Solution.answer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

SHA-256 for the successful full build:

```text
94775eaa602091479e73ca0fac72c1b6a2de65807f6ae370096edc585bbbe0aa  lean/Challenge.lean
5cb7407695f4f40306242acebf01890796d7da370ab3ef5274e9d355d3c31be3  lean/Solution.lean
d62dce7d29a2941d860a94edcf460d9e6db9b959cad8173c97dc5ded7ac71686  lean/Audit.lean
3a7df2d7c6fe9f7ec12a52681ec68d88ea574893c94989a8026a5df1d37537b8  lean/build.sh
eea33fc95c33d562d93afe56e08d266fc18eb265eddb6dfa812f5cc0d6dfc351  candidate/DoubleAP.lean
```

The project sources contain no `sorry`, `admit`, `native_decide`, extra axiom
declaration, `unsafe`, elaboration override, instance, or notation declaration.
The finite certificates use `decide +kernel`. The project imports only the
pinned standard library and these three local modules. The dependency audit
reports only standard axioms for the exact frozen claim.

## 2026-12-21, independent replay turn

No paper or Lean input changed. The source hashes above still apply.
An extra `nice -n 10 bash lean/build.sh` run hit the shell's 120-second
foreground limit while compiling `DoubleAP.lean`. The shell sent signal 15.
It returned no axiom output. This is not a failed theorem or a successful replay.
The same command ran detached and exited 0, with the three axiom lines above.
Its log is
`/var/folders/v7/470y835s4hg2c12v5cl55b7c0000gn/T/opencode/double-ap-build-audit.log`.

## 2026-12-21, review manuscript builds

After each manuscript change, a detached `nice -n 10 bash lean/build.sh`
run checked the unchanged Lean sources above. The script checked the exact
frozen theorem after each revision. Each exit code was 0.

| Manuscript change | SHA-256 of `review/main.tex` | Exit code |
|---|---|---|
| v1, first private review text | `b200a3954bf1f84a6f617e545bc194c5bf570e5c266730d6ab684163641acba4` | 0 |
| v2, fixed two overfull paragraphs and citation location | `96736bafd4eebdc38cf58f756dc729e7faa6d66c5c8d3b9598ae73931a0b1b3f` | 0 |
| v3, added the step-by-step box and parameter table | `9659c89e8874715827f8f1838e0deba168a471f38695cde13af727bfda676641` | 0 |

All three runs printed these lines:

```text
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
'DoubleAP.brown_jungic_poelstra_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'DoubleAP.Binary.binary_clause' depends on axioms: [propext, Quot.sound]
'Solution.answer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The Opus referee independently ran `bash lean/build.sh` on v3. It exited 0
and reported the same three standard axioms for `Solution.answer`.
The referee found a truncated script hash above. The corrected hash comes
from `shasum -a 256 lean/build.sh`. No script, proof, or paper input changed.
