# Ordinary Thompson Sampling Has Bayesian Regret at Most 2d√T in Linear Bandits

## Result

Thompson sampling draws an environment from its posterior each round and plays the best action for that draw. Gouverneur, Rodríguez-Gálvez, Oechtering and Skoglund (2024) asked whether the original algorithm, which updates after every observation, has Bayesian regret O(d√T) in d-dimensional linear bandits, without the √(log T) factor of Dong and Van Roy (2018) and without changing the algorithm.

The answer is yes. Under a known prior with finite second moment, bounded features, i.i.d. contexts and conditional reward second moment at most one, exact Thompson sampling has expected regret at most d/√t in round t and total Bayesian regret at most 2d√T. This holds for every prior and every action set, including continuous menus.

The proof extends to increasing generalized linear links with bounded secant slopes. For finite menus with K actions per context and S contexts, ordinary Thompson sampling and the minimax optimal policy both have Bayesian regret Θ(min{T, √(DLT)}), where D = min(d, KS) and L = min{D, 1 + log K, 1 + log(KS/D)}.

This paper is not peer reviewed.

## Paper and archive

- Publication and permanent archive (version 2): [doi:10.5281/zenodo.25469180](https://doi.org/10.5281/zenodo.25469180)
- All versions: [doi:10.5281/zenodo.25465118](https://doi.org/10.5281/zenodo.25465118)
- [PDF](paper/paper.pdf) and LaTeX source ([paper.tex](paper/paper.tex))
- [Checks](paper/checks/): what the script verifies

Version 2 adds a comparison with Hamidi and Bayati (2021) and Kalkanlı and Özgür (2020). The theorems are unchanged.

The `paper/` folder matches the Zenodo archive.

## Run the checks

The checks need a POSIX shell and Python 3.10 or later. They use the standard library only and no network access. From the repository root, run:

```sh
(cd projects/thompson-sampling-optimal/paper && shasum -a 256 -c SHA256SUMS.txt)
sh projects/thompson-sampling-optimal/paper/checks/replay.sh
```

A passing run ends with `PASS`. The script runs twice, once in normal mode and once with `-O`.

The checks cover finite examples and discrete calculations in exact rational arithmetic. They do not prove the theorems. The paper proves them.
