# Waypoint: Exact Gap-Affine DNA Alignment with a 10× Median Speedup over BiWFA on a Mixed Long-Read Benchmark

Waypoint computes exact pairwise DNA alignments under single and dual gap-affine scoring. In the reported tests, its optimal scores match WFA2 and its alignment traces pass the validity checks.

The benchmark compares Waypoint with Bidirectional Wavefront Alignment (BiWFA). The table reports median speedups for reads of 10–500 kbp and 1–15% measured divergence.

| Long-read benchmark pool | M1 Max, single | M1 Max, dual | x86-64 AVX2, single | x86-64 AVX2, dual |
| --- | ---: | ---: | ---: | ---: |
| Fixed grid, 30 pairs per mode | 12.25× | 71.49× | 11.67× | 43.82× |
| Five fresh seeds, 83 pairs per mode | 12.96× | 71.92× | 10.99× | 31.02× |
| Fresh seeds plus 48 ONT pairs | 10.29× | 67.70× | 7.58× | 26.69× |

Benchmark results vary with the mix of reads. The median speedup on 38 structured long-read pairs was 0.82× for single-affine scoring and 0.96× for dual-affine scoring. Some inputs with tandem repeats, mixed divergence, or large insertions and deletions took more time and memory than BiWFA.

[Read the preprint on Zenodo](https://doi.org/10.5281/zenodo.25363292). The paper gives the scoring parameters, results for each group of inputs, and measured losses.
