"""Run all exact standard-library verification certificates for Equal-Mass Instability.

Requires Python 3.10+ standard library only (zero external packages).
Exit status 0 iff every certificate passes.
"""
from pathlib import Path
import sys
import time

_SCRIPT_DIR = str(Path(__file__).resolve().parent)
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

import check_examples
import check_small_cc
import check_bessel
import check_triangles


def main():
    t0 = time.monotonic()
    print("=== [1/4] Worked examples and unequal-mass corollary constants ===")
    check_examples.main()
    print("\n=== [2/4] Small configurations (n = 3..7, 34 certified shapes) ===")
    check_small_cc.main()
    print("\n=== [3/4] Positive radial Bessel kernels (n >= 10 cutoff and n = 8, 9 bounds) ===")
    check_bessel.main()
    print("\n=== [4/4] Trivariate triangle certificates (n = 8, 9) ===")
    check_triangles.lower_polys()
    for n in (8, 9):
        print("Testing n =", n, flush=True)
        check_triangles.check(*check_triangles.array(n))
    elapsed = time.monotonic() - t0
    print(f"\nALL CERTIFICATES PASSED ({elapsed:.2f}s).")


if __name__ == "__main__":
    main()
