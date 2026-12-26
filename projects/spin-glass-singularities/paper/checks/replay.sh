#!/bin/sh
# Replays the exact-arithmetic check of Appendix A of arXiv:2610.00127 (Lopatto).
cd "$(dirname "$0")" || exit 1
PYTHONDONTWRITEBYTECODE=1 python3 -I lopatto_appendix_a.py
