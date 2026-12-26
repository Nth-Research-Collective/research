#!/bin/sh
# Replays the seven programs and their controls. About 30 seconds in all.
# python3 -B (not -I) is used because killing_currents.py imports stress_identity.py from its own folder.
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
for p in field_equations twist_equation stress_identity killing_currents kerr_response multiplier_identities noncircular_reduction; do
  echo "== programs/$p.py"
  (cd programs && python3 -B "$p.py")
done
echo "REPLAY PASSED: all seven programs ran."
