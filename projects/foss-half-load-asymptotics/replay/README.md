# Replay: exact waiting-time tails in multiserver queues

Use Python 3.9 or later. The scripts use only the Python standard library.

1. Extract the archive into a clean directory.
2. In that directory, run `python3 -I -B verify.py`.
3. Check that the command exits with status zero and prints `PASS: all finite controls`.

The verifier checks both script hashes before it runs either script. No network access, data downloads, or package installs are needed.

`check_tails.py` checks the rank comparison, suffix-work bound, and fluid map on finite input sets. It also checks exact identities for the tail coefficients.

`verify_foundations.py` tests saturation, stationary coupling on fixed input blocks, and the last-zero comparison. It checks the conditional suffix law and the expiration of a delayed service. It checks the two terms that sum to the coefficient \(3c^2\).

These tests are exact finite controls. They do not establish convergence or classify prior art. Read the paper for the analytic proof.
