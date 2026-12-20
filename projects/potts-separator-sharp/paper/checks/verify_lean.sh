#!/bin/sh
set -eu
cd "$(dirname "$0")/lean"
if [ -d "$HOME/.elan/bin" ]; then
  PATH="$HOME/.elan/bin:$PATH"
  export PATH
fi
lake build LeanProject.PottsC4Check LeanProject.PottsThreeColorCheck
lake env lean LeanProject/PottsC4Check.lean
lake env lean LeanProject/PottsThreeColorCheck.lean
