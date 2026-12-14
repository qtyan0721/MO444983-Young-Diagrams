#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
for f in CoreCollision ChargeStep; do
  lean -j2 -DautoImplicit=false -o "$f.olean" "$f.lean"
  leanchecker --verbose "$f"
done
python test7.py
python verify.py 3 400
python verify.py 5 90
python verify.py 7 100
python lifted.py
echo PASS
