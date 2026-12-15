#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
if [ -f ../../lean/RadiusBound.lean ]; then
  (cd ../../lean && lean -j4 -DautoImplicit=false -o "$OLDPWD/RadiusBound.olean" RadiusBound.lean)
else
  lean -j4 -DautoImplicit=false -o RadiusBound.olean RadiusBound.lean
fi
leanchecker --verbose RadiusBound
lean -j4 -DautoImplicit=false -o Compact.olean Compact.lean
leanchecker --verbose Compact
python3 check.py
