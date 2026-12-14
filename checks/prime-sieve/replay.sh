#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
lean -DautoImplicit=false -o Sieve.olean Sieve.lean
leanchecker --verbose Sieve
dir="${1:-../degree-doubling}"
g++ -O3 -std=c++17 -fPIC -shared "$dir/pf.cpp" -o "$dir/pf.so"
python3 -c 'assert __debug__'
python3 check.py "$dir"
echo PASS
