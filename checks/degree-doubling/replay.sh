#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
for m in Fiber Degree; do
 lean -DautoImplicit=false -o "$m.olean" "$m.lean"
 leanchecker --verbose "$m"
done
g++ -O3 -std=c++17 -fPIC -shared pf.cpp -o pf.so
python3 -c 'assert __debug__'
python3 test.py
python3 recover.py
python3 verify.py
python3 degree.py
python3 powers.py
python3 mixed.py
python3 nineteen.py
echo PASS
