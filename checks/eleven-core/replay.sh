#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
lean -j2 -DautoImplicit=false -o Eleven.olean Eleven.lean
leanchecker --verbose Eleven
python3 -u - <<'PY'
import numpy,sympy,sys
from polynomials import build
from interpolate import certify
from search import search
from final import check
from witness import witness
assert __debug__
print(sys.version,numpy.__version__,sympy.__version__)
B,L=build(20)
certify(B)
pairs=search(L)
check(pairs)
witness()
import bound
print('PASS')
PY
