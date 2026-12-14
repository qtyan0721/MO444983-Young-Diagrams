#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean -o Prime.olean Prime.lean
leanchecker --verbose Prime
python3 -c "assert __debug__"
python3 -u run.py
python3 easy.py
python3 -u scan.py
python3 witness.py 2 26
