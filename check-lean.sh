#!/usr/bin/env bash
# Invoke from a Mathlib project.
set -euo pipefail
dir="$(cd "$(dirname "$0")" && pwd)"
for f in "$dir"/lean/*.lean; do
  basename "$f"
  lake env lean -DautoImplicit=false "$f"
done
