#!/usr/bin/env bash
# Run from a Mathlib v4.33.1 checkout, with its cache installed.
set -euo pipefail
source_dir="$(cd "$(dirname "$0")" && pwd)"
test "$(git rev-parse HEAD)" = "0df444a360eaa60ab8c11dca51a86af692955474"
export LEAN_PATH="$(lake env printenv LEAN_PATH | tr ':' '\n' | while read -r d; do realpath -m "$d"; done | paste -sd ':' -)"
export PATH="$(lake env printenv PATH):$PATH"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$source_dir"/../../lean/*.lean "$source_dir"/*.lean "$tmp/"
cd "$tmp"
export LEAN_PATH="$PWD:$LEAN_PATH"
lean --version | grep -F 'version 4.33.1'
if grep -En '\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by)\b' ./*.lean; then exit 1; fi
modules=(TwoSteps Fiber Stair Contrast ModThree)
for f in *.lean; do
  case "$f" in TwoSteps.lean|Fiber.lean|Stair.lean|Contrast.lean|ModThree.lean) continue;; esac
  modules+=("${f%.lean}")
done
for name in "${modules[@]}"; do
  echo "Compiling $name"
  lean -j2 -o "$name.olean" "$name.lean" | tee -a build.log
done
if grep -E 'sorryAx|error:|warning: declaration uses' build.log; then exit 1; fi
leanchecker -v "${modules[@]}"
