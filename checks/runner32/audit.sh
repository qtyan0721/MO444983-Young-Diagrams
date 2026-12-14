set -eu
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
for m in RunnerRigidity MovingMoments; do
  src="$m.lean"
  if [ ! -f "$src" ]; then cp "../../lean/$src" "$src"; fi
  lean -j4 -DautoImplicit=false -o "$m.olean" "$src"
  leanchecker --verbose "$m"
done
lean Check.lean
