set -eu
here=$PWD
if [ -d ../../lean ]; then cd ../../lean; fi
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
if [ ! -f CoreRecovery.olean ]; then
  lean -j4 -DautoImplicit=false -o CoreRecovery.olean CoreRecovery.lean
fi
for m in HookResidues HookFilter ChargeSeparation;do
  lean -j4 -DautoImplicit=false -o "$m.olean" "$m.lean"
  leanchecker --verbose "$m"
done
lean "$here/Test.lean"
