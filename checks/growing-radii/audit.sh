set -eu
here=$PWD
if [ -f ../../lean/GrowingRadii.lean ]; then cd ../../lean; fi
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
lean -j4 -DautoImplicit=false -o GrowingRadii.olean GrowingRadii.lean
leanchecker --verbose GrowingRadii
lean "$here/Audit.lean"
