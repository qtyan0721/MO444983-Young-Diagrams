set -eu
here=$PWD
if [ -f ../../lean/AllWeights.lean ]; then cd ../../lean; fi
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
if [ ! -f TwoThree.olean ]; then lean -j4 -DautoImplicit=false -o TwoThree.olean TwoThree.lean; fi
lean -j4 -DautoImplicit=false -o AllWeights.olean AllWeights.lean
leanchecker --verbose AllWeights
lean "$here/Audit.lean"
