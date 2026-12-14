set -eu
here=$PWD
if [ -f ../../lean/TwoThree.lean ]; then cd ../../lean; fi
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
lean -j4 -DautoImplicit=false -o TwoThree.olean TwoThree.lean
leanchecker --verbose TwoThree
lean "$here/Audit.lean"
