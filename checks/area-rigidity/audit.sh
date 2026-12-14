set -eu
here=$PWD
if [ -f ../../lean/AreaRigidity.lean ]; then cd ../../lean; fi
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
lean -j4 -DautoImplicit=false -o AreaRigidity.olean AreaRigidity.lean
leanchecker --verbose AreaRigidity
lean "$here/Audit.lean"
