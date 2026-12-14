set -eu
here=$PWD
if [ -f ../../lean/RadiusBound.lean ]; then cd ../../lean; fi
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
lean -j4 -DautoImplicit=false -o RadiusBound.olean RadiusBound.lean
leanchecker --verbose RadiusBound
lean "$here/Audit.lean"
