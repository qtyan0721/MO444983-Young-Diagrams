set -eu
here=$PWD
if [ -d ../../lean ]; then cd ../../lean; fi
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
lean -j4 -DautoImplicit=false -o FiveRoots.olean FiveRoots.lean
leanchecker --verbose FiveRoots
lean "$here/Audit.lean"
