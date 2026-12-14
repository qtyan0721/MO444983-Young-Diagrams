set -eu
here=$PWD
if [ -f ../../lean/UniformFive.lean ]; then cd ../../lean; fi
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
lean -j4 -DautoImplicit=false -o UniformFive.olean UniformFive.lean
leanchecker --verbose UniformFive
lean "$here/Audit.lean"
