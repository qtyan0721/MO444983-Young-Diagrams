set -eu
here=$PWD
if [ -d ../../lean ]; then cd ../../lean; fi
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
lean -j4 -DautoImplicit=false -o Adjacent.olean Adjacent.lean
leanchecker --verbose Adjacent
lean -j4 -DautoImplicit=false -o Residual.olean Residual.lean
leanchecker --verbose Residual
lean "$here/Audit.lean"
