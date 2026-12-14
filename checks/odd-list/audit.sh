set -eu
here=$PWD
if [ -d ../../lean ];then cd ../../lean;fi
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
for m in CoreList GeoList; do
  lean -j4 -DautoImplicit=false -o "$m.olean" "$m.lean"
  leanchecker --verbose "$m"
done
lean "$here/Audit.lean"
