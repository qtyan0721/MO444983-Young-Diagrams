set -eu
here=$PWD
if [ -d ../../lean ];then cd ../../lean;fi
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
for m in CoreRecovery HookResidues HookFilter ChargeMoments Oriented Eighth;do
 if [[ "$m" == ChargeMoments || "$m" == Oriented || "$m" == Eighth || ! -f "$m.olean" ]];then
  lean -j4 -DautoImplicit=false -o "$m.olean" "$m.lean"
  leanchecker --verbose "$m"
 fi
done
lean "$here/Audit.lean"
