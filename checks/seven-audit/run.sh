#!/bin/bash
set -eu
cp "$1/logs.dat" .
sed 's/<<"split14 "<<P<<" "<<d<<endl/<<"split14 "<<P<<" "<<d<<" z "<<f(a[2]*(y[4]-a[4]))<<" n "<<a[1]<<" X "<<a[2]<<endl/' "$1/sieve.cpp" > local.cpp
export OMP_NUM_THREADS=3
for p in 11 13 17 19 23 29 31 37 41 43 53 47 59 61; do
 flags=""
 if ((p>=29)); then flags="-DSIMD -flax-vector-conversions"; fi
 g++ -O3 -march=native -fopenmp $flags -DMOD=$p local.cpp -o run$p
 ./run$p 4 20 >out$p
 ./run$p 5 20 >five$p
done
