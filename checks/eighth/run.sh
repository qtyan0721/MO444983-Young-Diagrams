set -eu
python3 interpolate.py
python3 identities.py
python3 gen.py > funcs.h
for m in sieve direct;do
 g++ -O3 -std=c++17 -Wall -fsanitize=undefined -fno-sanitize-recover "$m.cpp" -o "$m"
done
./sieve > pairs
test "$(wc -l < pairs)" -eq 32967
./direct 1 1 < pairs
python3 exact.py
python3 bound.py
