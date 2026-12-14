set -euo pipefail
python3 -c 'assert __debug__; import sys; sys.exit(int(not __debug__))'
python3 -u proof.py | tee proof.log
g++ -std=c++17 -O3 -Wall -fPIC -shared fast.cpp -o fast.so
python3 -u blocks.py 13 17 19 23 29 31 | tee scan.log
python3 -u witness.py scan.log | tee witness.log
# Optional one-coordinate-at-a-time cross-check of each maximum
if [ "${CROSSCHECK:-0}" = 1 ]; then
  python3 -u recover.py 13 17 19 23 29 31 | tee recover.log
  diff <(grep '^best ' scan.log) <(grep '^best ' recover.log)
fi
