set -eu
g++ -std=c++17 -O3 -Wall -fPIC -shared jet.cpp -o jet.so
python3 -u tests.py
python3 -u lift.py
python3 -u witness.py
