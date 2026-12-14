set -eu
g++ -O3 -std=c++17 -Wall -fsanitize=undefined -fno-sanitize-recover separate.cpp -o separate
./separate
python3 second.py
python3 example.py
python3 bound.py
