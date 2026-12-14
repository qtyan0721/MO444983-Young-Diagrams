set -eu
python3 terminal.py
g++ -O3 -std=c++17 -Wall -fno-sanitize-recover=undefined -fsanitize=signed-integer-overflow scan.cpp -o scan
./scan 32 > candidates.txt 2> enumeration.log
diff counts.log enumeration.log
python3 check.py candidates.txt
python3 verify.py
