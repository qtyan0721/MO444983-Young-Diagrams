set -euo pipefail
python3 -u run.py | tee run.log
python3 -u tiny.py | tee tiny.log
python3 -u sharp.py | tee sharp.log
