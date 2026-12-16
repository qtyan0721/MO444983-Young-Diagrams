"""Compare the full search records with those supplied in Computations.zip.

Use the two recomputed directories as arguments, in the order shown below.
Parallel record order is ignored. Multiplicities and within-row spaces are retained.
"""
import hashlib
from pathlib import Path
import sys
from zipfile import ZipFile

if len(sys.argv) != 3:
    sys.exit("usage: python3 compare.py path/to/Seven_Pade path/to/T05_Six_SevenLift")
studies = [
    ("Seven_Pade", Path(sys.argv[1]), ["verified.log", "large.log", "large73.log"]),
    ("T05_Six_SevenLift", Path(sys.argv[2]),
     ["solutions", "corrected/u.out", "first.log", "rare.log", "lowB.log", "highB.log"]),
]
with ZipFile(Path(__file__).with_name("Computations.zip")) as archive:
    for key, local, files in studies:
        for file in files:
            ref = sorted(archive.read("Computations/" + key + "/" + file).splitlines())
            got = sorted((local / file).read_bytes().splitlines())
            if not ref or ref != got:
                sys.exit(f"record mismatch: {key}/{file}")
            sha = hashlib.sha256(b"".join(row + b"\n" for row in got)).hexdigest()
            print(sha, len(got), key + "/" + file)
