"""Check the release checksums, the extracted Lean report, and the two paper examples."""
from pathlib import Path
import hashlib, re, subprocess, sys

if not __debug__:
    sys.exit("Use Python without -O")
here = Path(__file__).resolve().parent
root = here.parent.parent
files = sorted((root / "lean").glob("*.lean")) + sorted((root / "synthesis/formal").glob("*.lean"))
modules = {f.stem for f in files}
assert len(modules) == len(files) == 37
for f in files:
    assert not re.search(r"\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by)\b", f.read_text()), f
report = (here / "replay.log").read_text().splitlines()
assert report[0].startswith("Lean (version 4.33.1,")
for label in ("Compiling ", "replaying "):
    assert sorted(s[len(label):] for s in report if s.startswith(label)) == sorted(modules)
allowed = {"propext", "Classical.choice", "Quot.sound"}
printed = set()
for line in report:
    if line.startswith("'"):
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
        assert m, line
        if m[2]:
            assert set(m[2].split(", ")) <= allowed
        printed.add(m[1])
assert len(printed)==164
print("Lean log:", len(modules), "modules and", len(printed), "distinct dependency reports")
manifest = root / "SHA256SUMS"
for row in manifest.read_text().splitlines():
    digest, path = row.split("  ", 1)
    f = root/path
    assert f.resolve().is_relative_to(root) and hashlib.sha256(f.read_bytes()).hexdigest()==digest, path
print("Verified",len(manifest.read_text().splitlines()),"SHA-256 entries")
for name in ("reciprocal", "independent"):
    data = subprocess.check_output([sys.executable, "-B", str(here/(name+".py"))])
    assert data.splitlines()==(here/(name+".log")).read_bytes().splitlines()
    print(name,"passed")
