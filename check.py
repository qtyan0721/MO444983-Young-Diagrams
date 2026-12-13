"""Execute regression tests from an unpacked release. Standard library plus SymPy."""
import subprocess
import sys
from pathlib import Path
base=Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit('Assertions must be enabled')
for name in ('involution_test','pf','extra','localize','demo','escape'):
    run=subprocess.run([sys.executable,'-B',name+'.py'],cwd=base/'code',check=True,stdout=subprocess.PIPE,text=True)
    target='involution' if name=='involution_test' else name
    expected=(base/'checks'/(target+'.log')).read_text()
    if run.stdout.splitlines()!=expected.splitlines():
        raise RuntimeError('unexpected log in '+name)
    print(name,'PASS',flush=True)
