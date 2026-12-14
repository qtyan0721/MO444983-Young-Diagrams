"""Run with assertions enabled. See README.md for the scope of the proof."""
from cert import verify,certify
from check import prefix
from model import constraints,project
from zero import zero
from zeroD import dz
from zeroW import run
from projected import finalproj
from sieve import prepare,line,cub,finish
from small import check
from math import gcd
import sys
if __name__=='__main__':
 if not __debug__:raise RuntimeError('enable assertions')
 verify()
 prefix()
 for p in (11,13,17,19,23):check(p)
 rows=constraints(dict(certify()))
 zero(rows[:5])
 dz(rows[:5])
 ps=project(rows)
 run(ps)
 ys=prepare(ps)
 for j in range(4):line(j)
 cub()
 fs=finalproj(ys)
 if '--crt' in sys.argv:
  from fastcrt import fast
  x=fast(fs)
 else:
  x=gcd(*(int(fs[0].resultant(f)) for f in fs[1:]))
 print('final gcd bits',x.bit_length())
 finish(fs,x)
