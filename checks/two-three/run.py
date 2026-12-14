"""Run with Python 3.11+, SymPy 1.14 and python-flint 0.9.0. No -O."""
from concurrent.futures import ProcessPoolExecutor
from model import constraints, project
from cert import verify, certify
from check import prefix
from small import check
from zero import zero
from generic import generic
from branches import dz, wz
from one import one

if __name__=='__main__':
 if not __debug__:raise RuntimeError("Assertions required")
 verify()
 prefix()
 fs=dict(certify())
 one(fs)
 rows=constraints(fs)
 zero(rows)
 with ProcessPoolExecutor(4) as pool:
  jobs=[pool.submit(dz,rows)]+[pool.submit(check,p) for p in (11,13,17,19,23)]
  ps=project(rows)
  jobs.extend([pool.submit(wz,ps),pool.submit(generic,ps)])
  for job in jobs:job.result()
 print('All checks passed')
