from ctypes import c_int,CDLL
from itertools import islice
from random import Random
from pathlib import Path
import sys
sys.path.insert(0,'../thirteen-core')
from minors import obs,area
pf=CDLL(str(Path('pf.so').resolve())).prefix
pf.restype=None
def B(c,tag,K):
 p=len(c)
 z=(c_int*(K+1))()
 pf(p,(c_int*p)(*(x%p for x in c)),tag%(p*p),K,z)
 return list(z)
if __name__=='__main__':
 rng=Random(444983)
 for p in (3,5,7,11,13,17,19,23):
    for t in range(6):
        c=[rng.randint(-20,20) for _ in range(p-1)]
        c.append(-sum(c))
        K=min(18,2*p-2)-t%2
        a=B(c,area(c,p),K);b=list(islice(obs(c,p),K+1))
        assert a==b,(p,a,b)
    print('minors agree',p)
