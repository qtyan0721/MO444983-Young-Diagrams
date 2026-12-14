"""Exact checks. Run with Python 3 and assertions enabled."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from math import prod,factorial
import json


def layers():
    path=Path(__file__).parent/'../uniform-five/through14.json'
    data=json.loads(path.read_text())
    b=[{():F(1)}]+[{tuple(sorted(m)):F(c,d) for m,c,d in data[str(k)]} for k in range(1,15)]
    log=[{}]
    for k in range(1,15):
        row=defaultdict(F,b[k])
        for i in range(1,k):
            for m,x in log[i].items():
                for n,y in b[k-i].items():
                    row[tuple(sorted(m+n))]-=F(i,k)*x*y
        log.append({m:v for m,v in row.items() if v})
        if k%2:
            j=(k-1)//2
            assert {m:v for m,v in log[k].items() if sum(m)==k}=={(k,):F(1,k)}
            want=defaultdict(F)
            for i in range(1,j):
                want[tuple(sorted((2*i,2*(j-i))))]-=1
            if j and j%2==0:want[j,j]-=F(1,2)
            got={m:v for m,v in log[k].items() if sum(m)==k-1 and any(v%2==0 for v in m)}
            assert got==want,(k,got,want)
            print('row',k,'top and mixed next layer OK',len(got))
            continue
        j=k//2
        assert {m:v for m,v in log[k].items() if sum(m)==k}=={(j,j):F(1,k)}
        want=defaultdict(F)
        for u in (j-1,j):
            for a in range(1,u):
                key=tuple(sorted((a,u-a,2*j-1-u)))
                if any(v%2==0 for v in key):want[key]-=F(1,2)
        got={m:v for m,v in log[k].items() if sum(m)==k-1 and any(v%2==0 for v in m)}
        assert got==want,(k,got,want)
        print('row',k,'top and mixed next layer OK',len(got))

    return b

def parts(n,k):
    if n==0:yield ()
    for i in range(min(n,k),0,-1):
        for v in parts(n-i,i):yield (i,)+v

@lru_cache(None)
def delete(v):
    a=[1]+[0]*sum(v)
    for i,x in enumerate(v):
        if i+1<len(v) and x==v[i+1]:continue
        w=v[:i]+((x-1,) if x>1 else ())+v[i+1:]
        for j,t in enumerate(delete(w)):a[j+1]+=t
    return a

def test(b):
    count=0
    for n in range(15):
        for v in parts(n,n):
            a=[2*(x-i)-1 for i,x in enumerate(v) if x>i]
            d=[2*(sum(x>i for x in v)-i)-1 for i in range(len(a))]
            u=[F(sum(x**i for x in a)-sum((-x)**i for x in d),2**i) for i in range(15)]
            assert u[1]==n
            g=delete(v)
            for j,row in enumerate(b):
                val=sum(c*prod(u[i] for i in m) for m,c in row.items())
                ref=F(factorial(n)*g[n-j],factorial(n-j)*g[n]) if j<=n else 0
                assert val==ref,(v,j,val,ref)
            count+=1
    print('exact deletion checks including empty',count)

if __name__=='__main__':test(layers())
