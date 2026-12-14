"""Search all equal-area charge pairs with potential H=K=p for p=7."""
from itertools import combinations
from collections import defaultdict,Counter
from functools import lru_cache
from math import isqrt
def charges(p,N):
    z=p//2
    c=[]
    def visit(i,s,left):
        if i==p-1:
            val=-s
            rem=left-(p*val+i-z)**2
            if rem>=0:
                assert rem%(2*p)==0
                yield N-rem//(2*p), tuple(c+[val])
            return
        v=isqrt(left)
        for a in range(-((v+i-z)//p),(v-i+z)//p+1):
            l=left-(p*a+i-z)**2
            # remaining squares >= (sum remaining)^2 / count
            if l*(p-i-1)<(-p*(s+a)+sum(j-z for j in range(i+1,p)))**2:continue
            c.append(a)
            yield from visit(i+1,s+a,l)
            c.pop()
    yield from visit(0,0,2*p*N+p*(p*p-1)//12)
def moment(c,k,p):
    return sum(v*(i-p//2)**k for i,v in enumerate(c))
def area(c,p):
    return p*sum(x*x for x in c)//2+moment(c,1,p)
def index(c,p):
    for i in range(2,p,2):
        m=moment(c,i,p)%p
        if m:return i,m
    return None,None
def pairs(p,N):
    side=defaultdict(list)
    for n,c in charges(p,N):
        assert n==area(c,p)
        if c>tuple(-a for a in reversed(c)):continue
        key=n,tuple((x-y)%p for x,y in zip(c[:p//2],c[::-1]))
        for d in side[key]:
            i,U=index([x-y for x,y in zip(c,d)],p)
            j,V=index([-x-y for x,y in zip(c,d)],p)
            if i and j and i!=j and i+j+1==p:
                ant=moment(tuple(x-y for x,y in zip(c,d)),1,p)
                assert ant%p==0
                assert (2*(ant//p)+U*V)%p==0
                yield (n,c,d,i,j,U,V,ant//p)
        side[key].append(c)
if __name__=='__main__':
    import sys
    p,N=map(int,sys.argv[1:])
    k=Counter(); samples=[]
    for row in pairs(p,N):
        n,c,d,i,j,U,V,h=row
        if not k[i,j] or len(samples)<3:samples.append(row)
        k[i,j]+=1
    print(k,samples)
