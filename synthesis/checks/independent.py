"""Independent small-diagram tests for the paper. Python 3, integer arithmetic."""
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, isqrt, prod
from collections import defaultdict

def parts(n,cap):
    if n == 0:
        yield ()
    for a in range(min(n,cap),0,-1):
        for b in parts(n-a,a):
            yield (a,)+b

def tr(x):
    return tuple(sum(b>j for b in x) for j in range(x[0])) if x else ()

def down(x):
    for i,b in enumerate(x):
        if i+1 == len(x) or b > x[i+1]:
            yield x[:i] + ((b-1,) if b>1 else ()) + x[i+1:]

def up(x):
    for i,b in enumerate(x):
        if i==0 or b < x[i-1]:
            yield x[:i]+(b+1,)+x[i+1:]
    yield x+(1,)

@cache
def e(x,j):
    return sum(e(y,j-1) for y in up(x)) if j else 1

def coset(x):
    return min(x,tr(x))

def divide(a,b):
    q,r=divmod(a,b)
    assert not r
    return q

@cache
def cycle(x,k):
    # One-cycle central character from the Frobenius formula.
    h=len(x)
    z=[x[i]+h-1-i for i in range(h)]
    if k==2: return sum(a*(a-1-2*i)//2 for i,a in enumerate(x))
    value=sum(Fraction(prod(range(u-k+1,u+1))*prod(u-k-v for v in z if v!=u),
                             prod(u-v for v in z if v!=u)) for u in z)/k
    assert value.denominator==1
    return value.numerator

def endpoint(x,k):
    @cache
    def count(y):
        if sum(y)==k:
            return int(y==(k,) or y==(1,)*k)
        return sum(count(z) for z in down(y))
    return count(x)

def experiment(limit=42):
    assert __debug__
    inv=[1,1]
    for t in range(2,9):
        inv.append(inv[-1]+(t-1)*inv[-2])
    prev={}; total=reps=tests=0; maximum=0; checked=defaultdict(int)
    for n in range(limit+1):
        w=min(n,4*isqrt(n//2))
        cur={}; fibres=defaultdict(list); short=defaultdict(list)
        for x in parts(n,n):
            total+=1
            # Direct chain counts, compared with the hook formula for dimension.
            children=[prev[y] for y in down(x)]
            g=cur[x]=(1,)+tuple(map(sum,zip(*children)))
            assert len(g)==n+1
            y=tr(x)
            if x>y: continue
            reps+=1
            assert g[-1]*prod(u-j+y[j]-i-1 for i,u in enumerate(x) for j in range(u))==factorial(n)
            if n<=10:
                for j in range(9):
                    assert e(x,j)==sum(comb(j,i)*g[i]*inv[j-i] for i in range(min(n,j)+1))
                    tests+=1
            B=tuple(divide(factorial(n)//factorial(n-j)*g[n-j],g[n]) for j in range(w+1))
            fibres[B].append(x)
            if w>=8:
                z=tr(x) if cycle(x,2)<0 else x
                short[B[:7]].append((z,B[7],B[8],g[-1]))
            if x in (coset((6,3,3,3,3)),coset((6,4,4,2,2))):
                E=divide(endpoint(x,6)*factorial(18),factorial(12)*g[-1])
                print("example",tr(x) if len(x)>5 else x,"B",B[:8],"f",g[-1],"E6",E)
        maximum=max(maximum,max(map(len,fibres.values())))
        assert maximum<=2
        for group in short.values():
            for (x,b7,b8,f),(y,d7,d8,h) in combinations(group,2):
                r,q,m=2,4,6
                c=cycle(x,r)
                assert c==cycle(y,r)
                u,v=cycle(x,q),cycle(y,q)
                if not c or u==v: continue
                D=c*(v-u)
                T=cycle(y,7)-cycle(x,7)
                assert d7-b7==T-r*q*D
                assert d8-b8==(n-m-1-m*(m+1)//2)*(d7-b7)+q*(v*v-u*u)//2-r*r*q*(4*q+r+4)*D//2
                checked['two_rows']+=1
                if n<=25:
                    assert (endpoint(y,6)*f-endpoint(x,6)*h)*factorial(n)==2*D*h*f*factorial(n-6)
                    checked['row_column']+=1
        cycle.cache_clear()
        prev=cur
    print("max area",limit,"diagrams",total,"transpose orbits",reps)
    print("maximum window fibre",maximum,"up/down tests",tests)
    print("hidden support checks",dict(checked))

if __name__=='__main__':
    experiment()
