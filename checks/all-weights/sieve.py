"""Exact prime classification for specified total weight and prefix.
Reference implementation. Costs may be prohibitive even for small weights.
Use e.g. python sieve.py 3 5. Only the fixed-prefix algorithm is implemented.
"""
from rank import operators,pair,lift
from sympy import QQ
from sympy.polys.rings import ring
from math import comb, isqrt
from itertools import product

def multiply(f,g):
    out=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):out[i+j]+=a*b
    return out

def cross(g,h,a,b):
    return [x-y for x,y in zip(multiply(g,b),multiply(h,a))][:-1]

def flip(f):
    d=len(f)-1
    return [sum(f[j]*comb(j,i)*(-1)**(j+d) for j in range(i,d+1))
            for i in range(d+1)]

def unit_test(R,eq):
    # Buchberger over QQ. All divisors are monic. The only added
    # denominators arise when a nonzero remainder is made monic.
    base=[]
    pairs=[]
    excluded=1
    def insert(a):
        nonlocal excluded
        a=R(a)
        if base:a=a.rem(base)
        if not a:return False
        excluded*=abs(int(a.LC.numerator))
        if a.is_ground:return True
        a=a.monic()
        for b in base:
            if any(min(i,j) for i,j in zip(a.LM,b.LM)):pairs.append((a,b))
        base.append(a)
        return False
    for f in eq:
        if insert(f):return excluded
    while pairs:
        a,b=pairs.pop(0)
        def shift(a,b):return R.term_new(tuple(max(j-i,0) for i,j in zip(a.LM,b.LM)),QQ.one)
        if insert(a*shift(a,b)-b*shift(b,a)):return excluded
    return None

def obstruction(w,k):
    bad=1
    # Pad with cancelling pairs so the total is exactly w.
    for d in range(w//2+1):
        e=w-d
        R,*xs=ring(','.join('v'+str(i) for i in range(2*w+1)),QQ,order='grevlex')
        inv=xs.pop()
        def monic(t):return [xs.pop() for _ in range(t)]+[R.one]
        g,h,a,b=map(monic,[d,d,e,e])
        def series(u,v):
            return pair(operators(u,v),k) if len(u)>1 else [R.one]+[R.zero]*k
        eq=[x-y for x,y in zip(series(g,h),series(a,b))]
        for i,f in enumerate(cross(g,h,a,b)):
            for j,t in enumerate(cross(g,h,flip(b),flip(a))):
                v=unit_test(R,eq+[inv*f*t-1])
                if v is None:
                    print('infinite bad prime set, chart',d,e,i,j)
                    return None
                bad*=v
        print('covered split',d,e,flush=True)
    return bad

def wt(c,p):
    x=sorted(a%p for a in c)
    return sum(x[:p-sum(x)//p])

def key(c,p,k):
    # Laurent expansion at infinity in 1/z. Synthetic triangular subtraction.
    from sympy import Matrix
    D=[1]+[0]*k
    for i,m in enumerate(c):
        for _ in range(abs(m)):
            if m>0:
                for j in range(k,0,-1):D[j]=(D[j]-i*D[j-1])%p
            else:
                for j in range(1,k+1):D[j]=(D[j]+i*D[j-1])%p
    U=[[]]
    col=[1]+[0]*k
    for b in range(k):
        for j in range(1,k+1):col[j]=(col[j]-(b+1)*col[j-1])%p
        v=-D[b+1]%p
        U[0].append(v)
        for j in range(k-b):D[b+1+j]=(D[b+1+j]+v*col[j])%p
    for a in range(1,k):
        v=U[-1]
        U.append([(v[j+1]-(a+j)*v[j]+v[0]*U[0][j])%p for j in range(k-a)])
    out=[1]+[0]*k
    def rec(I,J,n):
        for i in range(I[-1]+1 if I else 0,k-n):
            for j in range(J[-1]+1 if J else 0,k-n-i):
                u,v=I+[i],J+[j]
                m=n+i+j+1
                out[m]=(out[m]+(-1)**sum(v)*int(Matrix([[U[a][b] for b in v] for a in u]).det()))%p
                rec(u,v,m)
    rec([],[],0)
    return tuple(out)

def test_prime(w,k,p):
    Q,e=p,1
    while Q<=k:Q*=p;e+=1
    seen={}
    def reps():
        if e==1:
            yield from product(range(Q),repeat=p-1)
            return
        # The top digit enters through moments 1,...,floor(k/B).
        B=Q//p
        r=k//B
        for low in product(range(B),repeat=p-1):
            if wt((-sum(low),)+low,p)>w:continue
            for high in product(range(p),repeat=r):
                yield tuple(x+(B*high[i] if i<r else 0) for i,x in enumerate(low))
    for rest in reps():
        c=(-sum(rest),)+rest
        mass=wt(c,p)
        if mass>w:continue
        orbit=min(tuple(i%p for i in c),tuple(-i%p for i in c[::-1]))
        area=sum(i*x+p*x*(x-1)//2 for i,x in enumerate(c))
        entries=seen.setdefault((area%Q,key(c,p,k)),{})
        for o,(v,d) in entries.items():
            if o!=orbit and v+mass<=w:return lift(p,e,c,d)
        entries[orbit]=(mass,c)
    return None

def classify(w,k):
    assert w>=1 and k>=0
    k=max(k,1)  # Equal area forces B_1.
    m=obstruction(w,k)
    if m is None:return
    # Deterministic trial division, only suitable for small demonstrations.
    ps=set(range(3,k+1,2))
    i=2
    while i*i<=m:
        if m%i==0:
            if i>2:ps.add(i)
            while m%i==0:m//=i
        i+=1
    if m>2:ps.add(m)
    ps=[p for p in sorted(ps) if not any(p%i==0 for i in range(2,isqrt(p)+1))]
    print('to test',ps,flush=True)
    hits={}
    for p in ps:
        h=test_prime(w,k,p)
        if h:hits[p]=h
    print('bad primes and equal-area witnesses',hits)
    return hits

if __name__=='__main__':
    import sys
    classify(*map(int,sys.argv[1:]))
