"""Independent small checks. Python 3, standard library only."""
from math import factorial,comb
from collections import Counter,defaultdict
def parts(n,h):
    if not n:
        yield ()
    for j in range(1,min(n,h)+1):
        for a in parts(n-j,j): yield (j,)+a
def row(f,p):
    v=[0]*p
    for i,a in f.items():v[i%p]+=a
    return v
def mass(v):return sum(abs(a) for a in v)//2
def threshold(N,p):
    k,s=divmod(N-1,p-1)
    return (s+1)*p**k
def div(f,p):
    q=defaultdict(int)
    for i in range(max(f),min(f)-1,-1):
        q[i-p]=q[i]+f.get(i,0)
    q={i:v for i,v in q.items() if v}
    assert all(q.get(i-p,0)-q.get(i,0)==f.get(i,0) for i in set(f)|set(q)|{j+p for j in q})
    return q
def data(a):
    c=Counter(j-i for i,r in enumerate(a) for j in range(r))
    d=c[0]
    return c,d,tuple(sorted((x,c[x]+c[-x]) for x in set(map(abs,c))))
def diff(c,e,fold):
    def u(i):return e[i]-c[i]+(e[-i]-c[-i] if fold else 0)
    s=set(c)|set(e)
    if fold:s|={-i for i in s}
    return {i:u(i)-u(i+1) for i in s|{j-1 for j in s} if u(i)!=u(i+1)}
P=[2,3,5,7,11,13]
cases=good=forced=double=twice=large=0
for n in range(1,14):
    a=[data(t) for t in parts(n,n)]
    for j,(c,d,_) in enumerate(a):
        for e,b,_ in a[:j]:
            for fold in [False,True]:
                f=diff(c,e,fold)
                if not f:continue
                cases+=1
                N=1
                while not (lead:=sum(v*i**N for i,v in f.items())):N+=1
                assert lead%factorial(N)==0
                A=lead//factorial(N)
                bound=(1+fold)*(d+b)
                assert mass(f.values())<=bound
                product=1
                for p in P:
                    v=row(f,p)
                    k=(N-1)//(p-1)
                    assert all(x%p**k==0 for x in v)
                    if any(v):
                        assert mass(v)>=threshold(N,p)
                        large+=threshold(N,p)>p**k
                        continue
                    forced+=threshold(N,p)>bound
                    good+=1
                    q=div(f,p)
                    assert p*mass(q.values()) <= (1+fold)*n
                    product*=4 if fold and p==2 else p
                    if N>1:
                        w=row(q,p)
                        assert all(x%p**((N-2)//(p-1))==0 for x in w)
                        if any(w):assert mass(w)>=threshold(N-1,p)
                        else:
                            double+=1
                            if p!=2 or not fold:product*=p
                assert A%product==0
                if fold:
                    assert N%2==1
                    g=sum((e[x]-c[x])*x**(N-1) for x in set(c)|set(e))
                    assert A*factorial(N-1)==2*g
                    if N>=7:twice+=1
print('nonzero differences',cases,'matched residues',good,'forced by coarse bound',forced)
print('double roots (prime tests)',double,'nonzero tests with stronger mass bound',large,'folded order >=7',twice)
for p in P+[17,19,23,29,31]:
    for N in range(1,101):
        v=row({i:(-1)**(N-i)*comb(N,i) for i in range(N+1)},p)
        k,s=divmod(N-1,p-1)
        assert all(x%p**k==0 for x in v) and any(x%p**(k+1) for x in v)
        assert mass(v)>=threshold(N,p)
print('pure differences: 1100 tests passed')
print('r=2, primes through 13:',1440*3*5*7*11*13)
high=0
for n in range(14,47):
    buckets={}
    for t in parts(n,n):
        c,d,_=data(t)
        key=tuple(sum(v*x**j for x,v in c.items()) for j in (2,4))
        if key not in buckets:
            buckets[key]=c,d
            continue
        e,b=buckets[key]
        f=diff(c,e,True)
        if not f:continue
        N=7
        while not (lead:=sum(v*i**N for i,v in f.items())):N+=2
        g=sum((e[x]-c[x])*x**(N-1) for x in set(c)|set(e))
        assert lead==2*N*g
        product=1
        for p in P:
            v=row(f,p)
            if any(v):assert mass(v)>=threshold(N,p)
            else:
                product*=4 if p==2 else p
                q=div(f,p)
                w=row(q,p)
                if any(w):assert mass(w)>=threshold(N-1,p)
                elif p!=2:product*=p
        assert lead%(factorial(N)*product)==0
        high+=1
    if high>=30:break
print('targeted folded order >=7 tests',high,'last area',n)
assert high>0
