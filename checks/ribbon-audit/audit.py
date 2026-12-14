"""Exact rational audit via corner transition eigenpolynomials. Python 3.10+, stdlib only."""
from math import comb, factorial, prod
from fractions import Fraction as Q
from functools import cache
import json
def partitions(n,b=None):
    if n==0: yield (); return
    for i in range(min(n,b or n),0,-1):
        for t in partitions(n-i,i): yield (i,)+t

def plus(p,q): return tuple(sorted(p+q,reverse=True))
def add(A,p,c):
    A[p]=A.get(p,0)+c
    if not A[p]: del A[p]

# log of the addable/removable corner polynomial ratio, normalized at infinity.
@cache
def expcoef(k):
    if k==0: return {():Q(1)}
    out={}
    for i in range(2,k+1):
        for j in range(i-1,0,-2):
            for p,c in expcoef(k-i).items():
                add(out,plus((j,),p),-Q(2*comb(i,j),k*2**(i-j))*c)
    return out

# Evaluate the generator n(I - down) on a monomial, using the moments
# of the co-transition measure, -expcoef(h+2).
@cache
def step(p):
    subst={((),0):Q(1)}
    for i in p:
        nxt={}
        for (t,h),v in subst.items():
            add(nxt,(t+(i,),h),v)
            for j in range(i-1,-1,-2):
                add(nxt,(t,h+j),-Q(2*comb(i,j),2**(i-j))*v)
        subst=nxt
    del subst[p,0]
    out={}
    for (t,h),v in subst.items():
        for r,c in expcoef(h+2).items(): add(out,plus(t,r),v*c)
    assert out.pop(p,0)==sum(p) and all(sum(r)<sum(p) for r in out)
    return out

def top(p):
    val=Q(1)
    for i in set(p):
        m=p.count(i)
        val*=sum(Q(1,factorial(m-2*j)*i**(m-2*j)*factorial(j)*(2*i)**j)
                 for j in range(m//2+1) if i%2 or 2*j==m)
    return val

@cache
def dimension(p):
    if not p: return 1
    return sum(dimension(p[:i]+((x-1,) if x>1 else ())+p[i+1:])
               for i,x in enumerate(p) if i+1==len(p) or p[i+1]<x)
@cache
def moment(p,j):
    return sum(Q((2*(v-i)-1)**j-(-2*i-1)**j,2**j) for i,v in enumerate(p))
def poly(k):
    f={p:top(p) for p in partitions(k) if top(p)}
    for d in range(k,0,-1):
        for p in partitions(d):
            if p in f:
                for r,c in step(p).items(): add(f,r,c*f[p]/(k-sum(r)))
    residual={}
    for p,v in f.items():
        add(residual,p,(sum(p)-k)*v)
        for r,c in step(p).items(): add(residual,r,c*v)
    assert not residual
    for n in range(k+1):
        for t in partitions(n):
            val=sum(v*prod(moment(t,j) for j in r) for r,v in f.items())
            assert val==(Q(factorial(k),dimension(t)) if n==k else 0), (k,t,val)
    print('B',k,'terms',len(f),'generator residual 0, all boundary tests passed')
    return f
def check(r,B):
    # For each branch r, drop even variables <r, retain dependence on
    # even variables >=q or odd variables >=l.
    q=r+2; l=r+q+1
    def relevant(k):
        return {t:c for t,c in B[k].items() if not any(i%2==0 and i<r for i in t)
                and any((i%2==0 and i>=q) or (i%2 and i>=l) for i in t)}
    assert all(not relevant(k) for k in range(l))
    assert relevant(l)=={(l,):Q(1,l),(q,r):-2}
    v=relevant(l+1)
    for tail in [(),(1,)]:
        scale=v.get((l,)+tail,0)*l
        for t,c in relevant(l).items(): add(v,t+tail,-c*scale)
    K=Q((q-1)*q**3-q*(q*q-1),24)
    C=q*r*(5*r+12)-2*K
    assert v=={(q,q):Q(1,2*q),(q,r,1):-1,(q,r):-C/(2*q)},v
    print('r',r,'q',q,'first odd gap',l,'area slope',2*q,'constant',C)
if __name__=='__main__':
    B=[poly(i) for i in range(13)]
    for r in (2,4): check(r,B)
    for i in (3,4,5,6,7,8):
        print(i,{p:str(v) for p,v in B[i].items()})
    with open('coefficients.json','w') as f:
        json.dump([[[p,str(v)] for p,v in sorted(d.items())] for d in B],f,indent=1)
