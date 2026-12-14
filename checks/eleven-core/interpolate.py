"""Check the entire interpolation simplex, using integer corner counts."""
from polynomials import build
from shift import parts
from functools import cache
from math import prod,factorial,lcm
@cache
def paths(w):
    if not w:return 1
    return sum(paths(w[:i]+((a-1,) if a>1 else ())+w[i+1:]) for i,a in enumerate(w) if i+1==len(w) or a>w[i+1])
def certify(B):
    K=len(B)-1
    table=[]
    for n in range(K+1):
        for v in parts(n):
            w=v[::-1]
            P=[sum((2*r-2*i+1)**j-(1-2*i)**j for i,r in enumerate(w,1)) for j in range(K+1)]
            table.append((n,P,paths(w)))
    for k in range(1,K+1):
        scale=lcm(*(q.denominator*2**sum(I) for I,q in B[k].items()))
        wt=[(I,q.numerator*(scale//(q.denominator*2**sum(I)))) for I,q in B[k].items()]
        count=0
        for n,P,f in table:
            if n>k:break
            count+=1
            y=sum(b*prod(P[i] for i in I) for I,b in wt)
            assert y*f==(scale*factorial(k) if n==k else 0)
        print('Interpolation',k,count,flush=True)
if __name__=='__main__':certify(build(20)[0])
