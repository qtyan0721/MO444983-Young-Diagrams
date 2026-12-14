"""Finite injectivity certificates for MO 444983; Python >=3.10, no dependencies.

For p odd and core area m, enumerate balanced integer charges c indexed from 0.
The packed beads on runner i are i+p*j for 0 <= j < R+c[i], using p*R beads.
Subtracting the vacuum bead sum gives m=sum i*c[i] + p*sum c[i]^2/2.
Completing the square gives the finite bound R below. Transposition reverses
and negates charges. We keep one row-length tuple per transpose orbit.

At a p-core the hook product H is a unit. Recover from the normalized
observations B_k mod p the residues H, P1^2 and P2 (Pj is the j-th content
power sum), and the residues g_j/p^v_p(j!) using the integer identities
  B_m = H, B_(m-j)=H*g_j/j!,
  B_3 = P2 + 4*binom(m,3) - binom(m,2),
  B_4 = P1^2 + (m-6)*P2 + 10*binom(m,4) - (m-5)*binom(m,2).
B_k is zero for k>m, g_j is zero for j>m. Never divide by p in the field.
Core.same_core_observations in lean/CoreResidues.lean supplies the transfer.
The finite checks are independent of Lean. Run with assertions enabled.
"""
"""Independent enumeration for the claimed injectivity ranges.
Uses an enclosing cube for the first p-1 runner charges, full hook formula,
and direct deletion recursion on tied entries. No precomputed tables."""
if not __debug__:raise RuntimeError("Enable assertions")
from itertools import product
from math import isqrt,prod,factorial
from functools import cache
@cache
def delcount(D,k):
 if k==0:return 1
 if k==1:return sum(i+1==len(D) or a>D[i+1] for i,a in enumerate(D))
 return sum(delcount(D[:i]+((a-1,) if a>1 else ())+D[i+1:],k-1)
            for i,a in enumerate(D) if i+1==len(D) or a>D[i+1])
def verify(p,N,K):
 R=(isqrt(2*p*N+p*(p*p-1)//12)+p//2)//p
 seen={};ct=0
 for v in product(range(-R,R+1),repeat=p-1):
  c=v+(-sum(v),)
  if abs(c[-1])>R:continue
  m=sum(i*x+p*x*(x-1)//2 for i,x in enumerate(c))
  if m>N:continue
  beta=sorted((i+j*p for i,r in enumerate(c) for j in range(R+r)),reverse=True)
  D=tuple(x+i+1-p*R for i,x in enumerate(beta) if x+i+1>p*R)
  assert sum(D)==m
  E=tuple(sum(l>j for l in D) for j in range(max(D,default=0)))
  if D>E: continue
  ct+=1
  h=1;x=y=0
  for i,a in enumerate(D):
   for j in range(a):
    h=h*(a+E[j]-i-j-1)%p
    x+=j-i;y+=(j-i)**2
  assert h
  key=m,x*x%p,y%p,h
  seen.setdefault(key,[]).append(D)
 for k in range(1,K+1):
  t={}
  for key,L in seen.items():
   if len(L)<2:continue
   for D in L:
    f=factorial(k);r=1
    while f%p==0:r*=p;f//=p
    d=delcount(D,k)
    assert d%r==0
    t.setdefault((*key,d//r%p),[]).append(D)
   delcount.cache_clear()
  seen=t
 assert max(map(len,seen.values()),default=0)<=1
 print('independent PASS',p,N,K,'cores modulo transpose',ct,flush=True)
if __name__=='__main__':
 verify(3,4761,4)
 verify(5,174,6)
 verify(7,72,6)
