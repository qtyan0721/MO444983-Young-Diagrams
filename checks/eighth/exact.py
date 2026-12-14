"""Independent witness, using actual beads over Z and no modular inverses."""
from math import prod
from itertools import permutations
from functools import lru_cache
from interpolate_part import partitions
@lru_cache(None)
def signs(n):
 return [(q,(-1)**sum(x>y for i,x in enumerate(q) for y in q[i+1:])) for q in permutations(range(n))]
def test(c):
 h0=10
 b=sorted(i+11*j for i,t in enumerate(c) for j in range(h0+t))
 h=len(b)
 assert h==110 and sum(b)-h*(h-1)//2==1159
 # multiply successive (X-x) in the falling factorial basis
 P=[1]
 for x in b:
  P=[(j-x)*v+(P[j-1] if j else 0) for j,v in enumerate(P)]+[1]
 assert P[-1]==1
 M=[[-v for v in P[:-1]]]
 for t in range(1,24):
  old=M[-1]
  M.append([(j-h-t+1)*v+(old[j-1] if j else 0)+old[-1]*M[0][j] for j,v in enumerate(old)])
 out=[]
 for k in range(24):
  S=0
  for lam in partitions(k,k):
   n=len(lam)
   pos=[h-n+i+v for i,v in enumerate(reversed(lam))]
   cols=[j-h for j in pos if j>=h]
   missing=[j for j in range(h-n,h) if j not in pos]
   sgn=(-1)**sum(j-h+n-i for i,j in enumerate(pos) if j<h)
   S+=sgn*sum(s*prod(M[col][missing[i]] for col,i in zip(cols,perm)) for perm,s in signs(len(cols)))
  out.append(S)
 return out
x=(2,1,-9,-4,2,-2,9,1,1,2,-3)
y=(-7,2,9,-2,-1,-7,2,2,2,2,-2)
assert x!=y and x!=tuple(-t for t in reversed(y))
X,Y=test(x),test(y)
R,S=[[v%11 for v in row] for row in [X,Y]]
print('area 1159',R,S,sep='\n')
print('exact B3',X[3],Y[3])
assert R[:23]==S[:23] and R[23]!=S[23]
