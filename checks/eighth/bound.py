"""Check the integer upper bound on the two quotient multisets."""
from math import lcm
def prime(p): return all(p%k for k in range(2,p))
def cols(a):
 yield a*a
 yield a**4
 for p in range(3,n+1,2):
  if not prime(p):continue
  yield int(a%p==0)
  if p in (5,7,11):
   for j in range(1,p//2):yield int(a%p in (j,p-j))
 for p in range(2,n+1):
  if p*p<=n and prime(p):yield sum(a%(p**k)==0 for k in range(1,8))
import json
weights=json.load(open('weights.json'))
for n,factor in [(34,224),(77,1),(85,2),(94,4),(101,7),(104,8),(112,14),
                 (114,16),(124,28),(126,32),(137,56),(151,112),(166,224)]:
 q=weights[str(n)]
 v=[a**6-sum(c*d for c,d in zip(q,cols(a),strict=True)) for a in range(1,n+1)]
 upper=sum(max(v[:i])-min(v[:i]) for i in range(1,n+1))
 minimum=lcm(302400,11,5**(2 if n==34 else 9))*factor
 assert 8*upper<13*minimum
 print(n,factor,minimum,13*minimum//8,upper)
