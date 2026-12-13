"""Independent evaluation of 21 supplied hard cases in shifted powers."""
from mirror import init, values, roots, integer_moments, evalb
from collections import Counter
from pathlib import Path
import json
W=json.loads(Path(__file__).with_name('hard21.json').read_text())
C=Counter()
for i,w in enumerate(W):
 p=values(w,18)
 y=init(p,2)
 list(roots(p,y,2,14,True))
 assert all(evalb(p,j)==evalb(y,j) for j in range(1,19))
 z=init(y,2)
 list(roots(y,z,2,14))
 assert all(z[j]==p[j] for j in range(1,18) if j!=16)
 assert y[4]!=p[4]
 j=next(j for j,v in enumerate(integer_moments(y,12),1) if v.denominator!=1)
 C[j]+=1
 print(i+1,sum(w),j,list(integer_moments(y,12))[j-1],flush=True)
assert C==Counter({9:14,10:5,7:2})
print('PASS',C)
