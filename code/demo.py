from reconstruct import *
from filter import parts
from branch import trans
from collections import Counter
@cache
def g(w):
 if not w:return (1,)
 children=[w[:i]+((a-1,) if a>1 else ())+w[i+1:] for i,a in enumerate(w) if i+1==len(w) or a>w[i+1]]
 return (1,)+tuple(map(sum,zip(*(g(c) for c in children))))
def obs(w):
 n=sum(w);v=g(w)
 return lambda k:F(factorial(n)*v[n-k],factorial(n-k)*v[n]) if k<=n else F(0)
if __name__=='__main__':
 for n in range(1,26):
  ct=Counter()
  for w in parts(n):
   if w<trans(w):continue
   trace=set()
   result=reconstruct(n,obs(w),trace=trace)
   assert w in result or trans(w) in result,(w,result)
   ct[len(result)]+=1
  print(n,ct,flush=True)
