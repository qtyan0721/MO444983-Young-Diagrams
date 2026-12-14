"""Independent modular minor computation for the two 751-cores."""
from math import comb
from itertools import permutations
p=751
k=11
def parts(j,b):
 if not j:yield ()
 for a in range(min(j,b),0,-1):
  for u in parts(j-a,a):yield (a,)+u
def power(c,j):
 if c>=0:return comb(c,j)
 return (-1)**j*comb(j-c-1,j)
def evaluate(c):
 # height p; all charge increments are reduced modulo p at these orders
 a=[1]+[0]*k
 for x,m in c.items():
  i=(x+p//2)%p
  a=[sum((-i)**j*power(m,j)*a[t-j] for j in range(t+1))%p for t in range(k+1)]
 # product over the base p runners is 1-u^(p-1)
 def base(s):
  f=[1]+[0]*k
  for j in range(p-s):
   for v in range(k,0,-1):f[v]=(f[v]-j*f[v-1])%p
  return f
 d=[(u-v)%p for u,v in zip(base(0),a)]
 rows=[[]]
 for i in range(1,k+1):
  rows[0].append(d[i])
  f=base(i)
  for j in range(k,i-1,-1):d[j]=(d[j]-d[i]*f[j-i])%p
 for a in range(1,k):
  r=rows[-1]
  rows.append([(r[b+1]-(a+b)*r[b]+r[0]*rows[0][b])%p for b in range(k-a)])
 def minor(l):
  arms=[v-i-1 for i,v in enumerate(l) if v>i]
  legs=[sum(v>i for v in l)-i-1 for i in range(len(arms))]
  s=0
  for q in permutations(legs):
   t=(-1)**(sum(legs)+sum(u<v for i,u in enumerate(q) for v in q[i+1:]))
   for i,j in zip(arms,q):t*=rows[i][j]
   s+=t
  return s
 return [sum(minor(w) for w in parts(j,j))%p for j in range(k+1)]
c={610:1,278:-1,0:-p,1:p}
d={42:1,488:1,694:1,19:-1,274:-1,599:-1,0:p,1:-p}
s=[1,332,246,621,418,293,558,595,184,438,81]
assert evaluate(c)==s+[647] and evaluate(d)==s+[201]
print("independent minors at 751",evaluate(c),evaluate(d))
