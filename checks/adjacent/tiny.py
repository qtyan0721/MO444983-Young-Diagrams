"""Small prime check by cached sums of falling-factorial minors."""
from itertools import product,permutations
from functools import cache
from math import comb
def parts(j,b):
 if not j:yield ()
 for a in range(min(j,b),0,-1):
  for u in parts(j-a,a):yield (a,)+u
def small(p):
 k=min(11,2*p-2)
 h=2*p
 def base(s):
  d=[1]+[0]*k
  for j in range(h-s):
   for i in range(k,0,-1):d[i]=(d[i]-j*d[i-1])%p
  return d
 bases=[base(i) for i in range(k+1)]
 @cache
 def advance(a,i,r):
  return tuple(sum((-i)**j*comb(r,j)*a[t-j] for j in range(t+1))%p for t in range(k+1))
 ops=[]
 for q in range(1,k+1):
  ops.append([])
  for l in parts(q,q):
   arms=[v-i-1 for i,v in enumerate(l) if v>i]
   legs=[sum(v>i for v in l)-i-1 for i in range(len(arms))]
   for w in permutations(legs):
    sign=(-1)**(sum(legs)+sum(u<v for i,u in enumerate(w) for v in w[i+1:]))
    ops[-1].append((sign,tuple(zip(arms,w))))
 def evaluate(a,t):
  d=[(bases[0][i]-a[i]+(t*a[i-p] if i>=p else 0))%p for i in range(k+1)]
  rows=[[]]
  for i in range(1,k+1):
   rows[0].append(d[i])
   f=bases[i]
   for j in range(k,i-1,-1):d[j]=(d[j]-d[i]*f[j-i])%p
  for i in range(1,k):
   r=rows[-1]
   rows.append([(r[b+1]-(i+b)*r[b]+r[0]*rows[0][b])%p for b in range(k-i)])
  out=[]
  for stuff in ops:
   total=0
   for s,w in stuff:
    for i,b in w:s*=rows[i][b]
    total+=s
   out.append(total%p)
  return tuple(out)
 seen={};count=0
 for v in product(range(p),repeat=p-1):
  c=(-sum(v),)+v
  w=sorted(x%p for x in c)
  mass=sum(w[:p-sum(w)//p])
  if mass>4 or tuple(x%p for x in c)>tuple(-x%p for x in c[::-1]):continue
  a=tuple(bases[0])
  for i,r in enumerate(v,1):a=advance(a,i,r)
  area=sum(i*x+p*x*(x-1)//2 for i,x in enumerate(c))
  for t in range(p):
   key=((area+p*t)%(p*p),evaluate(a,t))
   assert mass+seen.get(key,99)>4
   seen[key]=min(mass,seen.get(key,99))
   count+=1
 print("prime, cutoff, tagged inputs, distinct keys",p,k,count,len(seen))
for p in (3,5,7):small(p)
