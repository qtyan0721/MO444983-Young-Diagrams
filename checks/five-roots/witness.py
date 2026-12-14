"""Independent modular minor computation for packed equal-area witnesses."""
from math import comb
from itertools import permutations

def parts(j,b):
 if not j:yield ()
 for a in range(min(j,b),0,-1):
  for u in parts(j-a,a):yield (a,)+u
def power(c,j):
 if c>=0:return comb(c,j)
 return (-1)**j*comb(j-c-1,j)
def evaluate(c,p,k):
 # Formal height 2p. Retain the true exponents.
 a=[1]+[0]*k
 for j in range(p):
  for v in range(k,0,-1):a[v]=(a[v]-2*j*a[v-1]+(j*j*a[v-2] if v>=2 else 0))%p
 for i,m in enumerate(c):
  a=[sum((-i)**j*power(m,j)*a[t-j] for j in range(t+1))%p for t in range(k+1)]

 def base(s):
  f=[1]+[0]*k
  for j in range(2*p-s):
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
import ast,sys
from itertools import product
def area(c):
 assert sum(c)==0
 return sum(i*x+len(c)*x*(x-1)//2 for i,x in enumerate(c))
def lift(m,p):
 c=[-sum(pow(i-p//2,p-1-j,p)*m[j] for j in range(1,p))%p for i in range(p)]
 assert sum(c)%p==0
 for i in sorted(range(p),key=c.__getitem__,reverse=True)[:sum(c)//p]:c[i]-=p
 return c
def balance(a,b,p):
 # Shift c,d oppositely. The quadratic changes cancel in the difference.
 m=(area(b)-area(a))//p
 v=[2*i+p*(x+y) for i,(x,y) in enumerate(zip(a,b))]
 options={}
 for i,j in product(range(p),repeat=2):options.setdefault(v[i]-v[j],(i,j))
 for r,(i,j) in options.items():
  if m-r not in options:continue
  k,l=options[m-r]
  for u in [i,k]:a[u]+=p;b[u]-=p
  for u in [j,l]:a[u]-=p;b[u]+=p
  return True
 return False
def witness(p,k,m,d):
 a,b=lift(m,p),lift([x+y for x,y in zip(m,d)],p)
 assert sum(max(x,0) for x in lift(d,p))<=5
 assert d[4] and m[2] and not d[2]
 if not balance(a,b,p):
  for i,j in product(range(p),repeat=2):
   a[i]+=p;a[j]-=p
   if balance(a,b,p):break
   a[i]-=p;a[j]+=p
 assert area(a)==area(b)
 x,y=evaluate(a,p,k),evaluate(b,p,k)
 assert x[:k]==y[:k] and x[k]!=y[k]
 print("prime, degree, area, final residues",p,k,area(a),x[k],y[k],flush=True)
 print("charges",a,b,flush=True)
if __name__=='__main__':
 for line in open(sys.argv[1]):
  if line.startswith('best '):
   _,prime,record=line.split(' ',2)
   witness(int(prime),*ast.literal_eval(record))
