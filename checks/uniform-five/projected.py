from base import *
def elim(q):
 out=[]
 for j in [2,0,3,4]:
  r=q[1].resultant(q[j],0)
  assert r
  for f in lines+[W0,n]:
   v=raw(f)
   r=norm(r,[v//v.content()])
  print('eliminated y',j,r.degrees(),flush=True)
  out.append(r)
 return out
def reduced(f):
 checkunit(f.content())
 f=f//f.content()
 for u in [P([0,1]),P([15,1]),F(A1).numer(),F(A2).numer()]:
  while True:
   a,b=divmod(f,u)
   if b:break
   f=a
 return f
def finalproj(Ys):
 fs=[]
 for g in Ys[1:]:
  f=reduced(interpolate(Ys[0],g))
  print('eliminated K',f.degree(),f.height_bits(),flush=True)
  fs.append(f)
 return fs

def interpolate(f,g):
 """Exact Lagrange interpolation on consecutive integers, using a product tree."""
 from math import factorial,comb
 def banks(u):
  return [P([int(u[(0,j,i)]) for i in range(u.degrees()[2]+1)]) for j in range(u.degrees()[1]+1)]
 d=f.degrees()[1]*g.degrees()[2]+f.degrees()[2]*g.degrees()[1]
 a,b=banks(f),banks(g)
 start=1
 while True:
  bad=next((i for i in range(start,start+d+1) if not a[-1](i) or not b[-1](i)),None)
  if bad is None:break
  start=bad+1
 def tree(i,j):
  if j==i+1:
   t=start+i
   r=P([v(t) for v in a]).resultant(P([v(t) for v in b]))
   return P([r*((-1)**(d-i)*comb(d,i))]),P([-t,1])
  k=(i+j)//2
  u,v=tree(i,k)
  w,z=tree(k,j)
  return u*z+v*w,v*z
 u,_=tree(0,d+1)
 c=factorial(d)
 assert u.content()%c==0
 return u//c
