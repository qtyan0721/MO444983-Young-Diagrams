"""Check the fitted equations by raw Pfaffian observations, independently of any character tables."""
import sys,os
from pathlib import Path
root=Path(__file__).resolve().parent
src=(root/sys.argv[1]).resolve() if len(sys.argv)>1 else root.parent/'degree-doubling'
os.chdir(src)
sys.path.insert(0,str(src))
from recover import B,charge,moments,Random,area
from minors import obs
from itertools import islice
def log(M,K):
 p=len(M)
 y=B(charge(M),M[1],K)
 d=[0]
 for k in range(1,K+1):d.append((k*y[k]-sum(y[k-i]*d[i] for i in range(1,k)))%p)
 return [d[k]*pow(k,-1,p)%p if k%p else None for k in range(K+1)]
def branch(M,r):
 p=len(M);K=p+r+2
 Y=log(M,K)
 alt=M.copy()
 for j in range(r+2,p,2):
    h=r+j+1
    def eval_at(t):
        a=alt[:];a[j]=t%p
        if h<p:
            a[h]=(a[h]+h*(Y[h]-log(a,h)[-1]))%p
            return a,log(a,h+1)[-1]
        return a,log(a,h+1 if h==p else h)[-1]
    k=h+(h<=p)
    a,z=eval_at(0)
    _,z1=eval_at(1)
    if j==r+2:
        u=pow(2*j,-1,p)
        t=(-(z1-z-u)*2*j-M[j])%p
        if t==M[j]:return None
    else:
        if h<p:b=-r*(4*j+r+4)*pow(2,-1,p)
        elif h==p:b=3*r*r*pow(2,-1,p)
        else:b=-2
        assert (z1-z-b*M[r])%p==0,(p,r,j,h,z1-z,b*M[r]%p)
        t=(Y[k]-z)*pow(b*M[r],-1,p)%p
    alt,w=eval_at(t)
    assert w==Y[k]
 Z=log(alt,K)
 return alt,[(z-y)%p if y is not None else 0 for z,y in zip(Z,Y)]
rng=Random(444983)
for p,r in [(13,2),(17,2),(19,4),(23,4),(29,2),(29,8),(31,6),(37,10),(41,2)]:
 assert all((4*j+r+4)%p for j in range(r+4,p-r-1,2))
 while True:
    m=[0]+[rng.randrange(p) if j%2 or j>=r else 0 for j in range(1,p)]
    m[r]=rng.randrange(1,p);m[-1]=0
    base=branch(m,r)
    if base:break
 a,D=base
 slope=-2*(a[r+2]-m[r+2])%p
 assert slope
 for t in (1,p-1):
    m[-1]=t
    b,E=branch(m,r)
    assert a[:-1]==b[:-1] and (b[-1]-a[-1])%p==t
    assert D[:-1]==E[:-1] and (E[-1]-D[-1])%p==t*slope%p
 print('p,r,slope,only possible last coordinate:',p,r,slope,-D[-1]*pow(slope,-1,p)%p,flush=True)
# Check all 19 values of the exceptional branch containing two common roots.
rows={}
for row in open('charges.txt'):
 c=tuple(map(int,row.split()))
 M=moments(c,19)
 if M[4]!=12:continue
 assert area(c,19)==10108
 y=tuple(islice(obs(c,19),25))
 assert y==tuple(B(c,10108,24))
 rows[M[8]]=y
assert len(rows)==19
for k in range(25):
 if k in (20,23):continue
 assert rows[11][k]==rows[17][k]
assert [i for i in range(25) if rows[11][i]!=rows[17][i]]==[20,23]
for k,d in [(22,3),(24,4)]:
 y=[(rows[i][k]-rows[11][k])%19 for i in range(19)]
 a=[y[0]]+[-sum(pow(i,18-j,19)*y[i] for i in range(19))%19 for j in range(1,19)]
 assert a[d] and not any(a[d+1:])
 print('residual',k,a[:d+1],'roots',[i for i in range(19) if not y[i]])
print('pairs at indices 20,23',[(k,rows[11][k],rows[17][k]) for k in (20,23)])

def mixed_pair(p,i,j,n):
    h=i+j+1
    def f(a,b):
        m=[0]*p;m[1]=n;m[i]=a;m[j]=b
        L=log(m,h+1)
        # B_p here has the same tag for both inputs
        return (L[h] if h!=p else B(charge(m),n,p)[p],L[h+1])
    return tuple((x-y-z+w)%p for x,y,z,w in zip(f(1,1),f(0,1),f(1,0),f(0,0)))
for p,r in [(17,2),(19,2),(23,2),(29,4),(31,6),(37,8),(41,10)]:
 q=r+2
 for t in [p-5,p-3]:
    j=q+t-r
    h=q+t+1
    for n in (0,7):
        a,b=mixed_pair(p,q,t,n)
        c,d=mixed_pair(p,r,j,n)
        assert a==c==p-(1 if h==p else 2)
        assert (b-d)%p==(q-r)*(3*(q+r)-4*(q+t)-4)*pow(2,-1,p)%p!=0
 print('checked paired coefficients',p,r)
