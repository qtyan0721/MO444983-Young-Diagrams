from fractions import Fraction as F
from itertools import combinations
def mul(x,y):
 a,b,c,d=x; e,f,g,h=y
 return a*e,a*f+b*e,a*g+c*e,a*h+b*g+c*f+d*e
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def sc(x,k):return tuple(a*k for a in x)
zero=(0,0,0,0)
def get(i,j,K):
 # U_i=eps, U_j=eta, eps^2=eta^2=0, z=X-h+1/2. H(z)=e^{-eps*z^-i/i-eta*z^-j/j}
 V=[zero for _ in range(K+1)]
 V[i]=add(V[i],(0,F(1,i),0,0))
 V[j]=add(V[j],(0,0,F(1,j),0))
 if i+j<=K:V[i+j]=add(V[i+j],(0,0,0,F(-1,i*j)))
 # initial row U0b=[z^-1](1-H) (z+1/2)...(z+b-1/2)
 s=[1];R=[]
 for b in range(K):
  v=zero
  for m in range(b+1):
   if V[m+1]!=zero:v=add(v,sc(V[m+1],s[m]))
  R.append(v)
  s=[u+(b+F(1,2))*w for u,w in zip([0]+s,s+[0])]
 U=[R]
 for a in range(1,K):
  p=U[-1]
  U.append([add(add(p[b+1],sc(p[b],-a-b)),mul(p[0],R[b])) for b in range(K-a)])
 B=[zero]*(K+1)
 for a,row in enumerate(U):
  for b,v in enumerate(row):
   B[a+b+1]=add(B[a+b+1],sc(v,(-1)**b))
 # rank two: sum_{a<c,b<d} (Uab Ucd-Uad Ucb)
 for a in range(K):
  for c in range(a+1,K-a-1):
   m=K-a-c-2
   for b in range(m//2+1):
    for d in range(b+1,m-b+1):
     k=2+a+b+c+d
     B[k]=add(B[k],sc(add(mul(U[a][b],U[c][d]),sc(mul(U[a][d],U[c][b]),-1)),(-1)**(b+d)))
 L=[(u[1],u[2],u[3]-sum(B[t][1]*B[k-t][2] for t in range(k+1))) for k,u in enumerate(B)]
 return L
def certify(r):
 q=r+2;l=r+q+1
 a=get(r,q,l+2)
 b=get(l,l+1,l+2)
 assert [x[2] for x in a[l:]]==[-2,F(r**3+40*r**2+196*r+289,24),-F(33*r**4+290*r**3+1016*r**2+1869*r+1614,24)]
 assert [x[0] for x in b[l:]]==[F(1,l),-F(l+1,2),F((r+2)*(12*r**2+58*r+67),12)]
 s=-2*q*(a[l+1][2]+2*l*b[l+1][0])
 c=(F(3,2)*s-a[l+2][2]-2*l*b[l+2][0])/2
 assert c==-F(r*(33*r**3+174*r**2+338*r+281),24)
 print(r,s,c,flush=True)
if __name__=='__main__':
 print("r, constant in sum, constant in area relation")
 for r in range(2,22,2):certify(r)
