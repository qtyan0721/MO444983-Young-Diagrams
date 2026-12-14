from recover import *
from math import comb,factorial
def trial(p,r,q,full):
 assert p==2*q+r//2+2
 d=q-r-2;D=1
 while 2*r+4+D*d<p:D*=2
 K=2*r+4+D*d
 rng=Random(p)
 M=[0]+[rng.randrange(p) if i%2 or i>=r else 0 for i in range(1,p)]
 M[r]=1
 Y=B(charge(M),M[1],K)
 def probe(T,k):return B(charge(T),M[1],k)
 def residual(t):
    a=M[:]
    for i in range(q,p,2):a[i]=0
    for i in range(r+q+1,p,2):a[i]=0
    for j in range(q,p,2):
        H=r+j+1
        if H>K:break
        k=H+1 if H<p else H
        R=probe(a,k)
        if H<p:
            a[H]=H*(Y[H]-R[H])%p
            if j==q:a[j]=t
            else:
                w=probe(a,k)
                a[j]=(Y[k]-w[k])*pow(-r*(4*j+r+4)*pow(2,-1,p),-1,p)%p
            a[H]=(a[H]+2*H*a[j])%p
        else:a[j]=(Y[H]-R[H])*pow(-1 if H==p else -2,-1,p)%p
    return (probe(a,K)[K]-Y[K])%p
 A=[residual(t) for t in range(p if full else D+2)]
 def lead(n):return sum((-1)**(n-j)*comb(n,j)*A[j] for j in range(n+1))*pow(factorial(n),-1,p)%p
 top=1
 u=1
 while u<D:
    J=r+2+u*d
    top=top*top*pow(2*J,-1,p)%p
    u*=2
    if u<D:
        t=r+2+u*d
        top=top*pow(r*(4*t+r+4)*pow(2,-1,p),-1,p)%p
 print(p,r,q,K,D,top,lead(D),len(A),flush=True)
 assert lead(D)==top and top and all(not lead(i) for i in range(D+1,len(A)))
for args in [(19,2,8,True),(23,2,10,True),(29,6,12,True),(31,2,14,True),(41,6,18,False),(59,18,24,False)]:trial(*args)
