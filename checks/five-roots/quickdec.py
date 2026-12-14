"""First-digit list recovery at odd primes, using the minor-sum Pfaffian."""
from ctypes import CDLL,c_int,POINTER
evaluate=CDLL('./fast.so').evaluate
evaluate.restype=None
evaluate.argtypes=[c_int,c_int,POINTER(c_int),c_int,POINTER(c_int)]

def charge(p,M):
 return tuple(-sum(M[j]*pow(i-p//2,p-1-j,p) for j in range(1,p))%p for i in range(p))
def moments(p,c):
 return tuple(sum(v*pow(i-p//2,j,p) for i,v in enumerate(c))%p for j in range(p))
def area(p,c):
 assert sum(c)==0
 return sum(i*v+p*v*(v-1)//2 for i,v in enumerate(c))
def obs(p,c,tag,n):
 assert 1<=n<2*p
 r=(c_int*(n+1))()
 evaluate(p,tag,(c_int*p)(*[v%p for v in c]),n,r)
 return tuple(r)
