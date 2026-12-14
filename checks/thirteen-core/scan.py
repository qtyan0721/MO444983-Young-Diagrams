from solve import *
import solve,numpy as np
from itertools import product
from end import charge,check
def grid(vs):
 return np.array(list(product(*(range(1,7) if t in [x,z] else range(13) for t in vs))),dtype=np.int64)
def values(A,vs,X):
 out=np.zeros(len(X),dtype=np.int64)
 for mon,r in A.items():
    assert all(t in vs or mon[i]==0 for i,t in enumerate(V))
    v=int(r)
    for k,t in enumerate(vs):
        for _ in range(mon[V.index(t)]):v=v*X[:,k]%13
    out=(out+v)%13
 return out
def matrix(A,left,right,X,Y):
 groups={}
 for mon,r in A.items():
    assert all(t in left+right or mon[i]==0 for i,t in enumerate(V))
    key=tuple(mon[V.index(t)] for t in right)
    groups.setdefault(key,[]).append((mon,int(r)))
 U=[];W=[]
 for key,terms0 in groups.items():
    u=np.zeros(len(X),dtype=np.int64)
    for mon,r in terms0:
        v=r
        for k,t in enumerate(left):
            for _ in range(mon[V.index(t)]):v=v*X[:,k]%13
        u=(u+v)%13
    w=np.ones(len(Y),dtype=np.int64)
    for k,r in enumerate(key):
        for _ in range(r):w=w*Y[:,k]%13
    U.append(u);W.append(w)
 assert 144*len(W)<2**31
 return np.array(U,dtype=np.int32).T,np.array(W,dtype=np.int32)
def scan(second):
 init(second)
 piv=[v,d,u,a,f,None,h,j,o,g,None,l,None,None] if second else [v,b,y,u,q0,w,j,f,t0,h,o,None,l,None,None,None,None,None]
 left,right=([n,x,c],[e,w,z]) if second else ([n,x,a,c],[d,e,g,z])
 X,Y=grid(left),grid(right)
 print('tuples',len(X)*len(Y),flush=True)
 tests=[]
 for k,t in enumerate(piv,11 if second else 7):
    A=eliminate(k,t)
    if t is None:tests.append((k,A))
 mat=[matrix(A,left,right,X,Y) for k,A in tests[:3]]
 hits=[];counts=[0]*3
 for start in range(0,len(X),64):
    for i,(U,W) in enumerate(mat):
        if i<2:
            H=(U[start:start+64]@W).astype(np.int64)%13
            if i==0:r,s=np.where(H==0)
            else:
                keep=H[r,s]==0;r,s=r[keep],s[keep]
        else:
            keep=np.einsum('ij,ij->i',U[start+r],W.T[s]).astype(np.int64)%13==0
            r,s=r[keep],s[keep]
        counts[i]+=len(r)
    hits.append(np.hstack([X[start+r],Y[s]]))
 print('three tests',counts,flush=True)
 H=np.vstack(hits)
 for k,A in tests[3:]:
    H=H[values(A,left+right,H)==0]
    print('survive',k,len(H),flush=True)
 out=[]
 for m in (solve.P,solve.Q):
    out.append(np.array([values(sub(R(t)),left+right,H) for t in m[1:]]).T.tolist())
 pairs=[]
 for A,B in zip(*out):
    for k in range(1,25):
        assert sum(r*(prod(A[i-1] for i in I)-prod(B[i-1] for i in I)) for I,r in terms(k))%13==0
    pairs.append((charge(A),charge(B)))
 return pairs
if __name__=='__main__':
 pairs=scan(True)+scan(False)
 open("pairs","w").write(repr(pairs))
 assert len(pairs)==76
 check(pairs)
