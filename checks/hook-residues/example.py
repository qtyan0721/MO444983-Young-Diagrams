from math import factorial,prod
def parts(k,m):
    if k==0:yield ();return
    for a in range(1,min(m,k)+1):
        for b in parts(k-a,a):yield (a,)+b
def matrixdet(A):
    prev=1;sg=1;n=len(A)
    for i in range(n-1):
        k=next((j for j in range(i,n) if A[j][i]),None)
        if k is None:return 0
        if i!=k:
            A[i],A[k]=A[k],A[i];sg=-sg
        for j in range(i+1,n):
            for l in range(i+1,n):
                A[j][l],r=divmod(A[i][i]*A[j][l]-A[j][i]*A[i][l],prev)
                assert r==0
        prev=A[i][i]
    return sg*A[-1][-1]
def series(c):
    assert not sum(c)
    b=sorted(7*j+i for i,x in enumerate(c) for j in range(3+x))
    h=len(b)
    assert sum(b)-h*(h-1)//2==84
    V=prod(y-x for x in b for y in b if x<y)
    R=[]
    for n in range(13):
        S=0
        for D in parts(n,n):
            y=[h-1-i+(D[i] if i<len(D) else 0) for i in reversed(range(h))]
            S+=matrixdet([[factorial(a)//factorial(a-t) if a>=t else 0 for t in y] for a in b])
        assert S%V==0
        R.append(S//V%7)
    return R
x=(-2,1,1,3,-2,-2,1)
y=(2,-2,-2,0,2,2,-2)
X,Y=series(x),series(y)
assert X[:12]==Y[:12] and X[12]!=Y[12]
print(x,X)
print(y,Y)
