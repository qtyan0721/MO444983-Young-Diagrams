import ast
from collections import Counter
from functools import cache
from math import prod
from check import direct,content,transpose
def hooks(D):
    # Compute the hook product as the product of bead-hole differences
    r=len(D)
    b={x+r-i-1 for i,x in enumerate(D)}
    return prod(x-a for x in b for a in range(x) if a not in b)
@cache
def g(D,n):
    if not n:return 1
    if n==1:return len(set(D))
    return sum(g(D[:i]+((x-1,) if x>1 else ())+D[i+1:],n-1) for i,x in enumerate(D) if i==len(D)-1 or x>D[i+1])
def read():
    for line in open('last.txt'):
        w,t,line=line.split(' ',2)
        A,B,C,D=ast.literal_eval(line.strip().replace(') (','),('))
        yield int(w),int(t),A,B,C,D
def invariant(D):
    n,p,q,r,s,_,u=content(D)
    return n,p,q,s,u-16*p*r
def run():
    stats=Counter()
    for w,t,A,B,C,D in read():
        X,Y=direct(A,B,t),direct(C,D,t)
        assert X!=Y and X!=transpose(Y)
        assert invariant(X)==invariant(Y)
        assert hooks(X)!=hooks(Y)
        for k in range(1,9):
            if g(X,k)!=g(Y,k):
                stats[k]+=1;break
        else:stats[9]+=1
        g.cache_clear()
    print('Direct bead-hole products and moments OK:',sum(stats.values()))
    print('First deletion discrepancy (9 means unresolved through 8):',sorted(stats.items()))
    assert stats=={1:1612,2:550,3:84,4:18,5:6}
if __name__=='__main__':run()
