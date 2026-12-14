def parts(n,m):
 if not n:
  yield ()
  return
 for t in range(1,min(m,n)+1):
  for rest in parts(n-t,t):yield (t,)+rest
def stats(lam):
 c=[j-i for i,l in enumerate(lam) for j in range(l)]
 p=[sum(x**k for x in c) for k in range(7)]
 a=sum(1 if x%2==0 else -1 for x in c)
 b=sum(x%3==0 for x in c)
 d=sum([0,1,-1,-1,1][x%5] for x in c)
 return p,a,b,d
def profile(D,prev):
 return [1]+[sum(x) for x in zip(*(prev[D[:i]+((a-1,) if a>1 else ())+D[i+1:]] for i,a in enumerate(D) if i+1==len(D) or a>D[i+1]))]
