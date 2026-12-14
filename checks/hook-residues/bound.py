"""Exact residual certificate. No LP solver needed."""
from math import lcm
q={3:17688119,5:42896618,7:29119767,11:44193049,13:55966863,
17:24096612,19:32990410,23:34603390,29:-180093211,31:-306919795,
37:-741061383,41:-887411008,43:-827965973,47:-215044669,53:841751845}
assert all(all(p%i for i in range(2,p)) for p in q)
def R(a):
    return a**6-3185*a**4+2242770*a**2-sum(t for p,t in q.items() if a%p==0)
v=[R(i) for i in range(1,55)]
limit=sum(max(v[:i])-min(v[:i]) for i in range(1,55))
minimum=lcm(64,27,7,5**9)
print('minimum nonzero absolute product',minimum)
print('upper and lower bounds for absolute difference of quotient sixth sums:',limit,13*minimum//8)
assert limit==38209879783 and 8*limit<13*minimum
