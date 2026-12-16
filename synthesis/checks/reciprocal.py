"""Exact checks of the reciprocal construction. Standard library, no giant tableaux."""
from fractions import Fraction as F
from math import prod, lcm

def witness(q, L):
    assert q>=4 and q%2==0 and L>=0
    N=2**q
    a=[2*i+1 for i in range(N)]
    e=[(-1)**i.bit_count() for i in range(N)]
    M=2*N+1
    b=[2*M*i+1 for i in range(N)]
    P=prod(b)
    high=P*a[-1]
    u,v=high+2,high+4
    C=prod(a)*P*u*v
    assert C>v*v
    def moment(t):
        if t<0:
            return sum(F(s,x**(-t)) for x,s in zip(a,e))*sum(s*(x**(-t)) for x,s in zip(b,e))/P**(-t)
        return sum(s*x**t for x,s in zip(a,e))*sum(s*(P//x)**t for x,s in zip(b,e))
    assert all(moment(t)==0 for t in range(1-q,q))
    def delta():
        return moment(q)-C**q*moment(-q)
    if not delta(): C*=3
    assert delta() and delta().denominator==1
    T=2*L+5
    G2=u*u+(C//u)**2-v*v-(C//v)**2
    p2=G2*T*T//4
    dpq=F(-2*delta()*T**q,2**q)
    assert G2%4==0 and p2 and dpq and (dpq/q).denominator==1
    if q==4:
        W={x*(P//y):s*t for x,s in zip(a,e) for y,t in zip(b,e)}
        assert len(W)==N*N
        U={**W,**{C//x:-s for x,s in W.items()}}
        V={u:1,C//u:1,v:-1,C//v:-1}
        assert all(C%x==0 for x in U|V) and len(U|V)==2*N*N+4
        assert sum(U.values())==sum(V.values())==0
        assert all(sum(s*x**j for x,s in U.items())==0 for j in range(q))
        assert sum(s*x**q for x,s in U.items())==delta()
        # Compare cross products without evaluating factorials.
        assert prod(abs(x*x-y*y) for x,s in U.items() for y,t in V.items() if s==t)==prod(
            abs(x*x-y*y) for x,s in U.items() for y,t in V.items() if s!=t)
    print("q",q,"prefix",L,"Durfee size",N*N+2,"predicted first B difference",q+3)

if __name__=='__main__':
    assert __debug__
    for q in [4,6,8]:
        witness(q,30)
