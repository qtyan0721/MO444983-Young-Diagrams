"""Integer certificate using the auxiliary hypotheses stated in the note."""
from math import lcm
N,coef,expected=(77, [-119008240850, 69596030, 7441597608019, 1249583416199, 10640109265116, -3089703032430, 536884294402, 20594552659824, 39859099116279, 1820622384924, 1851098824378, -18053043014916, 30356103169848, 3762646738412, 1764807491259, 682898498156, 1073734553649, 24111589790858, 28274281962149, 30743982580273, 42702183180433, 34724477660305, 38012373980112, 72714776561668, 65345971629190, 57235850314354, 46035162623577, -13627698619727, -27512316291579, -26624642310505, 83863762340016, 161266374802566, 76998576901684], 4038676282324750)
def invariants(a):
    yield a**2
    yield a**4
    for p in range(2,N+1):
        if any(p%q==0 for q in range(2,p)):continue
        if p!=2:yield int(a%p==0)
        if p in [5,7,11]:
            for i in range(1,p//2):
                yield int(a%p in (i,p-i))
        if p==2 or p*p<=N:
            t=a
            v=0
            while t%p==0:v+=1;t//=p
            yield v
def R(a):
    return 10000*a**6-sum(c*v for c,v in zip(coef,invariants(a),strict=True))
w=[R(a) for a in range(1,N+1)]
limit=sum(max(w[:i])-min(w[:i]) for i in range(1,N+1))
minimum=lcm(64,27,7,5**9,11)
assert limit==expected and 8*limit<10000*13*minimum
print('Conditional quotient bound',N,limit,'<',10000*13*minimum//8,'(scale 10000)')
