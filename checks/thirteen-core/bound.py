# Under the hypotheses of section 5 of ../eleven-core/README.md, w >= 112.
# Apply the same proof with 13 | XZ and the additional folded counts modulo 13.
# The bound uses the full lifting argument. Run python3 bound.py separately.
"""Integer certificate using the auxiliary hypotheses stated in the note."""
from math import lcm
N,coef,expected=(111, [-490857787688, 139525298, 65218820922535, -1668845495102, 103025229297061, -66588784235719, 9945343772460, 225256446854901, -340100851543477, 625588256614, -28046389931498, 512183127343137, 217747891692705, 5397947465645, 9266048555602, -14997624105754, -13839606622513, 252953606901146, 42501593048345, 13502474110016, 2243086325282, 27129745781470, 33388588857934, 260413445622572, 250565468315020, 300484340016459, 294383710197640, 482961838224729, 373597281730756, 338124132618003, 324210642202903, 384476957627870, 631600772428067, 307260624124242, 584638769247747, 141116315348002, 62837118550238, 10864860303356, -110306780711536, -141164060586698, -33468341650267, 449798479169350, 644723837003865, 603374279337505, 2749089009889176, 3229090266914662], 52522004943635429)
def invariants(a):
    yield a**2
    yield a**4
    for p in range(2,N+1):
        if any(p%q==0 for q in range(2,p)):continue
        if p!=2:yield int(a%p==0)
        if p in [5,7,11,13]:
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
minimum=lcm(64,27,7,5**9,11,13)
assert limit==expected and 8*limit<10000*13*minimum
print('Conditional quotient bound',N,limit,'<',10000*13*minimum//8,'(scale 10000)')
