"""Run with Python 3 and SymPy. First check.py verifies the universal table."""
from check import log
import sympy as s
n,X,Y,Z,U,V,Q,D,W,P=s.symbols("n X Y Z U V Q D W P")
def row(k,m,d):
    # m = means, d = differences. D denotes first nonzero difference.
    def term(indices,sgn):
        return s.prod(m.get(i,0)+sgn*s.sympify(d.get(i,0))/2 for i in indices)
    return s.expand(sum(c*(term(idx,1)-term(idx,-1)) for idx,c in log[k].items())/D)
def put(eq,variable):
    a=s.cancel(eq)
    num,den=s.fraction(a)
    assert s.degree(num,variable)==1 and not den.has(variable)
    return s.factor(-num.subs(variable,0)/num.coeff(variable))
m={1:n,2:X,3:Y,4:U,5:Z,6:V,7:W}
d={4:D,6:Q*D,8:P*D}
for k in range(7,15):
    if k%2:
        d[k]=s.expand(-k*D*row(k,m,d))
        assert s.cancel(row(k,m,d))==0
    else:
        eq=row(k,m,d)
        if k==8:
            m[4]=put(eq,U)
            assert s.expand(2*m[4]-(8*n+165)*X)==0
        if k==10:
            m[3]=put(eq,Y)
            assert s.expand(m[3]+30*Q-3*n**2/2-177*3*n/4-s.Rational(15741,2))==0
        if k==12:
            m[6]=put(eq,V)
            d={j:s.cancel(c.subs(V,m[6])) for j,c in d.items()}
        if k==14:
            num,den=s.fraction(s.cancel(eq/X))
            print('row 14 numerator',num)
            print('row 14 denominator',den)
            assert s.expand(den-192*(-4*Q+24*n+1391))==0
            poly=s.Poly(num,W,Z,Q,X,n,P)
            def wt(idx): return sum(i*j for i,j in zip(idx,[28,20,8,9,6,16]))
            leading=sum(coef*s.prod(v**i for i,v in zip(idx,poly.gens))
                        for idx,coef in poly.terms() if wt(idx)>=34)
            assert s.expand(leading+768*Q*(W-Q*Z)-4608*n*W+3072*Q*n*Z+2560*Q**2*n**3+1920*Q**2*X**2)==0
assert s.expand(d[7]-14*D*X)==0
assert s.expand(d[9]-D*X*(18*Q+36*n-s.Rational(5751,2)))==0
print('mean 4, common 3, mean 6', m[4],m[3],m[6])
m={1:n,2:0,3:Y,4:X,5:Z,6:V,7:W}
d={6:D,8:P*D}
for k in range(7,15):
    if k%2: d[k]=s.expand(-k*D*row(k,m,d))
    elif k<12: assert row(k,m,d)==0
    elif k==12:
        m[6]=put(row(k,m,d),V)
        assert s.expand(4*m[6]-X*(24*n+1391))==0
        d={j:s.cancel(c.subs(V,m[6])) for j,c in d.items()}
    else:
        assert s.expand(12*row(k,m,d)-X*(-960*P-12*Y+18*n*n+6201*n+1398112))==0
print('both branches checked')
