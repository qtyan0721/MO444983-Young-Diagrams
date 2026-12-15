"""Check the rational endpoints in Section 3. Monotonicity is proved in the note."""
from fractions import Fraction as F
a=F(59,120)
m=F(43,240)*F(31,30)
assert m < F('1.56')*a**3
assert F(43,240)-a**3*F(30,31)<F(1,8)
assert a**3>F(3,120)+F(531,4*60**2)+F(15741,2*60**3)
assert F(3,5)**3 < F(8,17)**2
assert F(2,5)*F(8,25)**5<F('.0014')
assert F(2,3)*F(5,12)**5/6<F('.0014')
assert a**4-(a-F(1,20))**3*(1-a)>F('.0146')
assert a**3+a*a*F(3,20)>F('.155')
assert m<F('1.20')*F('.155')
assert F(5,12)*F('.20')+F('.0014')/F('.0146')<a*a
assert a**4-F(3,20)**3*(1-a)>F('.05')
assert F(4,15)*F('.56')+F('.0014')/F('.05')<a*a
assert F(7,30)*F('1.8')*F('.05')>F(1,48)
assert F(7,30)<a*a
assert a**3+a*a*(a-F(1,20))>F('.225')
assert F('.225')-m>F('.039')
assert 256*F(1,20)**3==F('.032')
print("all endpoint inequalities passed")
