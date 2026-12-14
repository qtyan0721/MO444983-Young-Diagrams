from collections import Counter
from fractions import Fraction as Q
import json
B=json.load(open('coefficients.json'))
print("""import RibbonAudit
namespace Ribbon
/- The following five polynomials are exported by export8.py from audit.py.
The theorem is about the polynomials. The link to g is proved on paper. -/""")
for k in (3,4,5,7,8):
    print(f'def b{k} (D : Seq) : ℚ :=')
    terms=[]
    for p,v in B[k]:
        c=Counter(p)
        if c[4]==1:
            assert c[2]>=1
            c[2]-=1
            c[4]-=1
            factors=['(D 2 * D 4)']
        else: factors=[]
        assert c[2]%2==0
        for j,m in sorted(c.items()):
            if m==0:continue
            if j==2:
                factors+=['(D 2 ^ 2)']*(m//2)
            else:factors+=[f'(D {j})'+(f' ^ {m}' if m!=1 else '')]
        terms.append('('+v+') * '+' * '.join(factors))
    print('  '+' +\n  '.join(terms)+'\n')
