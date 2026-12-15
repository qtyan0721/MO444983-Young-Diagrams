"""Exact finite checks for sections 3 and 8. Run with Python 3, no packages."""
from fractions import Fraction as F
from itertools import permutations


def contributions(j):
    """Extract U_1^2 U_(2j-2) U_(2j) from the five sums of Coefficients §4.2."""
    m = 2*j - 2
    out = [F(0) for _ in range(5)]
    for a, b, c, z in set(permutations((1, 1, m, m+2))):
        if a+b+c+2 == z:
            out[0] += F(1, 12)
        if a+b == c+z-2:
            out[1] += F(1, 8)
        if a+b+c-2 == z:
            out[2] += F(1, 12)
        # Differentiate C1 in either of the two symmetric slots or in
        # the last slot. The remaining two slots have ordered values a,b.
        for k, r, denom in [(3, c+z+1, 8), (4, z-c+1, 4)]:
            if r < 1:
                continue
            if abs(a+b-r) == 1:
                out[k] += F(r, denom)
            if abs(a+r-b) == 1:
                out[k] += F(2*r, denom)
    return out


def check_series(degree):
    """The infinite formal example after clearing the overall sign in W."""
    ids = range(degree+1)
    x = [F(1, 4)**i for i in ids]
    p = [2**(i+1) for i in ids]
    b = [p[i]*x[i] for i in ids]
    w = [2*(i+1)*2**i - i*F(2)**(i-1) + 2*8**i for i in ids]
    c = [w[i]-p[i]/x[i] for i in ids]
    for i in ids:
        assert w[i].denominator == 1
        assert (p[i]+2) % 2 == 0 and p[i]**2*x[i] == 4
        assert sum(b[k]*c[i-k] for k in range(i+1)) == sum(
            p[k]*p[i-k] for k in range(i+1))


if __name__ == "__main__":
    for j in range(2, 1001):
        terms = contributions(j)
        assert terms == [0, F(1, 2), 0, 2*j+F(3, 4), 2*j+F(1, 4)], (j, terms)
        assert sum(terms) == 4*j+F(3, 2)
    print("Loss-two coefficient checked for 2 <= j <= 1000 (999 rows).")
    check_series(128)
    print("Formal example checked through degree 128. No diagram pair asserted.")
