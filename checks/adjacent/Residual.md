# A sparse-difference test at total residual weight five

Follow-up to the [adjacent-candidate theorem](README.md). Same authorship, conventions and unrefereed status. The individual weights of the two vectors are **unrestricted** here. This note concerns a ball around a given candidate, so measure the difference after orientation.

**Result.** Fix $p\ge17$, $p\ne19$, and a first charge residue vector $c$. Among oriented vectors $d$ giving the same observations through degree 13 and satisfying $w(d-c)\le5$, there is at most **one** other residue vector. The following procedure constructs its only possible rational function. It can reject the rival outright, in particular by a square test at degree 11. Neither existence of the rival nor its exclusion for every input follows. The square obstruction itself works for every prime at least 13.

Orient as in the main note. Write $n=M_1(c)$, $X=M_2(c)$, $U=M_3(c)$ and $V=M_5(c)$. Represent the difference by an integer vector of mass at most five and form $F,G$ as products of $1-uz$ over its positive and negative entries respectively, repeating points with multiplicity. Thus $\log(F/G)=-\sum\Delta M_j z^j/j$ through 13. If $M_4$ agrees, so do all moments through 5, hence $F=G$. This includes the aligned case $X=0$. Otherwise the degree-8 equation fixes

$$ Z=(M_4(c)-(8n+165)X/2)/4\ne0,\qquad \Delta M_4=-8Z. $$

Write $h,K$ for the common linear and quadratic coefficients. From $\Delta M_5=0$ the difference is $2Z z^4(1+hz)$. At degree 7 the logarithm forces the common cubic coefficient $hK-8X$. Thus for two further unknowns $A,R$ we have the representation

$$ F,G=(1+hz)(1+Kz^2-8Xz^3+(A\pm Z)z^4)+Rz^5. $$

**Successive equations.** Set $L=2K+8n-639$. Equating degrees 9 and 10 gives

$$ R=-2XL,\qquad 180K=4U-6n^2-531n-31482. $$

The coefficients are units where division is needed. In particular $K$ and $L$ are fixed by the given candidate. At degree 11 put $W=M_6(c)+6KZ$, the average sixth moment. One must have

$$2XL h^2=8W+X(8Kn+2117K-84n^2-4252n+891149).$$

If $L\ne0$ this rejects any nonsquare quotient. If $L=0$ the right side must vanish, and $1+hz$ cancels from $F/G$ because $R=0$. For a *minimal* difference of mass five this last case is impossible. Indeed positive and negative positions are disjoint, and at least one side has five nonzero positions counted with multiplicity (zero can occur on only one side). The two products are coprime with maximum degree five, while cancellation gives degrees at most four.

At degree 12 the difference divided by $Z$ is a polynomial in $K,n,X,V,h^2$ minus $608XA$. The polynomial is printed in replay.log. At $L=0$ its dependence on $h$ disappears. Thus $A$ is fixed except in characteristic 19 among primes at least 17.

After imposing degree 12, the equation at degree 13 divided by $Z$ has the form
$$ E(K,n,X,Z,A,M_8(c),h^2)-16 X^2 Lh=0. $$
Here the eighth average equals $M_8(c)+8Z(A-K^2)$. The even polynomial $E$ is printed in replay.log. If $L\ne0$ the sign of $h$ is therefore fixed. In either case $F/G$ is fixed. Factor the two polynomials after cancellation. All factors must split over the field and their multiplicity differences determine the vector difference at nonzero points. Total sum determines the coordinate at zero. Verify the candidate against the original observations and weight restriction.

For an independent implementation, the two long coefficient rows can also be used by evaluation without copying the expanded polynomials. Use Newton recurrence on the displayed products and add the resulting moment differences to those of $c$. Evaluate the degree-12 difference using terms.json extended by through13.json, first with $A=0$ and then the solved value. At degree 13 test the two possible signs directly. For $L=0$ one may take $h=0$.

**Verification.** sparse.py certifies the table through 13 by full interpolation, substitutes the two quintics, checks the elimination coefficients and verifies all stated variable dependencies. In the script B6 and B8 are symbols for $M_6(c),M_8(c)$, not observations. [Residual.lean](../../lean/Residual.lean) checks the prime restriction and the final comparison assuming the coefficient consequences. Its cross multiplication is evaluated at every field element, which implies the polynomial identity since the degree is at most ten and $p>10$. The recurrence and passage to residues are paper and symbolic arguments.
