# A sharp cofinite theorem for five signed pairs

MO 444983, 14 December 2026. Project and research direction by @qtyan0721, mathematical analysis and verification with Codex (GPT-6). Unrefereed computer-assisted proof. See [the problem](https://mathoverflow.net/questions/444983), [the total-four argument](../adjacent/README.md) and [the preceding 1+4 proof](../five-roots/README.md). All cutoffs below are **indices**, including index zero in the observations.

## Results

Let $g_j$ count ordered corner removals from a partition of $N$, and let $B_k=N!g_{N-k}/((N-k)!g_N)$, zero above $N$. Reduce the integer after division. For an odd prime $p$, subtract the empty runner counts with padding to a multiple of $p$ rows to get the integer charges of the packed core. Label runners by $x=i-(p-1)/2$, $0\le i<p$. Write $c,d$ for the two charge vectors modulo $p$, $M_j(c)=\sum_x c_x x^j$, and

$$w(c)=\min\left\{\sum_i\max(v_i,0):v\in\mathbb Z^p,\quad \sum_i v_i=0,\quad v\equiv c\pmod p\right\}.$$

Assume $w(c)+w(d)\le5$. Transposition takes $c_x$ to $-c_{-x}$. All uniqueness statements for charges are up to this operation.

1. **Cofinite uniqueness.** For all but finitely many odd primes, equality of $B_0,\ldots,B_{13}$ modulo $p$ forces equality of the charge residues. There is no size bound. We do not determine the exceptional primes.
2. **Sharpness.** For infinitely many primes, there are two actual packed cores of equal area with weights 2 and 3, distinct even up to transpose modulo $p$, agreeing through degree 12 and differing at 13. In particular the cofinite cutoff cannot be lowered.
3. **All odd prime divisors of the area.** If $M_1=0$ on both sides, the same uniqueness conclusion through 13 holds for every odd prime. For $p=3,5,7$ also supply equal core areas modulo $p^2$. In fact these three small primes work at all first moments with that tag, and 11 and 13 work at all first moments without it for the 2+3 comparison. For full observations the tag is automatic from the last nonzero index modulo $p$. The [higher-digit argument](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/9cb057bcc9ef88d5c1fee1d7b31e4725b6286d61/checks/seven-core) then gives the same packed core in the stated ranges. Here $M_1$ equals both the original and the packed area modulo $p$.
4. **Characteristic zero.** The signed power sums of two pairs of multisets (positive and negative positions), with total positive cardinality at most five across the two sides and equal positive and negative cardinality on each side, are separated by the 13 polynomials below, up to transposition and cancellation. This works over any characteristic-zero field. In particular for two diagrams of total Durfee rank at most five, rational equality through 13 implies equality up to transpose, by using arms plus one half as positive positions and negatives of legs plus one half as negative positions.

In the cofinite assertion one may first orient and then subtract a common zero-sum vector with moments 1 through 8 zero before imposing the weights. All the comparisons used here depend only on these eight moments of the first side and the moment differences. The weight of a difference alone is a different condition.

## Reduction to two quadratic divisors

Work first in characteristic zero or $p>13$. The [interpolation justification](../adjacent/README.md) applies unchanged. For clarity, the falling-factorial alternant formula divided by the Vandermonde gives polynomials of filtered weight at most $k$ in shifted power sums. Alternant quotients indexed by partitions of size at most $k$ form a basis, since on these same partitions their evaluation matrix is triangular with nonzero diagonal by containment, and the dimensions agree by counting monomials. The verifier tests each table entry on all interpolation partitions through degree 13 by dimension recursion. Coefficient denominators divide $2^k k!$. Through indices below $p$ the shifted sums reduce to the runner moments by cancellation of empty positions. Denote the same polynomials on arbitrary signed moments by $B_k$.

We use the preceding total-four result. Its algebraic exclusions also hold in characteristic zero (the nonzero integer eliminants there are units). For 1+4, one.py replays [the two-root argument](../five-roots/README.md) through 13 only. The two projections have gcd proportional to $n(n+15)^3$, the $n=-15$ specialization has constant gcd, and the zero-pivot specialization also has constant gcd. Here and below $n=M_1$, which cannot vanish for a reduced weight-one side. In particular this proves the characteristic-zero assertion in that case.

For the rest write $X=M_2(c)$, $\Delta M_j=M_j(d)-M_j(c)$. The low rows give common $n,M_3,M_5,X^2$. Transpose to align $X$, then if $X=0$ align fourth moments using row eight. Form products $F,G$ of $1-uz$ over positive and negative positions of the formal difference $d-c$, before cancellation. Thus $F$ uses the positive positions of the second side and the negative positions of the first. Pad with equal positions up to degree five if needed. The logarithm through seven is $-\sum_j \Delta M_j z^j/j$. If fourth moments match, $F=G$ by degree five. Multiplicities give equality at nonzero positions, and total sum determines the zero coordinate. This also disposes of 0+5.

Otherwise $XZ\ne0$ where $Z=-\Delta M_4/8$. Rows seven and eight give $\Delta M_7=-112XZ$ and $M_4(c)=(8n+165)X/2+4Z$. The quintics in reversed monic form are

$$ F^*,G^*=(u+h)(u^4+Ku^2-8Xu+A\pm Z)+R. $$

Indeed the logarithm fixes the difference of the unreversed products to $2Zz^4(1+hz)$ and the common cubic coefficient to $hK-8X$. With $L=2K+8n-639$, rows 9 and 10 give
$$R=-2XL,\qquad 180K=4M_3(c)-6n^2-531n-31482.$$

In 2+3 let the two quadratics of the first side be $u^2-au+c_0$ and $u^2+bu+d_0$. Put $t=a-b$, $s=c_0+d_0$. Thus $a=(n+t)/2$, $b=(n-t)/2$ and $c_0,d_0=s/2\pm(nt-X)/4$. The positive quadratic divides $G^*$ and the negative one divides $F^*$. For a divisor $u^2-au+c_0$ define

$$ U=a^3-2ac_0+aK-8X,\quad V=c_0^2-(a^2+K)c_0, $$
$$ j=-(a+h)U-V,\qquad r=U(h^2+ah+c_0). $$

These are the forced values of $A-Z$ and $R$ by comparing the three quotient coefficients. Write $i,q$ for the same expressions with $(-b,d_0)$. We require
$$j-i+2Z=0,\quad r-q=0,\quad r+q+4XL=0,\quad A=(i+j)/2.$$

Three more equations come from degrees 11, 12 and 13. In particular
$$8(M_6(c)+6KZ)+X(8Kn+2117K-84n^2-4252n+891149-2Lh^2)=0.$$
For exact compact specifications of the other two rows, cert.py computes the Newton sums of the quintics, subtracts the observation polynomials and divides by $Z$, substituting each previous row. At 12 it also verifies the explicit expression in finite.py. The coefficient of $M_5$ after dividing by $XZ$ is 8, a unit. The use of its solved value at 13 introduces no additional exceptional characteristic above 13. model.py substitutes the actual quadratic moments, generated by $P_0=2,P_1=a,P_j=aP_{j-1}-c_0P_{j-2}$ on the first quadratic and likewise on the second.

## The branch n = 0

Here $Xt=60K+10494$ and the first divisor comparison gives $t(2h+t)/2+K+165/2-t^2/4=0$. If $t=0$, then $10494-30\cdot165=5544$ vanishes, impossible above 13. Otherwise substitute $X=(60K+10494)/t$ and $h=-(K+165/2+t^2/4)/t$. The second comparison is $3(10K+1749)(s-s_0)=0$, where

$$16t^2 s_0=3t^4+8Kt^2-16K^2-10320K-1452132.$$

The multiplier is nonzero. Substitute $s_0$, put $y=t^2$ and clear denominators. The remaining four equations yield six pairwise resultants in $y$ of degrees 14, 18, 18, 18, 18, 23 in $K$. After removing scalar contents supported at small primes, the gcd of their pairwise integer resultants is exactly
$$2^{796}3^{70}7^{32}11^{32}.$$
zero.py verifies these equalities and the support of every removed scalar. A common finite root forces vanishing of each resultant even if leading coefficients drop. This proves the claim in every characteristic above 13 when $n=0$.

For 11 and 13, small.py enumerates all disjoint position multisets in 2+3 with oriented nonzero second moment. The necessary low key is $(n,X,M_3,M_5,M_7-14XM_4,(2M_4-(8n+165)X)^2)$. Respectively 14 and 41 pairs match, and none survives through 10. For 3, 5, 7, tiny.py extends the preceding direct falling-factorial minor calculation to all tagged orbits of weight at most five, recording minimum weight per key. No two distinct orbits with the same key have weight sum at most five. At 7 some higher-total-weight keys do collide.

## Remaining characteristic-zero proof

Assume $n\ne0$. Put $y=t^2$, $H=2h+t$ and
$$ D=n(K+(n^2+y)/4-s)+Xt/2=K(n+30)+n^3/12+n^2+ny/4+177n/2+5247,$$
$$ E=K+n^2/4-12n+165/2-y/4,\qquad J=y-n^2+32n,$$
$$ W=4D-4Kn-n^3-ny=2Xt-4ns,\qquad C=(D+nE)J+2nE^2.$$
The second expression for $D$ uses degree 10. In this section $W$ is a scalar pivot. The first two divisor comparisons imply
$$DH+XE=0,\qquad 2nDH^2-nXJH+JX^2-DW=0,$$
hence $D^2 W=X^2 C$. See TwoThree.projections and TwoThree.square, which scale $D,E$ by 4.

**When D vanishes**, $E=0$, so $y=n^2-48n+330+4K$, and
$$6K(n+15)+n^3-33n^2+513n+15741=0.$$
This excludes $n=-15$. Either $J=0$ or $nH=X$. If $J=0$, both slopes $U$ vanish by their sum and difference, forcing $L=0$. But $2K=8n-165$ then gives $4n=201$ while the displayed equation gives $n^3-9n^2+378n+8316=0$, incompatible. Otherwise set $H=X/n$. The sum comparison divided by $X$ fixes $X^2$ because the coefficient after clearing factors is $-4(2K-8n+165)$. Each remaining row reduces to $u+vXt=0$ with rational functions of $n$. Using $u^2-v^2X^2y=0$ and all pairwise determinants, the numerator gcd is $n^3$. branches.py checks the denominators and this gcd.

**When D is nonzero**, put $v=D/X$, $V=v^2$, $T=vt$. Substitute $X=D/v$, $H=-E/v$, and solve the first definition of $D$ for $s$. Replacing $t^2$ by $y$ and pairing odd powers of $t$ with $v$ gives polynomials affine in $T$ with $T^2=yV$. We have $WV=C$. Denominators in this step involve only nonzero constants, $n,D,v$.

If $W=0$, it fixes $K$ linearly and $C=0$. The first three remaining rows (sum comparison, 11, 12) are linear in $(V,T,1)$. Take the determinant and for each pair of rows take their cross product $(i,j,k)$ and impose $j^2=yik$. This holds at all ranks, since a nonzero cross product spans the kernel of the pair. Eliminate $y$ against $C/n$. The gcd in $n$ is
$$(n^3+39n^2-1611n-24057)^3.$$
Modulo the cubic the common gcd in $y$ divides $D^2$, impossible here.

**Generic branch.** Now $W,C,D,n$ are all nonzero. Substitute $V=C/W$ into the four rows, obtaining $a_i+b_i T=0$. Form the four equations $W a_i^2-y C b_i^2=0$ and all six minors $a_i b_j-b_i a_j=0$. No inversion of a $b_i$ is needed. Remove scalar contents and factors known nonzero. In generic.py the resulting list is ordered by each square followed by the minors for that index with later rows, starting at index zero.

We first rule out the vanishing of each of the following four expressions.

$$90K+n^3-9n^2+18n+15741,$$
$$6K(n+30)+2n^3-90n^2+2943n+31482,$$
$$2K-8n+165,$$
$$6K(n+15)+n^3-33n^2+513n+15741.$$

Each is linear in $K$ with coprime coefficients in $n$. Substitute and divide out only common factors supported on the excluded locus. Take the gcd of the indicated pairwise resultants in $y$. For each remaining irreducible factor in $n$ compute the gcd of the ten equations over the corresponding number field. In each case it divides a power of the excluded product $CDW$ after substitution. The final expression has no remaining factors. Exact degrees are in run.log. The routine over implements Euclidean division in a rational polynomial quotient, checking invertibility of each leading coefficient.

Take resultants in $y$ of equation 1 against equations 2, 0, 3 in that order. Remove the four listed factors and powers of $W,n$ when present. This gives $P,Q,R$ of bidegrees $(18,41),(20,50),(27,68)$ in $(K,n)$. Write
$$f=n^3-57n^2+2070n+44496,\qquad g=n^3-9n^2+378n+8316.$$
In each cubic quotient the common gcd of $P,Q,R$ in $K$ divides the product of the four excluded expressions. Finally
$$\operatorname{Res}_K(P,Q)=n^{30} f^8 g^{12} U(n),\quad \deg U=990.$$
The exact division is checked over the integers. Modulo 1000003 the degree of $U$ is preserved and its gcd with $\operatorname{Res}_K(P,R)$ of degree 1488 is one. Both input degrees in $K$ are preserved. By Gauss's lemma a common nonconstant factor in characteristic zero would give one after this reduction, since the degree of $U$ is preserved. This finishes the characteristic-zero proof. The modular gcd here only certifies coprimality in characteristic zero.

## Transfer and sharpness

For each of the finitely many splits, take integral polynomial equations after clearing denominators, encoding inequations by adjoining inverse variables. For example require $XZ$ invertible in the surviving branch. Use the integer polynomial ring and the ideal of the equations. If the ideal contains no positive integer, a prime ideal over it disjoint from the multiplicative set of positive integers exists. The fraction field of the resulting domain has characteristic zero and supplies a solution, a contradiction. Hence a positive integer belongs to the ideal and only primes dividing it can give solutions, apart from primes dividing the cleared denominators. This argument is checked in TwoThree.finite_characteristics. It does not compute the integer.

**Why twelve cannot suffice cofinitely.** Use ten coordinates, the nonleading coefficients in descending order of two monic quadratics and two monic cubics. In each pair the first gives the positive positions, the second the negative positions. Compute moments by Newton sums. The ten equations are equality of $M_1,M_2,M_3,M_5$ and of $B_7$ through $B_{12}$. The first four imply equality through $B_6$ by the table. At
$$(5,26,18,2,20,27,9,4,24,21)\pmod {29}$$
sharp.py verifies all ten equations by direct evaluation. The Jacobian determinant is 12 modulo 29 by dual numbers. Here $M_2=1$, $\Delta M_4=22$, and $\Delta B_{13}=14$.

Lift the coordinates one power of 29 at a time by solving the invertible Jacobian system for the next digits. Taylor expansion modulo the next power proves the lift and gives a solution in the 29-adic integers. The three displayed nonzero quantities remain nonzero. The equations and inequations thus have a solution in a number field by the weak Nullstellensatz over the rationals (equivalently take a maximal ideal of the nonzero finitely generated rational coordinate algebra). Enlarge that number field so all four polynomials split.

Take an integral primitive element. Express all positions and inverses of the three nonzero quantities as polynomials in it with rational coefficients. At every prime outside finitely many denominators where its monic minimal polynomial has a root, specialize to that root. Infinitely many primes work. Indeed if the prime divisors of values of a nonconstant integer polynomial were a finite set of product $S$, translate so its constant term $a$ is nonzero. Values at $aSk$ divided by $a$ are integers congruent to 1 modulo every listed prime and unbounded, a contradiction. This supplies prime-field positions with identical observations through 12. The determinant check at 29 itself does not require splitting there.

These residue vectors lift to actual cores of **equal area**. Choose any integral zero-sum lifts $c,d$. The area $m(c)=\sum_i(ic_i+p c_i(c_i-1)/2)$ agrees modulo $p$ by $M_1$. Sending $(c,d)$ to $(c+pu,d-pu)$ with $\sum u_i=0$ changes the difference of areas by
$$p\sum_i (2i+p(c_i+d_i-1))u_i.$$
For adjacent pairs $(0,1)$ and $(2,3)$ the two coefficients after differencing are $2+pk,2+p\ell$. First shift $c$ by $pz$ from runner 4 to 3, preserving area modulo $p$ and changing $\ell$ to $\ell+pz$. With $u_0=(p+1)/2$, $w_0=ku_0+1$, choose $z=(\ell-k-1)w_0$. The two new coefficients generate the integers by TwoThree.balance. Hence the updated difference can be canceled exactly. All zero-sum charges define packed cores. Since $X$ is nonzero and common while fourth moments differ, neither equality nor transpose is possible. The earlier total-four theorem precludes cancellation to smaller total weight. Intersecting this infinite family with the cofinite upper bound proves sharpness.

## Replay and scope

Run **bash run.sh** here with Python 3.11+, SymPy 1.14 and python-flint 0.9.0. The integral resultant is the slowest step. For [the Lean lemmas](../../lean/TwoThree.lean), run **bash audit.sh** with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 on LEAN_PATH. The nine lemmas cover quadratic division, projection, zero pivots, transfer, and equal-area arithmetic. The observation identities, eliminants, Jacobian and number-field steps are paper arguments with external checks. The unrestricted problem and the full finite exceptional set for 2+3 remain unresolved here.
