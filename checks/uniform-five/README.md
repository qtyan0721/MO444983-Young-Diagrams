# A uniform cutoff of 14 at total weight five

MO 444983, 14 December 2026. Direction and project by @qtyan0721, analysis and code with Codex (GPT-6). Unrefereed computer-assisted proof. The main addition to the [cofinite result](../two-three/README.md) is the elimination of all exceptional characteristics in the 2+3 comparison by one more observation.

## Statement

Let $g_j$ count ordered sequences of $j$ corner removals from a partition of area $N$. Use the integers
$$B_k=\frac{N!g_{N-k}}{(N-k)!g_N}$$
with zero padding above $N$. For an odd prime $p$, let $c,d$ be the first charge digits of two diagrams, i.e. the packed abacus charges reduced modulo $p$. Runners are indexed by $x=i-(p-1)/2$ for $0\le i<p$, with padding to a multiple of $p$ rows. Write
$$w(c)=\min_{u\equiv c\pmod p,\ \sum u_i=0}\sum_i\max(u_i,0),\qquad u\in\mathbb Z^p.$$

**Theorem.** Suppose $w(c)+w(d)\le5$. If $B_0,\ldots,B_{14}$ agree modulo $p$ and, for $p=3,5,7$, the packed core areas agree modulo $p^2$, then $c=d$ or $c_x=-d_{-x}$ for every runner. This holds without an area bound. For full observations the core-area tag is automatic, and the [higher-digit result](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/9cb057bcc9ef88d5c1fee1d7b31e4725b6286d61/checks/seven-core) applies. The hypothesis is a sum of weights of two individual vectors. Bounding just the weight of their difference gives a different problem.

We do not determine whether cutoff 13 also works uniformly. The preceding result proves it suffices cofinitely and proves that 12 fails infinitely often. This proof covers the finite exceptions at cutoff 14 without computing a list of exceptions at cutoff 13. It leaves unrestricted reconstruction open.

## Starting equations

Use [total four](../adjacent/README.md), [1+4](../five-roots/README.md) and the reduction and notation of [2+3](../two-three/README.md). The latter handles 0+5, the vanishing second moment, matched fourth moments, $n=0$, and the small primes. The tagged checks for 3, 5, 7 and the 2+3 enumeration for 11, 13, 17, 19, 23 are included. Thus take $p\ge29$, $n=M_1\ne0$, $X=M_2\ne0$, $Z=-\Delta M_4/8\ne0$ with $M_j=\sum c_x x^j$. Orient by transposition before comparing. In the previous notation for reversed quintics the roots on one side give two quadratic divisors. The unknowns are $n,X,t,s,K,h$ as defined there. The equations are the divisor comparisons, the equation for $K$ and rows 11 through 14.

The same interpolation check now extends to 14. After the earlier substitutions the row-12 coefficient of $M_5$ is $8X$, the row-13 coefficient of $M_8(c)$ is 16, and the row-14 coefficient of the mean seventh moment is $-8X$. These are units. The remaining denominators after substituting the nonzero variable $V$ are $288V,288V,432V,1728V,13824V^2,864V^2$, in order. In cert.py, $d_j$ denotes half the difference of the power sums. Thus the row-14 substitution for the mean seventh moment is $M_7(c)-56XZ$. With the mean sixth moment fixed by row 11, degrees through 14 require only moments through eight of the first side, and the differences. The equations are necessary even without a splitting test for the two remaining cubics.

Set $y=t^2$, $H=2h+t$ and use
$$D=K(n+30)+n^3/12+n^2+ny/4+177n/2+5247,\quad E=K+n^2/4-12n+165/2-y/4,$$
$$J=y-n^2+32n,\quad W=4D-4Kn-n^3-ny,\quad C=(D+nE)J+2nE^2.$$
The preceding identities imply $DH+XE=0$, $2nDH^2-nXJH+JX^2-DW=0$, $D^2 W=X^2 C$.

## Zero pivots

* If $D=0$ then $E=0$, so $y=n^2-48n+330+4K$ and $6K(n+15)+n^3-33n^2+513n+15741=0$. At $n=-15$ the constant is $-2754$, a unit. If $J=0$, the two slopes in the quadratic divisions vanish as in the preceding proof, so $2K+8n-639=0$ and $2K=8n-165$. Hence $n=201/4$ and $n^3-9n^2+378n+8316=0$. The only possible primes above 23 are 109 and 953. At both, $n^2-32n$ is a nonsquare.
* Otherwise on $D=0$ use $H=X/n$ and the sum comparison to solve for $R=X^2$. Its pivot is proportional to $J$. Rows 11 to 13 give $u_i+v_iXt=0$ with coefficients rational in $n$. Form their squares $u_i^2-Ryv_i^2$ and pairwise determinants. The primitive numerators have gcd $n^3$. After removal, the gcd of the pairwise integer resultants has possible primes above 23 exactly $103,109,367,953,18059$. Checking roots with both square conditions and the unsquared equations gives none (zeroD.py).
* For $D\ne0$, set $v=D/X$, $V=v^2$, $T=tv$. As before $WV=C$, $T^2=yV$. The five remaining equations are affine in $T$ and of total degree at most two in $(V,T)$. If $W=0$, solve for $K$ and impose $C=0$. For each pair among the first three linear rows, their cross product $(i,j,k)$ satisfies $i=Vk,j=Tk$ even at rank loss. Impose $j^2=yik$ and all five homogenized equations. Resultants with $C/n$ in $y$ have primitive gcd $(n^3+39n^2-1611n-24057)^4$. On this cubic the quotient-ring test below yields only small primes. After removing the gcd, only 43 and 353 require testing. Neither survives (zeroW.py).

## Generic projection and exceptional loci

Now $n,D,W,C$ are units. Substitute $V=C/W$, obtaining $a_i+b_iT=0$ for five indices. Use the five squares $Wa_i^2-yCb_i^2$ and all ten minors $a_i b_j-b_i a_j$. They are ordered by each square followed by the minors with later indices, starting at zero. Strip only scalar units and powers of $n,D,W,C$. Call the results $q_i$. The four exceptional expressions, linear in $K$, are
$$90K+n^3-9n^2+18n+15741,\quad 6K(n+30)+2n^3-90n^2+2943n+31482,$$
$$2K-8n+165,\quad 6K(n+15)+n^3-33n^2+513n+15741.$$
Handle each vanishing expression by homogeneous substitution. The only singular pivot above 23 is $p=37,n=-30$ on the second expression. Test every $K$ there. Remove common factors supported on the excluded product, project by the pairs of $y$-resultants listed in sieve.py and handle their common factors in $n$ separately. Outside those factors test the primitive squarefree parts by the integer sieve below.

When none of the four vanish take $\operatorname{Res}_y(q_1,q_j)$ for $j=2,0,3,4$ and remove powers of these four expressions and $n,W$. The bidegrees in $(K,n)$ are $(18,41),(20,50),(27,68),(30,69)$. Project the first against the last three in $K$. Remove scalar units and powers of $n,n+15$ and
$$f=n^3-57n^2+2070n+44496,\quad g=n^3-9n^2+378n+8316.$$
For $n=-15$ the first two reduced projections have values with gcd supported on 2, 3, 5. For $f,g$ use the quotient-ring test. The residual degrees are 990, 1343 and 1435. The verifier uses exact integer Lagrange interpolation at consecutive integers with unchanged leading degrees, using the Sylvester degree bound in $n$ (sum of the products of opposite partial degrees).

**Quotient-ring test.** On a monic factor $F(n)$ work modulo $F$ over the rationals. Find a monic common polynomial in the remaining variable dividing a sixth power of an excluded product, verifying this by computing the gcd again with that power. The common polynomial has denominators supported only on primes at most 23. Monic division by it therefore specializes at every prime considered, even if $F$ becomes reducible or inseparable. The rational Euclidean steps used to find it need no specialization. Remove it by pseudo-division. Take resultants of the residual equations and then norms against $F$, or, for the two cubics $f,g$, take norms first and sieve the resulting univariates in $K$. Return to all the original necessary conditions at surviving roots. This accounts for primes where the specialized gcd grows.

## Integer sieve

A common finite root forces each selected resultant to vanish, including with leading degree drops. Only use pairs with some positive degree, or retain one constant directly. A prime must therefore divide the gcd of the resulting integers. In the last projection use the degree-990 polynomial against each of the other two. The absolute resultants have bit lengths 8019436 and 8696674. Their gcd has 1586658 bits. Removing all primes below 50000 leaves 24097 bits. Seven optional gcd hints from the first run, of lengths 18, 175, 262, 280, 46, 49 and 83 bits, exhaust its prime support. The verifier also processes any leftover modulus if hints are removed.

For a modulus $m$ test the common univariate roots simultaneously over every prime divisor. Use Euclidean division only at unit leading coefficients. A nonzero nonunit reveals a proper divisor by gcd. Recurse on that divisor and the part of $m$ left after removing all primes supported on the divisor, retaining the current equations. This covers all primes. A constant unit ends the branch. A monic linear gcd forces a unique residue at each prime. For repeated roots divide by the gcd with the derivative only when every residue characteristic exceeds the degree. Higher-degree prime-field root finding is used after primality checks. The same splitting rule applies to testing inequations and substituting back in the four bivariate and fifteen trivariate equations. An unresolved block raises an error. No inference uses the assumption that a residual composite modulus is prime.

For accelerated reconstruction, replace $x$ by $32x$ in the two polynomials of degrees $a,b$. Bound each Sylvester row norm by the maximum scaled coefficient times the square root of the row length before padding. Divide the resulting Hadamard bound by $32^{ab}$. The bound with two safety bits in fastcrt.py is 9373707 bits. CRT uses 151189 certified primes above $2^{62}$ preserving the three degrees. The signed representatives are unique by the bound.

## Replay

Use Python 3.11+, SymPy 1.14 and python-flint 0.9.0 with assertions enabled. Run `python3 tiny.py` and `python3 -u run.py`. The default uses direct integer resultants. For the faster CRT computation used here, run `python3 -u run.py --crt` on Linux x86-64 with the stated python-flint wheel. The large stages were checked separately, with exact interpolation checks on the two largest $K$-resultants. No stored resultants are required to replay the proof.

Run `bash audit.sh` with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 on LEAN_PATH. [UniformFive.lean](../../lean/UniformFive.lean) checks affine elimination with all zero-column cases, rank loss, homogenization, and the two arithmetic principles of the sieve. The table, resultant computations, root tests and overall theorem are external to Lean.
