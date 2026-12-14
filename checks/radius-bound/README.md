# Fixed number of radii gives an effective area bound for MO 444983

14 December 2026. Unrefereed proof proposal. Project and direction by @qtyan0721, mathematical development and code with Codex (GPT-6). This note builds on the project's CentralEdge §5 convolution, the parallel API exploration of short radii and multiplicative coincidences, and [the previous area calculation](../area-rigidity/README.md). It is a partial result for [the question](https://mathoverflow.net/questions/444983), not a proof of unrestricted injectivity. The limit argument and the quantitative bound below are paper arguments.

## Theorem

For a partition, a radius is a Frobenius arm or leg increased by $1/2$. Count **distinct** positive radii in the union of the two diagrams, with no orientation and without cancelling common coordinates. Denote this number by $L$. Write $g_j$ for the number of ordered legal sequences of $j$ single-corner deletions and $B_i=n!g_{n-i}/((n-i)!g_n)$ on diagrams of area $n$, with $B_i=0$ above $n$. Put

$$J=2L^2+4L,\qquad K=4J+2.$$

There is a computable $N(L)$ such that if two diagrams of the same area $n>N(L)$ agree on $B_0,\dots,B_K$, then they are equal or transposes. In fact for $L\ge2$ one can take

$$N(L)\le 2^{(C L)^{C L}}$$

for an absolute constant $C$. An explicit, very large bound in terms of integer coefficient norms is given in §7. In particular:

* For any fixed bound on the sum of the two Durfee sizes, all full collisions up to transposition are confined to an effectively finite search. Indeed $L$ is at most twice this sum. A fixed bound on the number of *uncancelled* radii alone does not suffice for this argument.
* Along any sequence of full counterexamples with $n\to\infty$, the sum of Durfee sizes is at least of order $\log\log n/\log\log\log n$ for sufficiently large $n$. No exclusion of a lone finite counterexample is implied.
* The bound concerns a family with fixed $L$. The diagrams in constructions agreeing through any prescribed fixed degree may use increasing $L$. Equality of a fixed prefix of normalized observations also need not force equality of the numbers of standard tableaux.

The decisive point is to keep the first correction to a vanishing even moment. Near each positive limiting radius it has a polynomial coefficient vanishing at the half-index. A grouped product identity then eliminates all distributions of limiting nodes, including repeated products and coalescing radii.

## 1. Coefficient input

Write $U_i=\sum_{\rm arms} a^i-\sum_{\rm legs}(-b)^i$ in radii, so $U_1=n$. Use $L_k=[z^k]\log\sum B_i z^i$, giving $U_i$ weight $i$. Each $L_k$ has weight at most $k$ and is invariant under negating all even variables. The highest weight part is $U_k/k$ if $k$ is odd and $U_{k/2}^2/k$ if $k$ is even. Only the terms involving even variables in the next weight are needed. For $j\ge1$ they are as follows, with empty sums interpreted as zero.

$$\begin{aligned}
 2j+1:\ &-\sum_{i=1}^{j-1}U_{2i}U_{2j-2i}-\tfrac12[2\mid j]U_j^2,\\
 4j+2:\ &-\tfrac12 U_{2j+1}\sum_{i=1}^{j-1}U_{2i}U_{2j-2i}
             -U_{2j}\sum_{i=1}^{j}U_{2i}U_{2(j-i)+1},\\
 4j:\ &-\tfrac12 U_{2j-1}\sum_{i=1}^{j-1}U_{2i}U_{2j-2i}
             -U_{2j}\sum_{i=1}^{j-1}U_{2i}U_{2(j-i)-1}.
\end{aligned}$$

For an independent derivation, the skew-tableau determinant expresses $B_k$ as the sum of factorial Schur polynomials indexed by partitions of $k$. With $h\ge k$ rows, numerator exponents $\nu_j+h-j$ use falling factorials in $\lambda_i+h-i$, divided by the vacuum alternant. This is the usual shifted Schur formula ([Okounkov–Olshanski](https://arxiv.org/abs/q-alg/9605042)). At top weight Littlewood's identity for the sum of Schur functions gives log series $R=\sum_{i\ {\rm odd}}p_i/i+\sum_i p_i^2/(2i)$, where $p_i=U_i$ and the series index is the weight.

For the next weight use $x_i=\lambda_i-i+1/2$. The first lowering operator on each monomial of the numerator is $(h-1/2)\partial_x-x\partial_x^2/2$, by expanding the falling product to one step down. Sum over variables and conjugate by the Vandermonde $V$ (the denominator does not change). Its multiplication term is zero by alternation and degree. In power sums use
$\sum_i x_i^m V_i/V=(\sum_{a+b=m-1}p_a p_b-m p_{m-1})/2$
with nonnegative indices and $p_0=h$, by summing over pairs. Replace ordinary power sums by $U_i+\sum_{a=1}^h(-a+1/2)^i$. At fixed weight everything is polynomial in $h$, stable for sufficiently many rows by zero padding and independence of the first $k$ power sums, so take the polynomial constant term at $h=0$. The chain rule gives

$$D=-\tfrac12\sum_{a,b\ge1}(a+b+1)p_ap_b\partial_{a+b+1}
-\tfrac12\sum_{i,j\ge1}ij p_{i+j-1}\partial_i\partial_j.$$

Now take $e^{-R}D(e^R)$, assigning series index one larger than weight. The mixed quadratic coefficient for distinct even indices is $-2$, the even square coefficient is $-3/2$, and the cubic part is
$-\sum_{a,b\ge1}p_ap_b(p_{a+b-1}+p_{a+b+1})/2$.
These give the three rows including the different endpoints in the last two sums. Transpose invariance holds polynomially by the determinant formula on partitions, since integer partitions in sufficiently many rows are Zariski dense in row coordinates.

## 2. Normalization and the extra row

Assume an unbounded sequence of nonidentical, nontranspose pairs at fixed $L$ with these observations equal. Pass to a subsequence on which the incidences of ordered radii with the four sides are fixed. Set $u_i=U_i(\lambda)/n^i,\ v_i=U_i(\mu)/n^i$ and

$$S_j=u_{2j}+v_{2j},\quad T_j=u_{2j}-v_{2j},\quad
 A=\max_{1\le j\le J}|S_j|,\qquad B=\max_{1\le j\le J}|T_j|.$$

Both sequences have value zero at index zero and satisfy the monic order-$L$ recurrence with roots $x_a=(a/n)^2$ for the distinct radii $a$. Its coefficients are uniformly bounded. Thus on each fixed index interval they are $O_L(A)$ and $O_L(B)$ respectively, allowing constants to depend on the interval. All $u_i,v_i$ for $i\ge1$ are bounded by 1. Products of even variables occur in pairs, and the difference of one pair is $(S_iT_j+S_jT_i)/2$. Induction on odd indices using the top log row gives $u_i-v_i=O_L(AB/n)$ for odd $i\le K$, since every lower weight costs at least $1/n$. The $4j$ row similarly gives $S_jT_j=O_L(AB/n)$ for $1\le j\le J$.

If $A$ or $B$ is zero, the odd sums agree and the even sums agree after possibly transposing one input. Vandermonde on the $L$ distinct positive squared radii, with odd weights multiplied by the radius, determines counts and orientations separately. Hence $AB>0$.

Pass to limits $s_j=\lim S_j/A$, $t_j=\lim T_j/B$, all $x_a$, and the odd moments $H_j=\lim u_{2j+1}=\lim v_{2j+1}$ in range, $H_0=1$. The recurrences define the normalized limits for every fixed index. Each of $s,t$ has maximum absolute value 1 through $J$, with $s_jt_j=0$ there. Let $E$ be the set of distinct positive limiting squared radii, $\nu_x$ their multiplicities among the $L$ nodes, and $h=L-\sum_{x\in E}\nu_x$ the number tending to zero. At least one node stays positive since each diagram has at most $2L$ radii counted with multiplicities. For $j\ge0$ extend

$$H_j=\sum_{x\in E} w_x x^j,\qquad w_x>0.$$

Indeed each side's weights are the respective multiplicities times $\sqrt x$ and the two sets of weights agree by Vandermonde on $E$.

Write $(a*b)_j=\sum_{i=1}^{j-1}a_i b_{j-i}$. In the three rows of §1 take differences, divide by $n$ to the row index, and multiply by $n/(AB)$. Terms at least two steps below the top vanish, as do changes of odd variables in the next weight. For $1\le j\le J$ the odd row and its double give

$$d_j:=\lim\frac{n(u_{2j+1}-v_{2j+1})}{(2j+1)AB}=(s*t)_j,\qquad
 H_jd_j=t_j(s*H)_j+s_j(t*H)_j. \tag{1}$$

For the second relation the uneliminated equation has $2H_jd_j$ on the left and an extra $H_jd_j$ on the right. The endpoint with $U_1$ vanishes by $s_jt_j=0$. Now use the **$4j$ row**, retaining the scaled top product instead of just its vanishing zeroth-order limit:

$$\lim\frac{n S_j T_j}{AB}
=2j\left[ H_{j-1}d_j +t_j\sum_{i=1}^{j-1}s_iH_{j-i-1}
                      +s_j\sum_{i=1}^{j-1}t_iH_{j-i-1}\right]. \tag{2}$$

The coefficient $2j$ comes from the top square divided by $4j$ and the factor $1/2$ in each mixed difference. This time $H_0$ must be retained.

## 3. One finite support

An exponential polynomial $\sum_x P_x(j)x^j$ on distinct positive bases has rank bound $\sum_x(1+\deg P_x)$ over nonzero polynomials. Unless identically zero it has at most this bound minus one distinct real zeros. Divide by one exponential, differentiate one more time than its polynomial degree and use Rolle's theorem inductively. In particular such expansions are unique. A recurrence with roots as above gives this form for $j\ge h$, with degrees below $\nu_x$. This follows by factoring out the zero-root shift and using the basis of polynomial times exponential solutions of the remaining recurrence.

On $L,\ldots,J$ the zeros of $s,t$ cover the interval, far more than $2(L-1)$ indices. One sequence must have identically zero positive-root part. They cannot both have finite support: at the sum of the last nonzero indices equation (1) has a single nonzero term on the left and zero on the right. Interchange the labels $S,T$ and their scales if needed. This is also effected by transposing the second input. We have

$$m=\max\operatorname{supp}s<h,\qquad
 t_j=v(j)=\sum_{x\in E}P_x(j)x^j\quad(j\ge L),\quad v\not\equiv0.$$

Here $v(j)$ denotes the tail function, distinct from the normalized diagram moments $v_i$. In particular $A\to0$. Otherwise a nonzero limit of $A$ would make $s$ at positive indices a plain sum of exponentials on the positive limiting nodes, which cannot have nonempty finite support.

Put $F(z)=\sum_{i=1}^m s_i z^i$, $D$ the backwards shift on functions of an integer, and
$G_j=F(D)H_j=\sum_{x\in E}w_x F(1/x)x^j$.
For $j>m$ and $t_j\ne0$ in range, (1) and (2) give

$$W_j=\lim n S_j/A,\qquad
 H_j W_j=2j\big(H_{j-1}G_j+H_j G_{j-1}\big). \tag{3}$$

Here division by $t_j$ is justified only at nonzero indices. We next extend the left factor $W$ to a tail without any division at the exceptional indices.

## 4. The lattice at the half-index

Among $L,\ldots,L^2+L-1$ there are $L$ consecutive indices with $t_j\ne0$, by partitioning into $L$ disjoint blocks and using at most $L-1$ zeros of $v$. Denote the start of one such block by $b$. Write $S_j=\sum_a \sigma_a x_a^j$ with fixed integer signs or signed counts $\sigma_a$. Thus the functionals

$$\Lambda_n(f)=\frac nA\sum_a \sigma_a x_a^b f(x_a)$$

converge on monomials through degree $L-1$ by (3). Despite potentially unbounded individual weights, each limiting cluster may be treated separately.

Indeed, for a function smooth near the limiting nodes take its polynomial interpolant of degree below $L$ at the distinct current nodes. The coefficients converge to the Hermite interpolant with matching derivatives through the respective multiplicities minus one. To see this, use the Newton divided difference formula with the nodes sorted. Within one limiting cluster the mean value formula gives convergence to the derivative divided by the factorial. Across clusters use the recursion with endpoint separation bounded away from zero. Thus $\Lambda_n(f)$ has a limit depending linearly only on those jets. Functions identically zero near the other clusters isolate an individual cluster.

For a positive limiting node $x$, apply this to $z^{j-b}$ near $x$ and zero near the others, for any real $j$. Its derivatives have the form $x^j$ times polynomials in $j$. Consequently

$$\lim\frac nA\sum_{a\to x}\sigma_a x_a^j=x^j C_x(j),\qquad \deg C_x<\nu_x,$$

where $a\to x$ abbreviates $x_a\to x$. At $j=1/2$ the left side is the limit of $\sum_{a\to x}\sigma_a a/A$. Its numerator is in $\tfrac12\mathbb Z$ and $A\to0$. Boundedness forces eventual zero. Hence

$$\boxed{ C_x(1/2)=0\quad(x\in E). } \tag{4}$$

At the zero cluster $z^{j-b}$ has all required jets zero for integer $j\ge b+L$. Thus $W_j=\sum_x C_x(j)x^j$ on this tail, whether or not $t_j=0$. In particular this works from $j_0=L^2+2L$ onwards. The half-index calculation took place **only on positive clusters**, so it needs no smoothness of the square root at zero.

## 5. Elimination without a distinct-products hypothesis

Consider (3) as an exponential-polynomial identity, using the tail formula for $W$. For each unordered pair $x,y$ the coefficient at base $xy$ has degree at most $\max(\nu_x-1,\nu_y-1,1)$. Distinct pairs giving the same product must be **grouped**. With $N=|E|$, $M=\sum\nu_x$, the rank is bounded by

$$\sum_{x<y}(\nu_x+\nu_y)+\sum_x(\nu_x+1)= NM+N\le L^2+L.$$

On $j_0,\ldots,J$ at most $L-1$ indices are lost to zeros of $t$. At least $L^2+L$ zeros of the difference remain. Therefore for every distinct product $p$, the following is a polynomial identity in $z$, with sums over **ordered** pairs:

$$\sum_{xy=p} w_x C_y(z)=
2z\sum_{xy=p}w_x w_y F(1/y)(x^{-1}+y^{-1}).$$

Evaluate the coefficient polynomials at $z=1/2$, using (4). The sum on the right is zero for **each product**. This is stronger than evaluating the original sequence equation at a single real index. Multiply by $p^j$ and sum over $p$ to obtain

$$H_{j-1}G_j+H_jG_{j-1}=0\qquad(j\ge1).$$

The ratio $G_j/H_j$ alternates in sign with constant magnitude. Since $H_j>0$ and a nonzero $G$ has an eventual strict sign by its largest nonvanishing base, necessarily $G\equiv0$.

## 6. The remaining tail cannot exist

By (1), $(s*t)_j=0$ for $m<j\le J$. For $j\ge L+m$ the convolution is $F(D)v(j)$. This exponential polynomial has rank at most $L$, so it vanishes identically. In fact $t_j=v(j)$ for every $j\ge1$. Otherwise let $d<L$ be the last positive index of an error. At $j=d+m$ the difference of the two convolutions is $s_m(t_d-v(d))\ne0$, a contradiction.

Let $k$ be the number of nonzero $s_i$. For each nonzero polynomial $P_x$ of degree $e$, the identity $F(D)v=0$ forces $1/x$ to have multiplicity at least $e+1$ in $F$. Indeed $D-1/x$ lowers the polynomial degree on that base by one, and a factor nonzero at $1/x$ preserves degree. A polynomial with $k$ terms has at most $k-1$ positive roots counted with multiplicities, by Descartes' rule or repeated division by the lowest power followed by Rolle's theorem. Thus $v$ has rank at most $k-1$. But $t_i=v(i)=0$ at all $k$ indices where $s_i\ne0$. This contradicts $v\not\equiv0$ and finishes the compactness proof.

## 7. Effectivity and growth

The compactness proof extends to a closed real relaxation. For each possible incidence pattern of the $L$ ordered radii in the four arm and leg sets, discard patterns equal or transpose and require equal arm and leg counts in each diagram. Take real variables $n,a_1,\ldots,a_L$ and require:

* $a_1\ge1/2$, $a_{i+1}\ge a_i+1$, and each diagram's sum of radii equals $n$.
* The two evaluations of the universal $B_i$ polynomials agree through $K$.
* For every consecutive interval of the ordered radii and each of the two signed count vectors for $S,T$, its signed sum of radii is either zero or of absolute value at least $1/2$.

All actual counterexamples occur in this relaxation. The last condition is exactly what §4 needs since each limiting cluster is consecutive. The argument for $A B=0$ uses only the incidence counts. All remaining steps use the polynomials, the positive radii and the sums. Thus for a fixed pattern the relaxed set is bounded, since an unbounded sequence would have $n\to\infty$ on a subsequence. The set is closed. A terminating bound follows already by real quantifier elimination and increasing an integer trial bound until no larger real solution exists.

Here is a quantitative version with an elementary height argument. Split the last disjunctions into closed charts and clear denominators. On one chart write $f_i=0,\ g_i\ge0$ for its integer constraints, and let $\|f\|_1$ be the sum of absolute coefficients. Set

$$b=L+1,\quad D=K+1,\quad d=2D-1,\quad R=d^b,\quad T=b(d-1)+1,$$
$$M=2+2D+2K\left(\sum_i\|f_i\|_1^2+\sum_i\|g_i\|_1^2\right).$$

For each nonempty chart an upper bound on $n$ is

$$\boxed{1+R!\big(2M^T\big)^R.}$$

Take the maximum over the finite charts, or use a uniform upper bound on $M$. To prove the estimate, choose a closed ball containing the compact feasible set in its interior. For $\epsilon>0$ maximize on this ball

$$\epsilon n-\Phi(X)-\epsilon^2\sum_{i=1}^b X_i^{2D},\qquad
 \Phi=\sum f_i^2+\sum\min(g_i,0)^2,$$

where $X_1=n$. Comparison with a feasible maximizer of $n$ shows every accumulation point as $\epsilon\downarrow0$ is feasible and maximizes $n$. Indeed $\Phi\to0$ and $n$ at the penalized maximizer is at least the feasible maximum minus $O(\epsilon)$. Thus the penalized maximizers are interior for small $\epsilon$. The penalty is continuously differentiable. Along a subsequence the negative constraints are a fixed subset, so the gradient equations specialize to those of one polynomial $\Phi_*$:

$$2D\epsilon^2 X_i^d=\epsilon [i=1]-\partial_i\Phi_*.$$

The right side has degree in $X$ less than $d$ and coefficient norm at most $M$. For each of the $R$ monomials $X^\alpha$ with individual exponents below $d$, reduce $X_1 X^\alpha$ by these equations, choosing any offending variable at each step. Total degree decreases, so each path has length at most $T$. After multiplying by $(2D\epsilon^2)^T$, each resulting row of polynomial coefficients in $\epsilon$ has total norm at most $M^T$ by induction, padding completed paths by $2D\epsilon^2$. This gives a matrix $C(\epsilon)$ whose evaluation on the vector of monomials equals $(2D\epsilon^2)^T X_1$ times that vector. The vector includes 1. Thus

$$\det\big((2D\epsilon^2)^T z I-C(\epsilon)\big)$$

vanishes at $z=X_1$. It is a nonzero integer polynomial in $\epsilon,z$ by its leading $z$ coefficient. Its norm is at most $R!(2M^T)^R$. Divide by the lowest occurring power of $\epsilon$ and take the limit. The feasible maximum is a root of a nonzero integer polynomial of the same norm bound. The elementary Cauchy root bound proves the claim.

Finally $\log M$ is polynomially bounded in $L$. Here are details to make the height dependence explicit. For $B_i$, take $K$ variables in the factorial alternants. The numerator has degree $O(K^2)$ and log coefficient norm $O(K^2\log(2K))$ by the determinant expansion. Dividing by each linear Vandermonde factor raises the norm by a factor at most one plus the degree by synthetic division. The quotient is symmetric of degree at most $K$. Express a monomial symmetric function as an ordered sum over distinct variable indices divided by the factorials of equal-part multiplicities. Inclusion-exclusion over at most $K^2$ forbidden index equalities converts the ordered sum to products of ordinary power sums, with at most $2^{K^2}$ terms before collection. The multiplicity denominator divides $K!$. Translate first to centered variables and substitute the power sums $U_j$ plus the vacuum sums of half-integer powers. Products of total weight at most $K$ have a common additional denominator dividing a power of 2 with exponent $O(K^2)$ and polynomial log norm. Summing over partitions does not change polynomial log growth. Each chart adds only $O(L^2+K)$ constraints. This proves the stated order of growth.

## Checks and remaining gaps

Run Python 3 on [check.py](check.py) with assertions enabled. It reconstructs the log from the project's [table](../uniform-five/through14.json), checks the top and relevant next-weight terms through 14, and compares every table evaluation on all 508 diagrams of size at most 14 including the empty one with independent deletion recursion. See [output](check.log). This tests normalization and signs, not the unbounded theorem.

Run bash audit.sh in this directory with Lean 4.33.1 and Mathlib on LEAN_PATH. [RadiusBound.lean](../../lean/RadiusBound.lean) and the [audit](audit.log) cover algebraic consequences of the row equations, the lattice gap, grouped coefficient evaluation, alternating-sign elimination, a last-error step and index arithmetic. The factorial expansion, compactness, Hermite interpolation, exponential-polynomial bounds, proof on diagrams and effective height argument are **not** machine formalized. The deliberately large area bound is not practical for enumeration. A proof uniform in growing $L$ strong enough to eliminate all counterexamples, and the remaining finite cases, are open here.
