# A single-exponential area bound with growing radius count

December 14, 2026. Unrefereed quantitative proof proposal for [MO 444983](https://mathoverflow.net/questions/444983). Project and direction by @qtyan0721, mathematical development and code with Codex (GPT-6). This builds on our [fixed-radius note](../radius-bound/README.md), the parallel Cluster and CentralEdge work and the API searches on multiplicative coincidences. The unrestricted question remains open here. This argument uses finite inequalities, with no fixed-order subsequence, root spacing assumption or genericity hypothesis.

## Statement

For two partitions of the same area $n\ge1$, let $L$ count the distinct radii (Frobenius arms and legs increased by $1/2$) in their union, **including** common radii. Put $B_i=(n)_{\underline i}g_{n-i}/g_n$ for $0\le i\le n$, zero above it, with $g_j$ the number of ordered sequences of $j$ legal corner deletions.

**Claim.** There is an absolute $C$ such that for distinct nontranspose diagrams

$$B_i(\lambda)=B_i(\mu)\quad(0\le i\le32L^2+2)
\quad\Longrightarrow\quad
\boxed{\log n\le C L^6\log(2L).}$$

In particular, for growing $L=o((\log n/\log\log n)^{1/6})$, this prefix eventually suffices for reconstruction up to transpose. A full counterexample at sufficiently large $n$ requires $L=\Omega((\log n/\log\log n)^{1/6})$. The same lower order applies to the sum of Durfee sizes since $L$ is at most twice that sum. We make no assertion of optimality of either exponent or observation count. The previous proof used a smaller prefix and gave a double-exponential area bound. No numerical value of $C$ is claimed.

Here is the proof. It is by contradiction along a sequence, so all sufficiently-large assertions below refer to that sequence. $L$ may stay bounded or tend to infinity. Set

$$\ell=\log(2L),\quad \log n=u^4L^6\ell,\quad u\longrightarrow\infty,\quad
 \delta=\exp(-u^2 L^4\ell),\quad J=8L^2,\quad d=2L,\quad N=4L^2+1.$$

Write $E_a$ for an upper bound $\exp(O(L^a\ell))$ with absolute constants allowed to increase from line to line. A fixed number of factors $E_a$ is still $E_a$. The margins in powers of $u$ absorb these constants. All logarithms are natural.

## 1. Interpolation facts used below

**Ordinary interpolation.** At at most $b$ points of $[0,1]$ counted with multiplicities, a polynomial of degree $<b$ interpolating the values and prescribed successive derivatives can be taken with coefficient 1-norm at most $2^b$ times the largest absolute divided difference through order $b-1$. For a smooth function the order-$r$ bound is $\sup |f^{(r)}|/r!$. These follow from the Newton formula, including its confluent version. If nodes are sorted into consecutive groups separated by at least $\rho\le1$, local bounds $M\eta^{-r}$ within each group give the bound $M(2/\min(\rho,\eta))^r$ globally, directly by the divided-difference recursion. In particular one may prescribe zero on one group and use a different smooth formula on another. We never divide by the smallest within-group distance.

**Extrapolation on positive nodes.** For an exponential polynomial on positive bases at most 1, of rank at most $b$ (sum of polynomial degrees plus one per nonzero term), values at any $b$ distinct nonnegative integer indices at most $D$ control any later value up to $D$ by a factor $(2+D+b)^{O(b^2)}$. For $b=O(L^2)$ and $D=O(L^2)$ this is $E_4$. Indeed interpolate the later monomial on the bases, with derivatives through their respective multiplicities, by monomials at the given indices. Cramer's rule gives quotients of generalized Vandermonde determinants. After cancelling the ordinary Vandermonde these are quotients of Schur polynomials, also for repeated positive nodes by continuity. A later exponent gives, after sorting, a partition containing the old one. On variables in $(0,1]$, restricting a semistandard tableau to the old shape loses factors at most 1. The number of extensions is at most $(2+D+b)^{O(b^2)}$ by recording each row's counts of each letter. This proves the bound, since monomial derivatives encode all polynomial factors in the index. Use only as many indices as the rank requires. The same argument with consecutive initial indices through $L$ and at most $L$ nodes has the sharper bound $(2+D+L)^{O(L)}$: after shifting the first index to zero the replacement shape is a hook, with the long row determined by its letter counts and the column by at most $L$ entries. One can also obtain this last estimate by ordinary interpolation of a monomial with derivative bounds $D^r$.

**A narrow sector.** We need another consequence. Suppose $f$ has degree $\le d$, largest absolute coefficient 1, and $k$ nonzero terms. Let $I\subset[0,d]\cap\mathbb Z$ have $k$ elements, not necessarily the support of $f$. For $d\le j\le4L$ strictly exceeding every element of $I$, there is a polynomial
$$P(z)=z^j-\sum_{i\in I}c_i z^i,\qquad \sum |c_i|\le E_1,$$
such that $P/f$ after cancellation is analytic on disks of radius $a/(10000L^2)$ about every real $0<a\le1$ and is bounded there by $E_1 a^{-d}$.

To see this, take the nonzero roots of $f$ of modulus at most 2 and argument of absolute value at most $1/(1000L^2)$, with multiplicity. There are fewer than $k$. Otherwise the confluent determinant on $k$ of them with exponents the support of $f$ would vanish. Its Schur factor is nonzero: each monomial has total degree at most $8L^2$ and thus real part at least half its absolute value. The remaining confluent Vandermonde factor is nonzero. Interpolate the power $j$ at these roots with any equal number of exponents from $I$. In the Schur quotients the denominator is bounded below by half its value on the moduli. Scale the moduli down by 2 and use tableau restriction. The degree difference is at most $4L$ and the *added boxes alone* have at most $(2L)^{4L}$ fillings, giving $E_1$. If the root list is empty take just the monomial.

For the quotient bound, write $f=c\prod_\alpha (z-\alpha)/\max(1,|\alpha|)$. Then $|c|\ge2^{-d}$ by the coefficient norm. Remove the interpolated factors from both polynomials. Each division of $P$ by a monic linear factor at a root of modulus at most 2 costs at most a factor $4L+1$ in 1-norm: use synthetic division from the leading end for modulus at most 1, from the constant end otherwise. Normalizing each factor costs at most 2 more. All remaining normalized factors have absolute value at least a constant times $a/L^2$ on the stated disk by the angle or modulus restriction, including roots at zero. This proves the assertion. Standard background for both determinant arguments is the bialternant and tableau formulas for [Schur polynomials](https://www.symmetricfunctions.com/schur.htm).

We also use the following elementary norm bound in the region near zero. Interpolating a power $z^j$ for $j\ge 1$ on at most $L$ distinct points of $(0,1]$ by powers $1$ through $L$ means first interpolating $z^{j-1}$ by a polynomial of degree below $L$, then multiplying by $z$. This involves no division by a node difference in the norm estimate.

## 2. Finite log rows

Use §1 of the [preceding proof](../radius-bound/README.md) for the universal top two weight layers of the formal log of the observation series. Write $u_i,v_i$ for the two shifted moments $U_i/n^i$ where $U_i=\sum a^i-\sum(-b)^i$ over arm and leg radii. For this note define

$$H_j=(u_{2j+1}+v_{2j+1})/2=\sum_x h_x x^j,\quad
 S_j=u_{2j}+v_{2j},\quad T_j=u_{2j}-v_{2j}.$$

The nodes $x=(a/n)^2$ are distinct and in $(0,1]$. The weights $h_x$ are positive and sum to 1. In particular $H_j\ge (2L)^{-2j-1}/2$ by taking a largest radius. Write $S_j=\sum_x\sigma_x x^j$, $T_j=\sum_x\tau_x x^j$ with integer coefficients of magnitude at most 2. Normalize $s_j=S_j/A,\ t_j=T_j/B$ by their respective maximum absolute values on $1,\ldots,L$. Here $B$ with no index is a normalizing factor. Each maximum is positive: if either vanishes, Vandermonde and the odd triangular rows recover both sets up to transpose as in the fixed-radius proof. Throughout $1,\ldots,J$ the normalized moments are bounded by $E_1$ by consecutive interpolation. Raw normalized moments are bounded by 1 in absolute value.

Write $(s*t)_j=\sum_{1\le i<j}s_i t_{j-i}$, $H^-_i=H_{i-1}$ for $i\ge1$, and $w_j=n s_j$. The three log rows at $2j+1$, $4j+2$ and $4j$ give, uniformly through $J$,

$$\begin{aligned}
 |s_j t_j|&\le E_4/n,\\
 H_j(s*t)_j&=t_j(s*H)_j+s_j(t*H)_j+O(E_4/n),\\
 w_j t_j&=2j\big(H_{j-1}(s*t)_j+t_j(s*H^-)_j+s_j(t*H^-)_j\big)+O(E_4/n).
\end{aligned}\tag{1}$$

Here are uniformity details. Through $K=4J+2$ each log polynomial has coefficient norm $\exp(O(K^2\log(2K)))=E_4$. For a row of size $k$ use $k$ padded variables in the factorial alternant. Its degree before division is $O(k^2)$ and its log norm $O(k^2\log(2k))$. Each Vandermonde factor removed costs at most the total degree plus one by synthetic division. Rewriting symmetric monomials of degree $\le k$ in power sums by inclusion-exclusion for equal indices costs at most $\exp(O(k^2\log(2k)))$, including the vacuum translation. In formal logarithm products the sum of the squared row sizes is at most $K^2$. To bound the lower terms after taking differences, pair even factors and telescope; a pair difference is bounded by $AB E_1$, and odd differences by their joint maximum $O_*$. All lower terms contribute at most $(E_4/n)(AB+O_*)$. The odd top terms give $O_*\le (E_4/n)(AB+O_*)$ so $O_*\le AB E_4/n$. This first gives the product bound from the top square. Retain the next layer, divide differences by $AB/n$ and discard the lower layers with error $E_4/n$. The normalized odd difference $n(u_{2j+1}-v_{2j+1})/((2j+1)AB)$ equals $(s*t)_j+O(E_4/n)$ since the extra diagonal product is small. Substitution into the doubled odd row and the $4j$ row gives (1). The same bounds on even indices above $J$ needed for lower monomials hold by interpolation up to $K$.

## 3. Tails cannot both be small

We will use the following twice. Let $P=4L^2$ or $2L$. It is impossible that both $s_j,t_j$ throughout $P\le j\le2P$ have absolute value at most
$$\exp(-\gamma P^2\ell)\quad\text{for some }\gamma\to\infty.$$

Indeed truncate the two series with zero constant to indices $1,\ldots,P-1$, and denote them by $S^*,T^*$. Use the coefficient 1-norm evaluated at $r=\exp(\sqrt{\gamma} P\ell)$, denoted by $\|\cdot\|_r$. Both norms are at least $r$. The second row of (1) bounds the norm of the product by
$$\exp(O(P\ell))\left(\|S^*\|_r+\|T^*\|_r+1\right).$$
Here the multipliers of $s_j,t_j$ in that row are bounded by $\exp(O(P\ell))$ since $1/H_j$ is so bounded. The weighted omitted terms are negligible. We may decrease $\gamma$ to $\min(\gamma,\sqrt u)$ so that the weighted $E_4/n$ errors are negligible too. On the other hand the product norm is at least $2^{-2P}\|S^*\|_r\|T^*\|_r$: apply the Mahler measure to the polynomials rescaled by $r$. For clarity, the measure is the absolute leading coefficient times the product of maxima of 1 and the root moduli; it is multiplicative, at most the coefficient norm by the circle mean of the log modulus, and at least $2^{-\deg}$ times the norm by expanding the factors. The two bounds contradict the choice of $r$.

Among $1,\ldots,2L$ at least $L$ indices on one side have magnitude $\le (E_4/n)^{1/2}$. Swap the roles if necessary. Positive-node extrapolation yields
$$|s_j|\le n^{-2/5}\qquad (d\le j\le J). \tag{2}$$
Except at fewer than $L$ indices through $4L^2$ we have
$$|t_j|>\exp(-u L^4\ell). \tag{3}$$
Otherwise extrapolate from $L$ exceptions through $J$, gaining at most $E_4$, and apply the preceding impossibility with $P=4L^2$. In particular at least $L$ indices through $2L$ satisfy (3). From the last line of (1) and extrapolation on those indices,

$$|w_j|\le \exp(2uL^4\ell)\qquad (d\le j\le J). \tag{4}$$

## 4. Half-integer sums at a finite scale

First $A\le n^{-1/(100L)}$ eventually. Set $\rho=n^{-1/(50L)}$. Join nodes of $\{0\}\cup\{x\}$ across consecutive gaps at most $\rho$. The group containing zero contributes at most $2L^2\rho$ to any $S_i$, $1\le i\le L$. On the other nodes interpolate $z^{i-d}$, prescribing zero in the zero group. The interpolation norm is at most $E_1 \rho^{-d-L}$ by §1: derivatives divided by factorials on $z\ge\rho$ are bounded by $E_1\rho^{-d-r}$ at order $r<L$. Pair the interpolant against $\sigma_x x^d$ and use (2) and $A\le 2$ to bound the contribution of all other nodes by $2E_1\rho^{-3L} n^{-2/5}$. This gives the stated estimate.

Suppose a subset $V$ of nodes lies above $\delta$ and is separated from the complement by at least $\delta$. Interpolate $z^{1/2-d}$ there and zero on the complement, dividing into consecutive runs if needed. As before the norm is at most $E_1\delta^{-3L}$. By (4),

$$\left|\sum_{x\in V}\sigma_x n\sqrt{x}\right|
\le A E_1\delta^{-3L}\exp(2u L^4\ell)=o(1).$$

Indeed the negative exponent from $A$ is at most $-u^4 L^5\ell/100$. The left side is the absolute value of a half-integer, so
$$\sum_{x\in V}\sigma_x\sqrt{x}=0. \tag{5}$$

This holds uniformly for every such subset. Neither the number of positive nodes nor the distance between two nodes in the same group has been fixed.

## 5. A test function constant after division by the square root

Let $F(z)=\sum_{i=1}^d s_i z^i$ and define $G_j=\sum_x h_x x^j F(1/x)$, with $G_j$ used here only at $j\ge d$. For $d<j\le J$, truncate the $s$-convolutions in (1) using (2). Multiply the last row by $H_j$ and substitute the second row. This gives

$$t_j D_j=O(E_4 n^{-2/5}),\qquad
 D_j=H_j w_j-2j(H_{j-1}G_j+H_jG_{j-1}).$$

On the indices (3), $|D_j|\le n^{-1/3}$ eventually. As a function of the index, $D$ is a sum of terms $(a+bj)p^j$ at products $p=xy$. Its rank is at most $2L^2$. Among $d+1,\ldots,4L^2$ there are at least $2L^2$ good indices for $L\ge2$. (For $L=1$ the only nonempty shape with one radius is self-transpose and determined by that radius.) Hence by §1

$$ |D_j|\le n^{-1/4}\qquad (N\le j\le J). \tag{6}$$

Write $\mathcal P$ for the distinct products and
$$a_p=\sum_{xy=p}(n/A)\sigma_x h_y,\qquad
 b_p=\sum_{xy=p} h_xh_y F(1/y)(x^{-1}+y^{-1}).$$
The sums are over ordered pairs. For any polynomial $f=z^N Q$ of degree at most $J$, (6) yields
$$\left|\sum_{p\in\mathcal P}\big(a_p f(p)-2 b_p p f'(p)\big)\right|\le n^{-1/4}\|Q\|_1.$$

Group $\mathcal P\cup\{0\}$ by consecutive gaps at most $\delta$. Let $c(p)$ be the least member of the group of $p$. For a chosen $j\in[N,N+2L]$ prescribe, on each group, the function
$$f(z)=z^{1/2}c(p)^{j-1/2}$$
and its first derivative at the group members, with zero data on the group of zero. Use Hermite interpolation of $z^{-N}f(z)$ on the positive product nodes to obtain a polynomial $Q$ of degree $<2L^2$. Then $z^N Q$ realizes the prescribed data. Its degree is at most $J$. The coefficient norm of $Q$ is at most $E_4\delta^{-(N+2L^2)}$ by the divided-difference bounds for $z^{1/2-N}$ on $z\ge\delta$ and separation between groups. Thus the right-hand error is $o(\delta)$ since $(N+2L^2)u^2L^4=O(u^2L^6)$.

The $a_p$ term cancels exactly. For fixed $y$, the $x$ whose products $xy$ belong to one nonzero group satisfy (5), since $y\le1$. The factor left after removing $\sqrt x$ is constant on this set. Also $2p f'(p)=f(p)$, and

$$0\le p^j-f(p)\le j L^2 \delta\,p^{j-1}.$$

Here the group diameter is at most $L^2\delta$, and the inequality follows from the mean value theorem, including the zero group. Finally $\sum_p |b_p|p^{j-1}\le E_1$ by $j\ge d+2$, since the negative powers in $F(1/y)$ and the shifts are absorbed. We obtain

$$|H_{j-1}G_j+H_j G_{j-1}|\le E_1\delta\qquad (N\le j\le N+2L).$$

Consecutive ratios $G_j/H_j$ have sum bounded in absolute value by $E_2\delta$. Either some ratio in this interval has absolute value at most that bound, or all consecutive signs alternate. The latter is impossible for a nonzero sum of at most $L$ real exponentials with distinct positive bases (divide by one exponential, differentiate and apply Rolle inductively). Propagate the small value in both directions. By (1) and (2), with the $s$ sum again truncated to $d$, we have proved

$$|G_j|+\left|\sum_{i=1}^d s_i t_{j-i}\right|\le E_2\delta+E_4 n^{-2/5}\qquad (N\le j\le N+2L). \tag{7}$$

## 6. Moving the high equations to large nodes

Use a scale $R$ within the range
$$\exp(u L^2\ell)\le R\le\exp(2uL^2\ell),\qquad B_*=\exp(\sqrt u\, L\ell).$$
There is a choice of $R$ with the following properties:
* Every $X=Rx$ satisfies $X<B_*^{-1}$ or $X\ge B_*$.
* Put $U=\max_{1\le i\le d}|s_i|R^i$ and $p_i=s_i R^i/U$. There is an $m$ with $|p_m|=1$ and $|p_i|\le B_*^{-1}$ for $i\ne m$.

Indeed take $d+L+2$ successive endpoints with ratio $B_*^2$ starting at the lower limit; the last fits for large $u$. The sum of the largest maximizing index and the number of nodes with $Rx\ge1$ is nondecreasing and bounded by $d+L$. On one interval both are unchanged. At its geometric midpoint the two assertions follow by comparing each monomial to the maximizing one at the appropriate endpoint. We have $U\ge R$.

Call the two node classes small and large, using subscripts $s,b$ on measures or moments. Do not confuse a subscript $s$ with the sequence $s_i$. Let
$$\mu=\sum_x(\tau_x/B)\,[x],\qquad \eta=\sum_x h_x[x]$$
be the two atomic measures giving $t,H$ respectively. Write $I=\{1\le i\le d: |s_i|\ge\delta^{1/4}\}$, a nonempty set, and $F_0$ for $F$ restricted to $I$. By (7) and the $E_1$ bounds,

$$\left|\int x^j F_*(1/x)\,d\nu\right|\le\delta^{1/5}
\quad (N\le j<N+L;\ \nu=\mu,\eta;\ F_*=F,F_0). \tag{8}$$

A useful rule follows. For any function $f$ on the large-node interval $[1/R,1]$ whose derivatives through order $L-1$, divided by factorials, are bounded by $R^{O(L^2)}$,

$$\left|\int_{\rm large} f(x) F_*(1/x)\,d\nu\right|\le\delta^{1/6}. \tag{9}$$

Indeed interpolate $x^{-N} f(x)$ on the large nodes and zero on the small ones, of degree $<L$. The gap is at least $1/(2R)$. By §1 and the product rule the norm is $R^{O(L^2)}$, absorbed since $\log(R^{O(L^2)})=O(uL^4\ell)$. Apply (8). This works for signed measures with arbitrarily large individual coefficients.

For $\nu=\mu,\eta$ write $\widehat\nu_b(j)=\int_{\rm large} X^j d\nu$ and similarly for the small class. The following consequences of (9) will be used:

1. For $1\le j\le 4L$,
$$\left|\sum_{i=1}^d p_i\widehat\nu_b(j-i)\right|\le\delta^{1/6}.$$
Use $f=X^j/U$ with $F$.
2. For $-d\le j\le0$,
$$|\widehat\mu_b(j)|\le E_1\max_{i\in I}|\widehat\mu_b(i)|+\delta^{1/6}.$$
Apply the narrow-sector interpolation of §1 to $F_0(Ry)/U$, which has maximum coefficient 1 since $m\in I$ (indeed $U\ge R$ and $R^d\delta^{1/4}<1$), with exponent set $\{d-i:i\in I\}$ and target $d-j$. At $j=0$ the target equals $d$, still strictly larger than all exponents used, so the identical proof applies. Put $y=1/X$. Multiplying that polynomial remainder by $X^d$ gives $X^j-\sum c_i X^i$. This is $F_0(1/x)$ times $X^d/U$ times the analytic quotient. Use (9).
3. For $d<j\le4L$,
$$\left|\int_{\rm large} x^j\,d\mu\right|\le E_1\max_{i\in I}\left|\int_{\rm large}x^i\,d\mu\right|+\delta^{1/6}.$$
Use the same interpolation with $x^d F_0(1/x)$ normalized by its largest coefficient (between 1 and $E_1$), exponent set $I$, and target $j$. The quotient is multiplied by $x^d$ divided by that largest coefficient when applying (9).

For clarity about the derivative hypotheses, at real $x\in[1/R,1]$ both $x$ and $1/(Rx)$ lie in $[1/R,1]$. On a complex disk of radius $x/(50000L^2)$ each argument stays in the disk allowed in §1. The analytic quotients are bounded by $E_1 R^d$ and the extra powers by $R^{O(L)}$ there. Cauchy's derivative inequality through order $L-1$ gives $R^{O(L^2)}$. No root separation is used.

## 7. Preventing contamination of the low moments

For $1\le j\le 3L$ the truncated scaled convolution satisfies
$$\left|\sum_{1\le i\le d,\ i<j}p_i\,\widehat\mu(j-i)\right|\le E_1. \tag{10}$$
Indeed multiply the second line of (1) by $R^j/U$. Terms discarded at $i>d$ and the scaled error are negligible by (2). The factor $R^j s_j/U$ is bounded by 1 if $j\le d$, and negligible otherwise. The unscaled $t_j,(t*H)_j,1/H_j$ are bounded by $E_1$ in this range. For the scaled $(s*H)_j$, use the first consequence of (9) with $\eta$ on the large class, subtracting the terms with $i\ge j$, each bounded by 1 since $X\ge1$ there. On the small class all positive powers of $X$ are bounded by 1. This proves (10).

Let $M=\max_{1\le i\le L}|\widehat\mu_s(i)|$. For $L<j\le4L$ ordinary interpolation at $X B_*\in(0,1)$ using exponents starting at 1 gives

$$|\widehat\mu_s(j)|\le E_1 B_*^{L-j}M\le M.$$

For $i\in I$, the first row of (1) gives $R^i|t_i|\le R^d E_4/(n\delta^{1/4})=o(1)$. Hence $\max_{i\in I}|\widehat\mu_b(i)|\le M+1$. The **second** consequence of (9) controls all the missing nonpositive moments of the large class by $E_1(M+1)$. This step is essential: extending the large-class convolution backwards without such a bound could introduce an uncontrolled boundary term.

Choose $1\le a\le L$ attaining $M$ and take $j=m+a$ in (10). Subtract the full large-class convolution from consequence 1. In restoring the missing terms $i\ge j$, all $i>m$, so their total absolute value is at most $d B_*^{-1}E_1(M+1)$. On the small class the coefficient at $i=m$ has absolute value 1 and all other terms together cost at most $d B_*^{-1}M$. Therefore
$$M\le E_1+B_*^{-1}E_1(M+1),\qquad M\le E_1,$$
since $B_*^{-1}E_1=o(1)$.

It follows that $|\int_{\rm small} x^j\,d\mu|\le E_1/R$ for $1\le j\le4L$. For $i\in I$ the large class is also bounded by $E_1/R$ in unscaled coordinates. By consequence 3, $|t_j|\le E_1/R$ for $d<j\le4L$. We include the endpoint $j=d$: if $d\in I$ use the first row of (1) directly, otherwise $d$ is strictly larger than all interpolation exponents and consequence 3 applies unchanged. Together with (2) this contradicts §3 for $P=2L$, since $\log R\ge uL^2\ell$. This finishes the proof proposal.

## 8. Reproduction and status

* The finite coefficient tests from [the earlier note](../radius-bound/check.py) cover the universal inputs through degree 14. Here [checks.py](checks.py) tests a confluent interpolation example, exact plateau cancellation with repeated products, the two directions of sparse interpolation, and grid selection. Run with Python 3 and SymPy, assertions enabled. See [checks.log](checks.log). They do not prove the estimates for arbitrary $L$.
* [GrowingRadii.lean](../../lean/GrowingRadii.lean) checks several finite steps, including the quiet-interval argument given monotone data, the residual identity, plateau identity, lattice gap, propagation of a small error and a dominant-term inequality on arbitrary finite sums. Run bash audit.sh here with Lean 4.33.1 and Mathlib on LEAN_PATH. See [audit.log](audit.log).
* The asymptotic theorem, determinant and interpolation estimates, the transfer through signed measures and their connection to diagrams are paper mathematics, not a completed Lean proof. The bound does not cover the full range up to order $\sqrt n$ radii. No finite exceptional pair or complete classification is obtained here.
