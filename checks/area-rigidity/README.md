# Four differences determine the area, with a sharp cutoff for every adjacent branch

14 December 2026. Research note on [MO 444983](https://mathoverflow.net/questions/444983). Project and research direction by @qtyan0721. Derivations and code with Codex (GPT-6). The starting points were the project's parallel API exploration of the case $r=2$ through degree ten and its signed finite-difference examples, and the [minor formula](../all-weights/README.md). This is a partial result. It does not establish injectivity or exhibit a collision for the full observations.

## Statement

Let $g_j$ count legal sequences of $j$ corner removals, $n$ be the area and $B_j=n!g_{n-j}/((n-j)!g_n)$ for $0\le j\le n$, with zero padding. Write $A,D$ for the sets of Frobenius arms and legs increased by $1/2$. Put

$$U_i=\sum_{a\in A}a^i-\sum_{d\in D}(-d)^i,\qquad \Delta_i=U_i(\mu)-U_i(\lambda).$$

Thus $U_1=n$. Transposition negates precisely the even moments. Take any positive even $r$, and put

$$q=r+2,\quad L=2r+3,\quad k=L+2,\quad P=33r^3+174r^2+338r+281.$$

Assume both diagrams have all positive even moments below $r$ zero and the same $U_r=X\ne0$. Let $z=\Delta_q\ne0$, $y=\Delta_{q+2}$, $b=\Delta_L$, $c=\Delta_k$ and $s=U_q(\mu)+U_q(\lambda)$.

**Theorem.** Equality of observations through $k$ is equivalent to $\Delta_i=0$ for odd $i<L$ and

$$ b=2LXz,\qquad s=\left(2qn-\frac{q(r^3-56r^2-140r+1)}{12}\right)X, $$
$$ \boxed{\frac{Lc}{kb}-\frac{y}{z}=rn-\frac{rP}{24}.} $$

For agreement through $k-1$ omit just the boxed identity. Thus the four differences alone fix the area, then also $X$ and both values at $q$. They are data on a hypothetical pair, not known from a single observation sequence. For $r=2$ this gives $7\Delta_9/(9\Delta_7)-\Delta_6/\Delta_4=2n-639/4$ using only degrees through nine. The cutoff $2r+5$ is optimal even for genuine diagrams with the **entire** difference sequence fixed, as proved below.

The theorem also holds for the reduced moment and observation polynomials over every prime field of characteristic $p>k$, with nonvanishing understood there. Thus on this branch it tests any pair of runner vectors, without any mass bound. Use $U_i=\sum_x c_x x^i$ modulo $p$ with centered runner labels $x$ and charges $c_x$ as in [the odd-prime note](../odd-list/README.md). Moving beads by $p$ does not affect those sums. This recovers the area residue only. It says nothing by itself about the other exceptional congruence branch or higher digits.

## Consequences

* In characteristic zero the earlier [character comparison](../../notes/Characters.md) and [recovery argument](../../notes/Recovery.md) reduce any full collision up to independently transposing the inputs to the adjacent case above. The present proof takes adjacency as a hypothesis and does not require those results for the prefix theorem.
* Common changes in the same orientation that preserve all differences through $k$ cannot change the area while keeping equality through $k$. Indeed if a first new common nonzero even moment appears at $t<r$, the log row at $t+q+1<L$ changes between the two inputs by $-2U_t z$, impossible. This uses the weight and loss-one formulas below. If instead the common $U_r$ becomes zero with no earlier one, row $L$ gives $b/L\ne0$. Thus the theorem still applies and fixes the area. In particular an arbitrarily large common group of Frobenius coordinates cannot be deleted from a full collision to give another collision in the same orientation. This does not show that the two diagrams have no common coordinates.
* If the new pair on the branch still agrees through $k-1$ and the area goes from $n$ to $n+m$ with unchanged differences, the new $\Delta B_k$ is exactly $-2rXzm$ when the initial prefix agreed through $k$.
* With integral differences $Z=2^qz,\ Y=2^{q+2}y,\ B=2^Lb,\ C=2^kc$, the lattice test is
$$6LCZ=kB(6Y+(24rn-rP)Z).$$
In particular $24rkBZ$ must divide $6LCZ-6kBY+kBrPZ$. Both the quotient and the sum formula must be compatible with actual radii.

## Minimum difference mass and an infinite excluded class

Cancel common arms and common legs in the fixed orientation. Let $\mathcal A$ consist of the remaining positive arms of $\mu$ and **negative** legs of $\lambda$, and $\mathcal D$ of the remaining positive arms of $\lambda$ and negative legs of $\mu$. Continue to use half-shifted radii. Both lists have the same size $w$ and their power-sum difference is $\Delta_i$. The following applies also to signed residue lists with multiplicities over $p>k$, except for the integrality and order conclusions.

**Corollary.** One has $w\ge q$. In the equality case each list has sum zero and

$$\sum_{a\in\mathcal A} a^2=\sum_{a\in\mathcal D} a^2=2q(n-P/24).$$

For actual diagrams this implies

$$n\ge (P+q^2-1)/24,\qquad 6\mid r\ \Longrightarrow\ w\ge r+3.$$

Indeed put $A(t)=\prod_{\mathcal A}(1-at)$ and $D(t)=\prod_{\mathcal D}(1-at)$. Then $\log(A/D)=-\sum_{i\ge1}\Delta_i t^i/i$ through the required order. The first change is at $q$, proving the mass bound. If $w=q$, write $A-D=\delta t^q$ with $\delta=-z/q$. The odd part of $A(t)D(-t)$ starts at $L=2q-1$, since its log has the indicated odd differences and no earlier ones. But this product equals $D(t)D(-t)+\delta t^q D(-t)$. Thus the odd coefficients of $D$ below $q-1$ vanish, in particular the linear one. Let $d=[t^2]D$. From $\log(1+\delta t^q/D)$ at $q+2<2q$ we get $qy=-(q+2)dz$. The product $A(t)D(-t)$ has quadratic coefficient $2d$ and degree at most $2q$, so at $L+2$ its odd log coefficient is $-2d$ times the one at $L$. Hence $Lc=-2kdb$. The area formula gives $24d=q(P-24n)$. Newton's second identity gives the claimed sum of squares.

Distinct odd halves on each list minimize their squared sum at the $q$ positions closest to zero, giving $q(q^2-1)/12$. Finally $S=\sum_{\mathcal A}(2a)^2$ is integral and satisfies $3S=q(24n-P)$. If $3\mid r$, the right side is $-2\cdot281$ modulo three, nonzero. Since $r$ is even this rules out every multiple of six at minimum mass. It does not exclude larger difference lists. The last modular contradiction concerns rational diagrams over the integers, not general residue vectors in an unrelated characteristic.

## Proof of the three rows

Write $F_j=[t^j]\log\sum_{i\ge0}B_i t^i$. The factorial Schur formula $B_i=\sum_{\nu\vdash i}s^*_\nu$ follows by the skew tableau determinant, see [the minor derivation](../all-weights/README.md) and [Okounkov–Olshanski](https://arxiv.org/abs/q-alg/9605042). Give $U_i$ weight $i$. Each $F_j$ has weight at most $j$ and is invariant under simultaneous negation of even moments. These identities hold polynomially, since at least $j$ padded variables suffice and partitions are Zariski dense there. The product formula for the sum of ordinary Schur functions (Littlewood identity) gives the weight-$j$ part from

$$ R=\sum_{i\ \mathrm{odd}}U_i/i+\sum_{i\ge1}U_i^2/(2i). $$

Call $j$ minus the weight the loss. Below $L$ a changed even moment needs a second even factor of index at least $r$. At weight $r+q$ the top part has no such mixed term. Induction on odd indices using $R$ therefore gives exactly the stated lower odd equalities. Write

$$\gamma=r^3+40r^2+196r+289,\quad \alpha=q(12r^2+58r+67),\quad \beta=33r^4+290r^3+1016r^2+1869r+1614.$$

The next differences of log coefficients are

$$ b/L-2Xz,$$
$$ sz/(2q)-nXz+\gamma Xz/24-(L+1)b/2,$$
$$ c/k-2Xy-3sz/2-2nb+9qnXz+\alpha b/12-\beta Xz/24.$$

Here and below $n$ is common by row one. For completeness, the only changing terms at loss zero are the odd linear terms and the square at $q$. At loss one the ordinary degree is at most three, excluding $U_1^2 U_r U_q$. At loss two only the linear term at $L$, the mixed term at $r,q$, and $U_1 U_r U_q$ are needed. Loss three needs only the mixed term at $r,q$. Higher losses cannot contribute. Coefficients are justified in the next two sections. Setting these rows to zero gives the formulas in the theorem by elimination. The first nonmatching log coefficient difference equals the ordinary coefficient difference, proving the residual formula. The Laurent expansion below and the formal log only require inverses of 2 and integers through $k$, so the rational identities specialize for $p>k$.

## Linear and mixed quadratic coefficients by bounded-degree interpolation

Use $H=\exp(-\sum U_i w^{-i}/i)$, $A_a=\prod_{j=0}^{a-1}(w-j-1/2)$ and $T_d=\prod_{j=0}^{d-1}(w+j+1/2)$. Put

$$V_{ad}=[w^{-1}]T_d(A_a-H[A_a/H]_+),$$

where the plus denotes the polynomial part at infinity. The minor formula sums determinants of $V_{ad}$ on increasingly ordered nonnegative row and column sets of equal size, weighted by $(-1)^{\sum d}t^{\sum(a+d+1)}$. Indeed $H$ is the occupied bead polynomial divided by its empty counterpart at centered argument. Polynomial division gives the displayed remainder, and multiplication by $T_d$ followed by residue extraction picks the column of leg $d$. The row recursion used in [coeff.py](coeff.py) follows by multiplying the previous remainder by $w-a+1/2$ and removing its constant term via $H$:

$$V_{ad}=V_{a-1,d+1}-(a+d)V_{a-1,d}+V_{a-1,0}V_{0d}.$$

Set $U_i=\epsilon,U_j=\eta$ with both squares zero and all other moments zero. Only minors of sizes one and two survive besides the constant. A linear entry times $i$ is $[w^{i-1}]A_aT_d$. The mixed entry times $ij$ is the sum over $x+y=i+j-1$ of

$$[w^x]A_a\,[w^y]T_d\,(-1+[x\ge i]+[x\ge j]).$$

For the mixed even indices the log correction is zero because even linear coefficients vanish. We give degree bounds to certify interpolation for **all** even $r$.

1. For loss $u$ the linear coefficient at $i=L$ times $i$ has degree at most $2u+1$ in $r$. The mixed coefficient at $i=r,j=q$ times $ij$ has degree at most $2u+2$. Indeed the coefficients $u'$ steps down from the top in each product are up to sign elementary symmetric sums of the first half-integers, polynomial in the length of degree at most $2u'$ by taking a forward difference. For a single entry the two drops sum to $u$. Sum over $x=0,\ldots,i-1$ or $0,\ldots,i+j-1$, splitting at the two indicator thresholds. The endpoints are affine with fixed parity. Splitting alternating sums by parity raises total degree by at most one.
2. For the two-entry products let the marks occupy $(a,d),(a',d')$, with $a+d=I=i-1+h$, $a'+d'=J=j-1+u-h$, $0\le h\le u$. The determinant contributes $\operatorname{sgn}(a-a')\operatorname{sgn}(d-d')(-1)^{d+d'}$ for each such ordered marking. The product of the two signs is $-1$ outside the interval between $0$ and $I-J$ for $a-a'$, zero at endpoints and $+1$ inside. The interval is fixed in $r$. Thus one sums polynomials of degree at most $2u$ with a parity sign on a rectangle and a fixed number of diagonals, increasing degree by at most two. The diagonal endpoints are affine since the offsets are between $0$ and $I-J$. Terms with insufficient length vanish by the elementary symmetric formula.

After multiplication by the indicated indices both predictions and actual coefficients have degree at most eight for the following table. Nine distinct points suffice. The script verifies ten points $r=2,4,\ldots,20$ in exact rational arithmetic by the recursion, without evaluating the predicted polynomial inside the recursion.

| monomial | row $L$ | row $L+1$ | row $L+2$ |
|---|---:|---:|---:|
| $U_L$ | $1/L$ | $-(L+1)/2$ | $\alpha/12$ |
| $U_r U_q$ | $-2$ | $\gamma/24$ | $-\beta/24$ |

## The cubic term and loss one

Here are details independent of the interpolation for the remaining coefficients. Work in $h$ variables $x_i=\lambda_i-i+1/2$, with power sums $p_j$. In the numerator alternant substitute for each monomial $x^m$ the polynomial

$$\prod_{a=0}^{m-1}(x+\delta(h-1/2-a)).$$

The denominator Vandermonde $V$ is unchanged. Each factor of $\delta$ records one unit of loss. On a single variable the operator logarithm through order two is

$$\delta((h-1/2)\partial-x\partial^2/2)+\delta^2(x\partial^3/12+(1-2h)\partial^2/8).$$

This follows on $x^m$ from the first two elementary symmetric sums and subtracting half the square of the first operator. Sum the logarithms on all variables and conjugate by $V$, i.e. apply to $Vf$ and divide by $V$. The zero-order multiplication terms vanish by alternation and degree. Use $p_j=U_j+\sum_{i=1}^h(-i+1/2)^j$. Everything here is polynomial in $h$ at each fixed weight, with $p_0=h$. The resulting shifted expressions are stable for all $h$ sufficiently large by the factorial Schur formula. Algebraic independence through each fixed weight for large $h$ allows us to take the polynomial constant term in $h$. Thus $p_j$ now means $U_j$ for $j>0$ and is zero for $j\le0$.

For clarity the two Vandermonde identities used before taking the constant term are

$$\sum_i x_i^m V_i/V=\tfrac12(\sum_{a+b=m-1}p_ap_b-mp_{m-1}),$$
$$\sum_i x_i^m V_{ii}/V=\tfrac13\sum_{a+b+c=m-2}(p_ap_bp_c-3p_{a+b}p_c+2p_{m-2}).$$

Here subscripts on $V$ denote derivatives. Indices in these two convolutions include zero. Group the differentiated factors by unordered pairs and triples of variables and take the first and second divided differences of $x^m$ respectively, giving these identities after excluding repeated indices.

Write $\partial_i=\partial/\partial p_i$. The chain rule now gives the following coefficients $D_1,D_2$ of the conjugated operator logarithm. All free summation indices below are positive.

$$D_1=-\tfrac12\sum_{a,b}(a+b+1)p_ap_b\partial_{a+b+1}
-\tfrac12\sum_{i,j}ij p_{i+j-1}\partial_i\partial_j,$$

$$D_2=\tfrac1{24}\sum_i i(i-1)^2 p_{i-2}\partial_i
+\tfrac1{12}\sum_{a+b+c=i-2}i p_ap_bp_c\partial_i
+\tfrac18\sum_{a+b=i+j-2}ij p_ap_b\partial_i\partial_j
+\tfrac1{12}\sum_{i,j,d}ijd p_{i+j+d-2}\partial_i\partial_j\partial_d.$$

The loss-one part of the log series is $T=e^{-R}D_1(e^R)$. As throughout this calculation, the series variable is implicit, with each monomial assigned its weight plus the indicated loss. Write $e_i=[i\text{ odd}]$. Using $i\partial_i R=e_i+p_i$, the quadratic part $Q$ of $T$ has coefficients $-2$ on distinct indices of the same parity, $-3/2$ on squares and zero otherwise. Its cubic part is

$$C=-\tfrac12\sum_{a,b}p_ap_b(p_{a+b+1}+p_{a+b-1}).$$

In particular $[p_1p_rp_q]C=-1$. There are no higher ordinary degrees.

At loss two the logarithm gives

$$e^{-R}D_2(e^R)+\tfrac12\left(D_1T-\sum_{i,j}j p_{i+j-1}(e_i+p_i)\partial_j T\right).$$

For the coefficient of $p_1p_rp_q$ the four terms from $D_2$ give $0,1/2,3/2,1/2$. In the last term the output is $q$ and the unmarked derivative has index 3. Inside parentheses the contributions are as follows.

* The splitting term of $D_1Q$ leaves one of $1,r,q$ and contributes $2L+2(q+2)+3q=9r+20$. The joining term cannot contribute by ordinary degree.
* The term with $p_i\partial_j Q$ including its sign gives $2r+2q+6=4r+10$ from the ordered output and input pairs $(r,1),(q,1),(q,r)$.
* The term with $e_i\partial_j C$ including its sign gives $1,r,q+2r+(r-2)$ for outputs $1,r,q$ respectively. The last summand is absent at $r=2$.

Thus the required coefficient is $5/2+(18r+31)/2=9q$. This finishes the row calculation.

## Sharpness on actual partitions

For a superincreasing list $S$ of $m$ positive integer steps take all radii $u+\frac12\sum_j\sigma_j S_j$ with $\sigma_j=\pm1$, signed by $\prod_j\sigma_j$. Superincreasing means each step exceeds the sum of all preceding ones. Keep the two signs as two equal-size sets. Choose centers so that all radii are positive odd halves, with disjoint ranges between blocks. The exponential generating function of the signed sums is $e^{ut}\prod_j 2\sinh(S_jt/2)$. Its moments vanish below $m$, the moment at $m$ is $m!\prod S$, and the ratio of moments at $m+2$ and $m$ is

$$\binom{m+2}2 V_S,\qquad V_S=u^2+\sum_j S_j^2/12.$$

In each diagram the arms and legs below refer to the shifted radii. Equal radii on different sides are permitted. Each block in our construction costs $2^m u$ in area, since $m\ge2$.

1. Take a list $H$ of length $r$ centered at a large even integer $M$. Use its plus set for arms and minus set for legs in both diagrams. This gives $X=r!\prod H$. Choose $\sum H_j^2\equiv-r^2+57r+95\pmod{24}$. For $r=2$ use residues 2 and 3. For $r\ge4$ use four squares for the least nonnegative residue, then zeros. Adding multiples of 24 makes the steps positive and superincreasing. Their sum is odd.
2. Use a list $K$ of length $q$ with minus arms and plus legs in the first diagram, swapping in the second. Then $z=2q!\prod K$ and $y/z=\binom{q+2}2 V_K$. Its contribution to $s$ is zero. All blocks below are symmetric within each diagram. Therefore $s=2X\binom{r+2}2 V_H$ and the required area is exactly
$$ n=(r+1)M^2/2+n_0,\qquad n_0=((r+1)\sum H_j^2+r^3-56r^2-140r+1)/24.$$
The chosen congruence makes this an integer.
3. Use a list $J$ of length $L$ with minus radii on both sides in the first diagram, plus on both in the second. Choose $L!\prod J=2LX q!\prod K$. Then $b=2L!\prod J=2LXz$, with all smaller odd differences zero. One choice starts both lists $K,J$ with powers of two from 1 through their penultimate steps. Choose the last step of $K$ to be $L!$ times the product of the initial $J$ steps times $24L(L+1)2^{k(k-1)/2}$. Solve the displayed equation for the last step of $J$. Both are superincreasing. Fix the centers for $K,J$ independently of $M$.
4. The still needed correction to $c$, divided by $2k!$, equals
$$\frac{\prod J}{L(L+1)}\left(\binom{q+2}2 V_K+rn-rP/24-\binom{L+1}2 V_J\right)=E M^2+D_0.$$
Indeed the contribution already present is $b\binom{k}2 V_J$. Both coefficients $E,D_0$ are divisible by $2^{k(k-1)/2}$ by the choice in step 3. Realize each nonzero coefficient by a block of length $k$ of the same type as $J$, reversed for a negative coefficient. Start with $1,2,\ldots,2^{k-2}$ in geometric progression, and set the last step to the absolute coefficient divided by the product so far. This is at least $2^{k-1}$. For the $E$ block multiply the last two steps by $M$. This preserves strict superincrease and realizes the quadratic factor at only linear cost in $M$.
5. Place the correction blocks beyond $H$. The sum of all area costs and the largest radius are $O_r(M)$, whereas $n$ grows quadratically. For sufficiently large even $M$ pad the remaining area with a common symmetric radius of twice-radius equal to the remainder if odd, or two distinct sufficiently large odd twice-radii summing to the remainder if even. This is possible beyond all blocks. Positive distinct odd halves within each side and equal side cardinalities give valid Frobenius coordinates. The pair is neither equal nor transpose because $b\ne0$.

This produces infinitely many pairs agreeing through $k$ at fixed $r$. To see why one fewer observation cannot determine area from differences, start from any such pair. Add to both diagrams the same order-$q$ block with plus arms and minus legs (reverse for negative $X$). Use steps $v,2v,\ldots,2^{q-1}v$ with $v$ an arbitrarily large multiple of $2q|X|$ for our integral $X$. The center may be the sum of the steps plus $1/2$. Pad symmetrically so that the total added area is

$$m=q!\prod_{i=0}^{q-1}(2^iv)/(q|X|).$$

This is integral and dominates the linear cost. All differences are unchanged in every degree. Both values at $q$ change by $qmX$, and $X$ stays fixed. The first two equations are preserved at area $n+m$. The last fails by exactly the residual stated above. This operation can be repeated arbitrarily often to obtain nested examples agreeing through $k-1$ with identical differences and distinct areas. None of these prefix examples is asserted to agree on all observations.

## Reproducibility and scope

* Run Python 3 on [coeff.py](coeff.py) and [family.py](family.py) from this checkout with assertions enabled. The latter uses the earlier [coefficient table](../uniform-five/through14.json). See [coefficient output](coeff.log) and [family output](family.log). At $r=2,4$ all observation differences through $k$ were evaluated with that independent table, including extensions. At $r=6$ the example checks coordinates and moment identities only.
* Run bash audit.sh here with Lean 4.33.1 and the project's Mathlib on LEAN_PATH. [AreaRigidity.lean](../../lean/AreaRigidity.lean) proves elimination from three cleared rows over commutative rings, uniqueness under cancellation, the exact residual, the minimum-mass elimination from the two auxiliary identities, and the integral implications. The [replay and axiom report](audit.log) covers these algebraic statements. The derivation of the rows and auxiliary identities, the degree bound and the constructions are paper arguments, not formalized. No official checker for the full conjecture is claimed.
