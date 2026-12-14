# MO 444983 · two-runner reconstruction with an unrestricted staircase

Research note, 14 December 2026. Direction by @qtyan0721. Developed with Codex (GPT-6). This is an unrefereed partial result for [the deletion-census step](https://lefttosolve.com/p/mo-444983.R1.H3.R1.H2).

Let $g_j$ count chains of $j$ successive corner removals. Write $n$ for the area, $l$ for the length of the staircase 2-core, $t=2l+1$ and $w=(n-l(l+1)/2)/2$ for the total 2-quotient size.

1. **Computer-assisted theorem.** For two diagrams of the same area and the same full census, if one has $w\le32$, the diagrams coincide up to transposition. There is no bound on $l$ or $n$. With the core given, just the last eight entries and the first five positive deletion counts suffice (use available entries for small diagrams).
2. **Fixed-pair theorem.** For any two distinct unordered oriented quotient pairs of weight $w>0$, at most $2w$ staircase lengths give the same census. If the relative hook polynomials coincide, at most one length remains. This is a pairwise bound, not a uniform bound on the number of exceptions across weights.

The first proof is independent of the second. The previous Lean file [CoreRecovery.lean](../../lean/CoreRecovery.lean) gives the common core. [MovingMoments.lean](../../lean/MovingMoments.lean) verifies algebraic steps of the first proof. [RunnerRigidity.lean](../../lean/RunnerRigidity.lean) verifies the power-series and root-count argument of the second assuming the displayed tests. Neither the enumerations nor the derivation of those tests from the census is formalized here.

## 1. Two runners and terminal observations

Use $2w+l$ beads. Put the partition $A$ on the odd runner with $w+l$ beads and $B^t$ on the even runner with $w$ beads. Thus a runner with $r$ beads and partition $D$ has indices $D_i+r-i$ for $1\le i\le r$. The packed abacus is the staircase. The inverse construction gives all pairs $|A|+|B|=w$. Transposition exchanges $A,B$, as also follows from the content formula below. A content multiset determines the shape since its nonnegative diagonal counts give arm lengths by successive differences, and its nonpositive counts give leg lengths.

Every cell of content $c$ in $A$ contributes the two contents $(t+4c\pm1)/2$ over the staircase. For $B$ negate this pair. This follows by moving a bead two steps on adding the cell. The row telescope $(X-1)X^{h-1}\sum X^c=\sum X^{\lambda_i+h-i}-\sum X^{h-i}$ with $h=2w+l$ also works when beads cross.

Put $P_j=\sum c^j$ on the full diagram. Write $B_k=n!g_{n-k}/((n-k)!g_n)$, extended by zero for $k>n$. Equal terminal entries imply equality of

$$P_1^2,\quad P_2,\quad P_4,\quad P_6-16P_1P_3.$$

Here is a reproducible derivation. By the alternating determinant and lowering recurrence of CoreRecovery, $B_k$ is the sum of $\det[(x_i)_{\underline{y_j}}]/V(x)$ for strictly increasing nonnegative $y$ of sum $\binom h2+k$, with $x$ the increasing beads. The summands are symmetric polynomials of degree at most $k$. They stabilize upon padding by zero rows, by expanding at the new zero bead and cancelling the common row factors. In at least $k$ variables use the centered power sums with the empty diagram subtracted. These telescope to $p_j=\sum_c((c+1/2)^j-(c-1/2)^j)=jP_{j-1}+\cdots$. They are algebraically independent through degree $k$, so the stabilized polynomial has weighted degree at most $k$ in $P_i$ of weight $i+1$. These polynomial identities may be tested on partitions since strictly decreasing tuples of nonnegative integers are Zariski dense. Direct interpolation by terminal.py gives rank 45 on the 45 diagrams through area 7. The new terms in $B_3,B_4,B_5,B_7$ respectively are $P_2,P_1^2,P_4,P_6-16P_1P_3$. This is exact rational interpolation with a degree bound.

## 2. Removing the infinite parameter

Transpose to align $P_1$. Let $U_j$ be the sum and $V_j$ the difference of content moments on $A,B$. The staircase contributes zero to odd moments and cancels in even comparisons. Binomial expansion of the two contents above gives the following three equal keys.

$$x=tV_0+4V_1,\qquad y=tU_1+2U_2,\qquad z=t^3U_1+6t^2U_2+16tU_3+16U_4.$$

At equal keys the last test is equality of

$$
24U_1t^5+240U_2t^4+1280U_3t^3+3840U_4t^2+6144U_5t+4096U_6
-128x(V_0t^3+12V_1t^2+48V_2t+64V_3).
$$

Indeed, multiply the last moment invariant by 32 and cancel already equal lower terms. The omitted leading term $wt^6$ is common.

For two pairs write $u_j,v_j$ for differences of $U_j,V_j$. Each $|V_1|\le\binom w2$ since the sum of the row binomials and the sum of the column binomials are each so bounded. If $v_0\ne0$, oddness of $t$ forces $4\mid v_0$ and $t\le w(w-1)$. For larger $t$, $v_0=v_1=0$. Then $u_1\ne0$ fixes $t=-2u_2/u_1$. Otherwise $u_2=0$ and $u_3\ne0$ fixes $t=-u_4/u_3$. If neither fixes $t$, all three keys agree identically and the final test is a polynomial of degree at most two. These are all cases.

The C++ pass compares all positive odd $t\le w(w-1)$ and separately handles the tail. Hash collisions are resolved by exact comparisons. Identical polynomials are passed once with sentinel 0. The integer terms fit in signed 64 bits on the short range for $w\le32$ since $|U_j|,|V_j|\le32\cdot31^j$. For the tail the potentially cubic comparison uses signed 128 bits. Python checks the last test in arbitrary precision, extracting integer roots by exact square root and divisibility. No last polynomial was identically zero on the sentinel list.

| Stage | Count |
|---|---:|
| Ordered pairs of component partitions summed over weights 1 to 32 | 4,062,064 |
| Comparison records after the three keys, excluding identical pairs and swaps | 1,437,388 |
| Of those, polynomial identities in the three keys | 8,774 |
| Fixed candidates passing the last test | 2,152 |
| Additional positive odd roots from identities | 118 |
| Surviving equal hook products | 0 |

Records include different orientations, not necessarily distinct unordered comparisons. The largest remaining $t$ was 43. Rebuild both diagrams for each of the 2,270 comparisons. Direct hook products differ in every case. Independently, the first differing $g_j$ occurs at $j=1,2,3,4,5$ in 1612, 550, 84, 18, 6 records respectively. Weight zero is the staircase itself. The previously proved 2-core theorem removes the assumption of a given core for the full census.

## 3. Fixed pairs of arbitrary weight

For a partition $A$ let $C_A(X)=\sum X^c$, $Z=X+X^{-1}-2$, and $a=1+Z C_A$. Define $b,c,d$ analogously for $B,C,D$. Here lower-case $c$ in products denotes the boundary Laurent polynomial of the third partition. The relative hook polynomial is

$$K=(ab-1)/Z=C_A+C_B+Z C_A C_B.$$

Its coefficients $K_j$ are nonnegative integers summing to $w$, supported on $|j|\le w-1$. For a proof, write $F_A=\sum_{i\ge1} X^{A_i-i}=a/(X-1)$ expanded at infinity. Then $K=X(F_AF_B-F_\varnothing^2)$. The coefficient at $j$ is the count of pairs $u-v=j$ with $u$ an occupied Maya position of A and $v$ a hole of the transpose of B, minus $\max(0,-j)$. For $j<0$ this count is at least $-j$ since subtracting the reversed occupancy count gives $-j$ by telescoping against the vacuum. Support and total follow directly from the formula for $K$.

Let $H$ be the product of hook lengths. The full diagram has

$$H(\lambda)=H(\mathrm{staircase}_l)\,2^w H(A)H(B)\prod_j |t+2j|^{K_j}.$$

Indeed the same-runner hooks give the even factors. In opposite runners the differences of bead and hole coordinates are $t+2j$ in one direction and $-t-2j$ in the reverse. At each signed index $j$ the change in the two counts from the vacuum is the same $K_j$ by the telescoping identity. Only the positive length is a hook. More explicitly the odd bead is at $2(w+l+u)+1$ and the even hole at $2(w+v)$, using the infinite extension with the negative tail occupied. Negative beads create no positive-length hooks below zero.

Thus the absolute values of two degree-$w$ polynomials agree at every exceptional $t$, by equality of $g_n=n!/H$. If the polynomials are unequal up to sign, there are at most $2w$ choices. Moreover, when the exponents differ, cancel common factors and choose a remaining $t+2j$ on one side. It divides the opposite product evaluated at $-2j$, a nonzero integer of absolute value at most $w!(4w)^w$. This gives an explicit, coarse bound on $t$. Equal polynomials up to sign imply $ab=cd$ by comparing multiplicities.

### The equal-product branch

Evaluate $a,b,c,d$ at $X=e^{2z}$. Define

$$W=a+b-c-d,\quad S=a-b+c-d,\quad T=a-b-c+d,\quad E=e^{tz/2}/\cosh(z/2).$$

The full boundary of the first diagram at $e^z$ is $(E(z)a(z)+E(-z)b(-z))/2$, by the domino formula including the staircase. In particular its even part minus the other even part is the even part of $EW/2$. The sum and difference of the two odd parts are the odd parts of $ES/2,ET/2$ respectively.

**Deletion test.** Suppose $i,j\ge3$ are odd and $ES,ET$ have zero odd coefficients below $i,j$ respectively. Use subscripts for series coefficients. All even coefficients of $EW$ below $i+j$ vanish, and

$$2\binom{i+j-2}{i-1}(EW)_{i+j}=(ES)_i(ET)_j.$$

Here is the derivation of the test used as input in Lean. In the shifted sums $p_k$ of section 1, transposition negates even subscripts. The boundary equals $1+2\sinh(z/2)\sum_{k\ge1}p_k z^k/k!$. Set $r=i-1,q=j-1,m=r+q$. The sum and difference of even-subscript power sums vanish below $r,q$ respectively. Every transpose-invariant polynomial is a polynomial in the odd-subscript sums and the pair products of even-subscript sums (average over transposition). Thus no such pair product changes below weight $m$.

The top weighted component of $B_k$ is the sum of ordinary Schur functions of size $k$ by taking leading powers in the determinants. Littlewood's sum identity gives its generating series, with a variable of weight $j$ denoted $p_j$,

$$\exp\left(\sum_{j\text{ odd}}p_j/j+\sum_{j\ge1}p_j^2/(2j)\right).$$

Inducting at odd weights below $m$ therefore forces agreement of every odd-subscript $p_k$ there. For $r=q$, equality at $m$ forces equality of $p_r^2$ by its coefficient $1/(2r)$, so all pair products through weight $m$ agree and so does $p_{m+1}$. For $r\ne q$, the only possible additional change at weight $m$ is $p_r p_q$, with zero coefficient in the top part of $B_m$. Its product with $p_1$ also has zero coefficient in the top part of $B_{m+1}$.

In the component one below top of $B_{m+1}$ the coefficient of $p_r p_q$ is $-2$ for distinct even $r,q$. For completeness take $N$ padded rows and centered variables $x_i=\lambda_i-i+1/2$. The degree-$u$ falling column starts with $x^u+(N^2-u^2)x^{u-1}/2$ for $u>0$. Lowering one exponent therefore acts on the Schur sum $L$ by $N^2\partial_{p_1}/2$ (one-box removal) minus half the operator obtained by applying $\sum_i(x_i\partial_i^2+\partial_i)$ to the Vandermonde times $L$ and dividing by the Vandermonde. In ordinary power sums, with $p_0=N$, this latter operator is

$$\sum_{h\ge1}h\sum_{u+v=h-1}p_up_v\partial_{p_h}
+\sum_{u,v\ge1}uv p_{u+v-1}\partial_{p_u}\partial_{p_v}.$$

This follows by the product rule using the logarithmic derivative of the Vandermonde. Both the $p_1$ derivative and the centering corrections contribute zero to the desired monomial. For $r<q$ the first sum gives 2 from $h=m+1$ and the second gives 2 from the two orders of $(r,q-r+1)$. This proves the coefficient. Hence $\Delta p_{m+1}/(m+1)=2\Delta(p_rp_q)$, with $2\Delta(p_rp_q)=(p_r^{(1)}+p_r^{(2)})(p_q^{(1)}-p_q^{(2)})$ after ordering the sum and difference indices. The crossed product vanishes by the lower assumptions. Converting through the boundary identity gives exactly the test, including when a leading coefficient cancels.

**Rigidity.** Assume $ab=cd$. Then $W(a+b+c+d)=ST$. If $S$ or $T$ vanishes the pairs coincide up to exchange, since the factor multiplying $W$ is a unit. Boundary series determine partitions. Otherwise let $u,v\ge2$ be the orders of $S,T$. Then $W$ has order $u+v$ with leading coefficient $S_uT_v/4$. Round $u,v$ up to odd indices $i,j$. If both orders are even the lower vanishing in the test fails. If both are odd the equality would require the binomial coefficient to be 2, whereas it is larger. If exactly one is even the equality is affine in $E_1=t/2$, with nonzero slope $(\binom{i+j-2}{i-1}/2-1)S_uT_v$. Hence at most one parameter remains, even if a rounded coefficient vanishes. This proves the second assertion.

## Reproduction

Use Python 3.10 or later, GNU C++17 with signed 128-bit integers, and a Unix shell. Run `bash run.sh` from this folder. It rebuilds the candidate list, checks the counts per weight, and independently recomputes the final hook and deletion discrepancies. Leave Python assertions enabled. Reference output is in rerun.log. Enumeration records are generated locally.

For the formal part use Lean 4.33.1 with Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. From this directory run `lake env bash audit.sh` within that Mathlib project with its oleans present. The audit copies the Lean sources into the working directory if absent. It checks the two supplementary files with autoImplicit disabled and replays both with leanchecker. It is not the full Left to Solve checker.

Background includes [Okounkov and Olshanski on shifted Schur functions](https://arxiv.org/abs/q-alg/9605042), [Bonneux, Dunning and Stevens on fixed quotients and changing cores](https://arxiv.org/abs/1909.03874), and the earlier folded-moment and character calculations in this project. No claim of priority.
