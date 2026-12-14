# A list of at most 2p cores at every odd prime

14 December 2026. Unrefereed research note for [MO 444983](https://mathoverflow.net/questions/444983). Project and research direction by @qtyan0721, mathematical development and code with Codex (GPT-6). This combines the project's parallel work on exterior powers and cycle products, including ideas from the API explorations. The result is a bound on ambiguity. Unconditional uniqueness for all primes remains open here.

## Statement

Let $g_j$ count legal sequences of $j$ single-corner removals from a partition of $n$. Use the integer observations $B_k=n!g_{n-k}/((n-k)!g_n)$, padded with zero above $n$. Fix an odd prime $p$. Write $m$ for the area of the packed $p$-core. It is the last nonzero index of $B$ modulo $p$. For $h=pR$ padded rows and beads at $\lambda_i+h-i$, runner $a$ has $R+c_a$ beads. Put $x=a-(p-1)/2$. Then

$$\sum c_x=0,\quad m=\sum x c_x+\tfrac p2\sum c_x^2,\quad M_j=\sum c_x x^j.$$

Indices of the vector in programs run from left to right in increasing $x$. Transposition is $c_x\mapsto-c_{-x}$. Count candidates up to this involution.

**Theorem (paper).** The data $m\bmod p^2$ and $B_0,\ldots,B_{2p-2}\bmod p$ allow at most $2p$ vectors $c\bmod p$. Consequently the complete observations modulo $p$ allow at most $2p$ actual cores. Given exact $m$, even the prefix through $2A-2$ suffices for the latter bound, where $A$ is the least positive power of $p$ exceeding $2L$ and $L=\lfloor(1+\sqrt{1+8m/p})/2\rfloor$. This prefix has degree $O(p+\sqrt{pm})$. It may use padded zeros.

If all positive even moments through $p-1$ vanish modulo $p$, the list has at most one member. Otherwise let $r$ be the first nonzero one. This index and the value of $M_r$ up to sign are forced. There is at most one candidate if $p\le 2r+3$. There are at most two unless an even integer $q$ satisfies

$$ r+4\le q,\qquad r+q+1<p,\qquad 4q+r+4=2p. \tag{E} $$

In particular the two-candidate bound holds if $p<19$, $r\not\equiv2\pmod4$, $2p<5r+20$, or $r=2$ and $p\equiv1\pmod4$. For actual cores with the same exact $m$ it holds also if $p^2>25m$.

The stronger individual results through [13](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/7679a40a04ac567d580c4c2a551db3088cb2666b/checks/thirteen-core) use additional coefficients or arguments. The point here is uniformity in $p$.

## 1. The only possible first disagreement

We use the exterior-power first-change formulas of the [seven-core note, §§1–5 and 8](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/9cb057bcc9ef88d5c1fee1d7b31e4725b6286d61/checks/seven-core). Recall the details needed here. Decompose $c=a+b$ into antisymmetric and symmetric parts over the integers localized at $p$, and $d=a'+b'$ similarly. For a nonzero direction take the largest common power $u$ of $p$ dividing its entries and then the first nonzero moment $t$ modulo $p$ after division by $u$. The centered Vandermonde is invertible, so $1\le t<p$. The first change for $a'-a$ is at $H=tu$ with coefficient $M_t((a'-a)/u)/t$. The two symmetric directions $e=b'-b$ and $f=-b'-b$ have even indices $i,j$ given separately by $(t+1)u-1$. Their joint first change is at $K=i+j+[i\ne j]$, with coefficient a nonzero multiple of the product of the two leading moments. Missing directions have infinite index. At unequal orders the earlier change survives.

An equal finite order requires distinct $i,j$. If either is elevated ($u>1$), it is $-1$ modulo $p$, so $K>p$ is nonzero modulo $p$, impossible for $H$. Otherwise $K<2p$. At a tie at $p$, write $h=M_1(d-c)/p$, $U=M_i(e)$, $V=M_j(f)$. Equality of the area tags alone gives $2h=\sum e_x f_x=-UV$ modulo $p$ by the complementary-moment identity of §5 there. The total change at $p$ is $h+UV=UV/2\ne0$.

For two distinct residue orbits either $H\le p-2$ or both symmetric indices are at most $p-1$ and $K\le 2p-2$. Thus agreement leaves only $H=K<p$. Orient the first nonzero even moment in $1,\ldots,(p-1)/2$. If the leading even degrees or oriented values disagreed, $i=j$ would give an even $K$, impossible. Thus $r$ and its value are common, and the first differing even moment is at some $q>r$. Here $j=r$, $i=q$, and $H=r+q+1$. All odd moments below $H$ agree. Put $l=r+q$. In particular $l+2<p$.

## 2. The second coefficient in the prime field

We give the support calculation to explain precisely where the modular exception enters. Lift the residue vectors to packed integral charges with the prescribed tag. A transfer of $p$ between adjacent runners adjusts the tag by $p$ modulo $p^2$. Increasing lifts by zero-sum multiples of $p^2$ permits arbitrarily large areas without changing the prefix, by Frobenius. Throughout this calculation the two sizes $N$ may differ, but agree modulo $p$.

Let $C_j$ be the scalar of the class sum of single $j$-cycles. For $2\le j<p$ this is $M_j/j$ plus terms of lower weight modulo $p$, with moment weights equal to indices. Indeed for shifted sums $T_s=\sum_i((\lambda_i-i+1/2)^s-(-i+1/2)^s)$ one has $T_s\equiv M_s$. Frobenius' formula at infinity is

$$ C_j=-j^{-2}[w^{-1}](w-1/2)_{\underline j}\exp\left(\sum_{s\ge1}\frac{T_s}{s}(w^{-s}-(w-j)^{-s})\right). $$

This follows by moving one bead down by $j$ in the dimension alternant, with reordering sign from the rim-hook rule. Equivalently sum the residues of $z_{\underline j}\prod_b(z-b-j)/(z-b)$ over bead positions $b$, divide by $-j^2$, and telescope the empty configuration at $z=w+h-1/2$. Each factor of $T_s$ costs at least $s+1$ powers, so only the linear top term has weight $j$ and all denominators are units. By transposition we may project onto parity $(-1)^{j-1}$, negating even moments. Thus $C_r=M_r/r\ne0$, $\Delta C_q=\Delta M_q/q\ne0$, and odd $C_j$ agree through $l-1$ since any changed even factor needs a companion of degree at least $r$. Here $\Delta$ denotes second minus first.

Write $D=C_r\Delta C_q$. We claim

$$ \Delta B_{l+1}=\Delta C_{l+1}-rqD, $$
$$ 2\Delta B_{l+2}=[q=r+2]q\Delta(C_q^2)-r^2q(4q+r+4)D\qquad(\Delta B_{l+1}=0). \tag{1} $$

For a list $v$ of nontrivial cycle lengths, use $Z_v$ for the class scalar multiplied by the factorials of multiplicities, and $P_v=\prod C_i$. Write $J$ for summing over pairs of positions, merging lengths $i,j$ to $s=i+j-1$ with factor $s$ (choose the common point). Write $F$ for loss of exactly two support points in the class product. Through loss two we have $P=(1+J+F)Z$, hence $Z=(1-J+J^2-F)P$. Loss at least three cannot contribute a difference here. Indeed lower support coefficients depend only on the size modulo $p$, by choosing any extra labels outside the specified output in binomials of order below $p$. All products in the expansion have even permutation parity, and through support $l$ only $(r,q)$ can change. At $l+1$ only the single cycle can change.

By branching and the Frobenius–Schur formula, summing dimensions weighted by restriction multiplicities here amounts to summing characters on squares in the smaller symmetric group (all its irreducibles have indicator one). Thus if $S_j=\sum_{|v|=j}w(v) Z_v$ with $|v|$ the support, then

$$ B_k=\sum_{j\le k}\binom{N-j}{k-j} I_{k-j} S_j,\quad
\sum_v w(v)X^v=\exp\left(\sum_{i\ge3\text{ odd}}X_i+\sum_{i\ge2}i X_i^2/2\right). $$

Here $I_t$ counts involutions on fixed points. Odd cycles admit a single root, while two equal cycles admit $i$ interlacings. In particular $(r,q)$ has weight zero. The only weighted merge to it at $l+1$ comes from $(r,r,q-r+1)$ with weight $r/2$ and factor $2q$. This proves the first equation. At $l+2$ the direct weighted change is just the square in (1) with factor $q/2$ when adjacent. The remaining contributions to $\Delta S_{l+2}$ are as follows.

* Merging two cycles to $l+1$ gives $-l(l+1)\Delta C_{l+1}/2$. For two cycles summing to $l+2$, the odd singleton weight sums to $(l-2)/4$ and the equal pair adds $(l+2)/4$.
* Two cycles sharing two points contribute $-rq(rq+r(l+2))D/4$. Choose one point on each output cycle in $rq$ ways. From the first common point traverse $x-1$ further points of its cycle, switch to the second common point and traverse $y-1$ more there. The other factor is forced. Of $1\le x\le r,1\le y\le q$, exactly $rq/2$ have odd sum and $r$ have sum $(l+2)/2$. Divide the ordered count by two, adding the equal-pair weight.
* Three merging to $q$ with one $r$ untouched contribute $q(q+1)r(q-r)D/2$. For three lengths summing to $q+2$, the twice-merged count is $q(2q+1)$ and the direct count $q^2$. For the latter, a shared point gives $q!$ labeled triples. Two distinct intersections with middle length $i$ give $q!(i-1)$ by choosing the intersection distance and ordering the other labels. Sum over middle choices and divide by $(q-1)!$. The untouched even cycle needs a partner of length $r$, leaving two lengths summing to $q-r+2$ of total weight $(q-r)/2$ after that pairing. Leaving $q$ is impossible.
* Two independent merges contribute $rq\,r(r-2)D/4$. Two orders minus one direct product leave one. Each pair needs an even and an odd length. The two even lengths agree, giving weight sum $2+4+\cdots+(r-2)$.

These are all intersection patterns with loss two and output $(r,q)$. Substitute $\Delta C_{l+1}=rqD$ and add. Since the earlier weighted differences vanish, the binomial transform gives (1).

## 3. Encoding the entire list

For adjacent $q=r+2$, divide (1) by $q\Delta C_q$. Distinct values must sum to

$$ S=r^2(4(r+2)+r+4) C_r. $$

Thus at most two values occur. One bit, comparing the standard representatives of $C_{r+2}$ and $S-C_{r+2}$, distinguishes them. A fixed point $2C_{r+2}=S$ allows just one value. If the index is outside the range needed for a possible tie, the list already has at most one member.

Otherwise (1) forces $p\mid4q+r+4$. The expression is positive, even and less than $4p$, hence equals $2p$. This gives exactly (E). The only possible further first split within either value is at $q_*=(2p-r-4)/4$. Recording $C_{q_*}$ when (E) holds separates the remaining members. This proves the bound and the one-bit assertion when (E) fails. The congruences and inequalities following the theorem follow by substitution, using primality to exclude 15. For example, if the content sum is nonzero mod $p$, then $r=2$ by telescoping row squares. All $p\equiv1\pmod4$ in this case have the two-candidate bound, and the fixed point yields uniqueness. Explicitly, for $p\ge11$, writing $P_i$ for ordinary content power sums, $M_2=2P_1$, $M_4=4P_3+P_1$ and $C_4=P_3-(2m-3)P_1$ by the single-cycle formula. Hence the fixed point is $2M_4=(8m+165)M_2$ in the field. This condition is invariant under transposition.

For the area refinement, compare actual packed diagrams of Durfee sizes $d,e$ in the same bit class. The shifted sums $T_j$ are the sums $\sum (a_i+1/2)^j-\sum(-b_i-1/2)^j$ over diagonal arm and leg lengths (the missing particles on the negative side). Move the subtracted terms to opposite lists. Both lists have length $d+e$. Their power sums agree through $q-1$ but disagree at $q$. If $d+e<q<p$, Newton identities in the field would give identical monic polynomials. Therefore $q\le d+e$. In (E) this forces $2p\le5q\le10\sqrt m$, proving the assertion. This argument uses exact areas, unlike the first-digit theorem.

## 4. Constructive lifting and the cutoff

First solve in moments modulo $p$. Start at $M_1=m\bmod p$. Until the leading even moment is found, test each even $q$ at $2q$ for its square, retaining the canonical sign. Odd $t<p$ enters at $t$ with slope $1/t$. After $r$ is found, each even $q>r$ enters at $k=r+q+1$. If $k<p$, try its values, fit the odd moment at $k$, then filter at $k+1$. No later odd or even variable can affect this even test. Within a parent the two tests imply (1), since earlier moments agree as required in §2. Only the adjacent test can double the list and only (E) can multiply it by $p$. At $k=p$ the area-tag calculation in §1 gives a nonzero slope. At $k>p$ the complementary product vanishes since $r+q>p-1$, so changes with equal tag do not alter the degree-$p$ antisymmetric digit. Its next possible order is at least $3p$. Hence each such step has at most one continuation per parent. Future unassigned entries may be filled with zero for each probe, adjusting the area tag. Check the whole prefix at the end. This costs $O(p^3)$ prefix probes.

For an actual core, each coordinate satisfies $p(|c_x|^2-|c_x|)/2\le m$ by the area formula termwise, so $|c_x|\le L$. Compute in integral moments modulo $Ap$ with $M_0=0$. The Vandermonde determinant is a unit there. For each residue candidate, process the remaining places $u=p,p^2,\ldots,A$ in order of **observation**:

* Odd $t$ has order $tu$.
* Even $t$ has index $i=(t+1)u-1$. Before any nonzero symmetric digit its test order is $2i$ and gives a square, allowing the sign choice. After the first nonzero symmetric index $s$ is known the order is $i+s+1$.

These statements follow from §1 applied to changes in one digit, since the odd moments see only the antisymmetric part and the even moments only the symmetric part. Within either parity indices increase from one place to the next. In a square test the product is proportional to a difference of squares, including zero when the digits are opposite. With an earlier nonzero symmetric digit it is a nonzero constant times the digit difference. Odd and even tests cannot tie at these elevated indices. Thus two probes at digits 0 and 1 give the offset and slope for a linear or square test. Later changes cannot alter a test already used. If the leading symmetric digit occurs late, conjugation flips all symmetric moments together while preserving the odd ones.

Stop after $2A-2$. All places $u<A$ have odd orders at most $A$ and even indices at most $A-1$, so they have all been recovered. The extra place allows the intervening odd order $A$. Places beyond $A$ cannot interfere. Reduce the inverse moments modulo $A$ and center the coordinates to recover the only possible integer vector up to transpose. Check sum, exact area and prefix. For an exact list for full data one may then compare all remaining observations. In particular the lists for the cutoff and for full data both satisfy the bound. The additional lifting uses $O(p^2\log_p A)$ probes over all candidates. No scan of $p^{p-1}$ vectors is needed.

## 5. Coefficient oracle and validation

For degree $k$, use even height $h$ a multiple of $p$ at least $k$. With falling factorials $f_j$, work modulo $P=\prod_a(X-a)^{h/p+c_a}$. One may first take arbitrarily large height. The coefficient of $f_{h-1-b}$ in the remainder of $f_{h+a}$ is $U_{ab}$. Obtain the initial row by triangular subtraction in $f_h-P$, then use

$$ U_{ab}=U_{a-1,b+1}-(a+b)U_{a-1,b}+U_{a-1,0}U_{0b}. $$

Only leading coefficients through $k$ matter, unchanged in the triangular calculation by padding both polynomial and basis with powers of $X^p-X$. Thus the implementation can use formal height, with exponents interpreted at infinity. For the residue mode a transfer of $pt$ from runner 0 to 1 multiplies the reversed polynomial by $1-tz^p$ through degree $2p-2$. In full mode use the base-$p$ digits of each exponent change.

Take $R=[I\mid V]$ with $V_{h-1-b,a}=z^{1+a+b}U_{ab}$, truncating through degree $k$. By the determinant formula in the seven-core note, the sum of maximal minors is the generating polynomial of the observations to that order. This equals $\operatorname{Pf}(RJR^T)$ for the skew matrix $J$ with every strict upper entry 1. Indeed the Pfaffian minor expansion follows by multilinearity and alternation in the rows, grouping by chosen columns. Every even principal Pfaffian of $J$ is 1 by expansion along the first row. Unaffected initial rows can be eliminated in pairs since their off-block entries coincide. Subsequent consecutive pivots have constant term 1. This gives $O(k^5)$ field operations per probe with ordinary truncated multiplication.

Run **bash run.sh** here with Python 3.10+ and g++ (assertions on). The harness has limits $p\le61$, degree at most 122. Use decode(p,tag,target) for residues and recover(p,m,target) for integer candidates through the proved cutoff. See checks.log. The 4,788 diagram comparisons use direct integer corner recursion through size 15. All tagged inputs at 3 and 5 are checked against exhaustive lists. Larger-prime tests are samples. For $p=11$ and tag 70, two residue orbits agree through degree 22 and split at 23. This is a prefix ambiguity. The lifts used there need not have equal exact area. For $p=19,23$ the examples demonstrate branching at (E) followed by filtering to a singleton. None is a counterexample to reconstruction.

Run **bash audit.sh** here with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 on LEAN_PATH. See [CoreList](../../lean/CoreList.lean), [GeoList](../../lean/GeoList.lean) and audit.log. Lean checks the encoding and bounds **assuming** the pair equation and index hypotheses in Data, the cleared coefficient simplification, the area inequality assuming the support bound, and cutoff arithmetic. The operator, character, support and algorithm arguments are paper mathematics. The programs are independent of Lean. No official proof of the full Left to Solve target is claimed.
