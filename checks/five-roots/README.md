# A single signed pair against four, and sparse differences of mass five

14 December 2026. Research by @qtyan0721 and Codex (GPT-6). Unrefereed computer-assisted paper proofs for [MO 444983](https://mathoverflow.net/questions/444983). See [the total-four bound](../adjacent/README.md), [the quintic reduction](../adjacent/Residual.md) and [the arbitrary-weight list bound](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/a847580fe8492d5669163778ec8f775a18bb08be/checks/degree-doubling). The problem of unrestricted uniqueness remains open in this work.

For a diagram of area $N$, let $g_j$ count ordered corner removals of length $j$. Reduce the integers $B_k=N!g_{N-k}/((N-k)!g_N)$ modulo an odd prime $p$, padding above $N$ by zeros. The tag is the area $m$ of the packed core modulo $p^2$. With a multiple of $p$ rows, subtract the empty runner counts from the bead counts to obtain the charge vector. Write $c,d$ for such vectors reduced modulo $p$, indexed by $x=i-(p-1)/2$ on runners $0\le i<p$. They sum to zero. Put

$$ M_j(c)=\sum_x x^jc_x,\qquad w(c)=\min_{u\equiv c\ (p),\ \sum u_i=0}\sum_i\max(u_i,0),\quad u\in\mathbb Z^p. $$

Transposition sends $c_x$ to $-c_{-x}$. Orient the two vectors to make their second moments agree, and if both vanish, align fourth moments. This is possible given equality through degree eight for $p\ge11$. The choice in this definition matters for a difference bound.

**A. All odd primes.** If $w(c)=1$ and $w(d)\le4$, equal tags and observations through degree 14 imply equal first charge residues up to transpose. For $p\ge11$ omit the tag. For $p\ge13$ one can instead impose these weight hypotheses after subtracting the same zero-sum vector with moments 1 through 8 zero from both oriented vectors. Indeed only these moments of the first side and differences of moments are used below. The bound includes actual Durfee ranks one against at most four on the packed cores.

**B. Unrestricted individual weights.** Given equal tags, if the oriented difference satisfies $w(d-c)\le5$, the following are the **least** cutoffs $k$ such that equality through $B_k$ forces equality of the first digits up to transpose. The lower bounds hold even with identical integer core area.

| prime | quintic seeds | cutoff | witness area | first unequal residues |
|---:|---:|---:|---:|---:|
|13|66|20|3923|0, 10|
|17|312|26|14649|9, 6|
|19|666|27|20974|7, 3|
|23|2046|31|36638|6, 8|
|29|8582|37|50082|21, 9|
|31|12960|39|92594|0, 29|

For the full sequence the last nonzero index gives $m$. Invoke the [higher-digit argument](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/9cb057bcc9ef88d5c1fee1d7b31e4725b6286d61/checks/seven-core) after first-digit recovery to get the actual core up to transpose in both results. A short prefix alone does not assert recovery of the higher digits.

## Shared reduction

For $p\ge13$ and $k<p$, use the shifted-power-sum table certified by interpolation as in the [preceding note](../adjacent/README.md). In characteristic zero the falling-factorial alternant quotient has weight at most $k$. Evaluation on partitions of size at most $k$ is injective there by triangularity of the individual alternant quotients. The table uses denominators dividing $2^k k!$. The verifier checks the dimension recursion at every interpolation point through degree 14. Use rows through 12 only at 13 in A, and through 10 for the seed step of B.

Set $n=M_1(c), X=M_2(c)$ and $\Delta M_j=M_j(d)-M_j(c)$. The first five rows give common $n,M_3,M_5,X^2$. After orientation, rows seven and eight give $\Delta M_7=14X\Delta M_4$ and either matching fourth moments or their average $(8n+165)X/2$. This explains the orientation at $X=0$.

Represent $d-c$ by five positive and five negative units, allowing common padding. Let $F,G$ be the respective products of $1-uz$ over their positions. In A use the positive units of $d$ and negative unit of $c$ for $F$ and vice versa for $G$, padding $d$ as needed. Then $\log(F/G)=-\sum_j\Delta M_j z^j/j$ through degree seven. Matching fourth moments give $F=G$ by degree five and hence identical charges, including at zero by total sum. Otherwise put $Z=-\Delta M_4/8\ne0$, so $XZ\ne0$ and $M_4(c)=(8n+165)X/2+4Z$.

Matching the logarithm in degrees four, five and seven fixes the difference and common cubic coefficient as in [Residual.md](../adjacent/Residual.md). With the upper sign for $F$,

$$ F,G=(1+hz)(1+Kz^2-8Xz^3+(A\pm Z)z^4)+Rz^5. $$

Put $L=2K+8n-639$. Rows nine and ten imply

$$ R=-2XL,\qquad 180K=4M_3(c)-6n^2-531n-31482. $$

## Proof of A

Write $c$ as positive at $a$ and negative at $-b$. Then $n=a+b\ne0$, $t=a-b$, $y=t^2$, $X=nt$ and $M_j(c)=a^j-(-b)^j$. Row eleven yields $g=Lh^2$, where

$$2g=8(M_6(c)+6KZ)/X+8Kn+2117K-84n^2-4252n+891149.$$

The reversed quintics have roots $a$ for $G$ and $-b$ for $F$, even for a zero position. Set

$$ \alpha=a^4+Ka^2-8Xa-Z,\quad \beta=b^4+Kb^2+8Xb+Z,\quad P=A+(\alpha+\beta)/2, $$
$$ e=(\alpha-\beta)/X=K+(n^2+y-24n+165)/4. $$

The two equations are $(n+t+2h)(2P+nte)=8ntL$ and $(-n+t+2h)(2P-nte)=8ntL$. Subtraction followed by substitution gives

$$ E=-P-ye/2=eth,\qquad C=-E+(n^2-y)e/4-2nL=eh^2. $$

In particular no division by $e,h,L$ is needed. Using Newton recurrence for the quintics and substituting each preceding equality, rows 12 to 14 divided by $XZ$ take the form

$$ v_0+v_1Lth+v_2Lh^2+v_4Lh^4=0. $$

The coefficients are computed in cert.py and proof.py. Row 12 has $v_1=v_4=0$ and coefficient $-608$ on $A$. Solve it using $Lh^2=g$ outside characteristic 19. For the two later rows the verifier substitutes the preceding value of the fifth and then eighth moment, respectively. After replacing $A$, four necessary polynomials in $n,y$ are

$$ ge-LC,\qquad E^2-yeC,\qquad e(v_0+v_2 g)+v_1 EL+v_4 gC\quad(13,14). $$

All projection steps below are **necessary** tests. For $p\ge17$, $p\ne19$ the removed scalar contents and denominators are units. A common root forces all relevant integer resultants to vanish modulo $p$, even if leading coefficients drop.

* At $L=0$ solve the linear relation for $y$ using $n\ne0$. The gcd of pairwise resultants of $g,v_{0,13},v_{0,14}$ after clearing denominators is $2^{47}3^{14}103^4$.
* At $n=-15$ the analogous gcd for the four polynomials in $y$ is $2^{51}3^{40}5^3 19^2$.
* Else eliminate $y$ between the first polynomial and each other one. Remove scalar contents and factors $n^i(n+15)^j$ with pairs $(2,4),(1,3),(1,2)$. The resulting degrees are 48, 46, 51. The gcd of pairwise resultants is

$$2^{872}3^{907}7^4 (29\cdot367\cdot18059\cdot61231\cdot3589661\cdot4156183)^2.$$

For each of the six primes the common univariate gcd is linear. Its root either vanishes or forces a unique $y$ with $90L=n^3-6n^2+3ny+189n-88992=0$. Both cases are excluded in this branch. See proof.log.

At 13, 19 and 103 enumerate nonzero $n,t$, compute $Z,K,g$, try all solutions to $Lh^2=g$ including zero-pivot cases, then solve for $A$ using one of the roots. At least one of $a+h,h-b$ is nonzero. Check both roots and row 12 without dividing by 608. For each prime only two ordered cases remain and neither has both quintics split. At 11 the prior total-four result leaves only weight four against one. With $X\ne0$ the oriented key through eight contains $n,X$, determining the weight-one side. Of 146530 disjoint oriented weight-four representations, three pass this necessary key and none passes degree nine. At 3, 5, 7 the [prior direct computation](../adjacent/replay.log) has 18, 1520, 43505 distinct keys respectively, exactly the numbers of all tagged orbits of individual weight at most four. This finishes A.

## Proof of B

**Enumeration.** For each multiset of five field points form the monic polynomial with those roots. Read $h,K$ from the next two coefficients, then $X$ from the cubic-index coefficient $hK-8X$. The remaining coefficients are $J-8Xh$ and $hJ-2XL$. They determine $J,L,n$ in turn. Simultaneous transpose permits $1\le X\le(p-1)/2$ in standard representatives. Pair entries in the same $(n,X,K,h)$ group with distinct $J$, taking the larger representative as $A+Z$ by interchange of sides. Every possible pair occurs, including repeated or common roots and zero positions. This gives a seed consisting of $M_1,\ldots,M_4$ of the first side and the complete moment difference. The latter is computed by direct power sums.

**Affine blocks, valid for arbitrary primes $p\ge13$.** Fix a seed. In the [single denominator calculation](https://github.com/qtyan0721/MO444983-Young-Diagrams/blob/7679a40a04ac567d580c4c2a551db3088cb2666b/checks/thirteen-core/General.md) and [degree-doubling argument, section 1](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/a847580fe8492d5669163778ec8f775a18bb08be/checks/degree-doubling), the raw $B_k$ at fixed tag through $2p-2$ is a polynomial of weight at most $k$ in the moments, assigning $M_j$ weight $j$. It has even parity in the even-indexed variables. In top weight each even variable occurs to even exponent individually, by the Littlewood identity. The divided correction $(T_p-T_1^p)/p$ on shifted sums is replaced by a polynomial of weight at most $p-1$ and multiplies $B_{k-p}$. Changing the common tag by $pu$ adds $uB_{k-p}$ at these orders. Thus a first mismatch is independent of this common choice. Use $n$ as tag.

In the difference between the two observations, each expanded term contains a replaced factor of weight at least four. For an unknown common even moment $j\ge6$ the comparison can involve it only at $k\ge j+5$, since at $j+4$ the top pair $M_j M_4$ is forbidden. For an odd $j\ge5$ it requires $k\ge j+7$. Indeed the first odd difference has weight at least seven, and an even replacement needs another even factor of weight at least two. At $j+6$ the top term $M_j M_4 M_2$ is forbidden. Thus at odd $k$ introduce coordinate $k-5$, at even $k$ coordinate $k-7$, for $11\le k\le p+5$. This covers indices 5 through $p-1$ once, even if a scheduled coefficient vanishes.

If all still unknown indices are at least $s$, a product involving two such unknowns needs weight at least $2s+4$. Thus the differences through $2s+3$ are **jointly affine** in those unknowns. More generally a fixed difference starting at $r$ gives the bound $2s+r-1$ by the same argument. The Lean theorem affine_block checks the corresponding vanishing of the mixed finite difference for every monomial. By linearity it holds for a polynomial. Vanishing second differences imply additivity after removing the constant, hence linearity over a prime field.

At the next index $t$ let $s$ be the lesser of the next two scheduled indices. Solve the block through $\min(2s+3,p+6)$ using its values at zero and the unit vectors for the scheduled coordinates. Discard inconsistent systems and take **all** assignments to free columns in row-reduced systems. Continue recursively, with no new variable at $p+6$. For every completion locate the first discrepancy directly, extending to $2p-2$ if needed. The maximum in each row of the table exceeds $p+6$, so no earlier discarded branch could improve it. The one-coordinate version recover.py includes every zero-pivot assignment and reproduces the same maxima using the same oracle.

**Evaluation and lower bounds.** Invert moments by $c_x=-\sum_{j=1}^{p-1} M_j x^{p-1-j}$, with $0^0=1$. Use the [falling-factorial minor and Pfaffian algorithm](../odd-list/README.md). The optimized Schur update in fast.cpp uses consecutive pivot rows $i,i+1$ (zero based) in an even matrix of order $k$. Their entries to the right agree below order $v=k-i-1$, since the differing columns in the reversed minor matrix start in orders $k-i,k-i-1$. Previous pivot updates start at least at $v+2$, inductively. The entries in column $b$ above the diagonal have constant one and no further terms below $k-b$. Hence the normalized difference starts at $v$, and division by the pivot affects only degrees from $2v$ on. This proves the truncations. The implementation here is limited to degrees at most 62.

For each maximum, lift the two field vectors to integer zero-sum vectors and balance areas. Adding $p u$ to one lift and subtracting it from the other changes their area difference (first minus second) by $p\sum_i(2i+p(c_i+d_i))u_i$ for zero-sum $u$. The witness checker tests the final integer areas directly using $\sum_i(ic_i+p c_i(c_i-1)/2)$. It computes all the observations anew by direct determinant permutations with generalized binomials, without a Pfaffian or the tag shortcut. Charges are listed in runner order starting at zero. Nonzero common second moment and distinct fourth moments exclude equality and transpose. These are counterexamples only to stopping one degree earlier.

## Reproduction

Use bash run.sh with Python 3.11+, SymPy, g++ and assertions enabled. Set CROSSCHECK=1 for both traversals. For the small primes in A see also the previous [tiny.py](../adjacent/tiny.py). Run bash audit.sh with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 on LEAN_PATH. [FiveRoots.lean](../../lean/FiveRoots.lean) checks the offset identities, two-root projection, elimination, arithmetic collapse conditional on the six gcd outputs and the general weighted finite-difference lemma. The coefficient verification, resultants, scans and translation from diagrams are outside Lean. These files are research material, not a formal solution of the Left to Solve target.
