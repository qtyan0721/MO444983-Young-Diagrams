# MO 444983 · The eighth hook moment and a second 11-core certificate

Research note, 14 December 2026. Unrefereed partial results by @qtyan0721 with Codex (GPT-6). The human selected the research direction. The calculations, proofs and tests here were developed with AI. Target: [deletion chains H2](https://lefttosolve.com/p/mo-444983.R1.H3.R1.H2). We do not claim a proof of H2 or of the original problem.

The parallel [11-core note](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/17773ed8a85aabb28ac924331fdfa5d4f19bdb96/checks/eleven-core) already reports the 23rd coefficient and a weight bound of 78. Section 4 below independently checks these inputs. The new step here is the pair of higher divisibilities in §2 and their joint use in §3.

## 1. The mixed discrepancy

Suppose two Young diagrams of size $n$ have the same numbers $g_j$ of ordered chains removing $j$ corners, at every length. Write $P_j$ for the sum of jth powers of cell contents (column minus row), $H_j$ for that of hook lengths, and $\Delta$ for second minus first. Put

$$B_k=(n)_{\underline{k}}g_{n-k}/g_n,\qquad L_k=[t^k]\log\sum_{i\ge0}B_i t^i$$

with zero padding of $B$ above $n$. The area, $P_2,P_4$ and $P_1^2$ agree. Transpose if necessary to match $x=P_1$. Write $m=P_2$, $z=\Delta P_3$, $T=xz$, and assume $T\ne0$. Set

$$C=78m-39n^2-8365n-365768.$$

The identities used here follow by the exact coefficient certification in §4. At degrees 7 and 8 they give $\Delta P_6=16T$ and $P_3^{(1)}+P_3^{(2)}=(4n+82)x$. In fact, writing $q_j$ for shifted powers as below, the new terms in $L_7$ are $q_7/7-2q_2q_4$. Those in $L_8$ are $q_4^2/8+(283/8-n)q_2q_4-4q_7$. Now $q_2=2x$ and $q_4=4P_3+x$. Since $z\ne0$ we may cancel the fourth-power discrepancy. Let $d=\Delta P_5$ and $e=\Delta P_8$. The two next equations, from $3\Delta L_9$ and $\Delta L_{10}+45\Delta L_9$, are

$$3e=72dx+(96n-7720)T,\qquad x(90d+(6m-3n^2-265n-15666)z)=0.$$

The symmetric hook identity of [hook-residues §3](../hook-residues) gives $\Delta H_2=\Delta H_4=0$, $\Delta H_6=-104T$ and

$$\Delta H_8=e+28(32nT-12xd-20(4n+82)T)-560T.$$

Eliminating $d,e$ yields

$$\boxed{15(\Delta H_8-56\Delta H_6)=4CT.}$$

identities.py verifies the substitutions symbolically. Core.mixed8 checks the elimination over the integers. No assumption on the number of unmatched radii was used.

## 2. Higher divisibilities

**Unconditionally in this branch, $49\mid CT$.** By the [7-core theorem](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/9cb057bcc9ef88d5c1fee1d7b31e4725b6286d61/checks/seven-core), the two 7-cores agree up to conjugation. Removing a ribbon of length 7 takes away one cell of every content residue. Thus the content histograms modulo 7 agree up to reversal. The symmetric Laurent hook identity reduced modulo $X^7-1$ gives equal counts for each pair of hook residues $\{j,-j\}$. The same argument applies at 3, 5 and 11.

For $f(a)=a^8-4a^2$, we have $f'(a)=8(a^7-a)\equiv0\pmod7$, so $f(a)$ modulo 49 depends only on $\{a,-a\}$ modulo 7. Thus $49\mid\Delta H_8$ by equality of $H_2$. Also $7\mid T$ from [hook-residues](../hook-residues), so $49\mid56\Delta H_6$. This proves the claim. Equivalently, if $2P_2\not\equiv n^2+1\pmod7$ then $49\mid T$, since $C\equiv P_2-4n^2-4\pmod7$.

**If the odd hooks agree as multisets, $4096\mid CT$.** Subtract their contribution. For an even hook $a=2b$,

$$a^8-56a^6+784a^4-2304a^2=256b^2(b^2-1)(b^2-4)(b^2-9)$$

is divisible by $2^{14}$. The factor after 256 is zero modulo 64 as checked in Lean. Sum, use equality of $H_2,H_4$, and cancel 4 in §1. This hypothesis is available in the equal relative hook polynomial case of [runner32](../runner32).

Let $l$ be the staircase length of the common 2-core, $k=l(l+1)/2$ and $w=(n-k)/2$ the total 2-quotient area. Each removed domino contains one odd content. In the staircase the diagonals of constant row plus column with odd index (starting at zero) have even size. Hence $m\equiv w\pmod2$, and $C\equiv k(k-1)\pmod4$. If $l\bmod8\in\{2,3,4,5\}$ then $C\equiv2\pmod4$, so $2048\mid T$. This strengthens the factor 64 by 32. Both conclusions are independent of any 5-adic input.

## 3. Quantitative exclusions

Assume odd-hook agreement throughout this section. We have $3326400\mid T$ by the earlier 302400 and the 11-core constraint. Indeed, for every recovered odd prime, if contents match directly then $p\mid z$. If they match with signs reversed then $p\mid x$ and $p\mid P_3^{(1)}+P_3^{(2)}$. In particular the orientation is forced whenever $p\nmid x$. These statements do not force matching orientations at primes dividing $x$.

Put $D=448/\gcd(448,C)$. The preceding tests give $3326400D\mid T$ since $448=64\cdot7$ and $3326400=64\cdot7\cdot7425$. If in addition $5^9\mid T$ then $259875000000D\mid T$. This extra premise is a conditional input from the Power9 investigation, not assumed for arbitrary diagrams.

The even hooks divided by 2 are the combined hooks of the two quotient components, by restricting the bead-hole pairs to one runner. Their sixth sum difference $s$ satisfies $8s=-13T$. Their second and fourth sums agree. Also the counts divisible by any odd prime agree by Core.census_hits after subtracting odd hooks. At 5,7,11 the counts in each signed residue pair agree by §2, since multiplication by 2 permutes these pairs. Finally the products agree by the hook formula, so the total valuations at every prime agree.

Subtract any integer linear combination of these statistics from $a^6$ to obtain $R(a)$. For each multiset sorted increasingly, entry $i$ is at most $i$: visit cells in reverse diagram order, each hook already fully visited at its cell. For $w\le N$ we have

$$|s|\le\sum_{i=1}^N(\max_{1\le a\le i}R(a)-\min_{1\le a\le i}R(a)).$$

weights.json supplies integers chosen by linear programming. bound.py checks each inequality exactly using only integer arithmetic. The bounds below apply if the indicated factor divides D.

|Factor|Additional condition sufficient|Lower bound on w without Power9|With Power9|
|---:|---|---:|---:|
|1|none|33 from runner32|78|
|7|$7\nmid C$|33 from runner32|102|
|32|$C\equiv2\pmod4$|33 from runner32|127|
|224|both|35|167|

For factor 224, the lower bounds on $|s|$ are 1,210,809,600 and 94,594,500,000,000. At $N=34$ and $166$ the upper bounds are 1,043,601,405 and 91,410,701,551,146, respectively. The general result of runner32 for all pairs through 32 is unchanged.

## 4. Independent certificate for the first digit at 11

**Statement.** The 11-core area $M$ modulo 121 and $B_1,\ldots,B_{23}$ modulo 11 determine the charge vector modulo 11 up to negative reversal. The cutoff 23 cannot be reduced even at equal exact area. Full core recovery from the entire census then uses the odd-prime lifting proof in the [7-core note](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/9cb057bcc9ef88d5c1fee1d7b31e4725b6286d61/checks/seven-core), §§2–5. This is independent corroboration of #2581121. Our search uses a different split at index 17 and a different equal-area example.

**Rational coefficients.** Use $q_j=\sum_i((\lambda_i-i+1/2)^j-(-i+1/2)^j)$ over positive row indices. As in [runner32 §1](../runner32), the falling alternant gives each $B_k$ as a symmetric polynomial of degree at most k, stable under zero padding, hence the same weighted bound for $L_k$ in the $q_j$ of weight j. Here is why the checks in interpolate.py certify coefficients.txt exactly. Pad to 20 rows. In bead coordinates the alternating numerators indexed by partitions through 20 divided by the Vandermonde are a basis: their top homogeneous parts are ordinary Schur polynomials. On evaluating at partitions of size at most 20 the matrix is triangular by size, with nonzero diagonal, since falling factorials require each sorted exponent to fit its corresponding bead. Hence equality at the 2714 partitions certifies a polynomial identity. Passing to more rows preserves the same coefficients by stability and algebraic independence of the first 20 power sums. The check uses integer deletion recursion, the denominator-cleared logarithmic derivative, and no modular arithmetic. An optional slower generator, generate.py, constructs the same table via minors in the centered basis.

**Reduction at the singular index.** Work on the packed diagrams: the full $B$ passes to them modulo 11 by [hook-residues §1](../hook-residues), including padding. Equality of $B$ through any degree modulo 11 implies equality of log coefficients there modulo 11 in the sense of differences. Indeed the quotient of the two series is $1+11U$ to that order, and every $11^i/i$ is divisible by 11 in the local ring.

Index the runners by $r=-5,\ldots,5$, charge $c_r$ summing to zero, and set $Q_j=\sum_r r^j c_r$ in the field. Then $q_j\equiv Q_j$ and $Q_{j+10}=Q_j$ for positive j. The kernel $\sum_{j=0}^{10}x^jy^{10-j}$ is 1 off the diagonal and 0 on it. Consequently $c_r=-\sum_{j=1}^{10}Q_jr^{10-j}$, and $\sum c_r^2=-\sum_{j=1}^9 Q_jQ_{10-j}$ modulo 11.

The only nonintegral term at 11 in the table through degree 20 is $q_{11}/11$. Replace it by $(q_{11}-M)/11$ since the two tags agree modulo 121. The centered coordinates of each bead on runner r equal r modulo 11, so their 11th powers equal $r^{11}$ modulo 121, including the vacuum beads. Using $M=\sum rc_r+11\sum c_r^2/2$, the replacement becomes

$$\sum_r c_r(r^{11}-r)/11+\frac12\sum_{j=1}^9 Q_j Q_{10-j} \pmod{11}.$$

Here the quotient in the first term uses integer representatives before reduction. gen.py expands it using the inversion formula.

**Elimination.** The first five equations give common $Q_1,Q_3,Q_5$ and common $Q_2^2$. Align $Q_2$ by conjugation, which negates even coordinates. If $Q_2=0$, degree 7 gives $Q_7$, degree 8 gives $Q_4^2$, and 9 gives $Q_9$. For the first nonzero even coordinate in the following table, choose its sign. The later indicated degrees give linear equations for the remaining even coordinates in order. Their coefficients after the square test are $-2$ times the chosen coordinate, except at degree 11 where the coefficient is its negative by the correction above. This follows directly from coefficients.txt after putting the earlier even coordinates to zero.

|First nonzero even index|Square test|Later degrees|
|---:|---:|---|
|4|8|11,13,15|
|6|12|15,17|
|8|16|19|
|10|20|none|

If $Q_2\ne0$ and $Q_4$ agrees, degree 7 fixes $Q_7$. Degrees 9 and 10 have no nonzero solution for the differences in $Q_6,Q_9$ by ChargeMoments.no_ninth. Degrees 11 and 13 then fix $Q_8,Q_{10}$. Otherwise degrees 7 and 8 require the two fourth coordinates to sum to $8Q_1Q_2$ in the field.

sieve.cpp covers this last case. Normalize $Q_2$ to 1 through 5 and order the fourth coordinates. Try all common $Q_1,Q_3,Q_5$ and the differences at 7 and 9. Try both sixth and both eighth coordinates. Delay the common offsets at 7,9,10 through degrees 13,16,14 respectively. This is valid because through each indicated degree the respective variable appears only linearly with a coefficient depending on already common quantities, checked in interpolate.py. At index 11 the additional correction also has this property. All equalities are rechecked on the survivors. There are 32967 pairs at 17.

**Final minors.** For each pair and all eleven common tags, direct.cpp uses [the falling basis recurrence](../hook-residues) with formal height 33. For $u=1/X$ the quotient of two bead polynomials whose charges differ by $11d_r$ is $\prod(1-(r+5)u^{11})^{d_r}$. Equal area tags imply $\sum (r+5)d_r=0$ modulo 11. Thus up to order 23 the quotient is $1+v u^{22}$ for some v. Through 21 no further information is needed. Where comparison reaches 22, the program independently checks all eleven v on each side for invariance of both entries. The degree of the first difference over 362637 comparisons is:

|degree|18|19|20|21|22|23|
|---|---:|---:|---:|---:|---:|---:|
|count|329296|30096|2937|297|0|11|

For sharpness, the charges $(2,1,-9,-4,2,-2,9,1,1,2,-3)$ and $(-7,2,9,-2,-1,-7,2,2,2,2,-2)$ each give area 1159. exact.py multiplies the 110 actual bead factors over the integers and expands the minors by permutations. The residues agree through 22 and split as 6 versus 0 at 23. The integer $B_3$ already differs. This is not a counterexample to reconstruction.

## 5. Reproduction and scope

Run `bash run.sh` with Python 3.10+, SymPy and GNU C++17. Keep assertions enabled. Optional `python3 generate.py` produces computed.txt for comparison with coefficients.txt. The log equations and the finite searches are checked outside Lean.

Run `bash audit.sh` with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 available on the path. [ChargeMoments](../../lean/ChargeMoments.lean) proves finite-field inversion, the complementary pairing and two algebraic tie tests. [Oriented](../../lean/Oriented.lean) proves arithmetic implications from oriented residue assumptions. [Eighth](../../lean/Eighth.lean) proves the two pointwise tests, summation over bead-hole hooks, elimination, parity and the strongest two conditional exclusions given the stated upper bounds. It takes the terminal identities, residue and odd-hook agreement where relevant, and external bounds as explicit inputs. No Lean verification of the complete 11-core reconstruction or original H2 is claimed.
