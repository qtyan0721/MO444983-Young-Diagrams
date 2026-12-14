# Separating adjacent charge candidates at degree 11

See also the [residual-weight-five test](Residual.md), which can be used with arbitrarily large individual charge weights.

MO 444983, 14 December 2026. Unrefereed research with @qtyan0721 and Codex (GPT-6). The starting point is the project's API exploration of crossing two Frobenius products for Durfee ranks 2 and 2 in characteristic zero. Here we treat prime fields, unequal ranks, an extra common vector, and sharpness. See [the preceding odd-prime list bound](../odd-list/README.md) for the general ambiguity and notation.

## The short-prefix theorem

For an odd prime $p$, let $c$ be the runner charges, with coordinates $x=i-(p-1)/2$ for $0\le i<p$. Write $M_j(c)=\sum c_x x^j$ in the prime field. Transposition sends $c_x$ to $-c_{-x}$. Define

$$w(c)=\min\left\{\sum_i\max(v_i,0):v\equiv c\pmod p,\ \sum v_i=0,\ v\in\mathbb Z^p\right\}.$$

Equivalently use the fewest equal numbers of positive and negative unit entries to represent the vector, allowing repetitions. The positive mass of the actual charges is the Durfee size of the packed core, since exactly that many particles lie above the empty boundary. Thus the weight can be much smaller than the Durfee size.

Let $g_j$ count ordered removals of $j$ corners, let $N$ be the area, and let $B_k=N!g_{N-k}/((N-k)!g_N)$, extended by zero above $N$. Reduce this integer after division. Write $m$ for the core area, the last nonzero index modulo $p$.

**Theorem (computer-assisted paper proof).** Suppose $w(c)+w(d)\le4$. Equal $B_0,\ldots,B_{11}$ modulo $p$ and equal core areas modulo $p^2$ force $c\equiv d$ up to transpose. For $p\ge11$ the area tag can be omitted. For $p\ge13$ in the 2+2 case only degrees through 10 are needed. The uniform cutoff 11 is sharp even at equal exact core area. With the full observations the earlier [higher-digit comparison](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/9cb057bcc9ef88d5c1fee1d7b31e4725b6286d61/checks/seven-core) gives equality of the entire cores up to transpose under the same weight bound.

In particular two candidate cores with at most two diagonal cells each, or with one and three, are separated. This is a restriction on the pair. One small candidate alone does not exclude an unrestricted rival. The sharpness example concerns small weights modulo $p$, not small actual Durfee sizes.

**Common-vector extension.** For $p\ge13$, orient so $M_2$ agrees, and when zero orient so $M_4$ agrees (justified below). It suffices that some common zero-sum vector $b$ over the field satisfies

$$ M_j(b)=0\quad(j=1,2,3,4,6),\qquad w(c-b)+w(d-b)\le4. $$

The fifth moment and moments above six of $b$ are unrestricted. In the 2+2 case omit the sixth condition too. For example a constant field vector is allowed, by the sums of powers in the field, and need not have small weight. The orientation is chosen before subtracting $b$.

## Polynomial certificate

For $j<p$ the shifted sum $\sum_i((\lambda_i-i+1/2)^j-(-i+1/2)^j)$ reduces to $M_j$ by grouping particles and subtracting the empty configuration. We certify the exact polynomials for $B_k$ in the shifted sums for $k\le11$ using terms.json and check.py. In the falling-factorial alternant formula the numerator is alternating of degree at most the Vandermonde degree plus $k$. Division gives a symmetric polynomial of degree at most $k$ in the padded particles. With $k$ or more rows the shifted sums generate this filtration in characteristic zero by triangular change from ordinary power sums.

For clarity, the alternant quotients indexed by partitions of size at most $k$ form an interpolation basis. At a smaller size the determinant vanishes because the sorted column degrees cannot be matched to weakly larger particle positions. At equal size the matrix of evaluations is diagonal with nonzero diagonal. Their number is the dimension by the monomial symmetric basis. Thus it suffices to check all partitions through size $k$ for any padding height at least $k$. These checks use actual dimension recursion. Every coefficient denominator divides $2^k k!$. The table is only input to an exact verification and can be replaced by any table passing it.

Use $n=M_1$, $X=M_2$, $U=M_3$ and let $Y,W$ be the averages of $M_4,M_6$. Observations through degree 5 give common $n,U,M_5$ and common $X^2$. Orient so $X$ agrees. Set $\Delta$ equal to second minus first. With $\Delta M_4=-8Z$, equality through 7 gives $\Delta M_7=-112XZ$. At 8 the difference is

$$ Z((8n+165)X-2Y). $$

When $X=0$, the fourth moments thus agree up to sign and may be aligned. Otherwise either they agree or the displayed reflection holds.

## Crossing the two products

Represent the first residual vector by points of positive weight $a_i$ and negative weight $-b_i$, repeating as necessary. Put $A(z)=\prod(1-a_i z)$, $B(z)=\prod(1+b_i z)$, and use primes for the second vector. Set $F=BA'$, $G=B'A$. Then through all required orders below $p$,

$$ \log(F/G)=-\sum_{j\ge1}\Delta M_j z^j/j. $$

The common vector cancels. Both products have degree at most 4. If the fourth moments agree then $F=G$, which forces equality of residual vectors at nonzero coordinates by multiplicities, and at zero by total sum. A surviving disagreement requires total weight exactly four and $X Z\ne0$. Thus neither residual vector is empty.

Now $F-G=2Zz^4$. Comparing the fifth coefficient of the logarithm kills the common linear term. Comparing the seventh fixes the cubic term. We get

$$ F,G=1+Kz^2-8Xz^3+(J\pm Z)z^4 $$

in that order. Newton recurrence gives every needed moment difference from these polynomials. Substituting them into the certified table, with $Y=(8n+165)X/2$, the successive differences divided by $Z$ are

| degree | value using preceding equations |
|---|---|
| 9 | $4X(2K+8n-639)$ |
| 10 | $8X(U-3(2n^2-63n+29664)/4)$ |
| 11 | $16W-X(232n^2+20328n-3135061)$ |

The verification leaves all higher averages and the common fifth moment symbolic. Only the indicated moments of the common vector matter.

### Two and two

Let $a,b$ be the sums of the first positive and reflected negative points, respectively. Their second counterparts are $b,a$ by the zero linear term. Write $c,d$ for the corresponding products on the first side and $g,f$ on the second. Comparison in $F,G$ gives

$$ a(c-f)=b(g-d)=-8X,\qquad c+f=K+a^2,\quad g+d=K+b^2. $$

In particular $ab\ne0$. Averaging the second moments gives $X=8X(a+b)/(ab)$, hence $ab=8n$ since $a+b=n$. Averaging fourth moments gives $Y=X(-K+8n)$. Using the degree-9 value of $K$, the reflection and degree 10 give

$$4n-201=0,\qquad n^3-33n^2+864n+44496=0.$$

A Bézout combination gives $8414037=3^4\cdot109\cdot953$. At 109 and 953, $n^2-32n$ is a nonsquare, contradicting $(a-b)^2=n^2-32n$. See Adjacent.two_two.

### One and three

Exchange sides if necessary. For the first pair write $a+b=n$, $a-b=t$, so $X=nt\ne0$. The reversed quartics have roots $-b,a$, respectively. Their constants are

$$ J+Z=-b^4-Kb^2-8Xb,\qquad J-Z=-a^4-Ka^2+8Xa. $$

This remains valid at a zero root. Thus $Y=a^4-b^4-4Z$, $W=a^6-b^6+6KZ$ and $U=a^3+b^3$. Substitute the three successive equations above and the reflection to obtain

$$ t^2=-n^2+40n-1443, $$
$$ f=n^3-57n^2+2070n+44496=0,\quad g=n^4-40n^3+685n^2+41694n-804184=0. $$

Both reversed quartics split in the prime field. The product of their discriminants is a square, possibly zero. check.py computes its remainder modulo the equation for $t^2$ and $f$ and verifies the polynomial used as Adjacent.delta. A Bézout combination of $f,g$ gives $2^5\cdot3457\cdot179327\cdot13499407$. A second gives $2053268032n+103996549440$. In the three remaining characteristics the forced $n$ is respectively 2616, 104205 and 2461560. At 179327 the prescribed $t^2$ is a nonsquare. In the other two cases the discriminant product is a nonsquare. See Adjacent.one_three.

## Small primes and sharpness

At 11, check.py exhausts disjoint multisets of mass at most three up to transpose. A mass-four vector could only face zero, already handled by the zero-$X$ argument. Use the necessary key from degrees through eight, with $X$ oriented and last entries $M_7-14XM_4$ and $(2M_4-(8n+165)X)^2$. At 3, 5 and 7, tiny.py checks all tagged residue vectors of weight at most four, using degrees through 4, 8 and 11 respectively. To compute minimal weight, take residues in $[0,p-1]$ summing to $ps$ and subtract $p$ from the $s$ largest. Indeed if two entries differ by more than $p$, transferring $p$ from the greater to the lesser weakly decreases positive mass and strictly decreases squared norm. A minimum with smallest squared norm therefore has range at most $p$, yielding the stated rule up to ties. The minor oracle follows the [previous calculation](../odd-list/README.md) using direct permutations and height $2p$. Transferring $pt$ from runner 0 to 1 adds $pt$ to the tag and multiplies the reversed particle polynomial by $1-tz^p$ through these orders.

For sharpness take $p=751$ and denote by $E_x$ a unit charge on the centered runner $x$ reduced modulo $p$. Use

$$ c=E_{610}-E_{278}+751(E_1-E_0), $$
$$ d=E_{42}+E_{488}+E_{694}-E_{19}-E_{274}-E_{599}-751(E_1-E_0). $$

These define actual packed cores of the same area 423565834 by the integer area formula. Their residue weights are 1 and 3. Their common prefix through 10 is $(1,332,246,621,418,293,558,595,184,438,81)$. At 11 the residues are 647 and 201. direct.py verifies this independently by falling factorial minors. This is a counterexample to stopping at 10, not to the original conjecture.

## Replay and limits

Run **bash run.sh** here with Python 3.11+ and SymPy, assertions enabled. For the conditional arithmetic proofs in [Adjacent.lean](../../lean/Adjacent.lean), run **bash audit.sh** with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 on LEAN_PATH. Lean checks the final field contradictions, including the exceptional characteristics and nonsquares. The translation to the input equations is a paper proof with exact symbolic checks. No official proof of the complete reconstruction conjecture is claimed. Higher total weights and the nonadjacent modular exception remain open here.
