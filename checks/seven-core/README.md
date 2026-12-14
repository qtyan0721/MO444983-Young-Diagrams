# Recovering the 7-core from deletion counts

Research note v0.2.8-dev, 14 December 2026. Unrefereed partial result for [MO 444983](https://mathoverflow.net/questions/444983). Research direction and project by @qtyan0721, with AI assistance (Codex, GPT-6). The 3- and 5-core strategy, including the exterior-power first-difference argument and the unresolved degree-7 tie, came from a parallel investigation in the same project (GPT-6.2 Sol exploration and follow-up synthesis). This note gives the argument in full and adds an area identity that settles the tie. No priority claim is made.

## Result

Write g_j for the number of ordered sequences of j legal single-corner removals from a partition of n. Use the integer observations

    B_k = n! g_{n-k} / ((n-k)! g_n)     (0 ≤ k ≤ n),    B_k = 0 for k > n.

**Theorem (paper proof).** For each p in {3,5,7}, equality of the entire B sequence modulo p forces equality of the p-cores up to conjugation. In particular equal deletion counts at a common size suffice. There is no bound on the size or on the number of corners. The conjugation may be different at different primes.

More generally, let p be any odd prime. Write c,d for the charge vectors, with coordinate x in F_p indexed by the centered representative r−(p−1)/2, 0 ≤ r < p. Put a(c)=(c(x)−c(−x))/2 and b(c)=(c(x)+c(−x))/2. The same conclusion holds under either extra condition:

1. a(c)=a(d) modulo p.
2. For some 0 ≤ r₀ ≤ (p−1)/2 with p ≤ 4r₀+7, the positive even moments of each charge vector through degree 2r₀ vanish modulo p.

Thus it also holds for p=11 when both content sums vanish modulo 11. Indeed, the second charge moment is twice the content sum modulo p, by subtracting the empty particle squares and telescoping along the rows.

The proof uses the integer determinant and core observation principle of the project's [CoreRecovery work](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/4510441c929902e019e385000ace294568a2c6c3/lean). This note does not identify a partition from its cores. The statements for primes greater than 7 have hypotheses.

## 1. From corner counts to a finite exterior power

Take h=pR at least the number of rows. Order the particles λ_i+h−i increasingly as x₀,…,x_{h−1}, padding the partition by zeros. There are R+c_r particles in runner r. The charges sum to zero. Packing each runner into its lowest available positions describes the p-core and is uniquely specified by the charges. Reflection of the complemented particle configuration in a sufficiently large square shows that conjugation sends c to −c*, where * reverses the runners, x ↦ −x in centered coordinates.

Let f_j(X) be the monic falling factorial of degree j. For each increasing h-tuple of nonnegative indices j, give its wedge of columns f_j weight Σj−h(h−1)/2. Write S_k for the sum of all such wedges of weight k, S for their formal sum, and ε for extraction of the weight-zero wedge. Quotient each column by the monic polynomial P=∏(X−x_i), take its remainder in the ordered basis f₀,…,f_{h−1} and take the determinant. Denote this functional by E. It is integral even after specialization at coincident residues.

Over the integers E is the evaluation determinant divided by the Vandermonde, by multiplication with the evaluation matrix. For the numerator F, the identity

    Σ_i x_i F(x−e_i) = (Σx_i−Σj_i) F(x)

follows termwise from falling factorials. Collisions give zero. At equal weight only the matching tuple contributes, with value ∏x_i!. Iterating over n−k steps gives (n−k)! Σ_j F = (∏x_i!) g_{n-k} where the sum is over weight k. At k=0 the numerator is the Vandermonde. Division proves E S_k=B_k, including zero above n. Modulo p, P=P_c=∏(X−r)^{R+c_r}, so this evaluation equals that on the core for every k. At the core size m the unique matching tuple gives ∏x_i! divided by the Vandermonde. Each uncancelled factor is a difference between a particle and a smaller vacancy, hence prime to p by packing. Thus m is the last nonzero index modulo p. In particular the two cores have equal size. We may work entirely with the packed vectors. The size is

    m(c) = (p/2) Σ c_x² + Σ x c_x,                         (1)

using the centered integer x. This follows by summing the packed positions.

Given an integral charge change e of total zero, let G(e) be the exterior action of multiplying each column by the series at infinity P_c/P_{c+e}=∏(X−r)^{−e_r} and discarding strictly negative powers. Then E_{c+e}=E_c G(e). Indeed multiples of P_{c+e} map to multiples of P_c and on the low-degree basis this triangular map has diagonal 1. Negative powers cannot return, so G(e+f)=G(e)G(f). A correction starting at X^{−d} lowers weight by at least d. By Frobenius, changing the charges modulo a common power M of p only affects observations at indices ≥M (charges congruent modulo M give equal lower observations).

For any finite computation one can increase h through multiples of p. Zero padding does not change observations. Half-integral charge decompositions below can be evaluated by replacing 1/2 in every vector by the same integer inverse modulo a power M larger than all finite indices being compared. Sums zero and reflection symmetries are then exact, and any prescribed finite first nonzero digit is preserved. Use a sufficiently large h after this choice. For a vector that is identically zero keep it zero.

## 2. Lowering operators

Use s=j−h for a column index. Let J_d sum the operations replacing one index s by s−d with coefficient 1. Terms outside the lower boundary vanish and the wedge supplies collision zeros and reordering signs. All identities below are in fixed bounded weights, with h larger than the weights plus the distances involved.

For d>0,

    J_d S = J_{−d} S + [d odd] S.                         (2)

For a target occupancy n_i, extend the occupied positions to the far left, which is full at these weights. The coefficient difference is the sum over i of

    (n_i−n_{i+d})(−1)^{n_{i+1}+⋯+n_{i+d−1}}.

This telescopes as half the difference between the signs of the two neighboring length-d windows. Its value is (1−(−1)^d)/2. In particular εJ_d S=[d odd]. Further, [J_i,J_{−j}]=i [i=j] for positive i,j. Operations on different columns cancel in the commutator. At the lower boundary on a single column there are i surviving diagonal terms for i=j, and for unequal indices any surviving term moves into another occupied position. These are equalities in the field of odd characteristic.

Let Z=X^p−X. Since f_{j+p}=Z f_j modulo p, for d a positive multiple of 2p, J_{−d} is the sum of single-column multiplications by Z^{d/p}. Under E_c it acts by the trace on the quotient, zero since the operator is nilpotent. Thus E_c J_d S=0 by (2). J_d commutes with G(e), since it uses truncated multiplication by Z^{−d/p}. Consequently E_c J_d G(e)S=0. Also E_c J_d J_t S=0 if both d and t are positive multiples of 2p, by (2) and the commutator, whose scalar then vanishes. All statements are taken component by component, shifting the input weight as necessary.

## 3. The first effective step of a change

For a nonzero zero-sum vector e let L be the largest common p-power divisor of its entries and t the first positive index with

    M_t(e/L) = Σ_x (e_x/L) x^t ≠ 0 mod p.

The Vandermonde matrix gives 1≤t≤p−1. Write Y=X+1/2, so x=r+1/2 in the field. The first correction of the ratio for e/L is αY^{−t}, α=M_t(e/L)/t, by the logarithmic expansion only through order p−1. For e the index is tL by Frobenius. If e is antisymmetric, t is odd and the first change of the observations is at H=tL with coefficient α, by (2). A weight H input can only reach weight zero in the leading term.

For symmetric e, t is even. Put D=(t+1)L and i=D−1. Let W_D be the single-column lowering by D with weight s−(D−1)/2, summed over columns. After subtracting a linear combination of the invisible J_d from §2, the components of G(e)−1 through lowering D are

    A (J_i + w W_D),    (A,w)=(α,−t) if L=1,    (−tα,1) if L>1.     (3)

For L=1 compare the next coefficient of f_j in Y, namely −j²/2. Multiplication by Y^{−t} gives f_{j−t}−t(j−t/2) f_{j−t−1} plus lower terms, and h=0 in the field. For L>1, Y^L=Z^{L/p}+Z^{L/p²}+⋯+Z+Y. To the needed order the expansion of Y^{−tL} is

    Z^{−tL/p} − t Z^{−(t+1)L/p} (Z^{L/p²}+⋯+Z+Y),

where the sum of Z powers in parentheses is empty for L=p. The next correction starts at least at tL+2(L−L/p)>D. Pure Z terms give the invisible shifts. The term with Y gives (3) via Y f_j=f_{j+1}+(j+1/2)f_j. Truncation at the lower boundary is understood here as in §2. The next potential term of the initial even ratio is at (t+2)L; choosing two columns costs at least 2tL>D.

## 4. Separating the two directions

Write c=a+b and d=a'+b' using the anti- and symmetric decompositions. First compare a+b with a+b', then a+b' with a'+b'. The second comparison has index H for a'−a. For the first, put e=b'−b and f=−b'−b. If either is zero this part of the comparison is invisible by conjugation. Otherwise the four corners and conjugation give

    E_c (G(e)−1)(G(f)−1) S_k = 2 (B_k(a+b)−B_k(a+b')).

Subtract the invisible shifts in both factors by §2. Let (D,i,A,w) and (E,j,A',w') be the data of (3), ordering D≥E. At weight i+j the normalized coefficient is εJ_i J_j S=i[i=j]. If equal, i is nonzero modulo p. If distinct, at the next weight J_i J_j could leave weight one, but its coefficient is εJ₁ J_i J_j S=0 by (2) and commuting J_{−j} to the left. The two other terms give

    ε (w W_D J_j + w' J_i W_E) S = w j + w' i.

Indeed [W_D,J_{−j}]=j J_{D−j} and [J_i,W_E]=i J_{i+E}, by differencing the linear weights. Lower boundary terms in the first identity are off diagonal at occupied positions. In the second computation ε W_E J_{−i} S=0 since i>E. Both D−j and i+E are positive odd. The displayed value is −2ij if both powers equal 1, −2 if both exceed 1, and 2j if only the larger step has power exceeding 1. All are nonzero.

Thus the symmetric comparison has first index K=i+j+[i≠j]. With both powers 1 and distinct i,j, the coefficient of B(a+b')−B(a+b) at K is exactly

    M_i(e) M_j(f).                                        (4)

A missing comparison has index infinity. Both missing means equality up to conjugation. Unequal indices give a nonzero difference at the earlier index.

## 5. The new step at the coincident index

Suppose H=K is finite. H is odd, hence i and j are distinct even integers at least 2. Thus K≥7. H is either below p or divisible by p. If either i or j is at least p it is −1 modulo p, so K reduces to the other index, nonzero modulo p, yet K>p. This is impossible. Thus both powers in (3) are 1 and K<2p. If H is not below p, necessarily H=p and i+j=p−1.

When H=p, the antisymmetric increment is divisible by p with first moment equal to p h for some integer h (the symmetric part contributes zero). Its degree-p contribution is h modulo p. In particular d−c=e modulo p. From equality of the two areas in (1),

    2h = Σ_x (c_x²−d_x²) = Σ_x e_x f_x        in F_p.     (5)

In the second equality the antisymmetric part of −(c+d) has zero pairing with the symmetric e. Write U=M_i(e), V=M_j(f). The following convolution evaluates (5). For x≠y in F_p,

    Σ_{k=0}^{p−1} x^k y^{p−1−k} = (x^p−y^p)/(x−y) = 1,

and on the diagonal the sum is zero. Multiply by e_x f_y and sum. Since the total of e is zero and the only surviving complementary moments have k=i, this gives

    Σ_x e_x f_x = −U V.

Therefore the coefficient of B_p(d)−B_p(c) is

    h + U V = U V / 2 ≠ 0.                               (6)

The factor 1/2 in (5) is essential. This rules out the tie at p for every odd prime, including 7.

The only potential unhandled tie is 7≤H=K<p. It cannot occur for p≤7 or when the antisymmetric parts agree modulo p. Under condition 2, both indices must be at least 2r₀+2 if a smaller tie occurs. Distinct even indices then give K≥4r₀+7, again impossible. This proves the stated theorem.

## 6. Application to the eight-residual subcase

If, after cancelling the common multiset of Frobenius radii (arm and leg lengths plus 1/2), the signed residual roots t have an even monic polynomial modulo an odd prime p, then condition 1 holds. Indeed the difference of the folded multiplicities at x and −x is the difference of c_x−c_{−x} for the two diagrams. A particle is added at an arm coordinate and a hole left at the reflected leg coordinate. Evenness pairs all the nonzero roots, proving the claim. In particular this applies for every odd p dividing XZ in the conditional identity

    ∏(y−t_i) = y⁸−H y⁶+A y⁴−B y²−2XZ y+C.

This observation alone does not recover the centered runner modulo 25, which is not prime.

## 7. Checks and limits

Run bash replay.sh in this directory with Lean 4.33.1, Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 on the Lean search path, and Python 3 with assertions enabled. CoreCollision.lean proves the convolution and non-cancellation in a general prime field. ChargeStep.lean derives the pairing from equal integer areas and proves the index dichotomy and cutoff. The determinant-to-exterior argument, operator computations and the full statement about Young diagrams are paper arguments. The original Left to Solve goal has not been passed through its official checker here.

The finite checks use exact integer corner recursion in test7.py and modular remainder determinants in verify.py. The latter groups equal-area charge vectors by successive B coefficients, checking the leading coefficient on representatives of each split and on every degree-p tie. The enumeration bounds in collide.py follow from completing squares in (1). The class representatives identify c with −c*. For p=7 through area 100 there are 24,650 representatives and 5,404,191 same-area pairs. All are separated. All 19,026 ties at degree 7 obey (6). The two constructed pairs in lifted.py check a first difference at 23, outside the small-weight examples. These finite tests do not substitute for the paper proof. See replay.log.

A concrete tie is the pair (9,5,4,1,1,1,1,1,1) and (13,7,1,1,1,1), both 7-cores of size 24. The normalized values through index 6 agree modulo 7. At 7 their integer values are 86,555,520 and 138,511,296; the first minus the second is 2 modulo 7. They are not a counterexample to reconstruction.
## 8. How far do the low digits determine the observations?

**Finite test (sufficient, paper proof).** For any odd prime p the residues of B at indices 0 through 3p−1 depend only on the charge vector modulo p and the **core size** modulo p². The size of the original diagram must not be substituted here.

Indeed take two lifts with the same data. Their antisymmetric increment is divisible by p and its first moment by p², by (1) and the congruence of all the charges. Thus H is at least 3p, including the possibility of infinity. For the symmetric comparison e is divisible by p, hence i≥3p−1. If neither direction is zero then j≥2 and K≥3p+1. This proves the assertion. The order 3p cannot in general be included for p≥5. Take v with v(1)=2, v(2)=−1, extend antisymmetrically and set other entries to zero. The charges pv and −pv have equal area, zero first moment and opposite nonzero third moments after division by p (the difference is −24 mod p). They first separate at 3p.

Consequently a finite sufficient test for unrestricted core recovery at fixed p is to separate residues up to negative reversal within each tag of core size modulo p², using these 3p terms. Choose representatives summing to zero, and adjust the tag by transferring a multiple of p between neighboring runners. Equation (1) shows that transferring p from the first to the second increases the tag by p modulo p². Thus at most p^p tagged representatives are needed before symmetry, since there are p^(p−1) zero-sum residues and p possible tags per residue. If separation succeeds, full B equality gives congruent charges after optional conjugation, and §5 then applies. Failure of the finite test need not imply failure of full recovery. No exhaustive test at p=11 is claimed. The file normalize.py checks sample lifts independently.

## 9. An infinite obstruction to stopping at index 11

For p=11, from left to right in centered coordinates, take

    c = (−1,−2,1,1,0,0,1,0,0,0,0)
    d = (−1,1,1,−1,1,1,0,1,0,−1,−2).

Both cores have size 53. In the orientation B(c)−B(d), the degree-7 contributions are 1 and 6·9, summing to zero mod 11. The common residues at indices 0 through 11 are

    1,9,6,1,2,0,7,2,0,2,4,6.

The next two integer values (one per core) are 93791823674614272 and 39062741258867328, residues 9 and 2. Integer corner recursion and reduction of the particle polynomial agree. The integer observations already differ at index 3. These are not counterexamples to MO 444983.

Put v=(1,0,−1,0,0,0,0,0,0,0,0). For any integer t≥0 add 121t v to both charges. The two new sizes are both 53−24·121t+11·121²t² by (1), strictly increasing on the nonnegative integers. All indices below 121 are preserved modulo 11 by Frobenius, so each pair first separates at index 12. Run python witness.py and python normalize.py for the small checks. The optional search python eleven.py enumerates candidate ties up to core size 65.
