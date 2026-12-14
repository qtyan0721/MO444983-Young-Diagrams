# A power-of-two bound for the exceptional branch of odd-core recovery

Research draft 0.3.1-dev, 14 December 2026. Project by @qtyan0721, mathematical development and code with Codex (GPT-6). Unrefereed paper argument for [MO 444983](https://mathoverflow.net/questions/444983). This builds on the parallel [2p list argument](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/79383784cafe89847785635342265cce05f3ed23/checks/odd-list) (Left to Solve #2582809), the [single denominator lemma](../thirteen-core/General.md) and the project's [character calculation](https://github.com/qtyan0721/MO444983-Young-Diagrams/blob/v0.1.0/notes/Characters.md). The improvement is to retain an even equation above the prime and track its leading term in the exceptional coordinate.

## Statement

Fix an odd prime p. Write g_j for the number of ordered sequences of j legal single-corner removals from a partition of area N. Put B_k=N! g_(N−k)/((N−k)! g_N) and pad by zeros above N. Pad the partition to h rows for h a sufficiently large multiple of p. The charge C_s counts beads λ_i+h−i on runner s+(p−1)/2 minus h/p, with s centered. The packed core has size m=Σ s C_s + (p/2)Σ C_s². Write M_i=Σ s^i C_s modulo p. Transposition negates the even moments and preserves the odd ones.

**Paper theorem.** Given m modulo p² and B_0 through B_(2p−2) modulo p, count the possible C modulo p up to transposition. Let r be the first positive even index with M_r nonzero, through p−1. It is determined by the data. Without such r there is at most one candidate. There is also at most one when 2r+3≥p. Otherwise there are at most two unless an even Q satisfies

    Q ≥ r+4,    r+Q+1 < p,    4Q+r+4 = 2p.

If it exists, Q is unique. Put

    d = Q−r−2,
    D = least power of 2 such that 2r+4+Dd > p.

Then the number is at most **2D**. Indeed D<p since 2r+4+Dd ≤ 2p−2 and d≥2. Since p=(5r+12+4d)/2 and K_(D/2)≤p−1, we have D≤4+(r+2)/d. Thus **2D≤r+10≤2p/5+6**, a bound linear in the first nonzero even index, irrespective of p. In particular if M_2≠0 there are at most eight by doubling alone, improved to **six** uniformly in p by §4 (with a small exact computation at p=19). For p=1 mod 4 this last bound is two. More generally r divisible by four precludes the exception. The bound counts first digits. It extends to actual cores given all B modulo p by the separate higher-digit argument of the [seven-core note](../seven-core/README.md): the last nonzero index gives m and agreement of charges modulo p after orientation suffices for lifting. The proof below requires no higher-digit lifting for first digits.

For general diagrams M_2 equals twice the content sum modulo p, by telescoping the squares of shifted bead coordinates along the rows. The result is a list bound, not an assertion that a second candidate ever survives the full data.

## 1. Polynomial comparisons

Here are details of the polynomial structure used below. Put T_i=Σ_j[(λ_j−j+1/2)^i−(−j+1/2)^i]. Assign weight i to T_i. Over the rationals the polynomial B_k has weight at most k by the determinant quotient in the [11-core note](../eleven-core/README.md). It is invariant under simultaneously negating all even T_i by transposition. These are polynomial identities since evaluation on partitions of size ≤k is injective in this filtration.

Use the **raw** B observations. In the proof of General.md the intermediate identity before taking logarithms is

    B(t)=G(t)+(T_p−T_1^p)t^p F₀(t)/p   through 2p−2,

where G is p-integral and agrees with F₀ through p−1. Thus for k≥p the polynomial B_k−(T_p−T_1^p)B_(k−p)/p is p-integral. On the core substitute M_i for T_i in integral polynomials, reducing positive indices with period p−1. Substitute for the divided expression the following field element (the first term uses the fixed tag):

    (m−m^p)/p + Σ_s ((s^p−s)/p) C_s + (1/2) Σ_(i=1)^(p−2) M_i M_(p−1−i).

This follows by subtracting the empty bead list, using the area formula and the complementary-moment convolution of the preceding notes. The inverse C_s=−Σ_(i=1)^(p−1) M_i s^(p−1−i) follows from the same field kernel. The linear sum in the display contains only odd moments of index ≤p−2 by pairing opposite s. Hence the substitution has weight ≤p−1 and even parity in even moments. The first moment M_1 is fixed by m modulo p. Every zero-sum residue vector with that M_1 can be realized at the prescribed tag by transferring a multiple of p between neighboring runners. All B through 2p−2 depend only on these data. Denote the resulting polynomials by F_k.

We record the low-order coefficients needed for triangularity:

1. In top weight the rational generating series is exp(Σ_(i odd) T_i t^i/i + Σ_i T_i² t^(2i)/(2i)). Indeed top degree in each determinant is the ordinary Schur polynomial and summing gives the Littlewood identity. Equivalently the pure lowering operators J_i from the seven-core note give the same recurrence: moving J_i across the sum of inputs replaces it by J_(−i)+[i odd], and commuting the raising operator to the vacuum gives the Gaussian term. Thus a top-weight monomial involving an even variable must pair it with a second copy of that same variable. In particular the diagonal T_j² at weight 2j has coefficient 1/(2j) for even j. The p-integral subtraction above only changes terms involving T_p or T_1^p, and after specialization its correction has strictly lower weight. These facts preserve the pairing property for top-weight terms and the diagonal coefficient for j<p. One may keep M_1 as a formal variable before specializing it.
2. For even r<j with H=r+j+1≤2p−2, the coefficient of T_r T_j in B_H is −2. To see it, in the ratio-of-polynomials description of General.md, a derivative in T_i acts by a single-column multiplication by Y^(−i)/i. Through one additional lowering this is J_i/i−W_(i+1) with Y=X−h+1/2, where W_(i+1) lowers an index h+s by i+1 with coefficient s−i/2. This follows by comparing the first subleading coefficients of the falling factorials. In the mixed derivative apply the larger-index operator on the left. The two cross terms contribute −1 each, since
       
       ε W_(j+1) J_r S = r,    ε J_j W_(r+1) S = j.
       
   Indeed replace J_r S by J_(−r) S and commute past W, giving r J_(j+1−r). For the second identity commute J_j past W, giving j J_(j+r+1), with ε W_(r+1) J_(−j) S zero by weight. Both remaining indices are positive odd. Boundaries may be placed arbitrarily far into the occupied tail as in the seven-core note. These computations are over the rationals. Reduction preserves the coefficient except at H=p, when the area correction adds one, making it −1. In particular the product with a future even moment j+2 never occurs at H+1: the only possible top product has unequal even indices. At H+1, when j=r+2, the extra square M_j² has coefficient 1/(2j).
3. Odd indices H<p enter at H with slope 1/H. For j≥r+4 and H<p, first fit M_H to B_H while varying M_j. Then B_(H+1) is affine in M_j with slope

       −r(4j+r+4) M_r / 2.

   This uses equation (1) in §2 of the parallel 2p note. In its notation C_r there is the cycle scalar M_r/r, and ΔC_j=ΔM_j/j. The two fitted assignments have the same lower odd moments, the same earlier even moments and the same B through H, so the equation applies (no adjacent square). More explicitly the lower odd cycle scalars agree because a changed even moment must be accompanied by a second even moment of index ≥r, and the odd cycle scalars through H−2 have weight ≤H−2. Lifts of any moment assignments can be taken with arbitrarily large sizes at the fixed tag. The equation is affine here even as a formal polynomial: the weight bound excludes a quadratic in M_j and terms containing M_H twice, and any product with M_H can only have an additional M_1. Therefore a difference on inputs 0 and 1 proves the slope for any fixed earlier assignment.

## 2. The triangular path and its only free field parameter

Process the odd moments below p at their own indices, and test for the first nonzero even moment r at 2r. Until then any unknown even factor needs another of at least that index. The first nonzero square is recovered with coefficient 1/(2r). Choose one sign. If no such moment exists, the odd moments suffice. Once r is known, recover any remaining odd moment below 2r+3 and below p in increasing order.

For even j>r use H=r+j+1. When H<p, fit M_H and then test H+1. No later variable can affect either equation. At j=r+2 the second equation after fitting has a nonzero quadratic leading coefficient 1/(2j), giving at most two choices. Thereafter the slope in §1 determines M_j uniquely except when p divides 4j+r+4. Since this positive even number is below 4p, the only case is 2p. For H≥p there is no new odd variable, and the single equation at H has slope −M_r if H=p and −2M_r otherwise. This also explains the singleton case in the statement. All substitutions are legitimate even for artificial probes: unassigned moments can be set to zero.

At the exceptional Q fix one earlier branch and put y=M_Q. If the test at H+1 there fails, discard the branch. Otherwise all p choices continue through it. For the analysis, continue the unique triangular path as polynomials in y, imposing just the odd test at each step with H≥p. The formulas are raw equations and do not require agreement at skipped even tests.

## 3. Degree doubling and the additional even test

For each positive integer b put

    J_b = r+2+b d,    K_b = 2r+4+b d.

Thus J_1=Q, K_b=r+J_b+2, and K_(2b)=2 J_b. Also K_2=2Q<p. The first power of two D with K_D>p consequently satisfies K_D=2J_(D/2)≤2p−2. Use the following degree accounting along the polynomial path:

* A term of positive y-degree b in an even moment of index j requires j≥J_b.
* A term of positive y-degree b in an odd moment of index H requires H≥K_b−1.

Here is an induction proof. The seed y and its fitted odd moment satisfy these bounds. At a later step j set M_j and the new odd variable, if any, temporarily to zero. For a contribution of degree b from two or more positive-degree factors, the indices cost at least K_b, by adding their bounds. Equality requires exactly two even factors at their thresholds. For a single varying odd factor the cost is at least K_b−1. A single varying even factor needs an even companion of index at least r, so its cost is at least K_b−2. At exactly K_b−2 the top-weight pairing rule forbids an unequal pair, and a second copy of the same variable would cost more. Thus a new contribution cannot appear before K_b−1. If j<J_b, then H+1≤K_b−2 by parity. The two linear equations have constant pivots and cannot produce degree b. This proves the bounds, including the case when only the odd test at H is used. The pivot coefficients of M_j and M_H depend only on fixed M_1 and M_r by weight, or one can first fit M_H with M_j zero and use the constant effective slope. 

At j=J_b for b>1, all earlier varying even factors of degree b have index too small and earlier odd factors have index below K_b−1. Hence the equation at K_b−1 with the new entries zero has no term of degree b. In the next equation at K_b the only possible degree-b forcing is exactly two threshold even factors. They must have equal indices by the top-weight rule. Thus for even b the forcing coefficient is exactly

    [y^(b/2)](M_(J_(b/2))) squared, divided by 2 J_(b/2).

For powers of two b from 2 through D/2 we have K_b<p. The forcing is nonzero by induction starting with [y]M_Q=1. Solving divides its negative by the nonzero slope at J_b. In particular M_(J_b) has degree exactly b. At b=D the even equation at K_D is unused. If J_D≤p−1, only the single test at K_D−1≥p was used to determine M_(J_D), so that moment has degree strictly below D. If J_D>p−1 no such variable exists. In either case no fitted odd variable can contribute at this threshold. The same nonzero square therefore survives in the residual at K_D. No larger degree is possible by the bounds. Its D roots at most give D candidates for that adjacent branch, as claimed.

For r=2 the equation 2p=4Q+6 gives p=2Q+3 and K_2=2Q<p<K_4=4Q−8 for even Q≥6. Hence D=4. Also p must be 3 modulo 4. For any r, the exception requires r=2 modulo 4.

## 4. Mixed terms give a cubic

Assume the exceptional branch exists. Let A=[y²] M_(J_2), which is nonzero since K_2<p. If J_3+2≥p, the residual at K_3+1 has degree exactly three, with leading coefficient −2A. Indeed K_3+1=r+J_3+3>p and K_3+1<K_4=2J_2≤2p−2. Here J_2<p follows from K_2<p. No odd moment reaches the cubic threshold. The only possible single cubic even moment would have index J_3 itself and is either absent or determined by the odd test K_3−1≥p with zero cubic forcing. The latter inequality follows from J_3 even and J_3+2≥p. Three positive-degree factors cost at least K_3+r+2. With two such factors an odd one costs at least K_3+r+1 in total. Thus the only cubic contribution at K_3+1 is from M_Q M_(J_2) with coefficient −2. Multiplication by M_1 is ruled out by top-weight pairing, and higher degrees require at least K_4−1>K_3+1 (the index hypothesis implies d>2, as p=2Q+r/2+2). This gives at most three roots per adjacent choice.

In particular take r=2. Here Q≥8 because Q=6 gives 15. For Q≥10 the index hypothesis holds. At Q=8, p=19, J_1=8, J_2=12, J_3=16 and K_3=20. The cubic at 21 is used to fit M_18. At 22 it survives as follows.

* No odd moment can contain a cubic, and M_16 has degree at most two by the odd test at 19. A single cubic factor M_18 needs an even partner. Only M_2 can contribute, since M_4 M_18 is excluded by top pairing. Two varying factors producing a cubic cost at least 20, and at 22 the higher pairs (8,14) and (10,12) cannot contribute by top pairing. Three varying factors cost at least 24. A fourth degree cannot enter before 23.
* For the two products M_8 M_12 and M_2 M_18 the coefficients at 21 are both −2. At 22 they are 13−2M_1 and 4−2M_1 respectively. To certify the latter, the spare weight is two. A factor M_2 breaks parity and M_1² violates top pairing. Thus each coefficient depends at most affinely on M_1. No higher powers of either tested variable can contaminate the mixed finite difference (for M_2² M_18 use parity). In nineteen.py the mixed forward differences at zero, using 0 and 1 for each coordinate, evaluate to (13,4) at M_1=0 and (11,2) at M_1=1. These are exact sums of signed minors of the particle remainder matrix, cross-checked by Pfaffians. Changing the tag by a multiple of 19 only adds a multiple of B_3 at index 22, independent of both products.
* Put U=M_2 [y³] M_18. Fitting 21 gives −2A−2U=0. Thus the cubic at 22 is (13−2M_1)A+(4−2M_1)U=9A≠0. This completes the six-candidate bound for nonzero second moment.

## 5. Why the unused observations matter

The 38 rows of charges.txt give actual packed cores of the same area 10108 for p=19. Their residues are distinct even up to negative reversal, with M_2=1. All agree at 0 through 19 and 21. Thus the 2p list size is attained if one keeps only these triangular tests. Within this example the largest class on all indices through 20, 21, 22, 23 has respectively 4, 4, 2, 1 members. This is an obstruction to a sparse test only. It gives no counterexample to full reconstruction.

Run bash replay.sh from this directory with Lean 4.33.1, the corresponding Mathlib in LEAN_PATH, Python 3.10+ and g++ available. See replay.log. Fiber.lean and Degree.lean check the conditional list arithmetic, degree and root bounds, the cubic index and final field cancellation. The partition identities, degree accounting and exhaustiveness of the reconstruction are paper arguments. No claim of an official H2 proof is made.

The C++ evaluator uses the minor summation formula with the skew matrix of ones above the diagonal, whose even principal Pfaffians are one. The low columns are the identity and the high columns are weighted remainder columns. After truncation only the last K low rows (rounded up to even) can participate in a replacement. The omitted identity block can be chosen even by padding the bead list. The source caps p at 101. The independent Python routine enumerates the minors directly. In powers.py and mixed.py the output columns are p, r, Q, test index, predicted degree, predicted leading coefficient, finite difference estimate, number of samples. Rows with fewer than p samples are spot checks only. The decoder tests are seeded samples, not proofs of injectivity. The saved 38 rows suffice to verify the collision. The optional scripts common.py and early.py concern their construction.
