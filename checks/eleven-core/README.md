# The 11-core from corner counts, with a sharp first-digit test

14 December 2026 · research draft 0.2.9-dev · @qtyan0721, assisted by Codex (GPT-6).
Unrefereed computer-assisted partial result for [MO 444983](https://mathoverflow.net/questions/444983).
This combines the project's shifted power-sum and prime-core methods, including the earlier Sol exploration and the parallel [seven-runner calculation](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/ab73c5cf36e7d8f1545c1f0134f9671c96a31e7e/checks/hook-residues). No priority claim.

## Statement and scope

For a partition of size N let g_j count ordered j-step sequences of legal single-corner deletions. Put

    B_k = N! g_(N−k) / ((N−k)! g_N) for 0 ≤ k ≤ N, and 0 for k > N.

Use p=11. Pad to h=pR rows, placing beads at λ_i+h−i. Write C_s for the number of beads on runner s+5 minus R, for −5 ≤ s ≤ 5. These integer charges sum to zero and are independent of padding. Packing each runner from its bottom produces the p-core, of size

    m = Σ s C_s + (p/2) Σ C_s².

Transposition changes C_s to −C_(−s) by reflection and complementation.

**Theorem A, computer-assisted.** The data m modulo 121 and B_0 through B_23 modulo 11 determine C modulo 11 up to transposition, with no size bound. The index 23 is optimal even if the exact core size is given. This theorem concerns the first digit of the charges.

**Corollary B, also using the earlier paper argument.** All B_k modulo 11 determine the entire 11-core up to transposition. Indeed the last nonzero observation gives m, and after orienting the first digits the antisymmetric parts agree modulo 11. Apply criterion 1 of the [preceding note](../seven-core/README.md), sections 2–5. That lifting argument uses exterior operators and has not been formalized in full. No result here settles reconstruction from the remaining quotients.

## 1. Reducing to packed beads and explaining the last two digits of the size

For f_j(X) the falling factorial and X_i the bead positions, B_k is the sum, over partitions ν of k of length at most h, of

    det[f_(ν_j+h−j)(X_i)] / det[f_(h−j)(X_i)].

For the determinant proof see [section 1](../seven-core/README.md). Each quotient is integral: it is the determinant of the remainders of the numerator columns modulo the monic particle polynomial, in the denominator basis. Modulo p that polynomial depends only on runner counts, hence B is unchanged by packing. At packed size m, B_m is the product of differences between a bead and a smaller unoccupied position, none divisible by p. Larger observations vanish on the core. It suffices to prove A for packed diagrams.

For clarity the short precision used here has a direct proof. Suppose C and D agree modulo 11 and their areas agree modulo 121. Write D−C=11V. The area formula gives Σ s V_s=0 modulo 11. For a common sufficiently large h, the ratio of particle polynomials P_C/P_D at infinity is

    ∏(1−(s+5)/X)^(−11V_s) = 1 + a X^(−22) + O(X^(−33))  modulo 11

by Frobenius, the zero total and the first moment condition. To compute a determinant for D using the C functional, multiply each numerator column by this ratio and take its polynomial part. This sends multiples of P_D to multiples of P_C and acts by a triangular matrix with diagonal 1 on degrees below h. Through weight 23 the only possible change is one lowering f_j to a f_(j−22): the next coefficient at degree j−23 is zero because the linear subleading coefficients −j(j−1)/2 and −(j−22)(j−23)/2 agree modulo 11. Negative indices are discarded; a lowering beyond the input weight cannot yield distinct nonnegative indices.

In the sum over all inputs of weight 22 or 23 the signed single lowerings cancel. In coordinates j−h, complete each occupancy by filling the negative tail. Reflect and complement at −1/2. This transposes the input and takes a legal downward move of length 22 to a legal downward move of the same length. The number of occupied positions strictly between its ends changes from r to 21−r, reversing the wedge sign. The output has weight 0 or 1, hence is fixed by transposition. Taking h>46 removes all lower-boundary issues. Thus all B through 23 agree. This argument lets us compare any convenient lift at each tag m mod 121.

## 2. Exact interpolation, followed by the formal logarithm

Use shifted power sums

    T_j = Σ_i [(λ_i−i+1/2)^j − (−i+1/2)^j].

The determinant quotients are symmetric polynomials of degree at most k after division by the Vandermonde. Over the rationals they are polynomials in T_j of weighted degree at most k (weight j). For h≥k, evaluation on all partitions of size at most k is injective: the analogous quotient functions for all ν of size at most k give a triangular matrix, zero unless ν is contained in λ, and nonzero on the diagonal. Their number equals the number of allowed power-sum monomials. The evaluations and T_j on these points are stable under zero padding.

The program shift.py supplies candidate coefficients. Regardless of how the candidates were obtained, interpolate.py checks the full interpolation set, with exact integers, for each k≤20. The prescribed values are zero below k and k!/g_k at size k, using an independent corner recursion. There are 2714 interpolation points at k=20. This is a polynomial identity certificate.

Write L_k for the coefficient of t^k in log(Σ B_j t^j). The recursion k B_k = Σ_(i=1)^k i L_i B_(k−i) computes it over the rationals. Equality of the B residues implies equality of the L coefficients in differences modulo 11: the quotient series is 1+11U through the relevant precision, so each term of its logarithm lies in 11 times the 11-local integers. The individual L_k need not all be integral. The code checks that the only nonintegral monomial through 20 is T_11/11 at degree 11.

For packed diagrams let M_i=Σ_s s^i C_s over the field. Then T_i reduces to M_i, periodic in positive degrees with period 10. Also T_11 ≡ Σ s^11 C_s modulo 121, since changing a half-integer bead coordinate by a multiple of 11 preserves its eleventh power modulo 121. After dropping the common m/11 in comparisons, replace T_11/11 by

    Σ_s ((s^11−s)/11) C_s + (1/2) Σ_(i=1)^9 M_i M_(10−i).

Here the first sum uses centered integer representatives before division. The second follows from the area formula and −Σ C_s² = Σ M_i M_(10−i), including i=0,10 with zero contributions. Inversion is C_s=−Σ_(i=1)^10 M_i s^(10−i), also at zero with 0^0=1. Both identities follow from the finite-field kernel Σ_(i=0)^10 y^i s^(10−i), equal to one off diagonal and zero on it. Eleven.lean verifies these identities for general primes.

## 3. All branches of the elimination

Denote the reduced comparison polynomials by F_k. The first moment n is the area modulo 11. F_3, F_4 and F_5 successively determine M_3, M_2² and M_5. Transposing if necessary, align M_2=x.

* If x=0, F_7, F_8, F_9 determine M_7, M_4², M_9. With the odd moments known, take the first nonzero even moment of index l≥4. In ascending order F_(2l) determines its square if all lower even moments vanish. Choose the sign once. For even t>l, F_(l+t+1) then determines M_t linearly, with coefficient −2 M_l except at index 11 where it is −M_l. If all squares vanish both even parts vanish.
* If x is nonzero and M_4 agrees, F_7 determines M_7. F_9 and F_10 have matrix ((9,5),(5,6)) on (x M_6,M_9), with determinant 7 modulo 11. Thus a degree-nine cancellation cannot persist. F_11 and F_13 give M_8 and M_10 with coefficients −x and −2x. The code checks each dependence, including absence of any later variables.
* Otherwise simultaneously transpose both diagrams and exchange their order as needed. In the field, write their moment lists as M ± zD, with

      M = (n,x,a,b,c,d,e,f,g,h)
      D = (0,0,0,1,0,u,v,w,y,j),    x,z in {1,2,3,4,5}.

  After division of each difference by 2z the following linear pivots occur. Each row uses all previous substitutions.

|k|solved variable|coefficient|
|---|---|---|
|7|v|8|
|8|b|3|
|9|y|5|
|10|u|3x|
|11|d|10|
|12|c|10x|
|13|f|9|
|14|e|x|
|15|h|9|
|17|g|10x|

The implementation verifies each identity as a polynomial factorization, with no division by a parameter allowed to vanish. The six free variables (n,x,a,w,j,z) give 11^4·5²=366025 tuples. The tests at 16, 18, 19, 20 retain 32967, 3031, 295, 28 respectively. All 28 are substituted back into all twenty equations.

## 4. Final determinants and optimality

For each pair from inversion, there are eleven possible common area tags modulo 121. To reach a prescribed tag, transfer a multiple of 11 from the first runner to the next. Each transfer of 11 increases the area by 11 modulo 121. Section 1 proves that nothing is missed. For each lift, minors.py builds the particle polynomial by successive linear factors in the falling-factorial basis. Multiplication by X−r on f_j gives f_(j+1)+(j−r) f_j. It reduces all high columns by that polynomial and expands along the unchanged unit columns. This gives the determinant sum without dividing by a possibly zero Vandermonde in the field. Of 308 comparisons, 297 first differ at 21 and 11 at 23. This finishes A.

Two actual charges, in centered order, are

    (2,1,2,−4,2,−2,−2,−10,1,2,8)
    (4,2,−2,−2,−12,4,2,2,2,2,−2).

Both have area 1148. They are distinct modulo 11 even up to transposition. Their common observations through 22 modulo 11 are

    1 4 1 9 5 4 1 4 4 3 1 9 1 6 7 8 3 6 6 5 4 4 1

and B_23 is 1 versus 6 modulo 11. witness.py also recomputes the values over the integers using Newton divided differences at distinct actual beads. This is a sharpness example for the specified data only, not a counterexample to the original problem.

## 5. Consequences for actual deletion equality

For two diagrams of the same size with identical deletion sequences, let X denote their common content sum (orient the two diagrams so these agree), and let Z be the difference of their third content sums. Existence of this orientation follows from the first four rational observations: T_1 and T_3 agree, and the coefficient of T_2² in L_4 is 1/4. Telescoping along rows gives T_2=2X and T_4=4Σ content³+X. Thus **11 divides XZ**. Indeed if X is a unit the sign of T_2 is fixed modulo 11, and A forces T_4 to agree. This conclusion needs no restriction on the number of unmatched radii and uses A without the full higher-digit lift.

Here is a separate **conditional** application incorporating the parallel hook study. Assume XZ is nonzero, 64·27·7·5^9 divides XZ, the multiset of odd hooks agrees, and the total hook power sum differences at degrees 2,4,6 are 0,0,±104XZ respectively. These are explicit hypotheses; in particular the strong 5-adic bound in the earlier work had extra hypotheses. Assume also equality of all deletion counts at equal size. Then the total size w of the two components of the 2-quotient must be **at least 78**.

Indeed halving the even hooks gives exactly the combined hooks of the two quotient components by reading bead-vacancy pairs on each parity runner. Their second and fourth power sums agree, while their sixth sums differ in absolute value by 13|XZ|/8 ≥ 422296875000. Their products agree by the hook formula and odd-hook equality, so sums of prime valuations agree. The numbers divisible by each odd prime q agree by equality of the q-core sizes, since the number of q-divisible hooks is (N−m_q)/q.

For q=5,7,11 the combined hooks also agree in counts in each residue class folded by sign. To see this for the original diagrams, slide a bead down by q to a vacancy. Hooks with the other endpoint outside the interval retain their residues when affected. The end-to-end hook disappears and each interior position loses one hook of residue up to sign equal to its distance from the lower endpoint, whether occupied or vacant. Thus the folded change depends only on q. The packed cores agree up to transposition by the earlier results and B, and the numbers of slides agree. Remove the common odd hooks and divide by 2, a unit. This folded-count part uses the higher-digit lifting argument.

In ascending order the ith combined hook is at most i, by listing cells with cells to their right and below already listed, then sorting their hook lengths. Subtract from 10000 times the sixth power a fixed integral combination of the equal statistics above. bound.py verifies that for w≤77 the sum of the ranges of this residual on [1,i] is at most 4038676282324750, smaller than 4222968750000000. This proves the conditional claim. The integer coefficients were found by linear programming. No numerical optimizer is required to verify them.

## Reproduction

Run bash replay.sh with Lean 4.33.1, Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474 on LEAN_PATH, Python 3.12, NumPy and SymPy. The replay log includes versions and axiom output. Python assertions must be enabled. The Lean file covers field inversion, injectivity, the area convolution, the two-equation obstruction at 9–10 and the final content inference. The determinant argument, interpolation, finite elimination and general lifting are not Lean-certified as a whole. This is a research contribution, not a checked solution of the full Left to Solve target.
