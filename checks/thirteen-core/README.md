# Sharp 13-core first-digit recovery for MO 444983

Research draft 0.3.0-dev, 14 December 2026, @qtyan0721 assisted by Codex (GPT-6). Unrefereed computer-assisted result. See also the [all-prime logarithm lemma](General.md).

**Claim.** Write B for the normalized corner counts of the [11-core note](../eleven-core/README.md), m for the 13-core size. Then m modulo 169 and B_0 through B_26 modulo 13 determine the charge vector modulo 13 up to negative reversal. Index 26 is necessary even given m exactly. With all observations, the [higher-digit argument](../seven-core/README.md) then gives the full 13-core up to transposition. The latter step depends on the earlier paper proof. This does not recover arbitrary quotients.

## Reduction and coverage

Apply sections 1–2 of the 11-core note with p=13, centered residues −6 to 6, and interpolation through 24. In the short precision proof only the change at weight 26 needs checking. The ratio starts with 1+aX^(−26), by Frobenius and the common area tag. The weight-26 single lowerings to the empty partition cancel under transposition, since the 25 intervening positions have opposite parity of occupation after reflection and complementation. This justifies arbitrary lifts at each tag. The particle determinant also makes the last nonzero index equal to m.

For each k≤24, the full interpolation check at all partitions of size at most k certifies B_k, using 7338 points at degree 24. The rational logarithm calculation checks all denominators, independently of General.md. The only exception is T_13/13. After subtracting m/13 use

    Σ ((s^13−s)/13) C_s + 7 Σ_(i=1)^11 M_i M_(12−i)

in F_13, with centered s, charges C and moments M. Positive moment indices reduce periodically with period 12. Inversion is C_s=−Σ_(i=1)^12 M_i s^(12−i). Write F_k for the resulting comparison polynomials.

The first five equations determine M_1,M_3,M_5 and M_2². Align M_2 by transposition. The polynomial dependence tests are in easy.py.

* For nonzero common M_2 and common M_4, recover M_7 at 7. At 9 and 10 solve for M_2 M_6 and M_9 with rows (11,3),(8,8). At 11 and 12 solve for M_2 M_8 and M_11 with rows (11,6),(3,7). Both determinants are units. At 13 and 15 recover M_10 and M_12 with coefficients −M_2 and −2 M_2.
* For M_2=0 recover M_7, M_4², M_9 in order, aligning M_4. If M_4 is nonzero and M_6 differs, use branch II below. Otherwise M_11 is known from F_11. Take the first nonzero even moment at index r≥4, using F_(2r) to recover its square successively when all lower even moments vanish. Choose its sign. If r=4, M_6 already agrees. For each still unknown even index t>r recover M_t at k=r+t+1 with coefficient −2 M_r, except −M_r at 13. If every square vanishes, there is no sign choice to make.

## Remaining pairs

Write the moment lists as mean ± z times direction. By simultaneous transposition and pair exchange, x and z independently range from 1 through 6. All other free variables range over the whole field.

    I    mean (n,x,a,b,c,xd,e,xf,g,xh,l,xo)
         direction (0,0,0,1,0,u,v,w,y,j,q0,t0)
    II   mean (n,0,a,x,c,d,e,f,g,h,l,o)
         direction (0,0,0,0,0,1,0,u,0,w,v,j)

Here xd, xf, xh, xo are products. Dividing the equation differences by 2z, the following successive pivots are verified by polynomial factorization in solve.py and scan.py. Each coefficient is either a nonzero constant or a nonzero constant times x.

|Branch|Degrees|Eliminated variables|Free variables|
|---|---|---|---|
|I|7–17 and 19|v,b,y,u,q0,w,j,f,t0,h,o,l|n,x,a,c,d,e,g,z|
|II|11–15,17–20,22|v,d,u,a,f,h,j,o,g,l|n,x,c,e,w,z|

The remaining tests in I at degrees 18,20,21,22,23,24 reduce 173765124 tuples to 13359281, 1026945, 78667, 6080, 466 and 39. In II degrees 16,21,23,24 reduce 1028196 tuples to 73008, 5616, 438 and 37. The code splits monomials into two blocks for matrix evaluation. Integer dot products are bounded by 144 times the inner dimension, explicitly checked. All survivors are substituted back into the original comparison equations.

For each of the 76 pairs compare the thirteen possible area tags modulo 169. Transfer multiples of 13 between adjacent runners to realize the tag. The falling-factorial determinant calculation in minors.py separates 962 comparisons at 25 and 26 at 26. The example in witness.log has exact size 1796 on both sides. Integer Newton interpolation independently confirms the common prefix through 25 and values 12 and 2 modulo 13 at index 26. Thus the prefix threshold is sharp for these data.

For equal deletion sequences, orient to match the content sum X and let Z be the difference of third content sums. As T_2=2X and T_4=4 times the third content sum plus X, first-digit recovery forces **13 to divide XZ**. When X is a unit, the first digit fixes the sign. This consequence uses no higher-digit argument.

Run bash replay.sh in a fresh working directory containing these sources with Python 3.12, NumPy, SymPy and the previous Lean 4.33.1 Mathlib environment. run.py generates its own temporary coefficient cache L. Assertions must be enabled. Only the Wilson factorial identity in Prime.lean is formally checked here. Polynomial interpolation, enumeration, and determinant comparisons are separate exact computations. The full Left to Solve target has not been established.
