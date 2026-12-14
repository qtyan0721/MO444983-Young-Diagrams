# A prime sieve for reconstructing Young diagrams from corner counts

14 December 2026 · research draft 0.3.2-dev · unrefereed. Project and research direction by @qtyan0721, mathematical development and code with Codex (GPT-6). [MO 444983](https://mathoverflow.net/questions/444983) remains open here. This draft builds on the project's earlier algebra. Part of the argument was motivated by the parallel [adjacent-pair analysis](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/31bcadaedd7e1fe0e85d9a066c1dc4c179233027/checks/adjacent) and the earlier uniform-partition spectrum notes.

Let g_j count ordered legal j-step single-corner removals from a partition of n. Put B_k=(n)_{falling k} g_{n-k}/g_n for 0≤k≤n and zero thereafter. The [project certificate](https://github.com/qtyan0721/MO444983-Young-Diagrams/blob/v0.1.0/CERTIFICATE.md) explains the link to extension counts. We use the following conclusions of prior notes as inputs, with details below. The claims are paper results conditional on the validity of that algebra.

**Main claim.** Fix any 0 < b < 1/50. There exist positive C and c such that for every sufficiently large n and a uniformly random partition of n, the probability that some partition of n other than itself or its transpose agrees on
     
    B_0,...,B_K,     K = ceil(C n^(1/4) sqrt(log n)),

is at most exp(−c n^b log n). Only the sampled partition is random. The other partition is arbitrary. These observations use the *end* of the deletion sequence. We make no claim that the first K extension counts suffice. Even this exceptional proportion times the partition number need not tend to zero.

**Local claim.** For an odd prime p, fix the first moment and let r be the first positive even index with nonzero charge moment mod p. If p≥3r+22 then, among such first-digit vectors, a proportion at most 2/p³ can have another vector up to transposition with the same core area tag mod p² and the same B through 2p−2 modulo p. An adversarial common tag is allowed. In the absence of a resonance the bound is 1/p³. This counts vectors uniformly in the finite field, without partition weights. There is a separate tag-free one-coordinate assertion in §2 used in the main claim.

## 1. Polynomial input and the step straddling p

Set T_i=Σ_l ((λ_l−l+1/2)^i−(−l+1/2)^i), L_k=[z^k] log Σ B_i z^i. Work first over Q. Give T_i weight i. The determinant formula and the Schur top term give weight at most k, invariance under changing the signs of even moments, and top weight

    [z^k] ( Σ_(i odd) T_i z^i/i + Σ_i T_i² z^(2i)/(2i) ).

See [degree doubling §1](../degree-doubling/README.md) and [the earlier determinant argument](../eleven-core/README.md). For distinct positive even i<j and H=i+j+1, the coefficient of T_i T_j in L_H is −2. The logarithm does not change that coefficient by parity and weight. For j≥i+4 with all earlier even moments below i zero, fitting T_H to keep L_H fixed makes the slope of L_(H+1) in T_j equal to

    S(i,j) T_i,     S(i,j)=−i(4j+i+4)/2.                     (1)

This is the [cycle calculation, equation (1)](https://github.com/qtyan0721/MO444983-Young-Diagrams/tree/79383784cafe89847785635342265cce05f3ed23/checks/odd-list) or the [rational version](https://github.com/qtyan0721/MO444983-Young-Diagrams/blob/v0.1.0/notes/Characters.md). The fitted difference is unchanged on taking logarithms since all lower observations agree. More explicitly write C(i,j) for the coefficient of T_i T_j in L_(H+1), and h_H for that of T_H. These are constants, since extra weight one with either term is excluded by the top formula. Parity excludes an extra even factor of weight two, and a factor T_1² is also excluded at top weight. Thus

    C(i,j)+2H h_H = S(i,j).                                  (2)

One may also obtain this rational identity by (1) modulo arbitrarily large auxiliary primes, probing T_i=1 and T_j=0,1 and fitting T_H. At j=i+2 the fitted equation is quadratic with leading coefficient 1/(2j) by the same top formula.

Modulo p, T_i becomes M_i=Σ_s c_s s^i with s the centered runner from −(p−1)/2 to (p−1)/2 and c_s the bead count on runner s+(p−1)/2 minus the mean, after padding to a multiple of p rows. The equality follows by subtracting the empty diagram. M_0=0, M_1=n mod p. The coordinates M_1 through M_(p−1) freely parametrize zero-sum charge residues by Vandermonde, and positive indices repeat with period p−1. Transposition negates even moments and preserves odd ones.

By the [single-denominator lemma](../thirteen-core/General.md) the polynomials L_k for k≤2p−2 and k≠p are p-integral. They can also be read from the B residues by kL_k=[z^k] zB'/B. Terms containing an index ≥p lose at least p−1 weight on reduction, so they cannot change the coefficients of weight ≥k−2 considered here for p≥5.

Suppose i=r and j=p−r−1≥r+4. At H=p omit L_p altogether. In L_(p+1) the slope in M_j is **3r² M_r/2**. Indeed h_p is p-integral by the lemma and (2) gives C(r,j)=S(r,j) modulo p. No other terms with M_j survive by the weight and parity restrictions. This is why the core area tag will be unnecessary for the main claim.

## 2. The last even coordinate

Take p≥2r+9. Fix M_1 and the orientation of M_r. Suppose the observations coincide and the even moments below r vanish on both sides. The value of r and M_r² can themselves be read successively by the diagonal term at 2r and the odd linear terms below it. In detail, at each trial i≤r the unassigned even factors cost at least 2i together. Odd moments below 2i enter at their own indices with slope 1/j. The test at 2i then has only M_i²/(2i) left. Continue to obtain the odd moments below 2r+3.

For j=r+2,r+4,...,p−1 set H=r+j+1. Compare two vectors by writing the second as the first plus increments δ. For H<p fit the odd moment at H and test H+1. The first even choice q₀=r+2 has at most one alternative to its known value. For later j the fitted equation is linear by (1), with at most one singular index

    Q even,   Q≥r+4,   r+Q+1<p,   4Q+r+4=2p.                (3)

At H=p use §1. At H>p fit just the test H, with slope −2M_r. At each step later variables are absent by weight, top pairing and parity. Thus, after fixing the adjacent choice and, if present, δ_Q, all other increments are forced. If (3) is absent, any distinct partner must have δ_q≠0 for q=r+2. In particular (3) is absent when p is not congruent to r/2+2 modulo 4.

**Graph assertion.** When (3) is absent, fix all moments except x=M_(p−1). At most one x can admit such a partner, using L_k through p+r+2 with k≠p, without the tag. Indeed all increments before the final even pivot are independent of x. In that pivot at p+r the coefficient −2M_r is common to both vectors, so the increment u=δ_(p−1) is independent of x as well. At index p+r+2 the only surviving dependence on x in the difference is

    −2 (M_q+δ_q)(x+u) + 2 M_q x + constant.

A term using x requires an even companion. A companion of index r permits only additional weight at most three, where all allowed factors are common (an extra even factor alone violates parity). Index q allows just the displayed coefficient, with T_1 at top weight excluded. A square of x costs too much. The slope −2δ_q is nonzero. This proves the assertion. A test can fail earlier, so the possible value need not actually work.

## 3. Stronger single-prime count

Assume p≥3r+22. For this section also require equality of the tag m mod p² within each pair, m being the packed core size. We use B_p only in one boundary case. The [formula in §1 of the preceding note](../degree-doubling/README.md) gives B_p as an integral polynomial part evaluated on the moments, plus

    (m−m^p)/p + Σ_s ((s^p−s)/p)c_s + (1/2)Σ_(i=1)^(p−2) M_i M_(p−1−i).

The tag term cancels in each difference. The linear part has only odd moments. Hence at i+j=p−1 for distinct even indices the mixed coefficient is −1 instead of −2.

Consider two collision pairs with the same choice of adjacent branch and the same δ_Q if applicable. Let q be the first nonzero even increment, either r+2 or Q. The adjacent alternative depends just on the common low data by the quadratic step. Omit from the first vector the coordinates at

    t=p−5, p−3, p−1.

If there is a Q, also omit t=Q−2 when q=r+2, or t=p−7 when q=Q. These omissions depend only on the branch type. Here Q≥r+8 if present. Suppose the two first vectors agree off the omitted coordinates. Let t be the first omitted index at which they differ and z the nonzero change there. In all cases t≥q+4. Put H=q+t+1 and j=q+t−r.

Here is the comparison in detail. Up to index H−1 the increments forced by the triangular path are unchanged. Indeed in the difference of the two observation differences, a change of a baseline variable at t or later must meet a nonzero increment, first possible at q (odd increments start at r+q+1). Their cost is at least t+q, and equality is forbidden by top pairing. Thus each earlier nonsingular pivot gives the same increment, while the two branch parameters are fixed. This argument proceeds by induction, inserting equal trial increments in the two pairs before solving each pivot. At H and H+1 the mixed term from the baseline change is proportional to Z=z δ_q. A later changed coordinate costs at least H+1 together with q and the top unequal pair is absent. Odd increments cost too much. At H+1 an extra T_1² is excluded by top weight, and one extra M_2 by parity. The only other possible new terms come from the change in the fitted increment at j and, below p, at H. These multiply common leading coefficients, since an even partner for j costs at least r and a partner r+2 would be a forbidden top pair. These bounds also exclude cross effects involving the changed baseline and a newly fitted increment.

* If j>p−1 then H>p and −2Z=0 is impossible.
* At t=Q−2 for q=r+2 we have j=Q and H<p. Fitting the odd moment leaves S(q,t)Z=3qZ, since S(r,Q)=0. This is impossible.
* The remaining cases are q=r+2 with t=p−5 or p−3. Here H≥p. Write U=M_r times the change of δ_j. At H the relation is Z+U=0, using B_p when H=p and L_H otherwise. At H+1 it is C(q,t)Z+C(r,j)U=0. By (2) their coefficient difference is

      (q−r)(3(q+r)−4(q+t)−4)/2,

  respectively 2r+14 and 2r+6 modulo p. Neither vanishes in the stated range.

Consequently the retained coordinates and branch label determine the vector. Without Q there is one possible nontrivial branch and three omitted coordinates. With Q there are at most p adjacent alternatives labelled by δ_Q and p−1 nonadjacent ones, each omitting four coordinates. The counts relative to all first vectors in the stratum are at most p^(−3) and (2p−1)p^(−4) respectively. The argument fixes the first moment and any nonzero value of M_r. It allows a different common tag for each pair. This proves the local claim. In particular for p≥41 the total fraction at fixed M_1 is ≤3/p³, since M_2=M_4=M_6=0 has proportion p^(−3). No statement about the distribution of actual partitions follows from this count alone.

## 4. Isolating many primes with short integer polynomials

In the rest of the proof b is the exponent in the main claim. Put T=floor(n^b), W=floor(sqrt n). Choose a fixed small e>0 with b(25+14e)<1/2. Set P=T^(3+2e), A=ceil(T^(1+e)). Choose T different primes in [P,2P] in either prescribed odd class modulo 4. There are enough by the [prime number theorem in arithmetic progressions](https://personal.science.psu.edu/rcv4/568s20/568chapter11.pdf). Put d=Σ_p(p−1). Choose a fixed ρ strictly between (2+e)/(1+e) and 2, and N=ceil(ρd).

Consider polynomials of degree <N with coefficients in {0,...,A}. For every p record the p sums of coefficients grouped by exponent modulo p. Each sum is O(TA), so the number of records is at most (C T A)^(d+T). The number of inputs (A+1)^N exceeds this for large T by the choice of ρ. Subtracting two gives a nonzero integer polynomial F of height ≤A divisible by X^p−1 for all p in the family.

For at least c₀T of the primes the factor Φ_p=1+X+...+X^(p−1) occurs exactly once, for some c₀>0. Indeed the sum of p−1 over these primes is at least 2d−deg F. Keep this subfamily I. For each p in I define

    D_p = F/Φ_p = (1−X) F/(1−X^p).

This has integer coefficients. It is divisible by X^l−1 for every other prime l in I. By the geometric series its height is O(TA), its coefficient 1-norm is O(T² P A), and the absolute sum in each residue class modulo p is O(T² A)=o(P). Its reduction modulo (p,X^p−1) is nonzero: otherwise the small sums vanish as integers, giving another Φ_p factor. These short polynomials isolate a prime without taking a product of T difference operators with exponentially large coefficients.

## 5. A joint Fourier estimate

Index independent bits η_i, i in Z, by x_i=i+1/2, with occupancy probability 1/(1+exp(βx_i)), β=π/sqrt(6n). Subtract v_i=1 for i<0 and 0 otherwise. Almost surely there are finitely many changes. Work for now without conditioning. For every p in I record the vector

    V_p = ( Σ_i (η_i−v_i) x_i^j mod p )_(2≤j≤p−1).

Call its last coordinate X_p. The joint law is within exp(−Ω(TP log P)) in total variation of the law obtained by keeping **all** other coordinates jointly as they are and replacing only the X_p by mutually independent uniforms independent of those coordinates.

To see this, a character of the joint vector involving a last coordinate has bit phases

    θ_i = Σ_(l in I) f_l(i)/l   in R/Z,

where f_l is an F_l polynomial of degree at most l−1, interpreted by integer representatives. For some p its degree is exactly p−1, since the shift by 1/2 preserves the leading term. Apply D_p in the forward shift to the phase sequence. The surviving phase is g(i)/p with g a nonzero function of period p. Indeed Σ_(i mod p) f_p(i) is minus its leading coefficient, nonzero. In F_p[X]/(X^p−1) the sequence polynomial of f_p is a unit: its p-th power is the p-th power of its sum of coefficients, by Frobenius. Cyclic convolution by the nonzero residue of D_p (reversing exponents for forward shifts) therefore cannot vanish.

Write || || for distance to the nearest integer. Since N=o(W), on the first W−N nonnegative indices the squared distances after this filter sum to at least c W/P³, by periodicity. By the triangle inequality and Cauchy–Schwarz they sum to at most the square of the coefficient 1-norm times the original energy. Thus

    Σ_(0≤i<W) ||θ_i||² ≥ c W/(T⁴ P⁵ A²).

Each Bernoulli factor on this interval has modulus ≤exp(−c ||θ_i||²), by squaring the modulus and using that the success probabilities stay in a compact subinterval of (0,1). Vacuum subtraction only affects the phase. The Fourier coefficients involving a last coordinate are bounded by exp(−c W/(T⁴ P⁵ A²)). The other Fourier coefficients are unchanged under replacement. The logarithm of the number of characters is O(TP log P), whereas W/(T⁵ P⁶ A² log P) tends to infinity by b(25+14e)<1/2. Fourier inversion and the triangle inequality give the asserted estimate. We have not assumed independence of low moments across primes.

For a single such prime the whole V_p is within exp(−Ω(W/P³)) of uniform. Every nontrivial character gives a nonzero polynomial of degree ≤p−1, nonzero at least once per period. Apply the same energy argument without a filter and absorb O(P log P) in the exponent.

## 6. The adjacent obstruction is rare

Conditioning on Σ(η_i−v_i)=0 and Σ x_i(η_i−v_i)=n gives precisely uniform partitions of n. In fact listing occupied positions downwards gives λ_i−i+1/2, and the weight of each configuration in this event is exp(−βn) times the vacuum probability. The event has probability

    p(n) exp(−βn) ∏_(j≥0) (1+exp(−β(j+1/2)))^(−2) ≍ 1/n,

by [Hardy and Ramanujan](https://ncatlab.org/nlab/files/HardyRamanujanAsymptoticFormulae.pdf) and the integral of log(1+exp(−x)) on the positive half-line, π²/12, with O(1) sum error by monotonicity. Here p(n) is the partition number. Hence upper bounds for unconditional bad events may simply be multiplied by O(n).

Choose R=floor(δT) with δ>0 sufficiently small. The probability that the first floor(R/2) positive even T_j all vanish as rational numbers is at most exp(−Ω(T log n)), by the single-prime estimate and conditioning. Otherwise let r≤R be the first nonzero even index. By the rational triangular argument in §§1–2, a partner with the same B through K has the same first index and can be oriented to agree on T_r. We claim that the probability that such a partner can differ at q=r+2 is at most exp(−Ω(T log n)).

For each r take the prime family of §4 with class avoiding (3). Take I of size at least c₀T. For an adjacent disagreement the number

    (2^r T_r) · (2^q ΔT_q)

is a nonzero integer of absolute value ≤(4n)^(2r+6), since there are at most 2n changed positions per diagram with |x|≤n. Hence it has at most (2r+6) log(4n)/log P distinct prime divisors in I. Take δ small enough depending on b,e,ρ so this is less than half of |I| for large n. At every other prime in I we must be on the graph of §2: M_r≠0, the adjacent difference is nonzero, and K≥p+r+2. Here we fix M_1=n mod p and use M_0=0 when defining the graph on the unconditional coordinates. A partial graph may be completed arbitrarily to a function.

Under the replacement law of §5, after fixing the entire lower array, the probability of meeting at least half the graphs is at most 2^|I| P^(−|I|/2). The same bound plus the total variation error applies before conditioning. Conditioning and taking the union over r≤R preserves exp(−Ω(T log n)). The exceptional primes may depend on the partner. The bound was on a necessary event for the sampled diagram alone, so no factor counting possible partners is needed.

Outside these exceptional sets, orient any partner to agree on T_r. Now T_(r+2) agrees. Over Q the factors in (1) never vanish. Iterating the fitted equations for H+1≤K shows that all moments through M=K−r−2 agree. The odd moments below 2r+3 were already determined, and all subsequent odd moments needed here occur at the successive H. The zeroth moment is zero in both diagrams.

## 7. From moment agreement to the whole shape

We include the tail argument because discarding a single long row with a polynomial probability bound would destroy the claimed rate. Put U=C₁ sqrt(n) log n with C₁ sufficiently large. The expected number of changed sites beyond |x|>U in the unconditioned model is O(n^(−4)) by the geometric tail. Independence and the factorial moment bound show that at least T such sites occur with probability ≤(O(n^(−4)))^T/T!. This is still exp(−Ω(T log n)) after conditioning.

Suppose the input has at most T changed sites beyond U. The odd moments sum positive powers of the absolute radii of changed sites. Write E for the distinct input radii beyond U. For m=ceil(20(T+1) log n), use the nonnegative test on positive radii

    x^(2m+1) ∏_(a in E) (x²−a²)².

Its degree is ≤M for large n. Its input sum is at most 2n U^(2m+1) n^(4T). A radius >2U in the partner outside E would alone contribute at least (2U)^(2m+1), since distinct positive half-integers have nonzero integral differences of squares. This is impossible. Thus the signed difference of the occupancy sequences is supported inside [−2U,2U] and at most 2T additional positions.

If the difference has a nonzero site x₀ with |x₀|>4U, let S be its support outside [−2U,2U]. Test with the polynomial

    (x/x₀)^m ∏_(a in S, a≠x₀) (x−a)/(x₀−a).

It has degree ≤M, equals one at x₀, vanishes at the other exceptional sites, and has absolute sum over the interior support at most 4n 2^(−m)(2n)^(2T)<1. This contradicts moment agreement.

Finally translate the leftmost nonzero site of a hypothetical difference to 0. On the resulting integer interval 0,...,D with D≤8U the coefficients have absolute value ≤1 and the first is ±1. For D≥1 put J=ceil(2 sqrt D) and use

    (1−x/D)^ceil(8D/J) ∏_(j=1)^J (1−x/j²)^4.

It is one at zero. For each integer 1≤x≤D its absolute value is at most 1/(π⁴ x²), by Euler's product for sin(π sqrt x)/(π sqrt x). Indeed the reciprocal omitted tail before taking fourth powers is bounded by exp(2x/J), using −log(1−u)≤2u for u≤1/4. The first factor cancels this loss. The sum of the bounds is <1, while the degree is O(sqrt D)≤M by choosing C large. The case D=0 uses the constant test. This last argument is a direct variant of the small-coefficient polynomial method of [Borwein, Erdélyi and Kós](https://doi.org/10.1112/S0024611599011831). Thus the difference is zero, proving the main claim.

## 8. What failed and what was checked

At p=19 the two residuals in the preceding degree-doubling note need not have just one common root. Take the rows with M_4=12 and M_8=11,17 in the [38-row file](../degree-doubling/charges.txt). They have area 10108 and M_2=1. Subtracting the observation at 11, the residuals in y=M_8 are

    LHS_22 = 10+8y+13y²+y³,
    LHS_24 = 12+7y+13y²+5y³+16y⁴.

These are the raw B tests. Both vanish at 11 and 17. The two cores differ at B_20 (16 versus 17) and B_23 (4 versus 12). This refutes using only those two residuals and the triangular tests. It does not refute reconstruction.

Run bash replay.sh in this directory with Lean 4.33.1 and its Mathlib on LEAN_PATH, Python 3.10+ and g++. The adjacent slopes were spot-checked with the earlier Pfaffian evaluator. The 19-core example was checked by direct minors and Pfaffians. Sieve.lean verifies selected algebraic steps including the periodic filter identity, the single-coordinate and two-equation cancellations, and conditional counting. The character formulas, Fourier estimates, polynomial construction and main theorems have not been formalized. This is not a solution submission to Left to Solve H2. The local count and asymptotic bound require independent review, and priority is not asserted.
