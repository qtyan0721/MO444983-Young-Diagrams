# A single exceptional denominator for every odd prime

Use the notation and determinant formula of the [eleven-core note](../eleven-core/README.md). In the rational polynomial ring on the formal shifted power sums T_j, set F(t)=Σ B_k t^k. For every odd prime p,

    log F(t) − T_p t^p/p

has p-integral coefficients through t^(2p−2). This statement is about coefficients before specialization.

Take h a multiple of p larger than twice the truncation bound K=2p−2. In the falling factorial basis f_j(X), represent an input partition by its increasing bead wedge of h columns. Its weight is the sum of indices less h(h−1)/2. Write S_k for the sum of all inputs of weight k. The observation functional is the determinant modulo the monic particle polynomial in the low basis. Equivalently, on each column multiply at infinity by

    A = exp(Σ T_j Y^(−j)/j),   Y=X−h+1/2,

discard negative powers and then apply the empty-diagram functional. Indeed A is the ratio of the empty particle polynomial to the diagram polynomial by expansion of the logarithm. It maps multiples of the latter to multiples of the former after truncation, and has unit triangular action on the low basis. The identity extends to formal T_j through K by symmetric-polynomial independence in h variables. The empty functional extracts the weight-zero coefficient. A term Y^(−d) lowers the weight by at least d.

Through order K in 1/Y, write A=A₀(1+D Y^(−p)/p), with D=T_p−T_1^p and A₀ p-integral. To verify this multiply A by 1−D Y^(−p)/p. The T_p term disappears. In exp(T_1/Y) the corrections at p+r for 0≤r≤p−2 have coefficient 1/(p+r)!+1/(p r!), integral at p because (p+r)!/p ≡ −r! modulo p by Wilson's theorem. Every other exponential is already integral in this range.

Let F₀ use A₀ instead of A. Negative powers cannot return, so the two column maps compose. There can be at most one correction column. Modulo p its multiplier Y^(−p) agrees with 1/(X^p−X) through order K, since Y^p−Y=X^p−X in characteristic p. Because f_(j+p)=(X^p−X)f_j modulo p, this is the pure index lowering by p. The summed single-column lowering sends S_k to S_(k−p) for p≤k≤K. Indeed, for any output occupancy n extended by a full left tail and empty right tail, its coefficient is the sum over i of

    (n_i−n_(i+p)) (−1)^(n_(i+1)+...+n_(i+p−1)).

It telescopes as half the difference of signs of consecutive length-p windows, giving one for odd p. The lower boundary is full by the choice of h. Hence F=G+(D/p)t^p F₀ through K with G integral, G=F₀ through p−1. Consequently log F = log G + D t^p/p through K. The only nonintegral contribution to log G modulo integral polynomials is T_1^p t^p/p, by Frobenius applied to (G−1)^p. This proves the claim.

For packed charges the exceptional term is reduced exactly as in the 11-core note, replacing 11 by p and 10 by p−1. This supplies polynomial comparison equations for every odd prime. It does not establish their injectivity.
