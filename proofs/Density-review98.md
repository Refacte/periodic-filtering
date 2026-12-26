# Density, center test and two consequences

Proof audit. Line numbers below include blank lines in [Density97.tex](../paper/Density97.tex) and [Tests97.tex](../paper/Tests97.tex). All rates are fixed strictly between zero and onset. Constants may deteriorate toward either endpoint. I found no blocking error in Theorems 68 and 72 with the stated qualifiers. The proposed extensions below use either eventual one-sign masses or positive masses, according to the conclusion. Neither the density condition alone nor a finite list of sign checks implies those hypotheses.

## Theorem 68

- Lines 1–13. Moving the initial site by a fixed amount multiplies each mass by a fixed integral power of its node. The finite positive-part log losses change by at most a constant times the index. The zero set is unchanged. In the aggregate test, split the truncated sum at \(\epsilon m^2\) for sufficiency and charge at least \(\min(\epsilon,1)m^2\) to each exceptional index for necessity. The latter also covers losses equal to infinity.
- Lines 15–31. Assertion 3 implies 2 because \(4T_d=2d^2-2d\). The little-oh scale in assertion 3 uses \(d\to\infty\). A fixed missing power can satisfy that assertion and violate its all-orders variant.
- Lines 33–40. The constants in the square-root cut can be chosen in the order stated. In particular \(M=O(m^2)=O(dm)\), \(k=d+h+m\le 3d/2\). The number of good indices through \(d+h\) inclusive is at least \(d+1\).
- Lines 42–46. For the cardinal denominator at position \(j\) one extracts the higher modulus from each factor, costing exponent \(\sum_{i<j}n_i+(k-j)n_j\). The residual product is bounded below by \(\prod_{a\ge1}(1-\mu^a)^2>0\), since distances to the left and right are separately distinct. The numerator coefficient sum is bounded by \(\prod_{a\ge0}(1+\mu^a)\). Subtracting the exponent from \(\sum_{i<k}n_i\) gains \(\sum_{j<i<k}(n_i-n_j)\ge T_{k-j}\). Evaluation past the last node gains the additional \(n_k-n_j\) if \(j<k\). Both series are summable in the distance from the endpoint. This also covers \(j=k\), unit node, arbitrary gaps, and opposite signs of successive nodes.
- Lines 48–53. Lagrange interpolation and \(\|q\|_2=1\) give \(1\le CW\mu^{-T_d-dh}\). The maximum need only be over the selected good nodes. The cardinal at its maximizing index on the full list eliminates all intervening bad masses. For \(n>k\), the evaluation gain is at least \(T_{m+1}\), and \(\mu^{ln}\le\mu^{lj}\). Thus the tail can be made smaller than half the isolated atom independently of sign or parity. The choice of \(C_0\) must absorb the fixed product and mass bounds even at \(M=1\).
- Lines 55–61. Pairing the cardinal coefficients against weighted rows costs at most \(s^{-k}\) times their one-norm. The excess exponent \(T_k-T_d\) is \(O(d(h+m))\). The prescribed polynomial annihilates the nodes below \(d\) so a truncated cardinal starting at \(d\) suffices, at exponent \(\sum_{i=d}^{k-1}i=d(k-d)+T_{k-d}\). The bound on \(|P_d(a_n)|\) includes the endpoint \(n=d\) because \(\prod_{i\ge1}(1-\mu^i)>0\). A row restriction to \(b\ge B\) contributes \(s^{b-B}\) in a lower bound for a norm.
- Lines 63–68. A homogeneous \(d\)-by-\((d+1)\) system always supplies a unit vector. Monicity could fail here. On the first \(d\) nodes the last position is \(d-1\). The closest index subject to \(j<d-m\) is \(d-m-1\), so the evaluation gain there is exactly \(T_{m+1}\). Dividing only by the good selected masses is safe. The interpolation remainder vanishes for low monomials. For higher degrees the complete homogeneous factor is bounded uniformly by \(\prod_{a\ge1}(1-\mu^a)^{-1}\), since at most one variable has modulus one and the argument of evaluation is distinct. Thus a factor \(\sqrt{d+1}\) suffices on recombination. Absorption uses the sum of the cardinal evaluations, avoiding a factor \(d\) even for bounded \(M\).
- Lines 70–74. A second interpolation on the full first \(d\) nodes annihilates the interpolant by the row constraints. The remaining geometric row weights are square summable. For \(B<J\) let \(d'=d-(J-B)\). Although \(h+m\le d'/2\) may fail, the only needed bound is \(d'-m-h\ge d/2-J>0\), together with \(d'+h+m\le2d\). Padding changes no coefficient norm and delays the data exactly. The fixed order loss changes triangular exponents by \(O_\lambda(d)\).
- Lines 76–78. Both sides imply \(H=O(dN)\) from the lower singular bound. Use the density hypothesis with length \(2d+1\), for instance with threshold \((2d+1)^2/(9j)\le d^2/j\). Choosing the diagonal stages to tend to infinity with \(j\le d\) ensures \(M\ge1\), \(m+h=o(d)\). The resulting error is \(o(dN)\) even if the prefix grows arbitrarily rapidly.
- Lines 80–89. The zero-prefix price implies \(2H_{0,j}=2|\log\mu|j^2+o(j^2)+O(1+\sqrt{H_{0,j}})\) and hence the asserted order by absorption. Padding shifts columns, leaving row weights unchanged. In Gram–Schmidt each column distance is an infimum over monic polynomials of norm at least one, so the unit singular bound is a lower bound regardless of conditioning. The first column has positive norm from its nonzero limit before weighting.
- Lines 91–97. Absolute convergence follows for each fixed \(k\) by \(\sum|c_n|<\infty\) and uniformly bounded vector norms. The two Vandermondes have separate origins. The square root of the Gram determinant carries precisely \(s^{T_k}\). The denominator admits the positive lower bound from the product over all ordered pairs, including \((0,0)\), because \(s<1\). Signs cause no deficit in this upper bound.
- Lines 99–107. Each omission below \(m\) shifts every ordered position \(i\ge m\) by at least one. The extra exponent from both determinants is at least \(2j T_m\ge jm^2/2\), valid down to \(m=2\). Factoring the larger nodes leaves at most \(\prod_{a\ge1}(1+\mu^a)^{2k}\). The baseline sum follows by exchanging summations. Splitting \(\prod|c_n|\) into two square roots reserves one summable factor, bounded in total by \(\prod_n(1+\sqrt{|c_n|})\). The other factor charges at least half each retained loss, with a bounded correction from the finitely many masses above one. Zero-mass subsets can be discarded entirely.
- Lines 108–112. The common charge \(\min(1,\kappa)/2\) works for omissions and retentions. Dropping \(s^{T_k}\) weakens the upper bound, which is harmless. A log remainder of the stated order in the price gives the same order in the individual lower singular estimates. The fixed shift and replacing \(j^2\) by \(2T_j\) cost \(O(j)\). Summing to \(2m\) yields the stated \(O(m^{5/2}\sqrt{\log(m+2)})\) obstruction.
- Lines 114–117. The first missing power is already a witness if bounded orders are allowed, since the free slope uses the next surviving exponent. Nonvanishing at every index and the finite-order asymptotics in §245 suffice for any finite initial set of orders. No quantitative all-orders converse follows from this last step alone.

## Theorem 72 and the adjacent oscillatory test

- Lines 1–12. At the fixed point \(a=t=0\). The sign convention \(4(C_0-C)\) matters. The phrase “allowing the initial zero” refers to an endpoint switch of the orbit. The equality \(t_j^{\rm orb}=t(z^j w_*)\) is required for the actual orbit, including \(j=0\).
- Lines 14–15. Under nonnegative coefficients, continuation along the positive segment through \(w_*\) forces radius strictly larger than \(w_*\). If the radius ended at a regular point on this segment, the Taylor series around a slightly earlier positive point would reach past that endpoint. Expanding its nonnegative derivatives and interchanging nonnegative sums gives convergence of the original series there, a contradiction. The resulting measure has positive weights \(t_n w_*^n\) at the active nodes, which may themselves be negative. For the converse, on \(x^m P_n(x)\) all entries of the quadratic form come from orbit sites at least \(2m\). The first surviving summand is \(t_n w_*^n a_n^{2m}P_n(a_n)^2\). After dividing by \(\mu^{2mn}\), the remaining terms vanish by absolute convergence at one late even site and dominated convergence. This argument does not assume convergence at the initial site.
- Lines 17–20. The scalar in §308 is decreasing in \(x\) and bounded below by \((1-\mu)/(2(1+\mu)+\chi(1-\mu))>0\). The positive first coefficient follows from the orientation of the linearized chord, independently of a weak sign assumption. Retaining \(a_{n-1}t_1\) gives the claimed lower bound including \(n=1\).
- Lines 21–27. Every derivative of \(S\) at positive \(\alpha\) is positive by its series. Retain the term \(\alpha S'(\alpha)a_n\) in the chord product and use \(1-rz^n\le1+r\). This transfers the lower bound through any fixed rescaling at \(J\). The additional conclusion about initial-site moments uses the same continuation argument for the height. There is no need for every center coefficient to be strictly positive.
- Lines 29–37. The oscillatory hypothesis is separate. A single zero residue polynomial could remove a positive density of powers, unless that residue has a second expansion. A remainder only known to be \(o(1)\) then allows no quantitative inference on that residue.
- Lines 39–44. Distinct exponent vectors after clearing denominators correspond exactly to distinct frequencies modulo rational differences. The zero set on the torus is null by induction on dimension away from slices with an identically zero last-variable polynomial. The zero-dimensional case is a nonzero constant.
- Lines 46–50. Character averages use rational independence with 1. Products of the given kernels approximate continuous functions uniformly by compactness and concentration. A cutoff followed by a limit as \(u\downarrow0\) bounds the upper density without any Diophantine assumption. For fixed \(u\), absorb the asymptotic remainder below \(u/2\), so the losses elsewhere are \(O(n)+O_u(1)\). This permits infinitely many extremely close encounters, even exact zeros on a density-zero set.

## A sharper all-splits log bound under an eventual sign

Use the notation of §303. Suppose all \(c_n\ne0\) and their signs are constant from some fixed \(k\) onward, at the chosen \(J\). One may choose the parity of \(J\) first. Write \(M_d=\max_{0\le n\le d} b_n^*\), \(\kappa=|\log\mu|\), and let \(\Delta^P,\Delta^F\) be the log prices after dividing by \(p_N\) and subtracting their respective main terms in §303. Then
\[
 -2M_d-O_\lambda(d)\le \Delta^P_{B,d},\Delta^F_{B,d}\le O_\lambda(d).
\]
Consequently
\[
 \sup_{1\le j\le d,\ B,D\ge0}
 \max(|\Delta^P_{B,j}|,|\Delta^F_{B,j}|)=2M_d+O_\lambda(d).
\]
In particular the center hypothesis gives \(O_\lambda(d)\) throughout the split, including rates through \(1/10\) by §312. This statement does not settle whether a smaller linear-scale remainder can hold for the physical coefficients.

### Lower estimates

For the lower bounds choose the first \(b\ge\max(B,J)\) with \(l=b-J\) even. The restriction costs only \(s^{b-B}\), bounded below. At site \(b\), each shifted mass is \(c_n\mu^{ln}\). A fixed real polynomial \(G\) has \(c_nG(a_n)\ge c|c_n|\) uniformly. To construct it, orient the tail sign with a constant and insert a pair of simple roots bracketing each anomalous isolated node, with the closed intervals disjoint from all other nodes and 0. Then \(G(0)\ne0\), giving the uniform gap.

For a real unit coefficient vector \(q\) of degree at most \(d\), test the sequence \(q(S)Y^{[b]}\) against the coefficients of \(Gq\). The functional norm on weighted rows is at most \(\|G\|_1s^{-d-\deg G}\). The pairing is
\[
 \sum_n c_n\mu^{ln}G(a_n)q(a_n)^2
 \ge c e^{-M_d}\mu^{ld}\max_{n\le d}|q(a_n)|^2
 \ge c' e^{-M_d}\mu^{ld+2T_d}
\]
by the full cardinal bound. The real minimum suffices for a real matrix. For the prescribed residual and \(d\ge k\), every \(P_d(a_n)\) with \(n\ge d\) has the same sign, since \(|a_n|<|a_i|\) for \(i<d\). Its first row alone gives \(c e^{-M_d}\mu^{ld+T_d}\). Replacing \(l\) by \(B\) costs \(O_\lambda(d)\) in the log. Apply §§250 and 302.

### Upper estimates

The prescribed upper bound is §251. For \(B\ge J\), \(l=B-J\) even, \(d>k\), set \(q=P_k Q_{d-k}\) where \(Q_{d-k}\) is monic orthogonal for the positive weights
\[
 \nu_n=|c_n|\mu^{ln}|P_k(a_n)|,\qquad n\ge k.
\]
On that support \(c_nP_k(a_n)\) has constant sign. The first \(d-k\) residual rows vanish. For any remaining row subtract from \(x^i\) its interpolant at \(a_k,\ldots,a_{d-1}\). The remainder vanishes there and is at most \(C\mu^{T_d-T_k}\) everywhere later, uniformly in \(i\), by the complete homogeneous bound. Its \(L^2(\nu)\) norm is at most \(C\mu^{ld/2+T_d-T_k}\), as is the norm of \(Q_{d-k}\) by testing the monic nodal product. Cauchy–Schwarz and geometric row weights give \(\delta_{B,d}\le C\mu^{ld+2T_d}\) since \(k\) is fixed and \(\|q\|_2\ge1\). For odd \(l\) drop the first row of the preceding even problem at cost \(s^{-1}\). For \(B<J\) pad the construction at \(J\) in degree \(d-J+B\) by \(x^{J-B}\).

Thus \(H\ge H_0=\kappa(Bd+2T_d)-C d\). No upper bound on the losses is needed to use §302 for this direction. The function \(-2H+C_\lambda L(H)\) decreases for all sufficiently large \(H\), uniformly in \(B\), because either active branch of the minimum has derivative at most \(1/\sqrt H\). Substituting \(H_0\) gives the upper log error \(O_\lambda(d)\). Bounded orders use §§245 and 250 for large prefixes. Finitely many remaining budgets have uniform lower bounds from zero noise and positive price, and upper bounds from a fixed nonnegative feasible design. Equivalently one may state all estimates for large \(N\) and restrict the supremum accordingly.

### Matching obstruction

For any \(d\) and \(B\ge J\) the prescribed residual gives
\[
 \Delta^P_{B,d}\le 2\log(|c_d|+C\mu^{B-J})+O_\lambda(d).
\]
Indeed extract \(\mu^{(B-J)d+T_d}\) before bounding the row norm by the absolute mass sum. Sending \(B\) to infinity and selecting an index attaining \(M_d\) proves the cumulative claim. For the explicit remainder in §288, a missing coefficient is fatal by fixed-order slopes. If \(b_d^*>0\), take \(B=J+\lceil b_d^*/\kappa\rceil\). That remainder implies
\[
 b_d^*=O_\lambda\!\left(d^{3/2}\sqrt{\log(d+2)}+\sqrt{d b_d^*}\right),
\]
hence \(b_d^*=O_\lambda(d^{3/2}\sqrt{\log(d+2)})\) by absorption. This direction needs no sign assumption. Under the eventual sign the bound on individual losses and nonvanishing suffice, even with the \(\sqrt{dN}\) term removed.

## Calibration without consecutive ratios for positive even shifts

Suppose \(c_n>0\) and \(c_n\ge c e^{-C n}\) at a fixed \(J\), with the usual geometric upper bound. Let \(B\ge J\) with \(B-J\) even. This covers every even prefix from \(J=0\) under the center hypothesis. The three expansions in Theorem 71 then hold with their exact \(h_d,V_d,\alpha_d\), with \(\alpha_d=O_\lambda(E_d)\) and all three errors \(O_\lambda(E_d^2)\), where \(E_d=\mu^{d-K\sqrt d}\) for a fixed sufficiently large \(K\). The explicit replacement of \(h_d\) by the geometric-ratio formula of Theorem 65 is not asserted.

Use the positive subset weights \(W(S)\) of §296 normalized by \(\Delta_d\). For \(0\le j<d\) missing from a size-\(d\) subset replace its largest index \(n\ge d\) by \(j\), obtaining \(S'\). For fixed \(j,n\) the replacement is injective. The mass ratio is at most \(C e^{Cd}u^n\) independently of the even shift. Extracting the larger node in each difference gives
\[
 \frac{W(S)}{W(S')}
 \le C e^{Cd}u^n\mu^{(d-j)(d-j-1)}.
\]
Indeed the \(d-1\) unreplaced indices include at least \(d-j-1\) larger than \(j\). Their distinct distances from \(j\) contribute twice their sum to the exponent. The remaining product bounds from §304 are uniform. Sum first over \(n\), then over \(j\le d-K\sqrt d\). For any fixed \(A>0\), choosing \(K\) large enough bounds the probability of any such omission by \(O(e^{-Ad})\). Take \(A>2\kappa\).

By §298 the reversal is a subset average of products, and the determinant quotient \(R_d\) in §315 is the corresponding average of reciprocal products. Telescoping on good subsets and applying the uniform product bounds on bad subsets yield
\[
 \|V_d-V\|_\rho=O_\rho(E_d),\qquad
 \|R_d-1/V\|_\sigma=O_\sigma(E_d)
\]
for any fixed finite \(\rho\ge1\), \(0<\sigma<1\). To control consecutive norms differentiate \(\log\Delta_m\) in the mass \(b_j\), holding the other masses fixed. The subset formula and the orthogonal-basis expression for \(H_m^{-1}\) give
\[
 \Pr_m(j\in S)=b_j\sum_{i<m}Q_i(a_j)^2/h_i.
\]
Hence \(b_j Q_d(a_j)^2/h_d\le\Pr_d(j\notin S)\) by subtraction. Their sum over all \(j\) equals one. Summing against \(|a_j|^2\), using the omission estimate for early indices and the small node size elsewhere, gives
\[
 h_{d+1}/h_d+\alpha_d^2+h_d/h_{d-1}
 =\mathcal L(t^2Q_d^2)/h_d=O(E_d^2)
\]
by the monic three-term recurrence. All three terms are nonnegative. The inverse matrix has entrywise absolute sum \(O(1/h_{d-1})\) by summing the coefficient outer products divided by \(h_i\). Indeed their coefficient norms are uniformly bounded by the subset formula, the \(h_i\) are nonincreasing by testing \(tQ_i\), and their ratios eventually decay uniformly. Also \(h_d\le C\mu^{(B-J)d+2T_d}\) by testing \(P_d\).

These bounds supply the estimates used in §§298–299 and 315–318. In particular the monic coefficient perturbation costs \(O(E_d^2)\), and at any fixed \(1<\rho<1/\mu\) the reversed perturbation costs \(O(\rho^d E_d^2)=O(E_d)\). The numerator pole bound still works since \(\rho^d E_d\to0\). The two-term forcing estimate also follows immediately by bounding the absolute tail at \(\sigma<1\) by \(\sigma^2\mathcal L(t^2Q_d^2)/((1-\sigma)h_d)\). Quadratic projection errors are \(O(E_d^2)\), including the product of the \(O(E_d)\) first derivative error with \(\alpha_d\). The origin truncation costs \(O(\mu^{B+2d})\), still within the bound. The odd shift generally gives a signed measure and requires a separate argument.

