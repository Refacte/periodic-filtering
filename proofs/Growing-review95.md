# Theorem 53 and the growing-order lower bound

Review of [Growing94.tex](../paper/Growing94.tex). Line numbers count blank lines. This note separates the audit from a new theorem with explicit coefficient hypotheses. No calculation of finitely many nonzero coefficients establishes those hypotheses.

## 1. Line audit

**Verdict.** I found no error invalidating Theorem 53 in its fixed positive subcritical regime. Its quadratic exponent is an upper bound for consecutive prescribed roots. For freely fitted polynomials there is a good reason to expect twice that exponent, as developed below.

* **Lines 1–9.** With forward shift \(S\), the tap recurrence starts at \(B+1\) and the physical polygon recurrence starts at \(B\). Indeed multiplying \(\sum_{\ell\ge1}\ell\beta_{j+\ell}\) by the finitely many recurrence coefficients and shifting by a nonnegative number of indices never uses an earlier tap equation. A second difference recovers the taps in the reverse direction. Normalization divides all roots by \(r\) and the polynomial by \(r^d\) after evaluating at \(rx\). Consecutive powers are a valid choice even at a rate with a missing mode.
* **Lines 10–22.** All constants may depend on the fixed rate. The limit does not cover either endpoint of the subcritical interval. The order may increase with the last lag. The guarantee counts lag and feedback coefficients and assumes the unrestricted heights are available. The strict lower inequality for each prescribed order requires infinite support, supplied by Theorem 51. It is qualitative.
* **Lines 24–30.** Use a strict subdisk of convergence after choosing the common late index \(J\). Cauchy estimates give the stated geometric bound with \(c_n=\gamma_n v_J^n\) in the sign convention of line 27. The uniformity sought is in \(B,d,D\), so \(J\) may depend on the rate.
* **Lines 32–42.** For \(n\ge d\), factor \(z^n-z^j=-z^j(1-z^{n-j})\). All the positive differences \(n-j\) are distinct, giving the bounded product and triangular exponent. For \(B<J\) the late sum starts at \(i=J-B\), and otherwise at \(0\). Thus the first exponent is exactly \(n\max(B-J,0)\). The summation over \(i\) costs at most \(1/(1-\mu)\).
* **Lines 44–53.** The letter \(p_k\) is reused for polynomial coefficients in this paragraph. In each elementary symmetric product the exponent is at least \(\binom{d-k}{2}\). For \(k<l\le J\), this is at least \(\binom d2-Jd\). Use the bounded early heights for these terms. For \(0\le n<d\), cancel the entire polynomial evaluation before bounding the negative powers of \(z\). There are only \(l\) such terms and each loses at most \(Jd\) more in the exponent. The same identity holds for the stationary mode \(n=0\).
* **Lines 53–62.** For \(k\ge l,\ n\ge d\), the exponent minus \(\binom d2-dl\) equals \(k(k+1)/2+(n-d)(k-l)\ge0\). The number of summands and \(2^d\) are absorbed by \(\exp(O_\lambda(d))\). Early rows occur only for \(B<J\), hence \(d>N-J\). For late rows either \(d\) grows or \(B\) grows along any sequence escaping finite budgets. These statements prove the required uniform convergence.
* **Lines 65–71.** Multiplication by \(x^dP_d(1/x)\) has no initial correction terms because the first \(d\) errors vanish. The minus sign comes from \(P_d(S)u=-e\). The factor for the unit root is bounded from summable sequences to bounded sequences only, precisely the map used. The other inverse factors have uniformly bounded absolute coefficient sum for fixed \(\mu<1\).
* **Lines 71–75.** Substitution \(x\mapsto sx\) with \(s=\sqrt r\) gives the factor \(r^d\) on squaring the \(s^d\) shift. Uniformly small unweighted errors give strict positivity via the box at all positive sites, including site \(N\). At the origin there is no error. The first altered cell starts at \(N-1\) and costs at most a fixed factor \(r^{-1}\) more after shifting to the right endpoint. This is harmless for a fixed rate. The origin and geometric physical decay give the moments.
* **Lines 77–82.** For a finite-cost competitor one can justify all tangent cancellations directly by the test \(4-6t\) from §234, which gives \(\sum r^i|\widetilde X_i|<\infty\). This avoids any implicit hypothesis of bounded normalized trial heights. The true mixed pairs have a uniform positive Hessian minimum for indices at least one by stationary convergence and the finite remaining pairs. Beyond the small ball the tangent remainder divided by radial distance is nondecreasing along each ray. This gives a constant times \(\min(u_i^2,|u_i|)\) without needing a uniform Hessian on the entire trial segment. The \(B=0\) omitted site has zero displacement.
* **Lines 82–86.** The coefficient one-norm is at most \(2\prod_{k\ge1}(1+\mu^k)\). Jensen needs absolute coefficients as weights, signed arguments, and the remaining mass at zero. Evenness of \(\psi\) then gives the displayed inequality. When summing, \(r^{i+d}=r^{i+k}r^{d-k}\le r^{i+k}\). There is no factor \(d+1\) as the weights sum to at most one. For the residual's nonvanishing one can divide its expansion on late rows by the first surviving power and pass to the limit by absolute convergence. The first surviving power exists by infinite support, including exceptional rates.

## 2. Stronger conclusion under a Taylor coefficient condition

Throughout, fix a positive subcritical rate, write \(z=-\mu,\ s=\sqrt r\), and use physical price \(H-R\). Write \(F_{B,d}\) for its infimum over all real monic recurrences of degree at most \(d\) from tap \(B+1\), subject to the two affine and absolute moment conditions. Let \(n_0=0<n_1<n_2<\cdots\) list the constant term followed by the nonzero Taylor indices of \(\phi\). Set
\[
 a_j=z^{n_j},\qquad T_d=\sum_{j<d}n_j.
\]
Suppose there is a late \(J\) such that
\[
 Y_i=\lambda^{-2}-X_{B+i}
   =\sum_{j\ge0} c_j a_j^i,\qquad
 c_0=A,\qquad c_j=-\gamma_{n_j}v_B^{n_j}\ (j\ge1),\qquad
 |c_{j+1}|\le q|c_j|
 \tag{1}
\]
for every \(B\ge J\), with \(q>0\) sufficiently small depending only on the rate. The \(c_j\) here are signed polygon coefficients and depend on \(B\). All are nonzero. It suffices that the consecutive ratios along the nonzero support are bounded for some late suffix. Increasing \(J\) multiplies these ratios by at most \(\mu\) at each step, since \(v_{B+1}=zv_B\). A finite set of omitted powers is harmless.

**Claim.** Uniformly in \(B\ge J\), all sufficiently large \(d\) and every \(D\ge0\),
\[
 \boxed{\displaystyle
 F_{B,d}\asymp_\lambda p_{B+2d}|c_d|^2\mu^{4T_d}.}
 \tag{2}
\]
For the prescribed roots \(r a_j,\ j<d\), the comparison is instead
\[
 \boxed{\displaystyle
 P^{\rm supp}_{B,d}\asymp_\lambda p_{B+d}|c_d|^2\mu^{2T_d}.}
 \tag{3}
\]
For consecutive prescribed roots as in Theorem 53, use (3) with \(T_d=\binom d2\) and \(c_d=-\gamma_d v_B^d\) for all sufficiently large \(d\) when there are only finitely many missing powers. The proof of (3) below treats this version directly.

**Consequence at lag \(N\).** If \(\gamma_n\) is eventually nonzero, \(|\gamma_{n+1}/\gamma_n|\) is eventually bounded, and \(|\gamma_n|\ge\exp(-Cn)\) for large \(n\), then
\[
 \begin{aligned}
 \log(\mathcal P_{0,N}/p_N)&=N^2\log\mu+O_\lambda(N),\\
 \log(F_{0,N}/p_N)&=2N^2\log\mu+O_\lambda(N).
 \end{aligned}
 \tag{4}
\]
The coefficients may have either sign. An asymptotic \(\gamma_n\sim C_0 t_0^{-n} n^{-3/2}\) with real \(C_0t_0\ne0\) suffices. The prescribed upper bound at \(B=0\) is Theorem 53. For each lower bound shift the given recurrence to \(B=J\) without reducing degree and retain the same polynomial. The admissible class can only enlarge. For the free upper bound take \(B=J,d=N-J\) in (2), and multiply the resulting physical polynomial by \(x^J\) to represent the same trial from the first tap with degree \(N\). Since \(n_j=j+O(1)\), \(T_d=d(d-1)/2+O(d)\) and \(\log|c_d|=O_\lambda(d)\) in these shifted tests. All extra discounts cost only \(O_\lambda(N)\) in the logarithm. This proves (4) under its stated hypotheses. In particular, an attempted universal free lower bound with exponent \(N^2\log\mu+O(N)\) would be false under the same hypotheses.

## 3. Product estimates and prescribed price

Put \(m=\mu\), \(C_+=\prod_{\ell\ge1}(1+m^\ell)\) and \(C_-=\prod_{\ell\ge1}(1-m^\ell)>0\). On \(k+1\) nodes \(a_0,\dots,a_k\), the absolute denominator in Lagrange interpolation at index \(j\le k\) lies between \(C_-^2 m^{E_j}\) and \(C_+^2 m^{E_j}\), where
\[
 E_j=\sum_{\ell<j}n_\ell+(k-j)n_j,\qquad
 T_k-E_j=\sum_{\ell=j}^{k-1}(n_\ell-n_j)\ge (k-j)(k-j-1)/2 .
\]
Indeed each difference contributes one power of the larger modulus and a factor \(|1-z^l|\), and each positive integer \(l\) occurs at most twice. For \(n>k\),
\[
 |L_j(a_n)|\le C m^{(k-j)(k-j+1)/2},
 \qquad
 \sum_{j=0}^k |L_j(a_n)|\le C.
 \tag{5}
\]
The numerator powers here sum to \(T_k+n_k-n_j\). Coefficient one-norms of the numerator polynomials are uniformly bounded by \(\prod_{\ell\ge0}(1+m^\ell)\). The same estimates apply to interpolation on \(s a_j\) at \(s a_n\). In that case the denominators gain \(s^k\), and the sum of coefficient one-norms over all basis polynomials is at most \(C s^{-k}m^{-T_k}\).

For \(P(x)=\prod_{j<d}(x-a_j)\) and \(n\ge d\),
\[
 C_-m^{T_d}\le |P(a_n)|\le C_+m^{T_d}.
\]
The first omitted term therefore dominates the absolute sum of later terms in \(e_0\) of Theorem 53 once \(C_+q/(1-q)<C_-/2\). The same argument bounds \(|e_i|\le C|c_d|m^{T_d}|a_d|^i\). The proof of §252 applies verbatim on this support since the inverse products only shrink when indices are skipped, and absolute summability of the residual follows from this last estimate. This gives (3). For the consecutive-power version an omitted earlier mode merely has a zero coefficient and is still annihilated. Use all integer indices through \(d-1\) and the first nonzero coefficient at \(d\), valid beyond a finite exceptional set.

## 4. Arbitrary real polynomial lower bound

On rows and columns \(0,\dots,d\) form the symmetric Hankel matrix \(M_{ij}=s^{i+j}Y_{i+j}\). Every trial matrix \(\widetilde M\) is singular, by applying the normalized annihilator with coefficients divided by the corresponding powers of \(s\), including the padded cases. Let \(V_{ij}=(s a_j)^i\) and \(\ell_n=V^{-1}((s a_n)^i)_{0\le i\le d}\). The latter is the column of Lagrange evaluations in (5). Therefore
\[
 V^{-1}M V^{-T}=\operatorname{diag}(c_0,\ldots,c_d)+
 \sum_{n>d} c_n\ell_n\ell_n^T.
\]
The final sum has Euclidean operator norm at most \(C q |c_d|/(1-q)\). Choose \(q\) so this is at most \(|c_d|/2\). The diagonal has smallest singular value \(|c_d|\) even with arbitrary signs. The transformed trial matrix must consequently differ in operator norm by at least \(|c_d|/2\).

If excess \(L=H-R\) is smaller than a sufficiently small constant times \(p_{B+2d}\), the local quadratic estimate as in §76 gives
\[
 \max_{0\le l\le 2d}s^l|\widetilde Y_l-Y_l|
 \le C\sqrt{L/p_B}.
\]
Indeed a first departure from the uniform mixed-pair boxes already costs a fixed constant times \(p_{B+2d}\). Thus every entry of the untransformed Hankel error is at most this maximum. For a matrix \(A\), write \(|A|_\Sigma=\sum_{ij}|A_{ij}|\). By §3 above,
\[
 \begin{aligned}
 \|V^{-1}(\widetilde M-M)V^{-T}\|_2
 &\le |V^{-1}|_\Sigma^2\,\max_{ij}|\widetilde M_{ij}-M_{ij}|\\
 &\le C s^{-2d} m^{-2T_d}\sqrt{L/p_B}.
 \end{aligned}
\]
This proves the asserted lower bound in (2), since \(s^{4d}=r^{2d}\). Prices larger than the localization threshold already meet it after decreasing the constant. The entrywise estimate avoids a growing multiplicity loss from a Frobenius bound.

## 5. A real Padé polynomial with controlled coefficients

Use the \(d\) nodes \(a_0,\dots,a_{d-1}\) and their basis polynomials \(L_j\). Seek a monic degree-\(d\) polynomial
\[
 Q=P+\sum_{j<d} u_j L_j,\qquad
 \sum_{n\ge0}c_n a_n^i Q(a_n)=0\quad(0\le i<d).
\]
This is equivalent, by the Vandermonde inverse, to
\[
 u_j=-\frac{1}{c_j}\sum_{n\ge d}c_n L_j(a_n)
       \left[P(a_n)+\sum_{l<d}u_l L_l(a_n)\right].
\]
By (5), the affine map in the sup norm has Lipschitz factor at most \(C q/(1-q)<1/2\) upon a further fixed reduction of \(q\). Its value at zero is bounded by \(C q m^{T_d}\). Hence there is a unique real solution with
\[
 \|u\|_\infty\le C q m^{T_d},\qquad
 |Q(a_n)|\le C m^{T_d}\quad(n\ge d).
\]

Write \(Q^*(x)=x^d Q(1/x)\), and similarly for \(P^*\). For \(\rho>1\) fixed, put \(\|G\|_\rho=\sum_k |G_k|\rho^k\) on ordinary power series. Reversing the basis gives
\[
 x^d L_j(1/x)=
 \frac{x\prod_{l<d,\ l\ne j}(1-a_l x)}{\prod_{l<d,\ l\ne j}(a_j-a_l)} .
\]
The numerator has norm at most \(\rho\prod_{l\ge0}(1+\rho m^l)<\infty\). The denominator estimate summed with \(k=d-1\) gives
\[
 \|Q^*-P^*\|_\rho\le C_\rho q\,m^{T_d-T_{d-1}}
     =C_\rho q\,m^{n_{d-1}} .
 \tag{6}
\]
This uniform smallness of the reciprocal perturbation will also ensure a stable physical recurrence.

## 6. Residual and realization

Let \(e_i=Q(S)Y_i\). Then \(e_i=0\) for \(i<d\). For \(i\ge d\), eliminate the first \(d\) modes by the \(u_j\) formula. This gives
\[
 e_i=\sum_{n\ge d} c_n Q(a_n)
  \left(a_n^i-\sum_{j<d}L_j(a_n)a_j^i\right)
  =\sum_{n\ge d} c_n Q(a_n) P(a_n)\,
   h_{i-d}(a_0,\ldots,a_{d-1},a_n).
\]
Here \(h_l\) is the complete homogeneous symmetric polynomial, the coefficient of \(x^l\) in the reciprocal product of \(1-a_j x\) including \(a_n\). The interpolation error identity follows by summing the parenthesis against \(x^i\), obtaining \(x^dP(a_n)/((1-a_nx)P^*(x))\). Its numerator is divisible by \(x^d\) by exactness through degree \(d-1\), and the degree-\(d\) error is the monic nodal polynomial. Because the unit node occurs exactly once and all other moduli form a subset of \(m,m^2,\dots\), the complete homogeneous coefficients have modulus at most \(1/C_-\), independently of \(i,d,n\). Consequently
\[
 |e_i|\le C|c_d|m^{2T_d},\qquad
 \sum r^i |e_i|^2\le C r^d |c_d|^2 m^{4T_d}.
\]

Keep the true sites preceding \(B\) and match the true first \(d\) normalized polygon values beginning at \(B\). Advance by \(Q\). The first \(2d\) values match, by the \(d\) vanishing residuals and monicity. The error generating function is \(-x^d\sum_i e_i x^i /Q^*(x)\). On \(|x|\le s\), \(P^*\) is bounded away from zero by \(\prod_{j\ge0}(1-sm^j)>0\). By (6) the same holds for \(Q^*\) for all sufficiently large \(d\). Parseval on that circle thus gives
\[
 \sum r^i|\widetilde Y_i-Y_i|^2\le C r^{2d}|c_d|^2m^{4T_d}.
\]
A global quadratic upper bound for tangent remainders follows from uniform smoothness at each true late cell and linear growth at arbitrarily large displacements. Since the sites before \(B\) and the seam itself agree, the integral excess is at most the right side times \(C p_B\).

## 7. Why the positive-tail constraint is harmless

A small weighted error alone would not imply positivity, because the normalized continuation need not stay bounded. Choose a fixed \(1<\rho<1/m\). On \(|x|=\rho\),
\[
 |P^*(x)|\ge(\rho-1)\prod_{j\ge1}(1-\rho m^j)>0 .
\]
Exactly one zero of \(P^*\) is inside, the simple root at \(1\). By (6) and Rouché the same count holds for \(Q^*\). Its root is simple and real by conjugation, and differs from \(1\) by \(O(m^{n_{d-1}})\), since the product with the unit factor removed is uniformly bounded below throughout the disk. Write \(t_*\) for the reciprocal of this root. It is positive and \(1/\rho<t_*<1/r\) for large \(d\). The physical recurrence is stable, including any zero roots of \(Q\).

The generating function for the matched trial is
\[
 \widetilde Y(x)=
 \frac{[Q^*(x)Y(x)]_{<d}}{Q^*(x)},\qquad
 Y(x)=\frac{A}{1-x}+Y_1(x),\qquad
 \|Y_1\|_\rho\le \frac{\sum_{j\ge1}|c_j|}{1-\rho m}.
\]
Its numerator is uniformly bounded on the circle. Indeed \(P^*(x)A/(1-x)\) is a polynomial with bounded \(\rho\)-norm. For the remaining pole part, every coefficient of \((Q^*-P^*)A/(1-x)\) is \(O(m^{n_{d-1}})\) by (6), so the degree-\((d-1)\) truncation costs \(O(m^{n_{d-1}}\rho^d)\), bounded since \(m\rho<1\). The analytic part follows directly by multiplication of coefficient norms.

Cauchy's formula moving the coefficient contour out to \(\rho\) gives
\[
 \widetilde Y_i=C_* t_*^i+O(\rho^{-i})
\]
with an absolute uniform remainder, even if other roots outside the circle have multiplicity. A removable inner pole would correspond to \(C_*=0\). Taking \(i=d-1\) in the matched portion gives \(C_*\to A>0\), since \(t_*^{d-1}\to1\) and the nonconstant true modes there decay geometrically. Thus no cancellation of this pole occurs for large \(d\). For taps from \(B+i\), \(i\ge d\), the second difference of the physical polygon is
\[
 p_B (r t_*)^{i-1}
 \left[C_*(1-r t_*)^2+O((\rho t_*)^{1-i})\right]>0 .
\]
The expression is uniform because \(\rho t_*\) stays bounded above one. Earlier taps are exactly the true ones by initial matching. The origin height is unchanged and the physical polygon decays geometrically. This restores the moments and gives a zero noise penalty for every width. The argument finishes (2).

## 8. A weaker sufficient condition for the free lower exponent

One can drop all ratio assumptions for the lower logarithmic exponent if \(n_j=j+o(j)\) and \(-\log|c_j|=o(j^2)\) on one fixed late suffix. For degree \(d\) work on a larger scaled Hankel matrix of size \(k+1\), \(k=d+o(d)\). Conjugate by its scaled Vandermonde inverse as in §4 and retain only the leading \(d+1\) principal block. A trial of rank at most \(d\) is singular on this block. For \(n>k\) and \(j\le d\), (5) gains the factor \(m^{(k-d)(k-d+1)/2}\) even after summing the absolute entries over \(j\le d\), up to a fixed constant. Thus the projected tail has operator norm at most \(C m^{(k-d)(k-d+1)}\sum_n|c_n|\). Choose \(k-d=o(d)\) tending to infinity fast enough to make this less than \(\min_{j\le d}|c_j|/2\), possible by the coefficient hypothesis. The inverse cost uses \(T_k=d^2/2+o(d^2)\) and the localization threshold costs only exponentially in \(k\). The resulting lower bound is \(\log(F_{0,N}/p_N)\ge 2N^2\log\mu-o(N^2)\) after shifting to the late suffix.

This last argument does not by itself give the Padé upper bound, the sharper linear remainder in (4), or an unconditional theorem from support alone. For instance a hypothetical analytic series with nonzero coefficients of order \(\exp(-n^3)\) would have infinite support but a prescribed residual on a converging suffix much smaller than the scale in (4). A quantitative property of the actual orbit is essential.

