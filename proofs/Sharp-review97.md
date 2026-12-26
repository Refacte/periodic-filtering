# Prescribed projection and the sharp free constant

Proof audit of Theorems 61 and 65 in edition 96. Line numbers count blanks in [Moving96.tex](../paper/Moving96.tex) and [Sharp96.tex](../paper/Sharp96.tex). The first two parts check the existing proofs. The last three give further estimates for review. Throughout, the rate is fixed strictly between zero and the onset. Constants may depend on the rate, the choice of the starting site \(J\) in the moment hypothesis, and its moment sequence.

**Verdict.** Both stated results survived the audit. The role of the physical origin in 61 and the distinction between the product constraint and a genuine order-\(d\) filter in 65 are essential. I would expressly state the truncation convention in line 79 of Sharp96 and the causal inversion used in line 87. I give the details below.

## I. Theorem 61

* **1–15.** Under the two moment constraints, the forward tap recurrence at \(j>B\) gives a recurrence for the polygon at \(j\ge B\) by absolute summation, as in §246. The physical polynomial is \(r^d P_d(x/r)\). After dividing by \(p_j\) the polygon obeys \(P_d\), and the reversal acting on the weighted errors has coefficients \([x^{d-k}]P_d(x)\,s^k\) in delay \(k\). The indexing puts the impulse at \(N=B+d\), including when \(B=0\). The scalar \(Y_i\) is the normalized polygon. Its errors have the opposite sign to the height errors. Changing the sign of both slots leaves the Hessian term unchanged.
* **17–24.** The projection is well defined for all positive \(d\), including \(d=1\) where the factor \(T\) does not cancel. The qualification on rate is necessary. For example, estimates using the product over \(\mu^j\) need \(\mu<1\).
* **26–27.** Once \(B\ge J\), subtracting \(B+d\) from \(T_d+d(B-J)\), with \(T_d=\binom d2\), leaves \(T_d-d-J+(d-1)(B-J)\). For \(B<J\) the finitely many exceptional rows cost \(\exp(O_\lambda(d))\mu^{T_d}\). Both estimates give \(\eta=O(\mu^N)\). At fixed \(d=1\) one retains a fixed loss of \(\mu^{-1-J}\), allowed at fixed rate. Infinite support and domination by the first surviving late mode give \(\epsilon>0\). No division by the first residual is needed.
* **27–32.** At coefficient radius one the inverse products are bounded by convergent products of \((1-s\mu^j)^{-1}\) and the single-factor bound for \(T^{-1}\). At radius \(\mu^{-1}\) only the forward \(C_d\) needs to be summable. Its denominator has inverse cost \((1-s)^{-1}\). Both \(C_d^*\) and its inverse preserve the strictly negative half-line, so \(P_+ C_d^* P_+ (C_d^*)^{-1}f=f\). This establishes the lower comparison with \(\epsilon\), including when \(e_0=0\).
* **34–41.** The weighted recurrence reads \(P_+A_d g=-f\). For \(g_*=-A_d^{-1}C_d^*\Psi\), \(Tg_*=-C_d^{-1}C_d^*\Psi\). The latter filter is unitary on the bilateral line. For \(P_+A_dv=0\), commute the convolution factors to obtain
  \[
  \langle Tg_*,Tv\rangle=-\langle\Psi,(C_d^*)^{-1}A_d v\rangle=0.
  \]
  A unilateral adjoint could introduce a boundary error. Bilateral convolution followed by projection avoids it. Since \(T\) is invertible the minimizer is unique.
* **43–48.** The weight \(\mu^i\) increases to the left. At \(i<0\) a term involving \(\Psi_{i+k}\) has \(k\ge-i\), hence \(\mu^i\le\mu^{-k}\). Young's inequality on the extended sequence bounds the weighted negative half after applying the adjoint. A causal convolution on that half uses only earlier negative entries and costs at most its absolute coefficient norm with weights \(\mu^k\). In particular there is no need for an anticausal inverse estimate at radius \(\mu^{-1}\).
* **50–54.** The discarded part has ordinary norm at most \(C\mu^N\epsilon\). The right correction is supported at nonnegative indices and cancels exactly the change of the constrained rows. If \(B>0\), the polynomial degree \(d<N\) makes this correction zero. At \(B=0\) the term at the fixed origin can affect row zero and the correction is needed. The negative estimate persists.
* **56–57.** The global lower curvature bound of §252 may be used from site zero to control all the past, including the prefix before \(B\). For a competitor on the upper price scale, the unweighted errors through \(N\) are uniformly small since \(p_j\ge p_N\) there. Positive quadratic curvature then gives the weighted square sum on that whole half-line. On the right use \(A_d^{-1}\) after subtracting the contribution of the left half. Undoing the weights, the left inputs have absolute sum at most \((\sum_{i<0}s^{-2i})^{1/2}\|g\|_2\). The unweighted inverse has one factor \((1-x)^{-1}\), so its coefficients are bounded, which suffices on absolutely summable forcing. This proves a uniform \(O(\eta)\) bound on every unweighted error. The fixed origin, interior margin at every other site, §70 and physical decay give admissibility of the trial. The noise surcharge is zero.
* **59–63.** In a cell at \(j=N+i\), the weight \(p_j/p_N=s^{2i}\) cancels the two powers of \(s^{-i}\) from physical displacements. The resulting pair is \((g_i,s^{-1}g_{i+1})\) up to common sign. The coefficients of the stationary sum are \(b/2\) and \(sa\) for the square and the neighbor product. They equal \(U(1+\xi^2)\) and \(2U\xi\). To justify smoothness at the first cell, the slope at zero is strictly negative by convexity and a negative interior value. The switch at zero stays fixed under right-height variations. Every other cell has two distinct interior switches by §147. Their moment vectors are independent. At fixed rate, convergence to the stationary pair and finitely many early cells give uniform local bounds. In particular the quadratic form controls the whole square norm on the fixed-origin subspace by using cells \(j\ge1\).
* **65–70.** Bounded third derivatives give a relative cubic remainder \(O(\eta)\) by taking the supremum of one unweighted displacement and summing the weighted squares of the other two. The first variation cancels at the unrestricted solution by absolute convergence and the fixed origin. In the mixed product with \(g_\#\), the coefficient error is \(O(\mu^{N+i})\). The weighted negative norm bounds the sum by Cauchy–Schwarz, with at most \(\mu^{-1}\) for the adjacent coordinate. For \(i\ge0\) ordinary square summability suffices. Cells strictly before the origin contribute zero to the stationary form on the fixed-origin subspace.
* **72–78.** The variation \(g-g_\#\) is homogeneous and has norm \(O(\epsilon)\). It need not have the extra negative weight. Keeping \(g_\#\) in one slot and discarding only the positive quadratic term in the variation is therefore important. The error in the leading energy is \(O(\mu^N\epsilon^2)\). Finally the inverse adjoint on the point mass projects to the same point mass because the constant term is one. This verifies the last assertion whenever the indicated normalization exists.

## II. Theorem 65

* **1–17.** The coefficients are real, nonzero and absolutely summable, and \(B\ge J\). Here \(b_n=c_n z^{(B-J)n}\) is signed even when \(c_n>0\). The argument permits \(q=0\). All estimates are uniform as \(B\) increases independently of \(d\). At \(B=0,J=0\), \(p_{2d}=\lambda r^{2d}\), \(4T_d=2d(d-1)\), and \(c_d^2\sim K^2\theta^{2d}d^{-3}\) on the certified interval. The stated constant agrees.
* **19–30.** Multilinearity or finite Cauchy–Binet followed by absolute convergence gives the determinant sum. For fixed \(d\), the absolute Vandermonde is bounded on the compact node interval, so this step needs no positivity. All normalized terms are defined because no selected initial mass vanishes. The geometric product is positive for real \(q_B\) with \(|q_B|\le |q|<1\). Both it and its reciprocal are bounded uniformly by absolute convergence of the logarithms.
* **32–39.** For increasing selected indices \(p_i=i+\delta_i\), \(0\le i<d\), the ratio of the main Vandermonde powers in modulus is exactly \(\mu^{2\sum_i(d-1-i)\delta_i}\). For each displaced later index, the positive differences \(p_j-p_i\), \(i<j\), are distinct. Thus the product of the remaining factors costs at most \(\prod_{m\ge1}((1+\mu^m)/(1-\mu^m))^2\) per such index. The ratio of masses contributes at most \(C^\ell u^{|\kappa|}\), also when some early adjacent ratios exceed one. Summing over ordered positive parts gives an upper bound proportional to \((C_1u/(1-u))^\ell\mu^{\ell(\ell-1)}\). It remains summable against any fixed exponential in \(\ell\). This uniform majorant is the reason one can pass to limits with signs.
* **41.** For each fixed partition the node factors are unchanged when replacing the masses by the geometric ones. The displacement products of actual masses approach their geometric counterparts uniformly, since the factor \(z^{(B-J)|\kappa|}\) is bounded by one. For \(q_B\ne0\) the Cauchy determinant numerator is \(q_B^{T_d}\prod_{i<j<d}(z^i-z^j)^2\), exactly the leading subset weight in that model. At zero use the normalized partition terms, whose empty term is one and whose nonempty terms vanish. Dividing actual determinants by the geometric leading weight at zero would be invalid. Uniform domination proves the claimed comparison.
* **43–52.** For all large \(d\) the normalized determinant is separated from zero. The ratio of the first-subset weights equals \(b_d\mu^{2T_d}D_d^2\), \(D_d=\prod_{j=1}^d(1-z^j)\). The adjacent normalized determinant factors tend to the same positive expression for each common \(B\). Thus \(h_d\) can have either sign, with \(|h_d/h_{d-1}|=O(\mu^{2d-2})\). The rectangular Vandermonde cofactors are, up to a common sign and Vandermonde factor, the coefficients of the monic polynomial on the subset. Their absolute sum after factoring out the Vandermonde is at most \(\prod_{n\ge0}(1+\mu^n)\). Consequently the sum of absolute entries of the inverse is \(O(|W_{d-1}/\Delta_d|)=O(1/|h_{d-1}|)\). This strong norm avoids a dimension factor in the perturbation.
* **54–61.** The bordered-determinant formula gives a monic degree-\(d\) polynomial and orthogonality by duplication of a row. On a subset with \(\ell\) displaced indices the product retains the first \(d-\ell\) factors. All products are bounded by \(\prod(1+\rho\mu^n)\) for any fixed finite \(\rho\). The omitted and added factors cost \(O_\rho(\mu^{d-\ell})\) by telescoping. The preceding majorant absorbs \(\mu^{-\ell}\). This proves the claimed rate in coefficient norm.
* **63–69.** Subtraction of \(\widetilde Q_d(1/x)\) inside the functional gives a polynomial of degree below \(d\) after division by \(1-xt\). In the modified determinant with rows \(R_j=\mathcal L(t^{j+k}/(1-xt))\), replace \(R_j\) by \(R_j-xR_{j+1}\) in ascending order for \(0\le j<d\). This leaves the ordinary first \(d\) rows. Subtract their combination with coefficients \(1,x,\ldots,x^{d-1}\) from the row of resolvents in the bordered determinant. The remainder is \(x^d R_d\), cancelling the reversal factor \(x^{-d}\). The formula is an identity of formal series including degree zero. In the reciprocal-product argument one needs radius \(\sigma<1\) due to the unit node. The same telescoping as in line 61 actually gives an \(O_\sigma(\mu^d)\) norm error from \(1/V\).
* **71–75.** The price scale gives \(O(|h_d|)\) displacements through the seam \(B+2d\) and controls their weighted squares. For the first \(d\) rows, writing \(e=\max_{j<2d}|u_j|\), one has \(\|E\|_{1\to\infty}\le e\) for the Hankel perturbation, \(\|H_d^{-1}\|_{\infty\to1}\le C/|h_{d-1}|\) and right column perturbation at most \(e\). Since \(e/|h_{d-1}|=O(\mu^{2d-2})\), the fitted matrix is invertible. Its solution differs by at most \(C e(1+\|Q_d\|_1)/|h_{d-1}|\) in coefficient norm. Competitors of smaller order can first be padded by zero roots as in §246. A genuine order below \(d\) would in fact contradict invertibility of the perturbed matrix.
* **77–84.** The product recurrence has degree \(2d\), so for the nonnegative constraint rows it uses no sites before \(B\). Zero extension to the left of \(B\) concerns this constraint only. Arbitrary competitors may also change their earlier prefix. For a lower bound the earlier cell remainders may be discarded after tangent subtraction. The product on the right has forcing \(-1\) at index zero, because \(\mathcal L(Q_d\widetilde Q_d)=h_d\). The full forcing converges in weighted absolute sum as claimed. A bounded square norm of the entire negative part controls the unbounded past when passing to the constraint. The limiting filter is \(V(sL)^2\), with a causal summable inverse. Thus the bilateral minimum before multiplication by \(U\) is one. Both the site \(B+2d\) and the factor \(p_{B+2d}\) follow from the product degree.
* **86–87.** A free solution of the product constraint alone need not realize an order-\(d\) design. Specify the errors at sites \(2d-K,\ldots,2d-1\) relative to \(B\), leaving the preceding data unchanged. When \(K<d\) this preserves all first \(d\) seeds and also the next value. Fit the monic polynomial to the first \(d\) rows of these data. The row of index \(j\) determines value \(j+d\) from the preceding \(d\) values, so induction reproduces every prescribed value through \(2d-1\). Propagating with that same polynomial gives the product equation exactly. The right part of the weighted error is uniquely recovered by the causal inverse of the product acting on the forcing minus the contribution of the negative part. Operator convergence gives strong convergence for fixed \(K\), then square summability permits \(K\to\infty\).
* **89.** The reversal perturbation costs at most \(C\rho^d\mu^{2d-2}=O_\rho(\mu^d)\) for \(1<\rho<1/\mu\). On the circle the limiting denominator has one simple interior root and no boundary zero. Rouché, conjugation and the lower bound after removing \(1-x\) give a unique real root \(1/t_*\) with \(t_*=1+O(\mu^d)\). Matching the value at \(d-1\) fixes the positive sign of its residue coefficient in the impulse sequence. The contribution of the analytic remainder in the tap formula is \(O((\rho t_*)^{1-i})\) relative to the leading geometric factor at \(i\ge d\). Earlier taps agree because the fit also preserves the value at \(d\). All physical modes decay. The fixed origin and physical decay give the affine moments. The global quadratic upper bound for the tangent remainder is needed because the normalized pole \(t_*\) may exceed one. This establishes feasibility for every width and gives the correct upper constant.

## III. A stronger estimate for the prescribed trial

Keep the notation of Theorem 61. Let \(E(g)\) be the integral excess divided by \(p_N\), evaluated in weighted coordinates. On the competing scale considered in line 57 the whole segment from \(g_\#\) to \(g\) stays within \(O(\eta)\) in unweighted heights. Positive cell curvature in §252 therefore gives
\[
 E(g)\ \ge\ E(g_\#)+DE(g_\#)[v]+c\|v\|_2^2,\qquad v=g-g_\# .
\]
For the derivative, Taylor expansion in each cell and summation give
\[
 |DE(g_\#)[v]-2\mathcal Q_N(g_\#,v)|
 \le C\eta\epsilon\|v\|_2.
\]
One displacement is bounded by the unweighted supremum and the other by the weighted square norm. As in lines 65–75, the homogeneous constraint, weighted left bound and distance to \(g_*\) give
\[
 |\mathcal Q_N(g_\#,v)|\le C\mu^N\epsilon\|v\|_2 .
\]
Completing the square in \(\|v\|_2\), and remembering the zero noise surcharge of the trial, proves
\[
 0\le p_N E(g_\#)-\mathcal P_{B,d}\le C p_N \mu^{2N}\epsilon^2 .
\]
Thus the cost of the specific projected trial has relative error \(O_\lambda(\mu^{2N})\). The stationary formula itself retains its original \(O_\lambda(\mu^N)\) estimate. Any competitor costing at most the projected trial satisfies \(\|g-g_\#\|_2\le C\mu^N\epsilon\).

## IV. A first correction to the free price in exact determinant units

This argument gives an exponential estimate without any assumed rate of convergence of the consecutive mass ratios. Under Theorem 65, set
\[
 h_d=\Delta_{d+1}/\Delta_d,\quad \alpha_d=V_d'(0)-V_{d+1}'(0),
 \qquad M=B+2d .
\]
All estimates below are uniform in \(B\ge J\) and the noise width. Then
\[
 \boxed{\displaystyle
 \frac{\mathcal F_{B,d}}{U p_M h_d^2}
 =1+2r\left(\mu+\frac{2}{1-z}\right)\alpha_d+O_\lambda(\mu^{2d}),\qquad
 \alpha_d=z^d+q_B z^{d-1}+o_\lambda(\mu^d).
 }
\]
The second expression only identifies the first-order term. Substitution of that expression generally weakens the remainder to \(o_\lambda(\mu^d)\). These formulas allow cancellation of the first correction.

### 1. The forcing

Write \(R_k(x)=\Delta_k[\mathcal L/(1-xt)]/\Delta_k\). The reciprocal-product proof gives \(\|R_{d+1}-1/V\|_\sigma=O_\sigma(\mu^d)\) for \(0<\sigma<1\). Indeed on a subset of length \(\ell\) all factors below \(d+1-\ell\) agree and each inverse product is bounded by \(\prod_{j\ge0}(1-\sigma\mu^j)^{-1}\). Telescoping gives the claimed error after using the partition majorant. More generally, the same row identity as in §298 gives for \(j\le k\) near \(d\)
\[
 \sum_{i\ge0}\mathcal L(t^i Q_k Q_j)x^i
 =h_k x^{k-j} V_j(x)R_{k+1}(x).
\]
Consequently these series have norm at most \(C_\sigma|h_k|\) at radius \(\sigma\), even for signed data.

By eventual invertibility of the Hankel sections, monicity and orthogonality,
\[
 tQ_d=Q_{d+1}+\alpha_d Q_d+\beta_d Q_{d-1},
 \qquad
 \alpha_d=\mathcal L(tQ_d^2)/h_d,\qquad
 \beta_d=h_d/h_{d-1}.
\]
To see this without any assumption on small sections, subtract the three displayed terms from the left. The coefficient at degree \(d\) is killed by the derivative definition of \(\alpha_d\). Pairing with \(Q_{d-1}\) gives \(\beta_d\), since \(tQ_{d-1}\) is monic of degree \(d\). The remaining polynomial of degree at most \(d-2\) is orthogonal to all polynomials of degree at most \(d-2\), so invertibility of \(H_{d-1}\) gives zero. The estimates of §298 give \(\alpha_d=O(\mu^d)\), \(\beta_d=O(\mu^{2d})\) and \(|h_{d+1}/h_d|=O(\mu^{2d})\), with fixed powers of \(\mu^{-1}\) absorbed into constants. Insert this recurrence in
\[
 \mathcal L((tQ_d)^2/(1-xt))/h_d .
\]
Every term containing \(Q_{d+1}\) costs \(O_\sigma(|h_{d+1}/h_d|)\) in coefficient norm. The other terms cost \(O_\sigma(|\alpha_d|^2+|\alpha_d\beta_d|+|\beta_d|)\) by the mixed identity, including the \(Q_{d-1}^2\) term because \(|\beta_d|^2|h_{d-1}/h_d|=|\beta_d|\). Hence
\[
 f_i=s^i\mathcal L(t^i Q_d^2)/h_d \quad (i\ge0),
 \qquad
 f=\delta_0+s\alpha_d\delta_1+O_{\ell^1}(\mu^{2d}).
\]
Here \(\delta_j\) denotes a unit point mass and \(\sigma=s\) was used at the final step.

### 2. The linearized optimum

Put \(A=V_d(sL)^2\), \(T=1+\xi L\), \(C=A/T\). For the affine constraint \(P_+Ag=-f\), the stationary minimum divided by \(U\) is
\[
 m_d=\|P_+(C^*)^{-1}f\|_2^2,\qquad
 g_*=-A^{-1}C^*P_+(C^*)^{-1}f .
\]
The proof is precisely the projection in §282. The constant coefficient of \(C^{-1}\) is one and the coefficient of \(L\) is
\[
 \xi-2sV_d'(0)=\xi+\frac{2s}{1-z}+O(\mu^d).
\]
Since all other coefficients are bounded in absolute sum at unit radius, applying the inverse adjoint and projecting gives
\[
 m_d=1+2r\left(\mu+\frac{2}{1-z}\right)\alpha_d+O(\mu^{2d}).
\]

### 3. Comparing the true constrained designs to this optimum

The following details ensure the accuracy of \(m_d\) at second order. Use the full weighted errors \(g_i=s^i(\widetilde Y_{2d+i}-Y_{2d+i})/h_d\) from the physical origin, with earlier prefix sites interpreted as in §282 and with zero extension before the origin. This agrees with the truncated sequence of §299 wherever that constraint uses it.

Consider any trial of cost \(O(p_M h_d^2)\). Curvature through \(M\) gives \(\|P_{\{i\le0\}}g\|_2\le C\), and §298 gives \(\|\widetilde Q_d-Q_d\|_1=O(\mu^{2d})\). Write
\[
 \widetilde A=V_d(sL)\widetilde V_d(sL),\qquad
 \widetilde f_i=s^i\mathcal L(t^i Q_d\widetilde Q_d)/h_d\quad (i\ge0).
\]
Choose \(s<\tau<1\). In coefficient norm at delay radius \(1/\tau\), the change \(\widetilde A-A\) is \(O(\mu^{2d})\) since \(s/\tau<1\). Both causal inverses are uniformly bounded there by convergence to \(V(sL)^{-2}\). The mixed determinant identity of §298 gives \(\widetilde f-f=O(\mu^{2d})\) at the same radius. The past contributes bounded square norm with forward weight \(\tau^{-i}\) since this weight is at most one for \(i<0\). Apply the causal inverse to the right rows, after subtracting that contribution. This proves
\[
 \|g\|_2+\|(\tau^{-i}g_i)_{i\ge0}\|_2\le C,\qquad
 e=P_+Ag+f,\qquad \|e\|_2\le C\mu^{2d}.
\]
The same right-tail estimate applies to \(g_*\). On the left
\(\|(\mu^i g_{*,i})_{i<0}\|_2\le C\)
by the proof of §282, since \(V_d\) is bounded at fixed coefficient radius \(s/\mu\) and \(T^{-1}\) costs at most \(1/(1-s)\) at delay radius \(1/\mu\). For \(v=g-g_*\), \(v-A^{-1}e\) is homogeneous, so
\[
 |\mathcal Q_\infty(g_*,v)|\le C\mu^{2d},
 \qquad\mathcal Q_\infty(g)=U\|Tg\|_2^2 .
\]

To account for the physical origin let \(g^\circ=P_{\{i>-M\}}g_*\). It differs from \(g_*\) by \(O(\mu^M)\) in square norm and retains the left weighted estimate. Let \(\mathcal Q_M\) be the actual quadratic form in §283 with this seam. For \(w\) vanishing at and before the origin,
\[
 |(\mathcal Q_M-\mathcal Q_\infty)(g^\circ,w)|\le C\mu^M\|w\|_2 .
\]
Use \(w=g^\circ\) and \(w=g-g^\circ\), together with stationary orthogonality up to \(O(\mu^{2d})\). The discarded term \(\mathcal Q_M(g-g^\circ)\) is nonnegative. Since \(M\ge2d\), the result is \(\mathcal Q_M(g)\ge U m_d-O(\mu^{2d})\).

For passage from this quadratic estimate to the actual cost, choose an integer \(K\) so that \(\tau^K<\mu\). For \(i\le Kd\), all unweighted errors have modulus at most \(C|h_d|s^{-Kd}\), which is \(O(\mu^{2d})\) since \(|h_d|\le C\mu^{d(d-1)}\). The cubic Taylor bound through the cell with right endpoint \(Kd\) therefore costs \(O(\mu^{2d})\) in units \(p_M h_d^2\). The remaining cells cost \(O(\tau^{2Kd})\) in both the quadratic form and the tangent-remainder sum by the right-tail estimate and the global upper bound from §248. This avoids any uniform smallness assumption for the normalized pole tail. It proves the lower bound in the claimed units.

For the upper bound prescribe \(g_*\) on \(-d+1\le i<0\) and zero farther left. This negative part differs from the optimal one by \(O(\mu^d)\) in square norm. In the original heights the prescribed displacements are \(O(|h_d|)\). Fit the first \(d\) rows and propagate the resulting polynomial as in §299. The seed data agree through site \(d\) of the suffix. Every estimate on the fitted polynomial in §298 follows directly from those input errors. Admissibility follows from the same contour argument as in line 89, with constants independent of the length of the retained past. The causal inverse on the right proves the displayed norm and residual bounds without any initial cost assumption. Subtract the stationary constraint. Bounded causal inversion of \(A\) gives \(\|g-g_*\|_2=O(\mu^d)\). This time \(\mathcal Q_M(g-g^\circ)=O(\mu^{2d})\), so the preceding expansion also yields the upper bound. This proves the first assertion of Part IV.

### 4. The first correction coefficient

Subtract \(V'(0)\) from the derivative formula of §298 before comparing to geometric masses. For a subset with displacement length \(\ell\), the derivative difference has modulus at most \(C\mu^{d-\ell}\). After division by \(\mu^d\), the partition majorant still sums against \(\mu^{-\ell}\). For each fixed partition the mass comparison of §297 tends uniformly to zero, so the real and geometric derivatives differ by \(o(\mu^d)\), including their determinant normalizations.

For the geometric case let \(t=q_B\) temporarily denote the mass ratio, and \(Q_d(x)=\sum p_j x^j\). The rational function \(\sum_{j=0}^d p_j/(1-z^j x)\) vanishes at \(x=t z^k\), \(0\le k<d\). Its numerator after clearing the denominators is proportional to \(\prod_{k<d}(x-tz^k)\). Evaluate at \(z^{1-d}\) and \(z^{-d}\), taking the ratio to obtain
\[
 V_d'(0)=\frac{p_{d-1}}{p_d}
 =-\frac{1-z^d}{1-z}\frac{1-t z^{d-1}}{1-t z^{2d-1}}.
\]
At \(t=0\) this means the continuous extension in the normalized partition formula. Subtract the same expression at \(d+1\) and apply the comparison above to prove \(\alpha_d=z^d+q_B z^{d-1}+o(\mu^d)\).

## V. The correction in the original mass normalization

On the closed interval of Theorem 64, let \(t=\theta z^B\) and \(L(t)=\prod_{i,j\ge0}(1-tz^{i+j})^{-1}\). Then at each fixed rate, uniformly over all prefixes and noise widths,
\[
 \boxed{\displaystyle
 \frac{\mathcal F_{B,d}}
 {U p_{B+2d} b_d^2\mu^{4T_d}D_\infty^4}
 =1+\frac{3t L'(t)}{d^2 L(t)}+O_\lambda(d^{-3}).
 }
\]
The denominator here uses the actual mass \(b_d\). Replacing it by its first asymptotic term introduces a separate correction of order \(1/d\).

Indeed in §263 the singularity has the form \(x(w)+h(w)\sqrt{1-w/\rho}\) with \(x,h\) analytic on a larger disk and \(h(\rho)>0\). Taylor expand \(h\) at \(\rho\) through quadratic order. The remainder is \((1-w/\rho)^3\) times another analytic function on a larger disk. Convolving its exponentially decaying rescaled coefficients with the coefficients of \((1-w/\rho)^{7/2}\) gives \(O(n^{-9/2})\) in the rescaled coefficients. Split the convolution at \(n/2\) to obtain this bound. The first three powers have the binomial expansions from Stirling's formula. Thus, for some constants \(a,b\),
\[
 c_n=K\theta^n n^{-3/2}(1+a/n+b/n^2+O(n^{-3})),\quad
 \log(c_{n+1}/c_n)=\log\theta-\frac{3}{2n}+\frac{a'}{n^2}+O(n^{-3}).
\]
Denote \(Z_d=\Delta_d/W_d\). Write \(Z_d(\kappa)\) for its term with displacement partition \(\kappa\), zero if its length exceeds \(d\). At fixed partition, going from size \(d\) to size \(d+1\) adds the initial node and shifts all previously selected indices up by one. The new quotient of normalized Vandermonde factors equals
\[
 \prod_{j=1}^{\ell}
 \left(\frac{1-z^{d+1-j+\kappa_j}}{1-z^{d+1-j}}\right)^2
 =1+O(\mu^{d+1-\ell}).
\]
The logarithmic bound follows by summing over distinct positive exponents. Therefore the normalized node weights have a limit \(K_\kappa\) with the same relative error, obtained by telescoping the successive quotients. With geometric masses the limiting partition term is \(Z_\infty(\kappa)=K_\kappa t^{|\kappa|}\). Summing gives \(L(t)\) by §297. Absolute convergence, with all polynomial moments of \(|\kappa|\), holds on every smaller disk \(|t|\le u<1\) by choosing a slightly larger \(u\) in the majorant.

Restrict to \(m=|\kappa|\le d/2\). The remaining terms of either partition sum cost \(O(e^{-c d})\) by the same majorant. Write \(\rho_n=c_{n+1}/c_n\). The mass factor at size \(d\) relative to its geometric counterpart has logarithm \(O(m/d)\). The mass factor from size \(d\) to size \(d+1\) has logarithm
\[
 \sum_{j=1}^{\ell}\log\frac{\rho_{d-j+\kappa_j}}{\rho_{d-j}}
 =\frac{3m}{2d^2}+O\!\left(\frac{(1+m)^2}{d^3}\right).
\]
Indeed the change of the \(1/n\) term is \(3\kappa_j/(2(d-j)(d-j+\kappa_j))\), and the changes of the other terms sum within the error shown. These comparisons are between factors with the same sign, even for odd \(B\). The empty partition needs no logarithm. Combining the mass and node estimates and summing over partitions gives
\[
 Z_d=L(t)+O(d^{-1}),\qquad
 Z_{d+1}-Z_d=\frac{3t L'(t)}{2d^2}+O(d^{-3}).
\]
Since \(L\) stays bounded away from zero, use \(h_d=b_d\mu^{2T_d}D_d^2 Z_{d+1}/Z_d\) and \(D_d/D_\infty=1+O(\mu^d)\). Squaring and applying Part IV proves the stated formula. For explicit evaluation one can use \(L'(t)/L(t)=\sum_{k\ge1} t^{k-1}/(1-z^k)^2\), valid by absolute convergence.

These refinements are mathematical arguments. They do not certify the numerical computation of exponentially small signed determinants or the full nonlinear optimization in floating point.
