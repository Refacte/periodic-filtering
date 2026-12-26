# Theorem 48 and the full second-order displacement

Technical review for edition 93. Line references use [Crossing92.tex](../paper/Crossing92.tex) and [Tie91.tex](../paper/Tie91.tex) as retained in this edition. The [fixed-seam supplement](SharpGain92.md) gives the longer calculation. I found no false claim in Theorem 48 under its compact, positive-rate and bounded-parameter hypotheses. Below I give the line checks, a derivation of the missing quartic coefficient with both optimizations included, and an independent numerical evaluation from those formulas. The formal and numerical scope is stated separately at the end.

## Attack on the saving proof

* **Lines 220–229.** The price here is the unpenalized prefix integral in units \(p_B\). The summation is over cells \(B-l\) for \(1\le l\le B\), including the cell incident to the seam. Both the seam height and the origin are fixed. The free indices are \(1\le l<B\). Affine tangent subtraction would leave exactly the same variations, because at each free site the two linear terms sum to zero. For fixed continuation the tail integral cancels. The noise penalty depends on the taps and needs the separate feasibility argument in line 300. The uniform estimate is an **absolute** error on bounded seam sets. Its statement does not imply a relative equivalent when \(E\to0\) with the budget.
* **Lines 231–239.** For the gradient at physical site \(j=B-l\), the incident derivatives are the right derivative from cell \(j-1\) and the left derivative from cell \(j\). The first is divided by \(r\) after taking the gradient in the \(r^{-l}\) metric, since \(p_{j-1}/p_j=1/r\). This gives exactly \(P\) as the quadratic part of the centered stationarity equation. The triples in both \(\alpha\) and \(\kappa\) run in increasing physical index. In particular the left neighbor of the reflected sequence carries a factor \(\sigma\), and the right neighbor carries \(1/\sigma\). Swapping these factors would incorrectly select the unstable root. The identity \(DP(\alpha)[\kappa]=P(\alpha+\kappa)-P(\alpha)-P(\kappa)\) accounts for both mixed terms.
* **Lines 240–245.** The row multiplier in backward indexing is \(D_0(v)=av+b+ra/v\). Both positive bases \(r\) and \(\sigma^2\) have strictly positive denominators. A geometric pair in the inner product contributes \(\sum_{l\ge1} (uv/r)^l=uv/(r-uv)\). Every product involved has modulus below \(r\) since \(\max(r,|\sigma|,\sigma^2)=r<1\). The lower index 1 excludes the fixed seam. The factor \(1/2\) is required by the integral of the residual along the correction. I also recovered the coefficient from a different expression using only the diagonal and first off-diagonal of the Hessian, as detailed below.
* **Lines 246–254.** The leading seam parameter is \(u-1\) in the \(\delta=y_B\) coordinates. The four gains below agree with both enclosures in [moments92.log](../computations/moments92.log) and [the earlier supplement](SharpGain92.md). To use these in the common \(\epsilon=y_N\) scale, the leading conversion factor for the quartic price is \(z^{-4K}/r^K\). Subtracting the displayed gains directly from the common price would be wrong.
* **Lines 259–267.** Put \(d_0=|\delta|\) and \(\eta_l=d_0\mu^{-l}\). The true centered triple is \(\delta z^{-l}\alpha+O(\eta_l^2)\). The displacement \(h=\delta E\sigma^l\kappa\) obeys \(|h|\le C d_0 (r\mu)^l\). The uniform constant absorbs the neighbor factors because the interval stays away from zero and \(z,\sigma\) are nonzero. The linear coefficient annihilates \(h\) by \(a\sigma^2+b\sigma+ra=0\). In the cross term \(z^{-l}\sigma^l=r^l\) exactly, including both signs. The self-interaction has base \(\sigma^2\). Thus \(\gamma_l=EU r^l+E^2 V\sigma^{2l}\). This also shows why replacing \(rz\) by \(r\mu\) would fail.
* **Line 268.** Differencing the cubic and higher row terms costs \(O(\eta_l^2 |h|)=O(d_0^2 r^l\eta_l)\), using a derivative bound along the segment. Merely subtracting separate absolute Taylor estimates would lose the small factor \(|h|\). For each of the boundedly many initial physical sites \(j\), the quantity \(\eta_l\asymp\mu^j\) is bounded both above and below. The reflected perturbation of each free neighboring height is \(O(d_0^2r^l)\) there and all the required restricted derivatives are bounded. At \(j=1\) the left endpoint of the first cell is fixed. Omitting the fictitious left displacement costs \(O(d_0(r\mu)^B)=O(d_0^2 r^B)\). There is no need to differentiate through a negative perturbation of the origin.
* **Lines 270–276.** In backward order the stationary Hessian has upper and lower entries \(a\) and \(ra\). These are adjoint in the \(r^{-l}\) inner product. The roots of \(a v^2+bv+ra=0\) are \(\sigma=rz\) and \(1/z\). Only the first lies in the weighted space. Acting on each \((\rho^l-\sigma^l)/D_0(\rho)\) yields \(\rho^l\) and the seam value vanishes. The bound \(O(r^l)\) follows from the relative moduli and the denominator bound. This inversion does not rely on a finite matrix having a uniformly bounded inverse in unweighted coordinates.
* **Lines 277–280.** On the correction segment the neighboring extra changes are \(O(d_0^2 r^l)\), and the true deviations plus the reflection are \(O(\eta_l)\). Smoothness gives coefficient errors \(O(\eta_l)\) on the late sites. Consequently each Hessian application to the truncated \(w\) differs from its stationary row by \(O(r^l\eta_l)\). At bounded physical sites the constants may be enlarged as before. The omitted \(w_B\) in the last free row is \(O(r^B)\), absorbed since \(\eta_{B-1}\asymp\mu\). The Hessian here is the operator representing the second variation in the weighted metric.
* **Lines 283–289.** The smaller neighborhood may be chosen with \(r/\mu<1\) uniformly. Indeed \(r\approx0.3174\), \(\mu\approx0.5476\) at the threshold. However \(r/\mu^2>1\). The first sum is bounded by \(d_0(r/\mu)/(1-r/\mu)\). For the second sum use \(\eta_l^2\le(\sup_{l<B}\eta_l)\eta_l\) and \(d_0\asymp\mu^B\). Replacing the second estimate by \(O(d_0^2)\) would be incorrect. In fact, on a band with \(r>\mu^2\) uniformly, the second sum for large \(B\) is comparable to \(r^B\).
* **Lines 291–298.** The segment derivative is \(-\delta^2\langle g(s),w^{(B)}\rangle_r\), so that the sign of the correction is negative and the saving is positive. The leading residual is \((1-s)\delta^2\gamma\). Its integrated contribution is \(\delta^4\langle\gamma,w\rangle_r/2\). The remainder is bounded by \(C d_0^4\sum r^l\eta_l\). Extending the leading series costs \(O(d_0^4r^B)=O(d_0^5)\). At the corrected point the squared gradient is \(O(d_0^4\sum r^l\eta_l^2)=O(d_0^5)\). The norm of the correction tends to zero. The same local curvature and radial convexity argument applies with half the original radius and bounds the gain over every competing prefix. This last step is necessary because evaluating only the trial correction gives one inequality.
* **Line 300.** A second positivity proof is available directly from \(2|w_lw_{l+1}|\le w_l^2+w_{l+1}^2\) and \(b>(1+r)a\). In the weighted form the shifted square sum has factor \(r\), giving \(\langle w,Hw\rangle_r\ge (b-(1+r)a)\|w\|_r^2\). The force is nonzero for \(E\ne0\) since \(\gamma_l/r^l\to EU\) and \(U\) is separated from zero. For \(E=0\), exact stationarity and convexity settle the entire prefix. For bounded continuation parameters and the two fixed strides, the minimizer is \(O(d_0^2)\) from the reference in weighted norm. Heights remain in the positivity box away from the fixed origin through the required \(N+1\) sites, and the subsequent taps have multiplier \(0<tv<1\). Both designs therefore incur zero additional noise penalty. Nothing in this argument controls arbitrary sign-indefinite continuations.

## Full fourth-order price

Use the \(\delta=y_B\) coordinates until the last rescaling. Let \(W\) denote the degree-four homogeneous term of the stationary cell integral. In the notation of §203, with \(E_s=e^{-\lambda u}\) denoting the exponential at a switch, one obtains
\[
 W(x,y)=\sum_u\frac1{|k|}
 \left[\ell^2\left(\frac{j}{k}-\frac{E_s\ell}{2k^2}\right)^2
              +\frac{\lambda E_s\ell^4}{12 k^3}\right].
\]
In particular the denominator in the last term retains the sign of the switch slope. To verify the formula let the cell move along \((x,y)\) with parameter \(t\). The root has velocity \(v=-\ell/k\) and acceleration \(w=-(E_s v^2+2jv)/k\). Its slope becomes
\[
 k+(j+E_s v)t+\tfrac12 E_s(w-\lambda v^2)t^2+O(t^3).
\]
In the moving quadratic formula use \(\ell(t)=\ell+jvt+jwt^2/2+O(t^3)\). The coefficient of \(t^2\) in \(\sum\ell(t)^2/|k(t)|\) is \(6W\), since this sum equals half the second derivative of the displaced integral. Simplification yields the expression above.

### Third-order true orbit

Write \(P\) as in Theorem 48 and define
\[
 P_3(x,y,w)=W_2(x,y)/r+W_1(y,w),\qquad
 \alpha_j=(z^{-j},1,z^j),\quad
 \gamma=-\frac{P_3(\alpha_1)+\beta DP(\alpha_1)[\alpha_2]}
                   {a/z^3+b+ra z^3}.
\]
The denominator is nonzero by the two distinct stationary roots \(z\) and \(1/(rz)\), since \(z^3\) has smaller modulus than either. In the conjugating polynomial \(h(v)=v+\beta v^2+\gamma v^3\), the triple \(h(v/z),h(v),h(zv)\) kills the centered row through degree three. One way to make the formal calculation rigorous is to prescribe the initial centered height \(h(v)\) and insert the entire trial suffix \((h(z^i v))_{i\ge1}\) into the \(c_0\) equations of §212. Its residual is \(O(|v|^4)\) in the supremum norm. The bounded inverse at zero and continuity of the derivative give the same bound for the difference from the true local solution by integrating between the two suffixes. Hence, with \(x_i=z^i\),
\[
 y_{B+i}=\delta x_i+\delta^2 b_i+\delta^3 c_i+O(|\delta|^4),\quad
 b_i=\beta(x_i^2-x_i),\qquad
 c_i=\gamma(x_i^3-x_i)-2\beta b_i
\]
uniformly for \(i\ge0\). The \(-2\beta b_i\) term comes from inverting \(h\) at the seam. For any fixed negative \(i\) the same coefficients apply by smooth local inversion.

For the left summation one needs a uniform growing-distance bound. On the late sites set \(v_j=h^{-1}(y_j)\). Then \(v_{j+1}=z v_j+O(\mu^{4j})\). Summing backwards gives
\[
 |v_{B-l}-z^{-l}v_B|
 \le C\sum_{j=B-l}^{B-1}\mu^{-(j-B+l+1)}\mu^{4j}
 \le C'\mu^{4(B-l)}.
\]
Thus \(y_{B-l}=\delta z^{-l}+\delta^2 b_{-l}+O(\eta_l^3)\) where the third and higher terms are only bounded. The same inequality on the fixed initial sites follows by increasing the constant. This step protects the uniform remainder when the left end recedes.

### Cell remainder and two optimizations

Use the symmetric multilinear polarizations \(Q,T,W\) with repeated arguments understood, so \(Q(h,h)=Q(h)\). Let the true displacement pair be \(\delta X+\delta^2Y+\cdots\) and the trial minus true pair be \(\delta H+\delta^2J+\delta^3Z+\cdots\). The degree-four coefficient in the tangent remainder is exactly
\[
\begin{aligned}
 D_{\rm cell}={}&Q(J,J)+2Q(H,Z)
  +3T(H,H,J)+6T(X,H,J)+3T(Y,H,H)\\
 &+W(H,H,H,H)+4W(X,H,H,H)+6W(X,X,H,H).
\end{aligned}
\]
Every term contains at least two displacement factors from the trial minus true series, as required by the tangent subtraction. Using \([x]_i=(x_i,x_{i+1})\), take \(X=[x]_i,\ Y=[b]_i\) on both sides. The remaining pairs are as follows.

* On the left at \(i=-l\), set \(H=(u-1)(\sigma^l,\sigma^{l-1})\), \(J=Z=0\). These are the uncut reflected displacements in units of the signed \(\delta\).
* On the right at \(i=j+nK,\ 0\le j<K\), let \(A_c=\lambda^{-2}-q_\lambda\) and take the trial scalar coefficients
\[
 t_i=w_j+nd,\quad
 v_i=-(ndw_j+\tbinom n2 d^2)/A_c,\quad
 s_i=(\tbinom n2 d^2w_j+\tbinom n3d^3)/A_c^2.
\]
Then \(H=[t-x]_i,\ J=[v-b]_i,\ Z=[s-c]_i\). This is the next term of the exact recurrence of §204, including the cell crossing between residues \(K-1\) and 0.

Put \(D_{\rm raw}(\theta)=\sum_{i\in\mathbb Z}r^i D_{\rm cell}(i)\) for the leading reflected design with parameters \(\theta\). The actual conditional quartic coefficient is \(D_{\rm raw}(\theta)-\mathcal G(u-1)\), by Theorem 48. The following checks justify the \(O(d_0^5)\) remainder in units of \(p_B\) with all parameters in the competitive box.

* On a late left cell the integrated Hessian remainder after the quartic terms is \(O(\eta_l^3 d_0^2|\sigma|^{2l})\), with the same bound for errors in replacing the true pair through second order. The discount \(r^{-l}\) turns this into \(O(d_0^5(r/\mu)^l)\), summable on the chosen band. On each fixed initial physical cell, including the cut origin, the actual contribution is at most \(C r^{-l}d_0^2|\sigma|^{2l}=O(d_0^4 r^B)\) by a restricted local quadratic bound. The omitted terms of the infinite polynomial series from those initial cells and beyond are \(O(d_0^2(r\mu^2)^B+d_0^3(r\mu)^B+d_0^4 r^B)=O(d_0^5)\). The inequality \(r<\mu\) is essential for this estimate.
* On the right, take \(M>1\) with \(\sup r M^5<1\). The geometric power formula gives a fourth-order trial remainder bounded by \(C d_0^4(1+i)^4M^i\). The true base stays in a fixed regular neighborhood. The Taylor estimate for a tangent remainder \(\mathcal B(X,v)\) through total degree four has error \(O((|X|+|v|)^3|v|^2)\) locally. Outside a small displacement ball the same majorant absorbs the at-most-linear growth of the integral and the displayed polynomials. Substituting the pairs gives a summable \(O(d_0^5)\) error after discount, even when some normalized trial heights leave every compact set. The coefficient sums themselves are smooth in the rate and polynomial in the finite parameters. Each rate derivative adds at most polynomial growth in the indices to geometrically summable terms.

Let \(H_Q=\partial_\theta^2 Q_K\), \(g_C=\partial_\theta C_K\) at the quadratic minimizer \(\theta_0\). The optimized quartic coefficient in the \(\delta\) scale is
\[
 \boxed{D_K=D_{\rm raw}(\theta_0)-\mathcal G(u-1)
                 -\tfrac12 g_C^{\mathsf T} H_Q^{-1}g_C.}
\]
Indeed the minimizing parameters are \(O(d_0)\) from \(\theta_0\) by §217. On that ball, expand \(Q_K\) exactly, \(C_K\) through first order and \(D_{\rm raw}-\mathcal G\) through its value. The error is \(O(d_0^5)\) after the respective powers of \(\delta\). Minimize the remaining quadratic by substituting \(\theta_0-\delta H_Q^{-1}g_C\), feasible on a slightly enlarged uniform box by §§204 and 214. The same completion bounds the price from below for every minimizing vector. This argument avoids taking any derivative of an uncontrolled remainder.

### Conversion and displacement

Set \(a_*=z^{-K}\), \(b_*=b_{-K}\), \(c_*=c_{-K}\), \(t=r^K\). In the common signed final height one has \(\delta=a_*\epsilon+b_*\epsilon^2+c_*\epsilon^3+O(\epsilon^4)\). Thus in the notation of §§208–209 the new coefficient is
\[
 P_{N,K}=L_K\epsilon^2+M_K\epsilon^3+N_K\epsilon^4+O(|\epsilon|^5),\qquad
 N_K=\frac{Q_K(b_*^2+2a_* c_*)+3C_Ka_*^2 b_*+D_Ka_*^4}{t}.
\]
Here \(N_K\) denotes a price coefficient and is independent of the budget.

For clarity on the orbit amplitude write \(\mathcal A(\lambda)=\lim_j|y_j|/\mu^j\), and \(\alpha_0=\mathcal A'(\lambda_0)/\mathcal A(\lambda_0)\). In §213 let \(R_j=y'_j/y_j\). Uniform summability of the differences of \(R_j-j\mu'/\mu\), together with uniform convergence of the log amplitudes, proves \(\mathcal A\) is continuously differentiable and \(R_N=N\mu'/\mu+\mathcal A'/\mathcal A+O((N+1)\mu^N)\). For a sharper rate, write \(\psi(\lambda,x)=\log|f(\lambda,x)/z(\lambda)|\) from §213. Then
\[
 R_{j+1}-R_j-\mu'/\mu
   =\psi_\lambda(\lambda,y_j)+\psi_x(\lambda,y_j)y_jR_j .
\]
The smooth functions \(\psi_\lambda,\psi_{\lambda\lambda}\) vanish at zero. Differentiation gives
\[
 |R'_{j+1}|\le(1+C|y_j|)|R'_j|+C+C(j+1)^2\mu^j .
\]
The initial derivative at a fixed sufficiently late site is bounded by §212. Iteration gives \(R'_N=O(N+1)\). Hence for \(\Delta=\lambda_N-\lambda_0=O(|e|)\), \(e=y_N(\lambda_0)\) using the full-rate argument here,
\[
 \epsilon(\lambda_N)=e+e(N\eta+\alpha_0)\Delta+O(N^2|e|^3).
\]
This also follows by Taylor expanding the log ratio and exponentiating. Define
\[
 D_2=L_2-L_1,\quad D_3=M_2-M_1,\quad D_4=N_2-N_1,\quad
 J=D_2'(\lambda_0),\qquad \sigma_*=-D_3(\lambda_0)/J.
\]
Insert the expansion in the normalized price gap at its zero and use \(\Delta=\sigma_*e+O(Ne^2)\) from Theorem 47 inside the secondary terms. All coefficients on the right below are evaluated at the central rate:
\[
 \boxed{\begin{aligned}
 \lambda_N&=\lambda_0+\sigma_* e+
       (N\eta\sigma_*^2+\tau_*)e^2+O(N^2|e|^3),\\
 \tau_*&=\alpha_0\sigma_*^2-
     \frac{D_2''\sigma_*^2/2+D_3'\sigma_*+D_4}{J}.
 \end{aligned}}
\]
In particular the bounded residual from §218 has a limit. The sign of the amplitude contribution uses \(D_3=-J\sigma_*\).

## Independent numerical stress test

[quartic93.py](../computations/quartic93.py) evaluates the formulas using mpmath. Run Python with **-B** from this directory. Its [transcript](../computations/quartic93.log) uses both 85- and 110-digit runs with different symmetric cell cutoffs, rate steps and observation sites of the unconstrained orbit. It imports [tiecheck91.py](../computations/tiecheck91.py) only to obtain the unrestricted orbit in the amplitude derivative. It never solves or fits any finite-budget stride comparison. A separate moving-root primitive differentiation at an asymmetric displacement tests the switch formula through fourth order. The reflection gain is computed by expanding the quadratic form
\[
 \tfrac12\langle w,Hw\rangle_r=
 \sum_{l\ge1}r^{-l}\left(\tfrac b2 w_l^2+a w_l w_{l+1}\right)
\]
in its three geometric modes, providing a check on the expression in line 244. The quadratic gradient is checked at the stated minimizer, and positive definiteness is tested by Cholesky factorization. All runs are deterministic floating-point diagnostics. They give no rigorous enclosure of the amplitude slope or of the final decimal constants.

| Convention and stride | Raw quartic in seam units | Fixed-seam saving | Seed and drift saving | Final-site quartic coefficient |
|---|---:|---:|---:|---:|
| Prescribed 1 | 268.38937184 | 272.08028117 | 75.48410741 | 9376.25518995 |
| Prescribed 2 | 8.88789334 | 2.40269825 | 2.52029605 | 35707.91712876 |
| Free 1 | 154.59222616 | 81.79256065 | 77.28945286 | 4306.31139265 |
| Free 2 | 11.89810738 | 0.73062752 | 8.39098246 | 15131.83722285 |

The seam-scale fourth coefficient can be negative without any contradiction because the quadratic price is strictly positive. The common logarithmic amplitude derivative is approximately \(-0.3175463883076845234\). The two runs agree to within \(10^{-20}\) on the checked outputs.

| Convention | \(D_2''\) | \(D_3'\) | \(D_4\) | \(\tau_*\) |
|---|---:|---:|---:|---:|
| Prescribed | 98.98919022 | 1705.80281264 | 26331.66193881 | 97.57605150500359 |
| Free | 84.87494214 | 1035.95511481 | 10825.52583020 | 105.39698053110688 |

These independently computed values agree with the drift of the two parities in [the previous finite diagnostics](../computations/boundary92.log). A separate finite-budget proof would still need rigorous nonasymptotic inequalities. The analytic proof above uses the local regularity and uniqueness hypotheses of Theorem 47. No claim of a complete Lean proof is intended.
