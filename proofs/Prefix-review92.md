# Audit of Theorem 45 through the conditional price

Edition 92. Line numbers refer to [Tie91.tex](../paper/Tie91.tex) in edition 91. I checked lines 31–152, with special attention to the change from a stationary reflected prefix to the true optimum. No counterexample emerged on a sufficiently small closed positive band around the crossing. This review takes the uniform orbit bounds of §§75 and 106 and the identification of the crossing as inputs. It does not estimate a numerical cutoff in the budget.

## Local and trajectory terms

- **Lines 31–32.** Keep the two \(A\)'s distinct. In this proof \(A=\lambda^{-2}-q\) is the normalized stationary polygon height. The positive asymptotic amplitude from §106 is a different quantity. By §70, \(0<q<C_{\rm box}<\lambda^{-2}\), so the first \(A\) has a positive minimum here. The second gives \(|\delta|\asymp\mu^B\) uniformly. Also \(r,\mu\) stay bounded away from both zero and one.
- **Lines 36–42.** For a switch at \(s\), differentiation of the integral with a moving endpoint gives the second directional derivative \(2l^2/|k|\). Along the same displacement the root velocity is \(-l/k\), hence \(l'=-jl/k\) and \(k'=j-El/k\). It follows that \((l^2/|k|)'=(-3jl^2/k+El^3/k^2)/|k|\). The cubic coefficient is one third of that derivative. A slope sign must survive in the \(j/k\) term, even though the outer denominator is absolute.
- **Lines 44–50.** For a symmetric trilinear form \(S\) representing \(T\), the cubic after subtracting the tangent is \(S(e,e,e)+3S(e,e,X)\). This equals \(T(e)+DT(e)[X]\). Integrate the second derivative of the degree-four remainder twice, exploiting both powers of \(e\). A mere fourth power of \(|X|+|e|\) loses the prefix estimate. Linear parts telescope only after including the seam contributions from both sides. The summability in [§76](../paper/SharpSingle85.tex) is for physical heights \(p_j X_j,p_j\widetilde X_j\). The normalized true heights converge to \(q>0\).
- **Lines 52–58.** Dividing the quadratic residual in the centered hat equation by the square of the central linear amplitude gives \(T_2(1/z,1)/r+T_1(1,z)+\beta(a/z^2+b+ra z^2)\), with positive denominator. Inverting \(s\mapsto s+\beta s^2\) to order two gives \(P(y)=zy+\beta(z^2-z)y^2\). For a triple starting at \(y\), the central linear amplitude is \(zs\), which leaves the claimed residual of order three.
- **Lines 61–73.** On the segment between the two triples, the integrated partials tend uniformly to \(a,b,ra\). In particular the coefficient of \(e_j\) tends to \(b+ra z=-a/z>0\). One obtains \(|e_j|\le \theta |e_{j+1}|+C|y_j|^3\) for all sufficiently late \(j\) with one \(\theta<1\). Since the \(e_j\) are bounded and \(|y_{j+i}|\le C\mu^i|y_j|\), iteration gives the asserted cubic. For forward propagation there is a separate contraction from \(|P'|<1\). For the backwards estimate the error at site \(B-l\) is at most
  \[
    C\sum_{n=1}^l \mu^{-(l-n+1)}|\delta|^2\mu^{-2n}
       \ \le\ C'|\delta|^2\mu^{-2l}.
  \]
  The finitely many early one-step errors obey the same quadratic envelope by compactness and strict nonvanishing (§147).
- **Lines 75–86.** Use §106 to choose a competitive cost cap independent of noise. Each of the \(K+1\) seam heights is within \(O(|\delta|)\) of the true one by the truncated quadratic bound in §76. All their weights relative to \(p_B\) are uniformly positive for \(K\in\{1,2\}\). The polygon equation gives \(v=(A-\delta w_K)/(A-\delta w_0)\) and \(d=A(w_K-w_0)/(A-\delta w_0)\). Thus boundedness also excludes a vanishing polygon at \(B\). Expand \(v^n w_l+d\sum_{j<n}v^j\) to first order in \(\delta\). The second derivative is controlled by \(O((1+n)^3M^n)\) for each fixed \(M>1\) once \(B\) is large, uniformly for compact seeds and drift. The height itself contributes a further factor \(\delta\).

## The prefix estimate with the origin frozen

**Lines 89–98.** Fix the seam and the entire right tail. Write \(h_j\) for the displacement of the normalized height at site \(j\) in the reference, including \(h_B=\delta(u-1)\). Give the earlier free sites the squared norm
\[
 E(x)=\sum_{l=1}^{B-1}r^{-l}x_l^2,\qquad x_l\ \text{at site }B-l.
\]
Let \(F(x)\) be the unpenalized prefix cost divided by \(p_B\), evaluated at the reference plus \(x\). The contribution of cell \(B-l\) has weight \(r^{-l}\), \(1\le l\le B\). Thus
\[
 DF(0)[x]=\sum_{l=1}^{B-1}r^{-l}g_l x_l,\qquad
 g_l=L_1(\widetilde X_j,\widetilde X_{j+1})
      +r^{-1}L_2(\widetilde X_{j-1},\widetilde X_j),\quad j=B-l.
\]
The factor \(r^{-1}\) comes from the preceding cell. Subtracting affine tangents at the true solution makes no difference to the change in \(F\), since only interior sites vary. Dropping the noise penalty is justified for a lower bound on the total, independently of its width.

**Lines 98–105.** Subtract the zero row at the true orbit. In the stationary row the three uncut displacements, in order of increasing site, are proportional to \(((rz)^2,rz,1)\). Their contribution vanishes by
\[
 a(rz)^2+b(rz)+ra=r(a+bz+ra z^2)=0 .
\]
This includes \(l=1\) because the fixed seam has exactly the required displacement. For late sites, the difference of row coefficients from their stationary values along the reference segment is \(O(|\delta|\mu^{-l})\) by smoothness and line 69. The largest of the three displacements is \(O(|\delta|(r\mu)^l)\), absorbing \(1/(r\mu)\) on the band. Their product gives \(|g_l|\le C_g|\delta|^2 r^l\).

For the finite early sites \(|\delta|\mu^{-l}\asymp\mu^j\) is bounded below by a positive constant on that finite set. Bounded derivatives therefore suffice. At \(j=1\) hold the origin exactly fixed throughout. In the first cell use only derivatives in the right endpoint. Compare the resulting two varying entries to the corresponding two stationary coefficients. Separately charge the missing stationary term \(a\delta(u-1)(rz)^B\), of magnitude \(O(|\delta|^2r^B)\). This avoids assuming smoothness when moving a kernel zero across a cell endpoint.

**Line 108, curvature.** At the true orbit a positive right endpoint ensures a positive interval. Without a negative interval the hat equation at this endpoint would force the next cell to be negative almost everywhere. That contradicts continuity at the shared positive endpoint. This checks the use of [§147](../paper/Actual88.tex). Strict kernel convexity gives two simple interior switches \(s<t\) for positive endpoints. The Hessian is the sum of outer products of \((1-s,rs)\) and \((1-t,rt)\), with positive weights \(d_1,d_2\). Its determinant is \(d_1d_2r^2(t-s)^2>0\). At the first cell the zero at the origin remains fixed, the other switch \(t\) is simple and the right-coordinate curvature alone is \(2(rt)^2/|k(t)|>0\). Uniform convergence to the stationary pair controls all late cells simultaneously. Compactness and continuity cover the finite remainder.

Since \(|x_l|\le r^{l/2}\sqrt{E(x)}\), a fixed small radius \(\rho\) suffices, first leaving room for the reference itself. Each free coordinate appears as the left endpoint of a positive-endpoint cell with exactly its weight. The integrated Hessian inequality on \(E(x)\le\rho^2\) thus has the form
\[
   F(x)-F(0)\ \ge\ \langle g,x\rangle+cE(x)
\]
with a common \(c>0\), including the integration factor \(1/2\).

**Line 108, extension and gain.** More explicitly, put \(U=C_g^2|\delta|^4r/(1-r)\). Then
\[
 E(g)\le U,\qquad
 0\le E(g+2cx)=E(g)+4c(\langle g,x\rangle+cE(x)).
\]
For \(U<c^2\rho^2\), replacing \(c\) by \(c/2\) in the square proves strict cost increase on the sphere. Along every ray convexity of the unpenalized integral gives strict increase relative to the reference everywhere beyond the sphere. This argument uses convexity along segments from the reference, with no assumptions on the feasible set of the original problem. Inside the ball use the square as written. For every competing prefix
\[
 F(0)-F(x)\le \frac{C_g^2 r}{4c(1-r)}|\delta|^4.
\]
Moreover any prefix with \(F(x)\le F(0)\) has \(E(x)\le U/c^2\), by the square with \(c/2\). The unpenalized finite-dimensional minimum exists by compactness of the closed ball. Every minimizer differs from the reference by at most \(O(|\delta|^2r^{l/2})\) at distance \(l\). This strengthening is conditional on fixed seam and tail. Nothing here gives the same pointwise estimate after the seed or drift is varied.

[Prefix92.lean](../lean/Prefix92.lean) checks the geometric sum, gradient energy, completion of squares, ray extension and quartic gain, plus the improving-point bound within the ball, positive determinant and stationary cancellation. The inputs to the main bound are a coordinate envelope, local curvature inequality, smallness and convexity along rays. The analytic derivation of these inputs remains a paper proof.

## Summation and optimization

- **Lines 111–118.** At distance \(l\), factor the uncut pair as \(\delta(rz)^{l-1}(f,e)\). The leading centered base pair is \(\delta z^{1-l}(1/z,1)\). Successive ratios after weighting are respectively \(rz^2,r^2z^3,rz\) for \(Q,T,DT\). All three start with prefactor \(1/r\) apart from powers of \(\delta\). The sign on \(rz\) matters. Multiplying the base error \(O(\delta^2\mu^{-2l})\) by the squared displacement and the weight costs \(O(\delta^4 r^l)\), just as for the integrated fourth-order remainder. For any fixed early site \(j\) where the local stationary approximation is unavailable, the quadratic bound costs \(O(\delta^2(r\mu^2)^{B-j})=O(\delta^4r^B)\). Truncating all three geometric tails at \(B-O(1)\) costs at most a constant times
  \[
   |\delta|^2(r\mu^2)^B+|\delta|^3(r^2\mu^3)^B+|\delta|^3(r\mu)^B
          =O(\delta^4r^B).
  \]
  This also covers the changed first pair at the origin.
- **Lines 120–128.** The right-hand displacement is \(\delta H_i+\delta^2 J_i+O(|\delta|^3(1+i)^3 M^i)\). The expansion of \(Q\) supplies \(DQ(H_i)[J_i]\) with no extra factor of two. The cubic tangent term uses the true pair \([x]_i\). A normalized free trial may leave every bounded set, so a local Taylor estimate alone is insufficient. With base near stationarity, the actual tangent remainder grows at most linearly by the Lipschitz kernel integral. For displacements beyond a fixed radius this and all displayed terms are bounded by a constant times the fourth power. Together with the local bound, substitution gives the pre-weight envelope \(C|\delta|^4(1+i)^{12}M^{4i}\). One may choose \(M>1\) with \(\sup r M^4<1\).
- **Lines 131–136.** The lower estimate applies even to sign-changing competitors. The upper estimate requires positivity for every noise width. The gap between each true height and both box boundaries is uniform off site zero by convergence and finite compactness. The reflected displacements through \(B\) and the bounded number of new displacements through \(N+1\) vanish uniformly. The box test in §70 gives positive taps through \(N\). The first repeated tap is \(N+1=(B+1)+K\), with positive multiplier \(tv\) strictly less than one. The polygon has finite moments by geometric decay, affine exactness follows as in [§109](../paper/Fixed87.tex), and the noise penalty is zero. There is no need to keep the entire normalized tail in the box.
- **Line 138.** A null direction in the quadratic Hessian would vanish on the first \(K\) sites by cell coercivity, hence on all seeds, and then vanish at the next site, hence on the free drift. The dimension is fixed for each of the two strides. The lower eigenvalue is uniform by compactness. Geometric summation gives bounded derivatives of the cubic polynomial on any fixed compact set. Enlarge the competitive compact set to include all quadratic minimizers and line segments to them. Minimizing \(c\delta^2 x^2-L|\delta|^3x\) gives a possible saving of only \(L^2\delta^4/(4c)\). The unknown uniform fourth-order error needs no differentiability.
- **Lines 140–152.** In §§108–109 let \(P=\pi_K^2\) and \(\alpha=(1-tm)/((1-t)(1-m))\). The reduced quadratic is \(\Omega(1-u)^2+D_K(u+\alpha d)^2+D_1 t d^2/(1-t)^2\). The first stationarity equation gives \(1-u=P(1+\alpha d)\), since \(1+\Omega/D_K=P^{-1}\). In the free case the second gives \(1+\alpha d=\pi_1^2\), using \(P\alpha^2=t/(1-t)^2\). The prescribed case sets \(d=0\). This yields all three displayed values. For \(K=2\), the shifted constraint vector is \((z,1)\) with squared dual norm \(z^2+1/r\) in weights \((1,r)\). Its right-hand side is \((1-m)(u+\chi_0-1)\). Removing the shift \((1+\mu)dt/(1-t)\) in the first coordinate recovers the stated \(w_1\).

The fourth-order prefix estimate survives all of these checks. Uniformity here is on the stated compact positive band, for the two fixed strides, with bounded scaled seeds and drift after competitive reduction. Neither a simultaneous zero-rate limit nor increasing strides are included in this cubic expansion.
