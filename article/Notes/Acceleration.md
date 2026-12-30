# Directed loss and the price of one tap

Use the cell, shifted moments, balance rows and objective of Theorems 8--11. Write \(p_j=p(b+j)\), \(P_j=p_{j+1}>0\) and \(U=\sum_{j<n}m_j/2\). All claims about the physical record use the hypotheses of Theorem 11, including coverage of every possible active row in the open suffix. Finite optimization always fixes the last height at zero.

**Theorem 12.** Let \(Y''\ge P>0\) on a unit cell. Let \(I\) be the negative interval of \(Y\), of length \(h\) and center \(c\), and let \(J\) be any subinterval of \([0,1]\) of length \(k\) and center \(d\). Use a minimizing point in \([0,1]\) when \(I\) is empty. A zero-length comparison interval can be placed anywhere. Set
\[
 E=2\int_{I\triangle J}|Y|,\qquad L=k(c-d)^2+(k-h)^2(k+2h)/12 .
\]
For either half of the change in a sign moment, in absolute value \(m=|hc-kd|\) or \(m=|h(1-c)-k(1-d)|\), one has
\[
 E\ge P L,\qquad Phm^2\le 6 E,\qquad Pm^3\le 12 E.
\]
All three constants are sharp for this local problem.

**Proof.** Subtract \(Q(t)=P((t-c)^2-h^2/4)/2\). Convexity and the secant argument of Theorem 8 give \(Y\le Q\) on \(I\) and \(Y\ge Q\) outside. Only an interior endpoint needs equality when there is an exterior side. For an empty interval use the supporting line at a constrained minimum. Hence
\[
 E=2\left(\int_J Y-\int_I Y\right)\ge 2\left(\int_J Q-\int_I Q\right)=P L.
\]
Swapping two actual kernels and adding gives the lower bound
\(P(h+k)((c-d)^2+(k-h)^2/4)\), which implies the symmetric estimate of Theorem 8 since the disagreement length is at most \(\max(|h-k|,2|c-d|)\).

For the right moment use the identity
\[
 (6c^2+hk)L-h(hc-kd)^2
 =\tfrac{k}{6}\big(6c(c-d)-h(h-k)\big)^2
 +\tfrac{k}{12}(6c^2+hk)(k-h)^2.
\]
Here \(6c^2+hk\le6(1-h/2)^2+h\le6\). If \(h\ge k\), then \(m\le h\). If \(k\ge h\), expand \(hc-kd=h(c-d)+(h-k)d\). Cauchy--Schwarz gives \(k m^2\le(h^2+12d^2)L\le12L\), and \(m\le k\). Reflect for the left moment. Take \(Y=Q\) throughout. With \(k=0\), \(c=1-h/2\), let \(h\downarrow0\) for the square estimate. With \(h=0\), \(c=d=1-k/2\), let \(k\downarrow0\) for the cube.

**Reading a price.** Sum the two moment errors at the query. For either estimate of Theorem 11, use the directed losses on its own side. Replace \(1/c\) under the square root there by 6, and 4 outside the cube root by \(48^{1/3}\), using \((a+b)^3\le4(a^3+b^3)\) for nonnegative \(a,b\). Only the square improvement is needed in the accelerated code. The two-cell constants may have further restrictions at a physical optimum.

# How much does exact balance cost?

A local repair of a left moment by one, preserving its right moment, has least sup norm \(1+\sqrt2\). Indeed write \(\int (1-t)\tau=\int(1-\sqrt2 t)\tau\) if \(\int t\tau=0\), and integrate the absolute factor to get \(\sqrt2-1\). Equality uses a multiple of its sign. For rational operations one may instead use \(5/2\) up to \(2/3\) and \(-2\) thereafter. The next result permits both moments to change.

**Theorem 13.** On \(n\) cells prescribe arbitrary row increments \(|r_j|\le1\) and solve
\[
 \int_0^1(1-t)\tau_j(t)\,dt+\int_0^1t\tau_{j-1}(t)\,dt=r_j .
\]
Take rows \(j<n\) starting at 0 with \(\tau_{-1}=0\) for a free start, or starting at 1 at a fixed origin. Require at least one row. The smallest universal bound on \(\max_j\|\tau_j\|_\infty\) is \(1/\lambda_n\). Define
\[
 s(x)=\tfrac12-(1-\sqrt{1/2-x})^2,\quad
 U_0=\lambda\ \text{(free)},\qquad U_1=\lambda-\tfrac12\ \text{(fixed)}.
\]
Iterate \(U_{j+1}=\lambda-s(U_j)\) to row \(n-1\). The unique parameter with \(U_{n-1}=1/2\) and all earlier iterates in \([0,1/2]\) is \(\lambda_n\). The sharp bounds uniform in length are \(1+\sqrt2\) and 2, respectively.

**Proof.** Seek rows \(\lambda r_j\) using functions bounded by one. For prescribed left moment \(x\in[-1/2,1/2]\) the smallest right moment is \(-s(x)\). Use the sign positive up to \(1-\sqrt{1/2-x}\), then negative, and subtract a multiple of the left weight to check optimality. At either extreme left moment the function must be constant almost everywhere. By negation the largest right moment is \(s(-x)\), and convexity fills the interval.

For the fixed start choose the first right moment closest to \(\lambda r_1\) in \([-1/2,1/2]\). At a free start the first left moment is prescribed. With the left moment bounded in magnitude by \(U_j\), the possible right moments have lower end at most \(-s(U_j)\) and upper end at least \(s(U_j)\), since \(s\) decreases. Choosing the nearest one to the next request leaves magnitude at most \(\max(0,\lambda-s(U_j))\), even if \(s(U_j)<0\). For necessity prescribe alternating rows. Each left moment in the direction of its request is at least \(U_j\), by the same lower endpoint and induction. A requirement above \(1/2\) is impossible.

For a free start \(s(\sqrt2-1)=0\) and the critical iteration stays constant. At a fixed start and \(\lambda=1/2\) the iteration increases from zero to \(1/4\), since
\(x+s(x)=2\sqrt{1/2-x}(1-\sqrt{1/2-x})\le1/2\)
with equality only at \(1/4\). Above either critical parameter, increments are positive and bounded below for that parameter until failure. For the free case use that \(x+s(x)\) decreases above \(\sqrt2-1\). Each iterate increases continuously and strictly with the parameter. The one-row thresholds are \(1/2\) and 1. One more step at an old threshold takes \(1/2\) strictly past \(1/2\). Induction proves the claims, including convergence to the critical parameters.

**Repair of a dual.** Write \(\kappa\) for any sufficient correction bound. With residual norm \(\delta\), mix the cell functions and multipliers toward the alternating interior point of Theorem 10 by weight \(\rho\), then correct the remaining rows. Require \(2\theta\rho\ge\kappa(1-\rho)\delta\). Compression preserves the result. The loss in intercept is at most
\[
 U\{2(1-\theta)\rho+\kappa(1-\rho)\delta\},
\]
since the interior value is at least \(-(1-2\theta)U\). Equality in the mixing condition thus costs at most \(R\delta\), \(R=\kappa U/\theta\). For a single-moment correction all right moments stay at their post-mixing values. The sharp row norm is a worst-case norm before using the particular signs or costs of a bank.

# Endpoint transition and extremizers

**Theorem 14.** Denote the fixed-origin parameter by \(\lambda_n^D\). At a free start, give the first row budget \(w>0\) instead of one and denote the parameter by \(\lambda_n(w)\). Then
\[
 n^2(\lambda_n^D-1/2)\longrightarrow\pi^2/2 .
\]
The same limit holds for fixed \(0<w<1/2\). For \(w_n=1/2+\sigma/n\), with fixed real \(\sigma\),
\[
 n^2(\lambda_n(w_n)-1/2)\longrightarrow
 \tfrac12\min_{\|f\|_2=1,\ f(1)=0}\left\{\int_0^1 |f'|^2-\sigma f(0)^2\right\}
\]
on \(H^1(0,1)\). For fixed \(w>1/2\), let \(0<r<1\) solve \(w=1/2+(1-r^2)/(4r)\). Then
\[
 \lambda_n(w)=\frac{2r}{(1+r)^2}+\Theta_w(r^n).
\]
In particular the unweighted free problem has \(r=\sqrt2-1\).

**Proof.** The image of the unit ball of cell functions under the row map is a compact convex symmetric set, by the closed moment ranges just computed. Inclusion of the requested box is equivalent by separation to comparison of support functions. The row support in direction \(a\) is the integral of the absolute linear interpolant of the coefficients, extended by \(a_n=0\), also \(a_0=0\) in the fixed case. For given moduli the least integral uses alternating signs. Thus, now writing \(a_j\) for nonnegative moduli,
\[
 \lambda=\min\sum_{j<n} I(a_j,a_{j+1}),\quad
 I(x,y)=\frac{x^2+y^2}{2(x+y)},\quad
 w a_0+\sum_{j=1}^{n-1}a_j=1 ,
\]
with \(0/0=0\) and the first term of the constraint omitted in the fixed case. In particular
\[
 \lambda-\tfrac12=\min\left\{
 \tfrac14\sum_{j<n}\frac{(a_j-a_{j+1})^2}{a_j+a_{j+1}}
 +\tfrac{1-2w}{4}a_0\right\}.
\]

First suppose \(w>1/2\) fixed. Subtract from \(I(x,y)\) its tangent plane at \((1,r)\). The remainder is \((y-rx)^2/((1+r)^2(x+y))\). Summing the planes gives \(2r/(1+r)^2\) times the normalization. A normalized geometric sequence through \(n-1\) has only the last remainder nonzero, of order \(r^n\). Conversely put \(z_j=\sqrt{a_j}\), \(e_j=z_{j+1}-\sqrt r\,z_j\). The summed remainder dominates \(r\sum e_j^2/(1+r)^2\). For minimizers the upper bound therefore gives \(\|e\|_2=O_w(r^{n/2})\). Iteration and the sum of the geometric kernel bound \(\|(z_j-z_0r^{j/2})_{0\le j\le n}\|_2\le\|e\|_2/(1-\sqrt r)\). Hence \(z_0^2\to(w+r/(1-r))^{-1}>0\). Since \(z_n=0\), Cauchy--Schwarz in the last iteration gives \(\sum e_j^2\ge(1-r)r^n z_0^2\), proving the lower bound and geometric localization.

In the other cases interpolate \(f_j=\sqrt{n a_j}\) linearly at \(j/n\). After multiplying by \(n^2\), the cell term equals
\[
 \frac14\sum_{j<n} n(f_j-f_{j+1})^2
 \frac{(f_j+f_{j+1})^2}{f_j^2+f_{j+1}^2}.
\]
The last factor lies between one and two, taking it to be one at a double zero. Smooth nonnegative sampled tests with both ends zero give a uniform upper bound after normalizing. The interpolants have bounded squared integral by the normalization and convexity. The only possible negative term is \(-\sigma f(0)^2/2\), controlled by \(f(0)^2\le 2\|f\|_2\|f'\|_2\) since \(f(1)=0\). Hence the derivatives are bounded in \(L^2\). Pass to a uniformly converging subsequence with weakly convergent derivatives. Riemann sums give unit norm. For \(w<1/2\) fixed the positive boundary charge forces \(f(0)=0\) in the limit.

On compact subintervals where the limit is positive the factor converges uniformly to two. Lower semicontinuity and exhaustion give the lower limit \(\tfrac12\int |f'|^2\) for the cell term, because an absolutely continuous function has zero derivative almost everywhere on its zero set. The boundary term passes to the limit or is nonnegative. For the upper bound sample the nonnegative first eigenfunction and normalize. The bound two and convergence of the linear interpolation energy suffice. This proves the variational formula. With two zero ends the unique normalized nonnegative minimizer is \(\sqrt2\sin(\pi t)\) by the Dirichlet inequality. In the transition case the Euler equation gives \(f'(0)=-\sigma f(0)\). Nonnegativity and uniqueness for the linear initial value problem force positivity before the last endpoint and uniqueness after normalization. Thus the whole sequence converges uniformly. The critical value \(\sigma=0\) gives \(\pi^2/8\), and the limiting correction changes sign at \(\sigma=1\) by the linear test and \(f(0)^2\le\int|f'|^2\).

**Statistical corollary.** Observe \(J+B\) with \(J\in\{1,\ldots,n-1\}\) unknown and a single independent fair bit \(B\). The minimax mean squared error for \(J\) is \((1-\lambda_n^D)/2=1/4-\pi^2/(4n^2)+o(n^{-2})\). Indeed, for a prior \(a\) the posterior variance averaged over observations equals \(\tfrac12\sum a_j a_{j+1}/(a_j+a_{j+1})\), by the two possible causes of each outcome. This is half of one minus the summed cell integral. Minimax interchange holds on the finite prior simplex and the compact cube of estimates clipped to the parameter range, by convexity in the estimates and linearity in the prior. In particular the least favorable priors satisfy \(n a_j=2\sin^2(\pi j/n)+o(1)\) uniformly. This interpretation concerns a discrete shift experiment only.

**Finite equalizer.** There is also a direct solution. Set \(b_1=0\) and \(b_{j+1}=1-\sqrt{1-\lambda_n^D-b_j^2}\). The recurrence in Theorem 13 gives \(U_j=\lambda_n^D-1/2+b_j^2\). Thus \(b_n=1\) and all interior \(b_j\) lie strictly between zero and one. At observation \(y\) use \(y-b_y\). Each risk is \((b_j^2+(1-b_{j+1})^2)/2=(1-\lambda_n^D)/2\), and the estimate is Bayes for the unique normalized positive prior with ratios \(a_{j+1}/a_j=(1-b_{j+1})/b_{j+1}\) for \(1\le j<n-1\). Every maximizing prior must make this equalizer Bayes. Starting at any positive mass forces positive neighbors by the interior posterior means and then fixes all ratios. This includes \(n=2\) with no ratios required.

## Exact approach to the boundary

**Refinement of Theorem 14.** The geometric law has a strictly positive limiting coefficient. The exact crossover \(\lambda_n(w_n^*)=1/2\) occurs at
\[
 w_n^*=\tfrac12+\tfrac1n-\frac{1+d}{2n^2}+O(n^{-3}),\qquad d>0 .
\]
In particular \(w=1/2+1/n\) already lies strictly on the low-\(\lambda\) side at every finite length.

**Proof.** For \(0<\lambda\le1/2\) put \(q=(1+\sqrt{1-2\lambda})/2\), \(F_\lambda(x)=\sqrt{1-\lambda-(1-x)^2}\). Start with \(b_n=1\) and step backwards by \(b_j=F_\lambda(b_{j+1})\) through \(j=1\). Put \(a_n=0\) and choose positive masses through \(n-1\) with \(a_j/a_{j-1}=(1-b_j)/b_j\) for \(1\le j<n\). Then on edge \(j-1,j\) the two partial derivatives of \(I\) are \(1/2-(1-b_j)^2\) and \(1/2-b_j^2\). Each interior sum equals \(\lambda\). When \(1/2-(1-b_1)^2=w\lambda\), the tangent planes give the lower bound \(\lambda\) and these masses attain it. Strict decrease across such a value as \(w\) increases follows by testing the same masses. In the reverse direction equality at smaller \(w\) would require \(a_0=0\) and equality in every edge tangent, which propagates the zero to every mass.

For fixed \(w>1/2\) write \(\lambda_*=2r/(1+r)^2,\ \rho=(1-q)/q,\ g(\lambda)=1-\sqrt{1/2-w\lambda}\). At \(\lambda_*\) one has \(g=q,\ \rho=r\). On a small closed right neighborhood, \(F_\lambda\) fixes \(q\) and has derivative in \([0,\rho]\) on \([q,1]\), with \(\rho\) bounded strictly below one. Set \(h_i=F_\lambda^i(1)-q\). Then
\[
 \frac{h_{i+1}}{\rho h_i}
  =\frac{1-h_i/[2(1-q)]}{1+h_{i+1}/(2q)} .
\]
Since \(0<h_i\le(1-q)\rho^i\), the product gives a positive continuous \(H(\lambda)=\lim h_i/\rho^i\) with uniform convergence. The equation \(g-q=h_{n-1}\) has a solution in this neighborhood for all sufficiently large \(n\) by continuity and strict positivity of \((g-q)'\). It must give \(\lambda_n(w)\) by the tangent argument. The displacement is exponentially small. Thus \(\rho(\lambda_n(w))^{n-1}/r^{n-1}\to1\) and
\[
 \lim_{n\to\infty}\frac{\lambda_n(w)-\lambda_*}{r^n}
 =\frac{H(\lambda_*)}{r(g-q)'(\lambda_*)}.
\]

Finally take \(\lambda=1/2\) and put \(h_i=F_{1/2}^i(1)-1/2\). The matching weight is \(w_n^*=1/2+2h_{n-1}-2h_{n-1}^2\). Here \(h_0=1/2\) and \(h_i-h_{i+1}=h_i^2+h_{i+1}^2\). In particular \(h_i/3\le h_{i+1}<h_i\) by \(h_i\le1/2\). Hence
\[
 1/h_{i+1}-1/h_i=2+d_i,\qquad
 d_i=\frac{(h_i-h_{i+1})^2}{h_i h_{i+1}} .
\]
This gives \(h_i\le1/(2i+2)\), so \(d_i=O((i+1)^{-2})\). Summing and expanding the reciprocal proves the formula with \(d=\sum_{i\ge0}d_i\). The strict finite comparison follows already from the bound on \(h_i\).


**Two further corrections.** The same \(d\) controls both a small critical defect and the shift of effective length at a fixed origin.
\[
 \begin{split}
 n^3\big(\lambda_n(1/2+1/n)-1/2\big)&\longrightarrow -3(1+d)/4,\\
 \lambda_n^D&=\tfrac12+\tfrac12\tan^2\!\left(\frac{\pi}{n+1+d}\right)+O(n^{-5}).
 \end{split}
\]
For the first formula \(F_n(\sigma)=n^2(1/\lambda_n(1/2+\sigma/n)-2)\) is convex as the supremum of affine ratios with fixed positive denominators in the support formula. Its limit is \(-4\) times the variational value above. The latter has derivative \(-3/2\) at 1, since the normalized minimizer there is \(\sqrt3(1-t)\). Indeed nearby minimizers converge uniformly by the same compactness and uniqueness argument, and testing each in the other objective squeezes the difference quotient. Put \(\sigma_n^*=n(w_n^*-1/2)\). Squeezing the secant on \([\sigma_n^*,1]\) between secants to fixed points on either side and then shrinking their separation gives slope tending to 6. Use \(F_n(\sigma_n^*)=0\) and the expansion of \(w_n^*\).

For the second formula take the fixed-origin equalizer and put \(u_j=b_j-1/2\), \(q^2=(\lambda_n^D-1/2)/2\), \(q>0\). Then \(q\sim\pi/(2n)\), \(u_1=-1/2,\ u_n=1/2\), and
\[
 \Delta_j=u_{j+1}-u_j=u_j^2+u_{j+1}^2+2q^2,\qquad
 2(q^2+u_j u_{j+1})=\Delta_j(1-\Delta_j).
\]
The solution is antisymmetric by reflection and uniqueness of the forward recurrence. All increments are below \(3/4\) for large \(n\). Thus the increase in \(\arctan(u_j/q)\) is \(\arctan(2q/(1-\Delta_j))\), equal to \(\arctan(2q)/(1-\Delta_j)+O(q^3\Delta_j)\) by differentiating the error in \(\Delta_j\) on this compact range.

We claim \(\sum\Delta_j/(1-\Delta_j)=d+O(q^2)\). Compare nonnegative values from the right, \(v_i=u_{n-i}\), to the critical sequence \(h_i\) above. Subtraction gives
\[
 (1+h_{i+1}+v_{i+1})(h_{i+1}-v_{i+1})
 =(1-h_i-v_i)(h_i-v_i)+2q^2 .
\]
Hence \(0\le h_i-v_i\le2i q^2\). Since \(h_i\le1/(2i+2)\), paired increments \(\Delta\) and \(\delta=h_i-h_{i+1}\) differ by \(O(q^2)\). Write \(x/(1-x)=x+x^2/(1-x)\). The linear sums on both halves together and on the two infinite critical copies equal one, including any central step in the finite sum. The nonlinear terms differ pairwise by \(O(q^2)(\Delta+\delta)\). The omitted critical tail is \(O(n^{-3})\) since \(\delta=O((i+1)^{-2})\), and a central step crossing zero has \(\Delta=\Delta^2/2+2q^2=O(q^2)\). Finally \(2\delta/(1-\delta)=d_i\), proving the claim. Sum the angles to obtain \(\pi=(n+1+d)\arctan(2q)+O(q^3)\). Dividing and applying the squared tangent gives the stated remainder.

# Accelerated recovery of a feasible certificate

We specialize the universal gradient method of Nesterov and the similar triangles construction of Gasnikov and Nesterov. The exponent below is the usual universal exponent for a half-Hölder gradient. The issue here is to produce an exactly balanced interval dual, with a computable loss even for inaccurate steps.

**Theorem 15.** Write \(\Phi=f+h\) on the free coordinates, with \(f\) the cell integrals and incoming linear term, \(\beta=M+B y\) the vector of retained taps, and
\(h(y)=\max_{0\le u\le1/2}h_u(y)\), \(h_u=-u\cdot\beta\).
Start with \(A_0=0,\ y_0=z_0=0\), where subscripts now count steps. For any \(a_i>0\) take
\[
 A_i=A_{i-1}+a_i,\qquad
 x_i=(A_{i-1}y_{i-1}+a_i z_{i-1})/A_i.
\]
Use any affine minorant \(\ell_i\) of \(f\) from allowed cell functions at step \(i\), including the incoming linear term exactly. With any multiplier \(u_i\) in its box, put
\[
 m_i=\min_z\{\tfrac12\|z\|_2^2+\sum_{j\le i}a_j\ell_j(z)+A_i h_{u_i}(z)\},
 \qquad y_i=(A_{i-1}y_{i-1}+a_i z_i)/A_i,
\]
where \(z_i\) attains the quadratic minimum. Accumulate
\[
 E_i=\left[A_i\{f(y_i)-\ell_i(y_i)+h(z_i)-h_{u_i}(z_i)\}
                   -\tfrac12\|z_i-z_{i-1}\|_2^2\right]_+ .
\]
Use the weighted average of cell functions, the **last** multiplier and the repair of Theorem 13 with minimum mixing. The gap after \(T\) steps is bounded by
\[
 G\le\frac{\sum_{i=1}^T E_i+R^2/2}{A_T},
 \qquad R=\kappa U/\theta .
\]
In exact arithmetic one can achieve \(G=O(T^{-5/4})\) for every fixed finite record, using linear storage in the number of cells. If the trial negative lengths at the extrapolated points \(x_i\) are uniformly bounded below by \(g>0\), an appropriate fixed curvature gives \(O(T^{-2})\).

**Proof of the measured estimate.** Evaluate the old quadratic model at \(z_i\). Its value is \(m_{i-1}+\|z_i-z_{i-1}\|^2/2\). Replacing its hinge by the full hinge there can only increase it. Hence
\[
 m_i\ge m_{i-1}+\tfrac12\|z_i-z_{i-1}\|^2+a_i\ell_i(z_i)
 +A_i h_{u_i}(z_i)-A_{i-1}h(z_i).
\]
Apply convexity of \(h\) to \(y_i\), affinity of \(\ell_i\), and \(\ell_i(y_{i-1})\le f(y_{i-1})\). It follows that
\[
 A_i\Phi(y_i)-m_i\le A_{i-1}\Phi(y_{i-1})-m_{i-1}+E_i.
\]
Here \(m_0=0\) and the initial multiplier may be zero. The final affine intercept \(D\) satisfies \(m_T=A_TD-\|z_T\|^2/2\), and the residual is \(-z_T/A_T\). Apply Theorem 13 and use \(R\|z_T\|_\infty-\|z_T\|^2/2\le R^2/2\). One need not know any minimizing height bound.

## Exact steps and rates

For the exact smooth minorant use the signs at \(x_i\). Each zero set has measure zero, so differentiation of the cell integral follows by dominated convergence. Let \(\Delta_j\) be the larger absolute endpoint change on a cell. At displacement fraction \(s\), the symmetric estimate of Theorem 8 gives \(P_j\mu^3/4\le2s\Delta_j\mu\) for mismatch length \(\mu\). The derivative change paired with the full step is at most \(2\Delta_j\mu\). Integrate in \(s\), apply Hölder and use \(\sum\Delta_j^2\le2\|v\|^2\) for step \(v\). This yields
\[
 f(x+v)-\ell_x(x+v)\le C\|v\|^{3/2}
 \le\tfrac L2\|v\|^2+27C^4/(32L^3),
\quad C=\frac{4\sqrt8}{3}2^{3/4}\left(\sum P_j^{-2}\right)^{1/4}.
\]
The last inequality maximizes a scalar polynomial in \(\sqrt{\|v\|}\). With a length floor use \(\mu\le 8s\Delta_j/(P_jg)\) instead. A pure quadratic model holds for \(L=32\max_j(P_jg)^{-1}\).

Choose \(u_i\) to maximize \(m_i\). If \(g_i=\sum a_j\nabla\ell_j\), then \(z_i=-g_i+A_iB^\mathsf{T}u_i\). The multiplier gradient is \(-A_i\beta(z_i)\), so the hinge error vanishes. The system uses \(BB^\mathsf{T}\), with diagonal 6 except 5 next to the fixed terminal and off-diagonal 1 between retained sites two apart. No retained site neighbors a fixed origin. Project the ordinary Jacobi updates onto the box. The sup norm contraction factor is at most \(1/3\) and a fixed point satisfies the box optimality conditions. Exact solution is also possible by finite face enumeration and tridiagonal solves in linear storage. This says nothing about the time for enumeration.

For \(a_i=i/(2L)\), \(A_i=i(i+1)/(4L)\), we have \(L a_i^2\le A_i\) and \(y_i-x_i=a_i(z_i-z_{i-1})/A_i\). Thus the square cancels in \(E_i\). Since \(\sum A_i/A_T=(T+2)/3\),
\[
 G\le \frac{2LR^2}{T(T+1)}+\frac{9(T+2)C^4}{32 L^3}.
\]
Take \(L\) proportional to \(T^{3/4}\), or omit the last term for the pure quadratic model. Constants can be large when cell curvature is small. This is a gap rate, not a uniform complexity bound for physical prices.

## What the numerical implementation checks

In aggregate.py all model slopes and updates are rational, using a rational \(\widehat\theta\) in the linear term. Approximate cell intervals give genuine minorants. Recover the exact slope residual by adding \(\theta-\widehat\theta\) at a free first site. In the sharper estimate before completing the square retain \(-\|z_T\|^2/(2A_T)\), add \(|\theta-\widehat\theta|\) times the first absolute output height, and use the actual repair charge of Theorem 13 with \(\kappa=5/2\). The first-coordinate term vanishes at the origin. Directed enclosures bound every error. The optional search varies \(L\) to test the measured \(E_i\), so only the measured guarantee is used for that run. The independent gap checker recomputes the resulting interval dual and rejects any failure of its cap. No unverified face decision, asymptotic step rate or fixed precision suffices for acceptance.

# A single prefix probe at the trial height

**Theorem 16.** Use a free odd join \(b=k-1\) satisfying the physical input test of Theorem 11. Begin a probe at \(s=b-2r\) with \(r\ge1,\ i=s-1\ge2\). Use absolute indices here and the notation \(q_j=m_{j+1}/m_j\) of the logarithmic contraction theorem. Suppose
\[
 2400q_s\le1,\qquad a_*=(5q_i)^2<1,\qquad
 a_*p(i-a_*)\le m_i/20 .
\]
Freeze the incoming shifted force at \(s\) anywhere in \([1.5q_i,3q_i]\). At the **trial** terminal \(y_b\), enclose all corresponding optimal outgoing shifted forces in \([l,u]\), allowing one optimal solution per frozen input. For arbitrary \(0<\theta\le1/2\), use \(\omega=\max(|l-\theta|,|u-\theta|)\) in the free-start estimate of Theorem 11. No enclosure at a guessed true terminal is necessary.

**Proof.** The ordinary case of the logarithmic contraction proof gives \(X_i\le3q_i\), \(y=x_{i+1}\ge.85m_{i+1}\), and terminal root distance \(e\le1.21q_i<.001\). The ordinary case applies since the moment ratios are nondecreasing. We need a lower bound also on the binding branch. If \(z=x_i\le0\), write \(1-a\) for the entering root on the previous cell. Its negative interval ends at the join. Balance gives \(e^2=2a-a^2+2D_i^x\), so \(a\le e^2\). At the root the entering chord equals the positive Green integral, at least \(a m_{i-1}-a^2p(i-a)/2\) by subtracting the omitted triangle. The tap condition implies \(x_{i-1}\le m_{i-1}+p(i)/2+2z-y\). Combining the chord equation \(a x_{i-1}+(1-a)z\) with these bounds gives \(-z\le a p(i-a)\). Thus always \(z\ge-m_i/20\). The root at \(1-e\) on cell \(i\) satisfies \(ez+(1-e)y\le e m_i\), again by the Green formula. It follows that \(X_i\ge(2-e)e>1.5q_i\), using the nonnegative first-root and multiplier contributions.

For this actual frozen input take one optimal probe at \(y_b\) and compare with the physical prefix at \(x_b\). An outgoing shifted force minus \(1/2\) supports the convex value as a function of the terminal. Indeed, use the cell signs and subtract the optimal multipliers times their tap constraints. All free coordinates cancel and the last multiplier enters with a plus sign. The two supporting inequalities give
\[
 (y_b-x_b)(w(x_b)-\theta)\le(y_b-x_b)(w(y_b)-\theta)
 \le |y_b-x_b|\omega .
\]
This is exactly the unmatched term at the join. The true prefix with incoming \(X_i\) is optimal by physical stationarity.

**Finite test.** The file sparsedual.py checks a box of \(2r\) variable heights. On each lower face evaluate the unconstrained gradient at the upper neighbors and the largest incoming force. On each upper face use lower neighbors and the smallest force. Coordinate monotonicity follows by monotonicity of signs. Two alternating corners check all strict inward descent tests. The constrained box minimum of the smooth objective is therefore interior, and all even taps are checked nonnegative throughout the box. Zero tap multipliers work at this probe. The two extreme penultimate heights enclose its outgoing moment. Binding contacts in the actual prefix are allowed. One can align \(\theta\) with the first proposed dual balance if the new value is admissible, paying the full displacement of the center.

In the suffix, for query \(t=a+1\) in the local notation of Theorem 11, a positive certified lower bound on the multiplier implies \(\beta_t(x)=0\), hence
\[
 |v_a|\le2|v_t|+|v_{t+1}|+|\beta_t(y)|.
\]
For any \(j\) with \(b+j\ge4\) and \(p_j>.98p_{j-4}\), the terminal enclosure of the location supplement gives \(0<x_j<.16p_j\). The code uses this only for \(j\ge4\). Take minima with existing bounds and feed back into the left charge. As before, every finite pass is valid.

# The right endpoint

Retain all assumptions and indices of Theorem 11, including \(h>\max C\) strictly. The following refinement uses the same single trial and dual. It changes only the allowance on the right.

**Theorem 17.** Write \(p_j=p(b+j), P_j=p_{j+1}, \delta_j=|v_j|\). Work conditionally on
\[
                         H_h>G+\omega V_a+T_h.
\]
Otherwise no further allowance is required. The old one-cell tilt comparison gives \(\delta_j\le (4/5)\delta_{j+1}\) for every \(h\le j<n\), and \(\delta_n\le W_n\). The reverse recurrence below gives a bound \(E\) on \(\delta_{h+1}\) under this condition. Unconditionally,
\[
 H_h\le G+\omega V_a+T_h+
 \tfrac45 E\min\{1,32E/[P_h(r_h-l_h)]\}.
\]
Taking the minimum with the original allowance is always valid. The full list of tested cuts costs a linear number of additional real scalar operations.

## Cell bounds

At cell \(j\) suppose \(E\ge\delta_{j+1}\), hence also \(E\ge\delta_j\). Put
\[
 \eta=\frac{4E}{P_j(r_j-l_j)}.
\]
When \(\eta<\min\{l_j,1-r_j,(r_j-l_j)/2\}\), every intermediate cell between \(Y_j\) and \(X_j\) has two simple roots \(a,z\), with \(|a-l_j|,|z-r_j|\le\eta\). Indeed the perturbation is bounded by \(E\) on the cell. At 0 and 1 the trial comparison polynomial is above \(E\), and at the midpoint between its roots the trial is below \(-E\). At any intermediate zero the distance bound follows from the same comparison as in Theorem 11. These are strictly convex cells.

At either crossing the absolute slope is between \(P_j(z-a)/2\) and \(p_j(z-a)/2\), by integrating the curvature between the two roots with a linear weight. The Jacobian of the left and right sign moments with respect to the heights is
\[
 2\sum_{s=a,z}\frac{w_s w_s^{\mathsf T}}{|Y'_{\rm int}(s)|},
 \qquad w_s=(1-s,s)^{\mathsf T}.
\]
Here the derivative is for the intermediate cell. This follows by implicit differentiation of its two crossings. Integrate that Jacobian along the segment of the two endpoint vectors. The mean matrix maps the height difference to the moment difference exactly. Valid lower bounds \(L_j,B_j\) on its diagonal entries and an upper bound \(c_j\) on its nonnegative cross entry follow by interval evaluation of
\[
 \frac{4((1-a)^2+(1-z)^2)}{p_j(z-a)},\qquad
 \frac{4(a^2+z^2)}{p_j(z-a)},\qquad
 \frac{4(a(1-a)+z(1-z))}{P_j(z-a)}
\]
with the two root brackets. If the test fails, omit this cell matrix.

## Reverse recurrence

Descend from \(j=n-1\) to \(h\). Start with \(E=W_n\). Whenever \(j+1<n\), carry the unconditional-within-this-branch bound \(\delta_{j+1}\le E\) and a separate affine bound
\(\delta_{j+2}\le f\delta_{j+1}+g\), \(f,g\ge0\). Form the cell bounds for \(j\) using the current \(E\). When matrices for both \(j,j+1\) are available, use the trial imbalance
\[
 R_{j+1}=|B^Y_j+A^Y_{j+1}|.
\]
The true imbalance here is zero because \(j,j+1,j+2\) carry no depths. This is why the elimination starts at the row strictly after the first tested cut. In particular it never assumes that the row at \(h\) itself has no neighboring multiplier. Subtraction and the triangle inequality give
\[
 (B_j+L_{j+1})\delta_{j+1}
 \le c_j\delta_j+c_{j+1}\delta_{j+2}+R_{j+1}.
\]
Set \(d=B_j+L_{j+1}-c_{j+1}f\). When \(d>0\) set
\[
 F=c_j/d,\qquad J=(R_{j+1}+c_{j+1}g)/d.
\]
Then \(\delta_{j+1}\le F\delta_j+J\). If \(4F/5<1\) replace \(E\) by \(\min(E,J/(1-4F/5))\). Carry \((F,J)\) as the next affine bound on \(\delta_{j+1}\) in terms of \(\delta_j\). If either matrix or denominator test fails, including the initial terminal step, carry \((0,E)\) instead. For the current cut use this improved \(E\), then replace it by \(4E/5\) for the next step. The old cell brackets remain valid when \(E\) decreases.

At \(j=h\), the height error throughout cell \(h\) is at most \(E\), with \(\delta_h\le 4E/5\). A disagreement is confined to two radius-\(4E/[P_h(r_h-l_h)]\) intervals. Twice their total length gives the factor 32. The cut inequality of Theorem 11 proves the assertion. For a smaller tested cut the corresponding bad branch still implies the same tilt inequalities throughout the suffix. All reverse bounds therefore apply simultaneously as conditional implications. No iteration around an unverified boundary value is used.

## Effective rate

Suppose the test of Theorem 11 holds, \(W_n\le2p_n\), and \(h\le n-43\). The coarse estimates alone imply \(\eta\le .002\) throughout \(h\le j\le n-42\), since \(2(4/5)^{41}<.00024\), \(P_j\ge p_n\) and \(r_j-l_j\ge .48\). Hence the root boxes lie in \([.238,.262]\) and \([.738,.762]\). In exact arithmetic we may take
\[
 L_j=B_j=4.589/p_j,\qquad c_j=3.32/p_j
\]
by \(4(.238^2+.738^2)/.524>4.589\) and \(8(.262)(.738)/(.98\cdot .476)<3.32\). Here the cross bound uses monotonicity of \(s(1-s)\) on either side of \(1/2\). The numerical implementation uses its own safe outward interval estimates, which can be looser.

Restart at \(j=n-43\) with \(f=0,\ g=(4/5)^{41} W_n\). If \(0\le f\le1/2\), then \(d\ge(2\cdot4.589-3.32/2)/p_j\), \(F<.45\), and
\[
 J\le (2/15)p_j R_{j+1}+.45g.
\]
For the coefficient of \(g\) use \(p_{j+1}\ge.98p_j\), so it is at most \(3.32/(.98\cdot4.589+4.589-3.32/2)<.45\). Thus an explicit valid upper bound for \(\delta_{h+1}\) in the bad branch is
\[
 E=\frac{25}{16}\left[
 (.45)^{n-42-h}(4/5)^{41}W_n+
 \frac{2}{15}\sum_{j=h}^{n-43}(.45)^{j-h}p_j R_{j+1}\right].
\]
In the absence of trial imbalances this replaces the coarse terminal factor \(4/5\) by \(9/20\) per extra cell after a fixed warm-up. The quadratic terminal charge then has factor \(81/400\). This comparison isolates the terminal contribution. The global gap, \(T_h\) and left uncertainty must still be accounted for.

## Replacing the maximum moment charge by local obstacles

For one tested cell, \(Q=p_j,\ q=P_j\), trial roots \(a,b\), \(L=9/4,\ s=1/L\). Write \(A(Y)=\int_0^1(1-t)\operatorname{sgn}(Y(t))\,dt\).

**Quantitative tilt.** For either sign and every \(w>0\),
\[
 \pm\big[A(Y\pm w(1-Lt))-A(Y)\big]\ge
             \min\{1/128,\ w/(16Q)\}.
\]
Here the two signs in the formula agree. The proof keeps the margins in the one-cell comparison of the sixth supplement. Both tilted kernels are negative at \(s\), and \(l,r\) denote the ends of their negative intervals, possibly clipped.

In subtraction \(l\le a<s\le r\le b\). If \(l=0\) the loss is at least
\[
 2(.24-.24^2/2)-(1-s)^2>1/128.
\]
Otherwise quadratic comparison through \(a,b\) gives
\[
 a-l\ge \frac{2w(1-La)}{Q(b-a)},\qquad b-r\le\frac{2w(Lb-1)}{q(b-a)}.
\]
Indeed \((1-Lt)/(b-t)\) decreases and \((Lt-1)/(t-a)\) increases on the respective ranges. The weighted loss minus gain, including the sign factor two, is at least \(w/Q\) times
\[
 \frac4{.52}\left(.74(1-L\cdot.26)
       -\frac{L\cdot.76-1}{.98}\left(1-\frac{s+.74}{2}\right)\right)>1/16.
\]

In addition \(a\le l<s<b\le r\). If \(l-a\ge.053\), the first .053 of left gain suffices, since
\[
  2\cdot .053(.74-.053/2)-.26^2>1/128 .
\]
Otherwise \(l<.313\). The same monotone quotients give
\[
 l-a\ge \frac{2w(1-L\cdot.313)}{Q(.76-.313)},\qquad
 r-b\le \frac{2w(L-1)}{q(1-.26)}.
\]
The last inequality includes \(r=1\), since the trial value at 1 then does not exceed \(w(L-1)\). The net gain is at least \(w/Q\) times
\[
 4\left((.74-.053/2)\frac{1-L\cdot.313}{.76-.313}
       -\frac{.26(L-1)}{.98(1-.26)}\right)>1/16.
\]

**Theorem 18.** Use the hypotheses of the reverse recurrence. Work now on the larger branch \(H_h>G+\omega V_a\). At every tested cut \(j\ge h\) one has \(v_j(A_j^\sigma-A_j^X)<0\). Let
\[
 Q_j^*=|A_j^\sigma-A_j^Y|,\qquad
 e_j=\begin{cases}
 \min\{W_j,16p_j Q_j^*\},&Q_j^*<1/128,\\
 W_j,&\text{otherwise}.
 \end{cases}
\]
Then
\[
        \delta_j\le\max\{4\delta_{j+1}/5,e_j\}.
\]
Indeed if \(\delta_j>4\delta_{j+1}/5\), the true cell for \(v_j>0\) is below the trial minus the tilt of amplitude \(\delta_j\). For \(v_j<0\) it is above the trial plus that tilt. Monotonicity in the far height and the strict cut condition force \(Q_j^*>\min\{1/128,\delta_j/(16p_j)\}\). Either way the claimed maximum suffices.

In the reverse recurrence take \(\max(E,e_j)\) as the perturbation size when forming the matrix, and use the same \(F,J\) as before. If the denominator checks pass, tighten \(E\) by
\[
 E\leftarrow \min\left(E,\max\{J/(1-4F/5),Fe_j+J\}\right).
\]
This follows by the two branches of the bound on \(\delta_j\). Carry the same affine relation or reset on failure. Put \(E'=\max(4E/5,e_j)\), the next bound to the left. At this cut the total allowance on the right is now
\[
 E'\left(Q_j^*+
   \min\left\{1,\frac{32\max(E,E')}{P_j(r_j-l_j)}\right\}\right).
\]
This follows directly from the cut inequality and the mismatch tube. No \(T_h\) term is added. Each bound uses its own conditional induction. One may take the best of the old, accelerated and obstacle estimates. In the small-error regime the local moment mismatch now enters the final allowance in products of small quantities. The global gap and left allowance remain necessary.

# Sharp displacement rate in a stationary strip

**Theorem 19.** Assume the tested cells of Theorem 11, and \(v_j(A_j^Y-A_j^X)<0\) throughout \(h\le j<n\). Assume the unpenalized interior sign equations \(B_{j-1}+A_j=0\) for both sets of heights at \(h<j<n\), \(p_h/p_n\le D\), and \(\delta_n\le2p_n\). Then
\[
 \delta_h\le C_D\,3^{-(n-h)}\delta_n .
\]
The base \(1/3\) cannot decrease for this local problem. There is no claim of optimality over half-line algorithms. The effective result with nonzero imbalances is Theorem 17.

**Proof.** We first prove a summability assertion about the trial alone. Put \(\epsilon_j=1-p_{j+1}/p_j\), so \(\sum\epsilon_j\le\log D\). Compare the trial with nominal heights \(t_j=3p_j/32\). The cell at these heights differs from \(p_j(t-1/4)(t-3/4)/2\) by at most \(p_j\epsilon_j/8\) on the cell. Indeed the Green correction is nonnegative and bounded by this quantity, and the right height change is nonpositive with smaller magnitude. The roots of each nominal cell are thus in \([.23,.27],[.73,.77]\) by testing the four endpoints. Their distances from the respective quarter points are \(O(\epsilon_j)\) by the comparison polynomial. Both nominal sign moments are \(O(\epsilon_j)\), as the comparison moments vanish. The same two brackets hold throughout the interpolation to the trial by the signs at their ends.

The mean Jacobian on this segment has diagonal entries at least \(4.33/p_j\) and cross entry at most \(3.51/p_j\), by the formulas of Theorem 17 using \(.23,.27,.73,.77\) and \(p_{j+1}/p_j\ge.98\). Assemble interior rows and multiply each column \(j\) by \(p_j\). Its diagonal is at least \(1.98\cdot4.33\). Its off-column sum is at most \(2\cdot3.51\). The omitted endpoint terms have bounded total magnitude since \(|y_j-t_j|/p_j=O(1)\) there. Indeed two separated trial zeros imply a zero derivative between them and \(|Y'_j|\le p_j\) throughout the cell. All scaled entries are bounded above by absolute constants by the crossing slope bounds. Applying the reverse triangle inequality by columns to the scaled system gives
\[
 \sum_{j=h}^n |y_j-t_j|/p_j\le C(1+\log D)
\]
from the summed nominal imbalances. Comparison with the same quarter-point polynomial at each trial root now gives
\(\sum_{j=h}^{n-1}(|l_j-1/4|+|r_j-3/4|)\le C(1+\log D)\).

By tilt \(\delta_j\le.8\delta_{j+1}\). On cells through \(n-42\), the perturbation boxes of Theorem 17 are available. Their radii have bounded sum by the geometric inequality, \(\delta_n\le2p_n\) and \(P_j\ge p_n\). Thus the cell Jacobians averaged between trial and truth, multiplied by \(p_j\), differ from the matrix with diagonal 5 and cross entry 3 by errors with total norm \(O(1+\log D)\). Explicitly the two-sided slope bounds place each entry between its rational crossing formula with denominator \(p_j\) and the same formula with denominator \(P_j\) before scaling. These functions have bounded first derivatives on the separated root boxes. Replacing the scale of one adjacent cell by the next costs \(O(\epsilon_j)\).

Subtract the two stationary equations, multiplying row \(i\) by \(p_i\). For \(h<i\le n-42\) this gives
\[
 |3v_{i-1}+10v_i+3v_{i+1}|\le e_i\delta_{i+1},
 \qquad \sum e_i\le C(1+\log D).
\]
Put \(w_i=v_i+v_{i-1}/3\). Then \(|9w_i+3w_{i+1}|\le e_i\delta_{i+1}\) and
\((1-.8/3)\delta_i\le|w_i|\le(1+.8/3)\delta_i\). Consequently
\[
 |w_i|\le\tfrac13(1+e_i/(3-.8))|w_{i+1}|.
\]
Multiply, bounding the correction product by the exponential of the sum. Absorb the first step and at most 42 final steps by tilt, including shorter records. This proves the estimate with a prefactor independent of length.

**Sharpness.** On a record of fixed length \(n\), take constant curvature \(p>0\) and trial heights \(y_j=3p/32\). All trial kernels have roots \(1/4,3/4\) and vanishing left and right sign moments. The cell Jacobian there is
\[
                   p^{-1}\begin{pmatrix}5&3\\3&5\end{pmatrix}.
\]
Set \(v_0=t,\ v_1=-3t,\ x_j=y_j-v_j\). Solve the equations \(B_{j-1}^X+A_j^X=0\) successively for \(v_{j+1}(t)\), \(1\le j<n\), near zero. Each step is possible by the implicit function theorem because the derivative in the far coordinate is \(-3/p\). Thus
\[
 3v'_{j-1}(0)+10v'_j(0)+3v'_{j+1}(0)=0,\qquad v'_j(0)=(-3)^j .
\]
For all sufficiently small nonzero \(t\), every cut is adverse since \(v_j(A_j^Y-A_j^X)=-4v_j^2/p+o(t^2)\). Hence \(\delta_h/\delta_n\to (1/3)^{n-h}\). Taking first the small-amplitude limit for each \(n\) and then arbitrarily large lengths precludes a smaller base with length-independent prefactor. No uniform-in-length implicit function neighborhood is needed.

If desired use positive exponential curvature \(p\exp(-\epsilon t)\) on the finite record. For each fixed length the trial stationarity equations continue to small positive \(\epsilon\) with the two trial endpoint heights fixed. The interior Jacobian has diagonal \(10/p\), off-diagonals \(3/p\) at zero, hence is invertible. Root simplicity and the strict adverse tests persist for small enough \(\epsilon\) after fixing a nonzero small displacement in the constant case. This construction does not impose the external physical contact data.

# Reproducible checks

The search in windowfit.py first screens the query. For a surviving row it tries a bounded number of contact choices and asks for a direct certificate. If necessary it raises precision, adds prefix pairs or lengthens the tail according to the largest allowance. An exhausted budget is inconclusive. The proof uses only the final record. In physical mode the field \(\texttt{dual\_gap}\) stores the sum of local defects \(G\). One must include both boundary charges to control \(H\). A moving terminal can contribute even when \(G=0\).

For the two remote banks of the sparse supplement the target lag is \(999444760\). The last three rows below refer to this lag. The first two use lag two. Counts include probe cells. Radii are rounded upward.

|Fast rate|Prefix pairs|Suffix cells|Total|Absolute radius below|
|---|---|---|---|---|
|12, first bank|0|53|53|\(2.54\,10^{-15}\)|
|12, near transition|0|71|71|\(5.01\,10^{-22}\)|
|43|0|52|52|\(2.89\,10^{-14}\)|
|13|8|52|68|\(7.97\,10^{-15}\)|
|13|16|70|102|\(5.08\,10^{-22}\)|

These are accepted record sizes. For example the fourth search tried widths 34, 50 and 68. The fifth uses twice as many prefix pairs as the fourth. Proposal work, retries, arithmetic precision and the global screening step are separate costs. The files windows.json and windowtest.py include the exact inputs, another zero-centered case, higher precision replays and deliberate failures. In three finite tests the measured gaps after 128 accepted adaptive iterations were below \(0.0005\). Their model bounds were substantially larger. The file tailtest.py checks the elimination inequalities and compares perturbed records with separate corner certificates.

## An independent recurrence check

The code endpoint.py checks the finite norm by constructing a candidate vector of dyadic ratios \(b_j\). At the fixed origin use \(b_1=0\), and in both problems take \(b_n=1\). Divide each free nodal tangent sum by its budget. Their minimum is a lower bound by the tangent inequalities. Their maximum is an upper bound by taking matching consecutive mass ratios, which attain all tangencies simultaneously. The search for the ratios can be inexact. Only the final rational inequalities are used. For the fixed, subcritical and four transition tests at \(n=512,1024,2048,4096\) the widths after scaling by \(n^2\) were below \(10^{-12}\). The fair-bit tests check posterior means and both risk bounds at nine lengths. The printed extrapolations play no role in the proofs.

A separate directed iteration of the critical square roots with 192 fractional bits and \(m=65536\) steps gives
\[
  1.2553364172061501 < d < 1.2553364172061520 .
\]
Indeed \(d=1+2\sum\delta_i^2/(1-\delta_i)\), where \(\delta_i=h_i-h_{i+1}\). Bound the omitted tail by \(4h_m^3/(1-2h_m^2)\) since \(\delta_i\le 2h_m^2\) thereafter and \(\sum_{i\ge m}\delta_i=h_m\).

**Context.** The quantile interval underlying two-moment compression occurs in Beiglböck and Juillet, \emph{On a problem of optimal transport under marginal martingale constraints}, Example 4.7 on the shadow of an atom. The algorithmic background is Nesterov, \emph{Universal gradient methods for convex optimization problems}, and Gasnikov and Nesterov, \emph{Universal fast gradient method for stochastic composit optimization problems}. General exponential sensitivity estimates also occur in Shin, Anitescu and Zavala, \emph{Exponential decay of sensitivity in graph-structured nonlinear programs}. These comparisons concern ingredients of the arguments. The additional claims here have the specific constants, endpoint conditions and residual tests stated above.
