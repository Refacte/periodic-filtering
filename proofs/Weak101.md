# Removing twelve logarithms by comparing measures

This strengthens [the independent quadrature proof](Shift101.md). It uses the effective initial estimate and the fixed-strip transport of [Effective101](Effective101.md). In the full rate neighborhood proved there, put \(L=\log(e/\epsilon)\). The exponent of §375, in the original variable of §352, satisfies
\[
              |\omega_\epsilon-\omega|\le10^{4000}\epsilon L.       \tag{W1}
\]
The method uses the primitive of the singular quadrature error, then compares the two measures in a norm in which translation is bounded. This avoids making the number of continuation steps depend on the mesh.

## 1. The weighted measures and the norm

Keep \(\delta=10^{-100}, B=10^{260}, \eta=-\log(1-\epsilon),d=\eta/\epsilon, S_n=d s_n\). Let \(\nu^\epsilon\) have vector masses \(e^{-B S_n}u_n\) at \(S_n\) in their corresponding parities. Let \(\nu\) have vector densities \(e^{-B s}U_i(s)\). Work on \([0,\infty)\times\mathbb Z/2\) with addition in both coordinates. For a scalar measure on this space put
\[
 \|m\|_*=\sup_g\left|\int g\,dm\right|,\qquad
 |g|\le1,\quad {\rm Lip}(g(\cdot,i))\le\delta^{-2}
 \quad(i=0,1),
\]
using complex tests independently on each parity. Use the maximum of the two coordinate norms for vectors. By (1) in Effective101 every scalar coordinate has total variation at most \(10^{-123}\). For any two scalar measures
\[
 \|m*n\|_*\le\|m\|_*\,\|n\|_{\rm TV}
\]
by testing translates and integrating against the second measure. A scalar multiplier \(p\) acts with norm at most \(\sup|p|+\delta^2\max_i {\rm Lip}(p_i)\). This follows by testing \(pg\). These statements do not require closeness of the grid and continuum in total variation.

Write \(\psi=1\) through \(\delta/2\), linear down to zero at \(\delta\), zero thereafter. We first show
\[
                 \|\psi(\nu^\epsilon-\nu)\|_*
                      \le 10^{450}\epsilon L .                     \tag{W2}
\]

## 2. The primitive of the odd weight

The two parity rules without damping use respectively \(\eta\) at \(S=\eta m,\ m\ge1\), and \(\sqrt\eta\, C_m\) at \(\eta(m+1/2),\ m\ge0\). Compare them with the densities \(1\) and \(1/\sqrt{\pi s}\). The even cumulative error has absolute value at most \(\eta\). The odd cumulative error \(E(s)\) satisfies
\[
              |E(s)|\le 20\eta/\sqrt{s+\eta}.                       \tag{W3}
\]
Indeed if there are \(m\ge1\) odd nodes through \(s\), then
\(\sum_{j<m} C_j=2m C_m\) by telescoping the exact ratios. The Wallis inequalities place this sum between \(2m/\sqrt{\pi(m+1/2)}\) and \(2\sqrt{m/\pi}\). Since \(|s/\eta-m|\le1/2\), comparison with \(2\sqrt{s/(\pi\eta)}\) costs at most \(3/\sqrt m\). For no node use \(s<\eta/2\) directly. This proves (W3) including endpoints.

In the notation of the grid review multiply these rules by
\[
   g(s,i)\psi(s)e^{-Bs}l^{2q_i}s^{\rho s} Z_i(s),
\]
where \(Z_i\) is the corresponding normalized continuum coordinate. The actual samples in the two rules have the further factors \(d^{-1}\) and \(d^{-1/2}\), respectively, and use \(s_n\) for the tilt and normalized grid coordinate. Replacing them by the displayed samples costs below \(10^{310}\epsilon L\) in absolute sum by the normalized grid estimate, \(|s_n-S_n|\le2\epsilon S_n\), and
\[
   |(s^{\rho s}Z_i(s))'|\le10^{100}(1+|\log s|)
   \quad(0<s\le\delta).
\]
Here \(s|\log s|\le1\) and both bare rules have bounded mass through \(\delta\). The estimate includes the fixed first index.

The displayed multiplier is absolutely continuous with derivative of modulus at most \(10^{270}(1+|\log s|)\) almost everywhere on \((0,\delta]\). The value at \(\delta\) vanishes and there is no atom at zero. Integrate the two quadrature errors by parts against the multiplier. By (W3) and
\(\int_0^1 s^{-1/2}(1+|\log s|)\,ds=6\), their combined cost is below \(10^{275}\eta\). This proves (W2). A termwise absolute comparison with the continuous odd weights at all the sample points would lose a square root here.

## 3. The common tail equation

The convolution equations of §353 are exact for both measures. Indeed the exponential weight is multiplicative and the shifted multiplier in both models is \(x=(-1)^i e^{-s}\) at the physical argument of the measure. After applying \(1-\psi\) the inverse multiplier is
\[
  D_{\alpha,i}(s)=-(1-\psi(s))M_\alpha((-1)^i e^{-s})^{-1},
\]
defined to be zero for \(s\le\delta/2\). Thus for each model
\[
 (1-\psi)\nu_\alpha
       = D_\alpha\{\mathcal N_{0,\alpha}(\nu_\alpha)+
                           x\mathcal N_{1,\alpha}(\nu_\alpha)\}.
\]
The two entire nonlinearities start at degree two. No inversion at the exceptional first index occurs. For \(s\ge\delta/2\) the argument of §1 of Effective101 gives \(\|M^{-1}\|\le10^{109}\). Its \(s\)-derivative costs at most \(10^{226}\) by differentiating the inverse and using \(\|M_s\|\le10^8\). Thus \(D_\alpha\) has multiplier norm at most \(10^{110}\), including the two coordinates and both corners of the piecewise linear cutoff. The difference of the two matrices has sup norm below \(10^{230}\epsilon\) by the inverse difference identity and the parameter bound there. For this last difference total variation of the forcing suffices.

Telescope each product with one difference measured in the star norm and all other slots in total variation. By the majorants of Effective101 §1 the difference in the braces at a fixed rate has norm at most
\(10^{10}10^{-123}\|\nu^\epsilon-\nu\|_*\), allowing a factor two for \(x\). The braces themselves are bounded by one in total variation. Changing just the parameters at a fixed input costs at most \(10^{12}\epsilon\) in total variation by coefficient Cauchy estimates on the .01 parameter disk. Combining gives
\[
 \|\nu^\epsilon-\nu\|_*
 \le 10^{450}\epsilon L +10^{231}\epsilon
            +10^{-3}\|\nu^\epsilon-\nu\|_*.
\]
Therefore this discrepancy is below \(10^{451}\epsilon L\). This is an inequality between the two existing solutions, so no completeness assertion for this weaker norm is needed.

## 4. The fold and radius estimates

On \(B\le\Re y\le B+30,\ |\Im y|\le30\), the character tests \(e^{-(y-B)s}(\pm1)^i\) are admissible. In particular the seed discrepancy is below \(10^{451}\epsilon L\). Apply (5) of Effective101 on the fixed strip, with amplification below \(10^{3140}\). The initial inverse frame costs below \(10^{10}\), the accumulated forcing before amplification is below \(10^{14}(B+1)\epsilon\), and the physical frames cost below three. Thus the errors on the compact seed disks are bounded by
\(D=10^{3700}\epsilon L\).
All trial-ball hypotheses continue to hold since \(\epsilon\le10^{-100000}\), and \(\epsilon L\) increases with \(\epsilon\) there. As in the final paragraph of Shift101, or directly by the \(10^{6j}D\) chart estimate and the comparison of stationary minima, the rescaled exponent changes by at most \(10^{151}D\). Multiplication by \(d\) gives (W1).

In particular, with \(b=\gamma_0-\gamma/2\) and \(A_\epsilon=\rho\log(1/\epsilon)+b+\omega\), §379 gives
\[
 \frac{R_\epsilon}{\sqrt{\epsilon/(2W)}}=
 1-\frac{\epsilon A_\epsilon}{2}
 +\frac{\epsilon^2 A_\epsilon^2}{8}
 +O(\epsilon^2 L).
\]
The displayed quadratic term determines the coefficient \(\rho^2/8\) of \(\epsilon^2\log^2(1/\epsilon)\). This does not identify the next single logarithm. For \(s\to\infty\) with \(s\epsilon L\to0\), the exponential in Theorem 87 may also be replaced by \(e^{\omega s}\) with a relative error tending to zero.
