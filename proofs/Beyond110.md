# From endpoint amplitudes to individual coefficients

**Conditional coefficient transfer.** This file is outside the numbered results. It uses the proposed negative calculation in [Negative110.md](Negative110.md) conditionally. Even at the positive endpoint, a radial expansion in a narrow approach wedge does not by itself permit ordinary coefficient transfer.

## The missing estimate

Use a fixed tilted ray \(h=z/y,\ |z|=1\) at each junction. Put \(A=2\pi^2\) and \(a=\pm A\). In each annulus \(m/c\le y\le(m+1)/c\), form the normalized upper jump
\[
       C_a(y)=e^{a/h}\frac{F_{\rm side}(h)-P_m(h)}h .
\]
Seek a **uniform Gevrey-one expansion** in \(1/y\). The precise sufficient condition is
\[
 \left| C_a(y)-\sum_{j<N}c_j y^{-j}\right|
       \le M D^N N! y^{-N}\qquad(N\ge1,\ y\ge y_0)
\]
with constants independent of the annulus. One-sided definitions at the interfaces are harmless. An exponentially small additive error also suffices. A way to establish the estimate would be analytic functions \(U_n(h)\) on \(|h|\le b/n\), with exponentially small consecutive differences on the common disk and exponentially accurate normalized jump at \(n=\lfloor b' y\rfloor\), \(0<b'<b\). The shrinking disk summation of Theorem 100 would then work.

## Candidate central maps

At a fixed large height \(H\), keep \(Z=w+j\), \(0\le\Re w\le 2\), \(\Im w=\pm H\), \(-n\le j\le n\), and define the incoming and outgoing times by charts of degree \(m_n=\lfloor\alpha n\rfloor\) at the two ends. In the center use a fixed chart. For \(|h|\le b/n\) and small \(b>0\), the exponential quotient differs from \(Z\) by \(O(b|Z|)\). For large \(|Z|\) continue the log locally from the critical branch, allowing a crossing of the negative ray within the local disk. The critical estimates on bounded windows and \(|s|\asymp(1+|Z|)^{-1/2}\) elsewhere should give a uniform step product bound as in Chart110. The stronger disk \(b/n\), in place of \(b/n^2\), is essential.

At the two ends and over the last halves of both outer blocks the high chart can be used at a strict inner ratio by taking \(\alpha\) small. This should give exponentially small fast coordinates at the outgoing end, exponentially small differences on changing degree and length by one, and exponentially accurate periodicity in \(\Re w\). Extract the first harmonic by a fixed length-two integral. Take \(n=\lfloor b' y\rfloor\) with \(b'\) small and decrease \(\alpha\) again if necessary for the fixed ray. On the discarded half-lines the signed coordinate should be \(O_{p,b'}(y^{-1/2})\). Prove that the corresponding reference times reproduce the true first harmonics to exponentially small **absolute** error before applying the spatial Fourier kernel. The outer exponential is then supplied by that kernel, giving exponentially small **relative** error in the junction formula. On the negative side the mean term of (N13) would use the product of the two approximated first harmonics. Higher harmonics at the middle line are exponentially smaller for fixed \(p\). The stationary arguments can be replaced by shrinking-disk proposals in the phase at exponential accuracy.

## Calibration at the cycle

A growing degree chart on the negative side should be corrected as in [Chart110.md](Chart110.md) with \(L=m_n,\ K=L-4\). The desired bounds on \(|h|\le b_0/L,\ |s|\le a_0/\sqrt L\) are a fixed holomorphic frame, a defect \(O(e^{-\nu L}) V(s)^2\), and uniform derivative bounds on smaller disks. A possible proof uses Cauchy on \(|q|=\sqrt{b_1/L},\ q^2=-h\), with \(b_1>b_0\). The first derivative jets in the Hermite interpolation must themselves be bounded there. Use the projection of the degree-\(L\) derivatives onto the two compatible slow lines and average the two scales, retaining the formal jets through \(L-1\). The four errors then cost at most a polynomial in \(L\) before division by \(q^j\), so the coefficients can cost \((C\sqrt L)^L\). Their terms are still exponentially small at smaller \(a_0\). For division of the defect first remove \(s^{K+1}\), then use a surrounding \(h\) circle where \(|h+s^2|\gtrsim1/L\), taking \(a_0^2\) sufficiently small.

Here is why this modification should preserve the left normalization. Take the same transverse direction for the high and fixed corrected charts. At \(s=\pm q\), their derivative vectors differ by a scalar factor \(L_\star\), equal at the two roots by the exact one-step derivative relation. Write \(a_c=V'(q)=h/(1+h\sigma)\). For a terminal time \(D\) in the high chart with zero fast correction the corresponding fixed-chart time \(d\) satisfies
\[
        e^{a_c d}=L_\star e^{a_c D}.
\]
Indeed differentiate the two state curves at the root, where \(\Phi_D'(q)=e^{a_cD}\), or use the normalized identity after division by \(V\). This adds the same constant \(\log L_\star/a_c\) to time at the cycle. At zero the change is zero because the linear coefficients agree identically. Hence the zero mean at the far left is unchanged. The uniform high-chart bounds, if proved, would now give exponentially small incoming data from the normalized interior connection. One must check that this coordinate change stays within the common inverse disks even when \(a_c\to0\), using the high fixed prefix shared by the two references.

## Sufficiency of the uniform estimate

The kernel multiplier from Jump109 preserves the Gevrey estimate locally uniformly in \(t\). Write \(\omega=(a-t)/z\). By Borel transformation at \(1/y=0\) and a fixed small Laplace cutoff, the resulting amplitude can be written
\[
        c_0(t)+\int_0^\delta e^{-uy} B(u,t)\,du+O(e^{-\nu y}),
\]
where \(B\) is jointly analytic for \(|u|\le2\delta\) and \(t\) close to \(a\). This follows by truncating both expansions at a sufficiently small fixed multiple of \(y\), using the geometric bound on the analytic Borel series and the exponential Laplace tail. The residual then contributes a holomorphic germ at \(a\). The other two pieces of the junction integral reduce to
\[
   c_0(t)E_1(Y\omega)+\int_0^\delta B(u,t)E_1(Y(\omega+u))\,du,\qquad
   E_1(v)=\int_1^\infty e^{-vr}\,\frac{dr}{r}.
\]
The difference \(E_1(v)+\log v\) extends through zero by its derivative. After removing that analytic part, integrate the log term by parts in \(u\) with a primitive of \(B\) vanishing at \(u=-\omega\). The remaining quotient is analytic. Thus the continued expression is analytic plus analytic times \(\log\omega\), with a freely chosen local slit after adjusting the constant branch. This would overcome the angular limitation of the current argument.

Together with [Directions110](Directions110.md), these slit expansions at both endpoints would imply by ordinary coefficient extraction
\[
       B_{k+1}=\frac{(k-1)!}{A^k}
       \left[-\lambda_+-(-1)^k\lambda_-+O(k^{-1})\right].
\]
The leading positive-axis logarithm alone gives no such conclusion. The negative normalization and sign, uniform central maps, growing chart calibration and exponential comparisons above remain to be audited or proved.

