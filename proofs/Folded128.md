# Resolving the first bank correction in the mean comparison

Keep [MeanReview128](MeanReview128.md) and [PriceReview128](PriceReview128.md). This refines the model-free **failure price with measured data fixed**. It does not claim the physical trace satisfies the proposed bound. The [arithmetic checks](../computations/folded128.py) use the older enclosures for the low readings and complete jump. Throughout the integral is the normalized angular mean.

Write \(a=\widehat V(250)\), \(B=B_s\), \(k_*\) for the unique minimizer of the projected price, \(d=k_*-250\) and \(b_j=-\widehat V(-j)>0\) for \(j\ge250\). The notation \(b_j\) is distinct from the scalar \(b=L-K\). Put
\[
 S(t)=\sum_{j\ge1}t^j b_{jd-250},\qquad
 \Phi(t)=(1-t^2)(a-S(t))+tB .
\]
Define \(t_*\) by \(\Phi'(t_*)=0\) on \([.75,.76]\). For either of the indicated prefix lengths in MeanReview128 let \(I\) be its infimum in the presence of a failure. Then
\[
 0<I-\Phi(t_*)<\exp(-10^{684}),\qquad
 4.715\cdot10^{-765}<a+\frac{B^2}{4a}-I<4.717\cdot10^{-765}.
\]
The second bound encloses a *difference with the same exact parameters*. The absolute enclosures of \(a\) and \(B\) are much wider. Independently evaluating rounded prices and subtracting is unsound.

## 1. Lower comparison

For \(Z=z^{-250}(V'-L)\) at a failing frequency \(k\) with \(D=k-250\ge500\), pair directly with the conjugate of \((1-tz^D)/(1-tz^{-D})\). Its unit modulus and geometric series give
\[
 \|Z\|_1\ge(1-t^2)\left(a-\sum_{j\ge1}t^j b_{jD-250}\right)+tH(k).
\]
The translated indices from \(-499\) to \(-1\) are free and cannot enter the pairing. At \(D<500\) the single coefficient already costs more than two. At \(k=k_*\) the right side is \(\Phi(t)\). On \([.75,.76]\) all three of the correction and its derivatives through order two cost less than \(10^{-757}\). Indeed each \(b_j\le C<10^{-760}\), where
\[
 c=\frac{6.3262\cdot10^{28}s^{11}}{132b},\qquad
 C=\frac{6.3266\cdot10^{28}e^{11s}s^{11}}{132b},\qquad
 c e^{-js}\le b_j\le C
\]
by direct integration. The geometric derivative sums cost below 1000 times \(C\). Thus \(\Phi\) is strictly concave on the indicated interval and its derivative changes sign between .7527 and .7528. This defines a unique interior \(t_*\), close to \(\lambda=B/(2a)\), also in that smaller interval.

For all other \(k\ge750\), \(H(k)-B>1.40\cdot10^{-108}\). To see uniformity, the excluded parities and rays of Section 759 have larger explicit gaps. Within the band the signs in Section 760 are strict on either side of the transition. The new interval for \(\kappa\) places no even integer within \(10^{-18}\) of it. The two immediate neighbors are therefore the only other candidates for second place. Their common-input differences give the stated margin. The difference between the two negative series charges at \(t_*\) costs below \(2\cdot10^{-690}\), by the geometric estimate or by the norm of the fixed negative tail. Thus any other failing mode costs at least \(\Phi(t_*)+10^{-108}\). In particular every infimizing sequence sufficiently far along must fail at \(k_*\).

## 2. A matching nonnegative weight

Put \(t=t_*,\ r=4\) or 9, and for \(\ell\ge500\) define
\[
 h_\ell=\sum_{j\ge0}(j+1)t^j b_{\ell+jd-250}.
\]
Then \(h_d=S'(t)\) and \(h_d-th_{2d}=S(t)/t\). In order to align the phase of \(Z\) with the test, seek \(Z=(1-tz^d)^2 p\) with \(p\) real and nonnegative on the circle. Formally the negative coefficients of \(p\) from index \(-500\) down must equal \(-h_\ell\). First prescribe the real even low coefficients
\[
 p_j=a_{250+j}-2t h_{d-j}+t^2 h_{2d-j},\qquad 0\le j\le r .
\]
The adjustment is below \(10^{-756}\) by the uniform bound \(C\). If the high coefficients are imposed, this keeps the measured entries exactly. The value at \(d\) then becomes
\[
 -(1+t^2)h_d-2tp_0
 =-(1-t^2)S'(t)-2t(a-S(t))=-B
\]
by the critical equation. This last constraint is why the maximizing phase must be adjusted as well.

Use the representation in Part 3 of MeanReview128 to realize the low coefficients by a polynomial of degree at most 499 bounded below by .01. Indeed first subtract .01 from \(p_0\). In the transformed Toeplitz matrix this costs at most \(.01(1+.95)^2\) in absolute row sums. The tiny low coefficient adjustments, even with factor \(500/491\) and ten rows, cost below \(10^{-10}\). This leaves strict diagonal dominance. Construct the nonnegative polynomial as there and add .01 back to the constant.

Take \(H=\lfloor\exp(10^{685})\rfloor\). From the polynomial just built subtract \(2\sum_{\ell=500}^H h_\ell\cos(\ell\theta)\), leaving \(p>.006\), because
\[
 h_\ell\le \frac{1.74\cdot10^{-688}}{\ell-250},\qquad
 2\sum_{500}^H h_\ell\le 2(1.74\cdot10^{-688})(1+\log H)<.0035
\]
by the harmonic bound of MeanReview128 and \((1-t)^{-2}\). Since \(H>2d+r\), all needed modes for the low and failing coefficients occur. For \(Z_0=(1-tz^d)^2p\), before imposing the exact negative tail, equality holds in the unimodular pairing. Its norm is
\[
 (1+t^2)p_0+2t h_d=\Phi(t),
\]
by substituting the identities for \(p_0,h_d,h_{2d}\) and \(B\). To make all negative modes \(-\ell,\ell\ge500\) exact, add
\[
 E=-(1-tz^d)^2\sum_{\ell>H}h_\ell z^{-\ell}.
\]
It has no modes above \(-500\), and multiplying out the inverse series gives exactly \(-b_{\ell-250}\) in the specified range. Its \(L^2\) norm is at most \(4(1.74\cdot10^{-688})/\sqrt{H-250}<\exp(-10^{684})\). No assumption of uniform convergence of an infinite harmonic series is made. The target \(Z_0+E\) is approximable in \(L^2\) by the free polynomial additions and subtractions as in the earlier comparison. The equality failure at \(k_*\) is retained exactly once the cutoff includes it. This proves the upper estimate.

## 3. Strictness and the direction of the discrepancy

If equality at the lower bound were possible in the limit, take an infimizing sequence after discarding comparisons failing away from \(k_*\). Write \(Y=Z/(1-tz^d)^2\) for each of its members. The difference between the norm and the real pairing tends to zero. Since \(|1-tz^d|^2\ge(1-t)^2\), we have \(\int(|Y|-\Re Y)\to0\). Also \(\|Y\|_1\) is uniformly bounded, hence \(\||Y|-Y\|_1\to0\) by Cauchy–Schwarz. But the negative modes of \(Y\) are exactly \(-h_\ell\) for \(\ell\ge500\), and \(h_\ell\ge b_{\ell-250}\ge c'/\ell\) for some \(c'>0\) by integrating near the outer bank. For fixed \(N\), positivity of the Fejér mean of \(|Y|\) at zero gives, in the limit, an upper bound \(999\sup\|Y\|_1\) on
\(2\sum_{\ell=500}^N (1-\ell/(N+1))h_\ell\).
This diverges as \(N\to\infty\), a contradiction. Thus the lower slack is strictly positive.

Finally, for both \(t_*\) and \(\lambda\) the correction \((1-t^2)S(t)\) lies between
\[
 t(1+t)c\frac{(1-t)e^{-ds}}{1-te^{-ds}},\qquad t(1+t)C .
\]
The fraction decreases in \(t\). Evaluate the two ends on \([.7527,.7528]\) as in [folded128](../computations/folded128.log). Since the uncorrected parabola is maximized at \(\lambda\) and the corrected expression at \(t_*\) on this interval, the difference of maxima lies between the two corresponding correction bounds. The truncation slack is far smaller than the outward rounding in the statement. This proves both strict signs and the numerical bracket.
