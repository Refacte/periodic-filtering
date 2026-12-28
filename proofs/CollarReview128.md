# Theorem 265 and a wider physical collar

[Original statement](../paper/Collar127.tex) · [Original estimates](PhysicalReview127.md) · [Scalar verification](../computations/collarcheck128.py) · [Transcript](../computations/collarcheck128.log)

I found no failure of Theorem 265 on the stated premises. The proof needs shrinking comparison disks, genuine long-chart fast decay at the outgoing end, and a fixed-order identification before projecting. Below I give details of that audit, two improvements to the spatial and mesh estimates, and a separate continuation argument. The latter uses the hypotheses of [Section 716](../paper/Remote125.tex) as well. The arithmetic checks start from the supplied chart and projection balls. They do not regenerate the stationary trajectories or formally verify their physical identification.

## 1. Conclusions and dependencies

Put \(P_3=\sum_{s=0}^3q_su^s,\ P_W=a_1+a_2u+a_3u^2/2\), with the normalization of [Sections 708–709](../paper/Jets125.tex). Under the same hypotheses as Theorem 265, including the full sixteenth slot of the stored degree-221 spatial chart generated in [jump125](../computations/jump125.py), the two oriented jump germs have the following strict absolute bounds on the indicated complex disks.

| Radius | \(q-P_3\) | \(q'-P_3'\) | \(q''-P_3''\) | \(W-P_W\) | \(W'-P_W'\) |
|---|---:|---:|---:|---:|---:|
| \(2^{-235}\) | \(10^{-161}\) | \(2\cdot10^{-90}\) | \(3\cdot10^{-19}\) | \(7\cdot10^{-114}\) | \(1.1\cdot10^{-42}\) |
| \(2^{-167}\) | \(7\cdot10^{-80}\) | \(5\cdot10^{-29}\) | \(3\cdot10^{22}\) | \(2\cdot10^{-52}\) | \(.094\) |

On the larger real interval both \(q\) and \(11G(u)/u^{11}\) are in \((6.3262,6.3266)10^{28}\), \(q'\) is in \((8.1256,8.126)10^{29}\), \(5000<W<6000\) and \(|W'|<10^6\). In fact \(q''>0\) and \(W'>0\) there by the [actual low-order boxes](../computations/jetcheck126.log). The term \(q_3u^3\) is retained throughout. At zero use the continuous extension for the average. Germ estimates alone would say nothing about physical continuation of the regular term. Part 6 gives that separate step on the earlier contour assumptions. It reduces the very large eventual-sign index to \(1+2^{177}S^{12}\), a factor \(2^{68}\) in the offset from one. There is still no sign bound here on the uncomputed intermediate range.

## 2. Audit by proof step

References to lines are to [Collar127](../paper/Collar127.tex). The original analytic arguments are in [PhysicalReview127](PhysicalReview127.md), Parts 3–6.

**Lines 9–26.** For \(A=2\pi^2,\ b=L-K,\ F=2(246)_{10}\) the exact multiplier formula gives \(q_{j-11}=A^jh^*_{n,j}/(\pi(j-1)!)\) for \(j\ge11\). The \(j=10\) subtraction and the orientation of the negative bank are essential. See [Sections 538–540](../paper/Endpoints111.tex) and [the orientation audit](JetReview126.md). The imaginary parts select real Taylor coefficients **before** extension to a complex disk. The imaginary part of a holomorphic amplitude evaluated at a nonreal argument would generally fail to be holomorphic. The log multipliers fix these coefficients on the original slit, and identity of germs then suffices throughout a connected common domain. With \(G'=u^{10}q\), \(G(0)=0\), one has
\[
 W=G^{(12)}/(bF)=\sum_{s\ge1}\frac{(10+s)!\,q_s}{(s-1)!\,bF}u^{s-1}.
\]
In particular \(a_0\) does not appear in the density. The sign of a primitive after adding an arbitrary integration constant is not covered.

**Lines 27–43.** Section 591 and [the gauge calculation](Gauge117.md) supplies the absolute spatial sum at .040 on the mesh disk .007. Scaling a polynomial through degree 221 from .040 to .155 costs at most \((.155/.040)^{221}\). Cauchy in mesh and then in space, with margin .005 for one derivative, gives the stated \(10^{-33},10^{-30}\). At \(r=2^{-24}\) the same estimate for the mesh tail on .155 would be useless. The proof correctly uses a polynomial at this larger weight and restores the full chart only at \(10^{-13}\). The recorded bounds for \(\alpha-\alpha_0,\sigma\) are Wiener bounds at .01. In particular \(|\alpha-\alpha_0|\le1.245|\epsilon|\) and \(|\chi-\chi_0|<3|\epsilon|\) on the disks in question. The stored chart [chart125.json](../computations/chart125.json) represents coefficients already multiplied by \(r^k\), so every change of mesh weight must include \(r^{-k}\).

**Lines 44–63.** The shift remains in .155 by the near-one equation in [MultiAudit115](MultiAudit115.md). The retained spatial defect estimate on .2 uses the 1.1 state box, distinct from the .61 box used near the actual small states. The .15 mesh remainder is bounded by the Cauchy tail at \(r\) plus the replacement price at \(10^{-13}\). Without that replacement there is no reason for the high mesh orders to vanish through spatial order 221. After it, Schwarz applies. In the weighted spatial sum the exponent is \(3/2-222/2=-109.5\). Comparing \(R_j\) with \(\max(56,|\Re Y+j|/2)\) gives at most 225 central sites, then \(2+224/108.5\) in normalized tail units. Each free time increment includes the cost of passing from spatial argument to time. In the original calculation \(100(5/.74)10^{-27}<10^{-23}\).

The terminal comparison is made at a common trial position. The real estimate at \(J=2450\) uses \(|s_j|\le1.02/\sqrt j\), stronger than the general strip bound, from the opposite log error \(j-3-2(\log(2.1j)+\pi)>.988j\). The weighted real sum below \(10^{-180}\) pays for translation, and the difference from \(F_{641}\) at the same argument is at most \(.207(.021/.040)^{222}<10^{-62}\). The [finite substitute](../paper/Transfer121.tex) costs \(10^{-65}\) there. The extra row price \(10^{-58}\) includes the physical-to-finite-frame conversion. For a right inverse proposal \(B\), control \(I-D B\) before forming \(B(D B)^{-1}\). The same argument applies to a derivative averaged on a segment since the right defect bound is convex. It avoids any claim that a mean of invertible matrices is invertible. [Section 730](PhysicalReview127.md) uses a mixed derivative price \(16(2\cdot10^9)/.001^2\) on the larger ball. Even multiplying by \(1.5\cdot10^{10}10^{-36}\) gives less than \(10^{-8}\). The position variation price \(10^{11}\) absorbs the factor three in the terminal row.

**Lines 64–77.** The raw determinant has \(d_2=e^{-4\alpha}d_0\) by expanding the two rows of [GaugeReview116](GaugeReview116.md). The exact eigenvalue \(z=-e^{-h/2}\) gives the factorization
\[
 d_0(1-z^{j-1})(1-e^{-4\alpha}z^{j+1}).
\]
For odd \(j\ge642\) the first normalized factor on the circle has lower bound \(.05(641/642)-(e^{.05}-1-.05)>.04\), and for even \(j\) it exceeds one. The apparent resonance at zero is removable by the fixed-order normalization. There is no other zero inside because the exponential arguments are that small and the second normalized factor exceeds .9. On the spatial circle \(.01/\sqrt j\) comparison with \(w=e^h\) gives \(|w-e^h|\le1.24|s|^2\) and \(|X/s|^k\le e^{.051}\) for \(k\le j\). Only off-diagonal gaps of at least two enter. The convolution, including the factor for composing with \(X\), is rederived with sharper constants in Part 3.

**Lines 78–106.** The order in which the two ends and the two limits are handled matters.

* For even lengths \(m\le l\le2m\) use the smaller mesh disk \(\rho_l\). At the inlet and the outgoing end compare with the long chart on \(3/\sqrt m\), using Cauchy on \(2/\sqrt m\). The first and second derivative factors are \(\sqrt m,2m\). On the final \(m/20\) sites the auxiliary spatial increment must shrink to at most \(1/(4\sqrt m)\). The actual bound is \(O(10^{-17}m^{-3/2})\) on that part of the trajectory, so the local change of coordinates is interior. For the nonlinear estimate the critical short chart has bounded second derivative on .15 and the long-chart correction on the shrinking disk has the much smaller Cauchy bounds just given. Shrinking a disk while charging a uniform second derivative solely from a fixed sup norm would not suffice.
* For the Schwarz step on .038 one can use \(|w-1|<.003\) in the shift, giving \(|X|<.040\). The incoming fast coordinate when switching charts on the left can exceed the announced tolerance \(\Delta\). Its effect at the exit is multiplied by \(4^{-\lfloor m/20\rfloor}\). The forced recurrence in the **long** frame gives the final \(10\Delta\) bound without assigning that bound to the short-frame transverse coordinate.
* Translate all added outgoing sites by the actual terminal time. The fast error enters the first new left row once. With at most \(4m\) sites of weight at most \((3m)^{3/2}\), \(10^{10}\Delta\) per site costs less than \(3\cdot10^{11}m^{5/2}\Delta\). This leaves strict room in \(10^{35}m^{5/2}\Delta\) after a Cauchy price \(10^{20}\) on forces. At equal length replace the inlet, then convert the output in place, paying \(10^{12}m^{3/2}\Delta\) for time. No free extension step pays for that conversion.
* Keep mesh order \(k\) fixed for identification. The growing-chart tail beyond \(2k+221\) at either end is \(O_k(m^{-k-111})\) on a common disk of radius \(c_k/m\). This persists after both weight conversions \(O(m^3)\) and Cauchy's \(O_k(m^k)\). For the uniform high-line and real identifications use [Gevrey125, Part 4](Gevrey125.md), [InfinityCheck114, Parts 3–5](InfinityCheck114.md) with \(p=k+110\), and the critical seed identification. Use a smaller position disk for the implicit derivatives. The dyadic subsequence of the final chain is cofinal and all cuts are even. The two-site comparison gives a **periodic limit**. Projection can be moved in height only after this identification. There is no claim of a common nonzero mesh disk for the entire chain.

**Lines 107–125.** The coefficientwise conjugate power series at mesh \(\epsilon\) is obtained by conjugating the value at \(\bar\epsilon\). The quadratic term uses \(\bar c c\). Through order 29 at most one index can exceed 14. At order 30 the pair \((15,15)\) destroys this estimate. The split there and the separate switch to an all-orders bound at 220 are valid. The first chain comparison uses the factor \(2^{(i+1)j}\), from the smaller disk, including the first factor \(2^j\). Summing the costs reproduces \(8.09\cdot10^{18}\) as a strict upper bound for the original cubic remainder. Neither that original estimate by itself nor the four computed coefficients differentiate on the entire original collar with tight enough errors. The next two parts repair this limitation.

## 3. Bringing the long chart much closer

Retain the construction and the .038 Schwarz circle of Part 2. Change the spatial coefficient bound and the length at the fixed-length chart change to
\[
 D_c=2\cdot10^{11},\qquad V_j=6D_c^{j-1}\sqrt{j!},\qquad
 M_c=10^7 2^{102}.
\]
All other small mesh radii and comparison constants initially remain as in Theorem 265. We show that
\[
 |f_j(h)|_\infty\le V_j\qquad
 (|h|\le\min(.001,.1/j)).
\]
Through degree 641 use \(.207/.040<6\) and the much larger successive ratios in \(V_j\). For the induction at \(j\ge642\), the raw matrix is inverted at \(|h|=.1/j\), using the determinant in Part 2. The same adjugate price \(10^3\) and inverse price \(10^5\) work. The raw equations here have no division by \(\alpha^2\).

On the quarter state bidisk in the width excess and center variables the two exponentials cost at most \(e^{1.5}<4.5\), their mean at most 4.5 and their half-difference divided by width at most 6. We use \(|\chi-.74|<.02,\ |\chi|<.75,\ |e^{-4\alpha}|<.03\). The current second row has bracket \(\chi-2-C\) of modulus below 1.6, and the delayed one has \(\chi+2-C\) of modulus below three. The combined cost is below \(4.5+1.6(6)+.03(4.5+3(6))<32\). The first row fits directly. Consequently, at state degree \(p\) the sum of the absolute raw coefficients is at most \(32\cdot8^p\), by Cauchy and \(p+1\le2^p\). For the delayed linear row alone the operator norm is below 32 by the explicit partials at zero.

Set \(v=200/D_c\). By the shift estimate in Part 2 the lower-degree linear contribution before the delayed derivative costs at most
\[
 2\sum_{k\le j-2}(100\sqrt j)^{j-k}V_k/V_j
 \le 2v^2/(1-v).
\]
Here \(k!/j!\le(e/j)^{j-k}\). The same bound including the diagonal gives \(4V_i\) for every shifted coefficient at \(i<j\). The square-root factorial convolution estimate of [Identity-review105, Part IV](Identity-review105.md) gives \((V*V)_j\le(24/D_c)V_j\), for positive indices. Accordingly the normalized sum of degree \(p\ge2\) terms is at most
\(32\sum_{p\ge2}32^p(24/D_c)^{p-1}\).
Including inversion, the full ratio is at most
\[
 32\cdot10^5\left(\frac{2v^2}{1-v}
      +32\frac{768}{D_c-768}\right)<.394.
\]
Removability at zero and the maximum principle complete the induction.

In the doubling chain \(0\le i<102\) the chart remains \(F_{641}\). The comparison uses exactly the old \(\Delta_i=10^{-1100}2^{-321i}\). At \(M_c\) change to degree 1002, then take \(m=M_cn,\ L=2n+1000\). The strict tests
\[
 200D_c^{641}\sqrt{642!}(3/\sqrt{M_c})^{642}M_c^3<10^{-3000},
 \quad100(2D_c\sqrt{1002/M_c})^{642}<10^{-3500},
 \quad8D_c\sqrt{1004/M_c}<10^{-5}
\]
give the same end frame slack, fixed-length price and final \(10^{-4L}\), respectively. For the last test \((L+2)/m\) decreases with \(n\). The coefficient proof is on domains containing the full required smaller mesh disks through \(L+2\). The end comparison on the final chain uses Schwarz on \(1/(4D_c\sqrt L)\) with the doubled argument and geometric ratio at most one half. All real and complex comparisons of Part 2 still apply. In particular cutting off earlier does not change the fixed-order limits.

For the physical amplitudes \(J_{\pm A}\) of [Section 560](../paper/FurtherReviewed116.tex), denote either by \(J\). For \(0\le j\le239\) and then all \(j\ge0\) respectively,
\[
 |[\epsilon^j]J|\le 10^{301+13j}+10^{-2900+45j},
 \qquad |[\epsilon^j]J|\le10^{350+44j}j!.
\]
Indeed the first dyadic series has ratio at most \(2^{239+5/2-321}\) and sum before the \(10^{300}\) amplitude factor below \(10^{-975}\) in weight \(10^{-13}\). The equal-length change costs below \(10^{-3350}\). The last series costs below \(10^{-3850-5n}\) before amplitude factors since \(n^{5/2}\le10^{3n}\). The reciprocal mesh radius is below \(10^{44}n\). Use the smaller disk \(10^{44}(n+1)\) in reciprocal units and \((n+1)^j\le j!e^{n+1}\). In the finite range \(j!\le239^{239}<10^{570}\). These inequalities also retain the original \(10^{98+13j}\) through 29 by the same argument as [PhysicalReview127, Part 6](PhysicalReview127.md). For \(j\ge240\) we may use \(|q_{j-11}|\le10^{350+46j}\), absorbing \(j20^j\) into \(10^{2j}\).

## 4. A central polynomial with exact end charts

We next prove \(|[\epsilon^j]J|<10^{60+6j}\) for \(j\le20\). Only the complex displacement needs a new estimate. For the true stationary position \(Y\) through degree 229, [Sections 607–608](../paper/Far119.tex) and the trial norm below two in [larger119](../computations/larger119.py) give \(\|Y\|_{2^{-11}}\le 2+10^{-36}\). This is a finite weighted coefficient sum.

**Disks and time.** Take \(m=5000\cdot2^i,\ \eta_m=.005/m,\ \eta_0=10^{-6}\) where the subscript zero denotes the first weight. Work at scalar \(|\epsilon|\le\eta_m\) on \(|\Re Y_{\rm strip}|\le5,\ 56\le-\Im Y_{\rm strip}\le87\). Use the same critical time \(u_0\), site weight \(R_j=\max(56,|Y_{\rm strip}+j|/2)\), time translation \(|d|\le .01\) and continued logarithm as in [MultiAudit115, Part 1](MultiAudit115.md). There \(R_j\le|u_0|\le4R_j,\ |u_0|\le2.1m\). The change of \(\sigma\) costs at most \(2\eta_m\) by the stored coefficients through 14 and Cauchy's tail \(2(100\eta_m)^{15}/(1-100\eta_m)\). On the .01 relative ball, \(|hu|<H=.011\). The derivative and normalized center error for
\[
 u\longmapsto Y_{\rm strip}+j+d+u-\log(1+hu)/h
                     +\sigma\log u-\sigma\log(1+hu)
\]
cost less than .05 and .0065. For the latter use
\[
 \frac{.01+2\eta_m(\log |u_0|+\pi)+2H/(1-H)}{|u_0|}
          +\frac{H}{2(1-H)}.
\]
Thus \(|s_j|\le(.99R_j)^{-1/2}<.135\), and at \(.9m-3\le |j|\le2m+2\) on the smaller disk \(|s_j|\le1.1/\sqrt m\) by \(|u_0|\ge.9m-8-2(\log(4.04m)+\pi)\). The near-one branch fixes consecutive shifts by continuation from zero. All neighboring weight ratios \(R_j^{3/2}/R_{j+1}^{3/2}\) and their inverses are below 1.04. Time conversion on the actual increments costs less than \(100R_j^{3/2}\) by \(\partial_s Y=-2s^{-3}(1-\sigma/u)/(1+hu)\).

**Central equations.** Use \(U\), the mesh polynomial through 14 of \(F_{221}\), as a coordinate chart throughout the center. It need not solve the equations at higher mesh orders. The absolute sums on spatial .15, at mesh \(10^{-6}\), give \(\|U\|<.32,\ \|U'\|<5\), with deviations from \(F_{60}(\cdot,0)\) below \(10^{-7},10^{-6}\). At spatial .15 and mesh .009 the state sum is still below .32. At spatial .27 and mesh \(2\cdot10^{-6}\) it is below .59. These tests use the polynomial only. In the shift equation
\[
 w=1+(h+s^2)D_h\operatorname{exprel}(hD_h),\qquad
 D_h=(1+\sigma\log w)/(1+h\sigma),\quad X=-s/\sqrt w
\]
the .1 ball about one is sent into the .04 ball for \(|s|\le.135,\ |\epsilon|\le.009\), and into the .08 ball for \(|s|\le.25,\ |\epsilon|\le2\cdot10^{-6}\). The derivatives cost below .07 and .15. This keeps the shifted arguments inside .15 and .27, respectively. At the actual weight comparison with the zero-mesh shift at the same \(s\) costs below \(.2\eta_m\), using \(|D_h-D_0|\le2.7\eta_m\) and the near-one derivative.

In [MultiAudit115, Part 2](MultiAudit115.md) the combined state and parameter change is now at most \(3\eta_0\). Matrix changes are bounded by \(1200(3\eta_0)7+130\eta_0<.027\) and \(1200(3\eta_0)2<.008\). Starting from the [critical inverse](Horn109.md) and fast gain \(3,1/6\), the new bounds are \(4,.21\). On the .01 three-increment polydisk the row bound is \(10^5\). The nonlinear Lipschitz price after inversion on \(10^{-13}\) is at most \(4\cdot10^7(12\cdot10^{-11})/(1-3\cdot10^{-11})<.005\) by the three-variable Cauchy sum. This gives \(x_j\le5E_j+|b_{j+1}|/4\), with \(x_j\) the maximum of argument increment and fast norm, and \(E_j\) the free plus external row error.

**Two different residual charges.** On the .25 circle the defect of \(U\) costs below \(10^5\) at twice the first mesh weight. Its first fifteen mesh coefficients vanish through spatial order 221 by the exact chart equations. Cauchy in mesh, geometric summation and Schwarz give \(2\cdot10^5(|s|/.25)^{222}\) for these slots. The high mesh terms at the actual site are charged without spatial Schwarz. The row bound \(10^5\) on .135 at mesh .009 gives \(2\cdot10^5(\eta_m/.009)^{15}\). Both row bounds follow from the exponential integral formula on the indicated state boxes. Thus the total weighted defect is below
\[
 250\cdot56^{3/2}\,2\cdot10^5(.135/.25)^{222}
 +(2m+3)(2m)^{3/2}\,2\cdot10^5(\eta_m/.009)^{15}<10^{-43}.
\]
The first term uses \(|s_j|\le.135\sqrt{56/R_j}\), the second decreases like \(m^{-12.5}\). Paying the mesh remainder once per site is legitimate for this free estimate. Paying it anew in every comparison of two lengths would invalidate high-order extraction.

**End coordinates.** At the inlet prescribe the exact analytic \(F_{221}\), and measure the final time in that same chart. On \(2.5/\sqrt m<.040\) the difference from \(U\) is bounded by
\[
 D_m=.207(\eta_m/.007)^{15}/(1-\eta_m/.007).
\]
On \(2/\sqrt m\) its two derivative prices are \(2\sqrt m D_m,8mD_m\). The inverse frame is \(L^{-1}\mathcal C'\) with norm below \(4(130)\) at the actual states. Even with \(10^6\) for inversion the weighted error per conversion is below \(10^6(2m)^{3/2}D_m<5\cdot10^{-47}\). These frame inversions can use an argument radius \(\min(10^{-13},1/(4\sqrt m))\), with the second derivative of \(U\) from the .15 bound plus the derivative correction just given. The actual weighted sum puts all increments on the last \(m/20\) sites inside that radius. Summing the recurrence costs at most \(5/.74\) times the weighted charges including the inlet error. With external weighted force at most \(10^{-18}\) the total time has modulus below \(10^{-14}\), and without force below \(10^{-40}\), including both conversions. These bounds on every partial sum close the local smallness requirements.

Switch to the exact chart on the final \(m/20\) sites. There the same inverse and recurrence estimates apply by the tiny derivative changes. The true end residual, from .038 with \(|X|<.040\), is at most \(10^5 W_m\), where
\[
 W_m=\left(\frac{1.1}{.038\sqrt m}\right)^{222}.
\]
The outgoing fast error is below \(2\cdot10^6 W_m\) since \(4^{-m/20}<W_m\) at 5000 and the inequality improves. Now extend on the smaller disk by the incoming and fully translated outgoing exact charts. As in Part 2, the extra rows, including the first left join, cost at most \(10^{11} W_m\) each. The total external force costs below \(10^{14}m^{5/2}W_m<10^{-19}\). The Cauchy cost from the forced time bound on lines of radius \(8\cdot10^{-19}\) is below \(10^5\). Thus \(10^{26}m^{5/2}W_m\) bounds the time change. No discrepancy from \(U\) is inserted on the common interval, where the original equations have already been solved.

**Identification.** For each fixed \(k\le20\), compare exact end charts before retaining mesh slots. On a sufficiently high fixed line and on a common disk of radius \(c_k/m\), the comparison of the analytic \(F_{221}\) with the growing high graph is \(O_k(m^{-111})\) by [MultiAudit115, Part 3](MultiAudit115.md), using spatial degree 221. The estimates on any larger fixed compact strip apply for sufficiently large \(m\) by the same lower half-plane bounds. Both changes of time and removal of the mesh weight still leave \(O_k(m^{-111+3+k})\). In the interior \(U\) is only a coordinate system for the exact equations. Equality of the constant branch and invertibility of its current derivative identify the higher coefficients successively. The same comparison on overlapping two-site translates gives periodicity in the limit. Hence project at height 56, or take the limit down to that height from the interior by uniform convergence. With \(m_0=5000\), the first harmonic \(c\) satisfies
\[
 |c_j|\eta_0^j\le
 e^{56\pi}\left(10^{-40}+
 \frac{10^{26}m_0^{5/2}W_{m_0}2^{20}}{1-2^{-88}}\right)<10^{37}
 \quad(0\le j\le20).
\]
Here \(2^{5/2-111+20}<2^{-88}\) is the largest ratio.

The true harmonic through degree 14 has coefficient norm below one at \(10^{-6}\) by [the sampled projections](../computations/proj125.json) and the unscaled \(2\cdot10^{-11}\) allowance of Section 709. With \(a=1/\epsilon-1/h,\ h_e=h/\epsilon\), the mesh amplitudes are
\[
 J_{-A}=\tfrac12 h_e e^{A(\sigma-a)}\bar c(e^{i\pi Y}+i\pi c),
 \qquad J_A=-\tfrac12 h_e e^{Aa}c e^{-i\pi Y}.
\]
In the weighted finite algebra through 20, \(\|a-.5\|<.001\) by the reciprocal series, \(\|\sigma-a\|<1.51\), \(\|h_e\|<2\). Each analytic factor with or without the position exponential costs below \(2e^{20(1.51)+\pi(3.01)}<10^{19}\). In the quadratic product through 20 at most one factor has index above 14. The harmonic and product norms therefore fit \((1+7\cdot10^{37})(1+2\pi)\) including the direct term and \(\pi\). This gives the claimed amplitude bound.

## 5. The single mesh slot that controls the density slope

The preceding estimate at \(j=15\) alone would give a derivative error for \(W\) above \(10^{35}\) on the enlarged disk. We bound that coefficient separately. In [jump125](../computations/jump125.py) generation calls the [chart recurrence](../computations/prefix114.py) with \(K+1=15\). Each spatial coefficient is saved through mesh index 15 with a precision assertion on all 16 slots. The pole removal leaves at least 20 slots before final restriction as checked in [JetReview126](JetReview126.md). The order-14 projection routine discards the final spatial slot. Here we use that spatial slot, without assuming any order-15 trajectory or projected sample. This improvement depends on the accuracy of the supplied full chart. No storage of a sixteenth projected slot is required.

Work throughout the finite returns in the quotient by \(\epsilon^{16}\) with the sum norm at weight \(\eta=.05/m\), on \(m=5000\cdot2^i\). The initial weight is \(10^{-5}\). The exact analytic \(F_{221}\) reduced to this quotient is now available centrally as well as at the ends. In the following estimates substitute the norm for each scalar modulus.

* Time first uses the relative .1 ball and \(H=.12\). The derivative and center error in Part 4 are below .19 and .074. If \(|u_0|\le100\), repeat with .01 and \(H=.0011\), obtaining .05 and .001. Hence \(\|s_j\|\le.135\) everywhere and \(\|s_j\|\le1.2/\sqrt m\) at the ends. For the weighted spatial sum the sharper factor \(.135\sqrt{56/R_j}\) needs care. It holds when \(|u_0|\le100\). Otherwise, \( |Y_{\rm strip}+j|\le|u_0|+2(\log|u_0|+\pi)<1.2|u_0|\), so \(R_j\le .6|u_0|\) and the larger time disk gives the same bound with room. The inverse time cost below \(100R_j^{3/2}\) still holds because \(\|u\|\le4.4R_j,\ \|hu\|<.12\). On the actual small argument increments the inverse argument is controlled by \(\|\sqrt u\|\le\sqrt{|u_0|}/\sqrt{.9}\) from the binomial sum.
* The chart norm on .2784 is below 1.02. On .15 the state and derivative bounds are .32 and 5, and the differences from the critical degree-60 chart cost below \(5\cdot10^{-7},5\cdot10^{-6}\). The shift at the same argument still changes by at most \(.2\eta\), so a common state and parameter bound is \(1.3\cdot10^{-5}\). Indeed \(\|\sigma-\sigma_0\|\le2\eta\) by the stored slots, \(\|\alpha-\alpha_0\|\le1.245\eta\), and \(\|\chi-\chi_0\|<.6\eta\). For the last assertion continue along the line segment from \(\alpha_0\). The derivative bound \(1+.75^2\) first gives \(2\eta\), preserving \(\|\chi\|<.75\), then \(|1-\chi_0^2|+1.5(2\eta)\) in the derivative gives the stated refinement. The Jacobian bounds need only the rate and \(\chi\) in addition to the states.
* The two matrix changes cost at most \(1200(1.3\cdot10^{-5})7+130(5\cdot10^{-6})\) and \(1200(1.3\cdot10^{-5})2\). The resulting inverse and fast gain are below 5 and .40. Cauchy's nonlinear term after inversion is below .007. Hence \(x_j\le6E_j+\|b_{j+1}\|/2\), and the weighted sum costs at most \(6/.48\) times the forcing and defect.
* On a scalar spatial circle of radius .264 the near-one map preserves the .1 ball with derivative below .16 and \(\|X\|\le .264/\sqrt{.9}<.2784\). The integral representation for the divided exponential in [MultiAudit115](MultiAudit115.md) avoids division by \(1+A_{\rm state}\), which could fail a direct norm test. With exponent below 3.3, prefactors below 1.13 and brackets below 4.1, both normalized rows together cost below \(2(1.13)(5.1)e^{3.3}<1000\) in maximum norm. The residual vanishes through spatial degree 221 in this whole quotient. Cauchy in the scalar spatial variable followed by substitution of the argument jet gives \(3000(\|s_j\|/.264)^{222}\), including \(1/(1-.135/.264)<3\). Thus the total weighted residual is below
\[
 250\cdot56^{3/2}\,3000(.135/.264)^{222}<7\cdot10^{-57}.
\]
The unforced displacement costs below \(10^{-53}\), and the forced one below \(10^{-14}\) for weighted forcing at most \(10^{-18}\). Holomorphic dependence on forcing in this finite-dimensional quotient follows from the same contractions.
* On the last \(m/10-4\) steps use \(\|s_j\|\le1.2/\sqrt m\). The end defect is below \(10^{-250}(5000/m)^{111}\). Also \(2^{-m/10+4}<10^{-140}(5000/m)^{100}\) by the initial value and logarithmic derivative. Thus both end defect and final fast component fit \(\Delta_m=10^{-135}(5000/m)^{100}\). The same translated extension and force argument as Part 4 gives \(10^{26}m^{5/2}\Delta_m\) on the smaller weight. For the fixed-order identification compare with the exact analytic chart before passage to the quotient on a possibly smaller proportional weight. The remaining error after all conversions is \(O(m^{-111+3+15})\). This justifies the projection of the limit as before.

The first change costs below \(10^{-99}\). Removing the smaller weight in order 15 gives
\[
 |c_{15}|\le e^{56\pi}10^{75}
 \left(10^{-53}+\frac{10^{-99}2^{15}}{1-2^{-82}}\right)<3\cdot10^{98}.
\]
The lower harmonic slots through 14 still have norm below one at \(10^{-5}\) by the same projected balls. In each term containing \(c_{15}\) or its conjugate every other factor is constant. Since \(Y(0)\) is real, \(|e^{\pm i\pi Y(0)}|=1\). Each constant prefactor costs at most \(e^{20(1.39)}/2<10^{12}\) using \(\sigma_0<1.89\). The terms involving only lower harmonic slots use the full weighted analytic factors of Part 4 at \(10^{-5}\) and cost at most \(10^{20}10^{75}\) unweighted. Hence
\[
 |[\epsilon^{15}]J|
 \le(1+2\pi)10^{12}(3\cdot10^{98})+10^{95}<10^{113}.
\]
This calculation is insensitive to a large uncertainty in the phase of that coefficient.

## 6. Summing the bounds and continuing the physical function

**Coefficient sum.** For \(j=15,\ 16\ldots20,\ 21\ldots29,\ 30\ldots239\) use respectively
\[
 10^{113},\qquad 10^{60+6j},\qquad 10^{98+13j},\qquad
 10^{301+13j}+10^{-2900+45j}
\]
for each amplitude. Multiply by \(2\cdot20^j/(j-1)!\) for \(q_{j-11}\). From \(j=240\) use \(10^{350+46j}\) directly for \(q_{j-11}\). This proves convergence on a neighborhood of the larger disk. For \(W\) multiply the \(q\) bound by \((j-1)!/((j-12)!\,10^{33})\), since \(bF>10^{33}\). Use powers \(j-11,j-12\) respectively and the falling factors for each derivative. The successive ratios from 240 are less than \(5\cdot10^{46}2^{-167}<1/2\) even with the derivatives. [The checker](../computations/collarcheck128.py) doubles the term at 240 and supplies the table in Part 1. The primitive uses the positive average \(11\int_0^1 t^{10}q(tu)\,dt\). The density and derivative assertions then follow by addition of the four low-order boxes. Without using the sixteenth spatial slot one can instead put \(10^{150}\) at \(j=15\). The weaker cubic remainder below \(7\cdot10^{-43}\) still gives the jump and primitive sign on the larger interval.

**An independent continuation step.** Use the full assumptions of [Sections 716–717](../paper/Remote125.tex) including the sector identifications. Keep \(P,H,S,M=S^{1000}\), analytic start \(n_*=S^9\), physical start \(Y_*=S^{12}\), and \(c=2^{-12},r=2^{-18},p=2^{-24},\alpha=2^{-54}\) of [DistantReview125](DistantReview125.md). Here \(r,\alpha\) are contour constants. Separate the rate of the consecutive **analytic** differences from the rate of the **physical** error after dividing by the jump. We can take
\[
 \nu_a=2^{-56},\qquad \nu_y=2^{-75}.
\]
For clarity, on the common disk \(|h|\le c/(n+1)\) the consecutive estimates in Part 3 of that review start with \(2^{-n/3}+e^{-j/2}\), \(j=\lfloor2^{-54}n\rfloor\). Thus \(j/2\ge2^{-55}n-1\). All high-line, stationary and polynomial costs used there are absorbed by \(e^{2^{-100}n}\) for \(n\ge S^9\). Even twice that logarithmic charge leaves the rate \(\nu_a\). This estimate applies to the full analytic amplitudes \(C_{a,n}\), including the position exponential. Their initial bound \(e^{260}\) is unchanged.

On the actual rays \(n=\lfloor ry\rfloor\) and \(j/2\ge2^{-73}y-1\). The edge comparison in [Rim112, Part 6](Rim112.md) *before* rounding to a common exponent costs \(M^{20}(1+y)^6(e^{-j/2}+2^{-n/3})\) plus the projection weights and the central comparison. Part 3 of [DistantReview125](DistantReview125.md) absorbs these high-line losses with the same \(2^{-100}\) allowance per unit of \(y\). We can therefore use \(\Delta=e^{-2^{-74}y}\) in place of \(e^{-2^{-78}y}\). The estimate \(10e^{2\pi(H+2)}v_{\rm mid}^2<v_{\rm mid}\Delta\) persists since \(v_{\rm mid}\le e^{2A-Apy/2}\), \(Ap/2>2^{-22}\). The bottom mean bound, character reversal and product giving the second midpoint factor are unchanged. In [Sections 544–545](../paper/Revised113.tex) the normalized errors now have rates \(2^{-74},Ap/2,c/4-Ap\) before final losses. Each exceeds \(2^{-75}+2\cdot2^{-100}\). Thus the normalized physical error has rate \(\nu_y\) at \(y\ge Y_*\). This does not divide an unprojected error by the jump.

Set
\[
 d=2^{-82},\qquad e_0=d^2/4,\qquad
 \delta=e_0/2=2^{-167},\qquad R=1+\delta,\qquad \tau=2Ad .
\]
The needed inequalities for the [endpoint moment split](../paper/Revised113.tex) are
\[
 \tau<\nu_y/2,\qquad 6\tau<\nu_a r,\qquad
 \tau<c/2-Ap,\qquad 2^{13}A(2\delta)<\nu_a/2 .
\]
The second is closest. Its left side is below \(240\cdot2^{-82}\), its right side \(256\cdot2^{-82}\). The physical radial remainder is integrated against \(e^{\tau y-\nu_y y}\). Each analytic difference indexed by \(j\) in the moment expansion starts at corresponding height \(j/r\) and pays \(e^{3\tau j/r-\nu_a j}\). A bounded one-step endpoint offset costs at most \(e^{3\tau/r}\) if present. Thus all subsequent entire parts sum with decay at least \(\nu_a/2\), and the initial one retains \(e^{3\tau Y_*}\). The Taylor ratio \(r/(c/2)=1/32\), short arcs and initial circle retain the bounds of [Section 547](../paper/Revised113.tex). The analytic coefficients are still bounded by \(e^{200Y_*}\). Regrouping only the logarithmic multiplier from \(S^9\) uses the last displayed inequality. With \(D=2^{13}A S^9\) this gives \(|\Lambda_\pm(v)|\le e^{350+D|v|}\) on \(|v|\le2\delta\) and derivative price \(e^{351}D e^{Du}\) on \(0\le u\le\delta\) by Cauchy on \(1/D<\delta\). The local representations cover both entire closed segments with room.

For the remainder of the circle retain the projection construction of [ScaleCheck114, Part 1](ScaleCheck114.md) and the indices \(J=S^4,\ m_*=S^{10}\) of [DistantReview125, Part 4](DistantReview125.md). Use the new \(e_0,R\) also in \(\cos\theta=e_0/1000,\ \beta=(1-e_0/2)/(2\pi R),\ \lambda=\pi(1-e_0/8)\) and the collar fraction \(e_0/10000\). Outside the two endpoint disks, \(|\Re x|\le(R^2+1-d^2)/2<1-e_0\). The other projected width uses \(1/1.1<(1-e_0)/R\). The slack \(e_0/(2R)-4e_0/10000-e_0/100\) exceeds \(e_0/4\), the nonzero-period separation still exceeds \(e_0/16\), and \(\lambda-AR\beta=3\pi e_0/8>e_0\). The same lower Lipschitz bound \(2^{-450}\), primitive price \(2^{1500}/\sqrt H\), mesh bound \(7/(m+S^3)\) and inverse ray price \(4/e_0\) suffice because \(e_0\) has increased and remains below \(2^{-160}\). The high-cost seed split and geometric sum therefore still give \(e^{S^{11}}\). These are pointwise directional continuations of the same germ by the earlier construction. The endpoint and directional estimates together give \(M_o\le e^{201Y_*}\) after subtracting the constant logarithms, and \(e^{202Y_*}\) after the extra subtractions through degree ten.

Finally at \(k_0=2^{177}Y_*\), \(k_0\delta/4=256Y_*\), \(k_0>4D\) and \(32e^{351}D+64/\delta^2<k_0b\) by \(Y_*=S^{12}, b>4.5\cdot10^9\). The test of [Section 541](../paper/Revised113.tex) proves \((-1)^n B_n>0\) from \(1+k_0\) on these premises.

## 7. Significance for the angular problem

In the primitive comparison of [Section 736](PhysicalReview127.md), \(R=1+2^{-167}\) now gives a positive cut contribution on the full enlarged interval. A sufficient one-sided bound for its actual remaining angular coefficient is
\[
 H_{m+1}\ge -b\,C_m R^{m+1}/(m+1).
\]
The crude uniform tolerance \(b\,2^{-167}\) is larger by a factor \(2^{68}\), or above \(2.4\cdot10^{-41}\) using \(b>4.5\cdot10^9\). This remains a very small adverse angular allowance. The new absolute bound \(e^{202Y_*}\) is useful only in the distant range. There is no estimate of the required low angular readings in between. A polynomial perturbation of the regular term at a previously unconstrained order leaves both the jump and all smaller coefficients fixed. Hence even proving every local derivative bound above does not by itself settle onset at 230.

Run the scalar checks from the [computations directory](../computations/README.md) with the pinned Python and python-flint environment and assertions enabled.

    python -B collarcheck128.py
