# Theorems 273–274 and earlier bounds for the physical contour

[Statements under review](../paper/Tilt128.tex) · [Old collar argument](CollarReview128.md) · [Old support argument](TiltReview128.md) · [New statement](../paper/Collar129.tex) · [Scalar checks](../computations/collartest129.py)

I find no failure of either theorem under the stated hypotheses. The sixteenth slot, the separate comparison at infinity and the fine numerical scale in the Jacobi zero estimate all matter. The conclusions depend on physical identifications, analytic chart and sector estimates and, for the small jump jets, the certified low-order inputs. The checks use those inputs. They do not generate the high-precision trajectories or formalize the sector assumptions.

Parts 3–7 prove the new result. They keep the full regular part. With \(P=2^{2^{10^8}},\ H=P^{10000},\ S=H^3\) the exponent in the outer bound falls from \(202S^{12}\) to \(202\cdot2^{74}P^{117020}\). The radius increment increases from \(2^{-167}\) to \(2^{-159}\). A direct application of the old sign test gives \(1+2^{169}S^4\). The proof keeps an additional margin in the latter test. None of these estimates alone establishes onset at 230.

## 1. Audit of Theorem 273 by lines of Tilt128

**Lines 4–17.** The four Taylor coefficients \(q_0,\ldots,q_3\) correspond to mesh indices 11 through 14. Take the oriented imaginary parts on the real coefficient sequence, then complexify the resulting series. Taking the imaginary part at a nonreal argument would fail. With \(F=2(246)_{10}\) in falling notation and \(b=L-K>4.5\cdot10^9\),
\[
 G'=u^{10}q,\quad G(0)=0,\qquad
 W=\frac{G^{(12)}}{bF}
   =\sum_{s\ge1}\frac{(10+s)!}{(s-1)!bF}q_su^{s-1}.
\]
The first unknown term affects \(q\) at degree four but \(W'\) already at degree two. The \(a_0\) slot does not contribute to \(W\). The two leading logarithmic constants are \(-K,L\) in the order \(+,-\), so the main coefficient of \(f\) is \((K-(-1)^kL)/k\) at index \(k=n-1\). Its sign is \((-1)^n\).

**Lines 19–31.** The scalar approximation in [Part 4 of CollarReview128](CollarReview128.md) is through mesh index 14 with spatial degree 221. With the stored normalization \(r_0=2^{-24}\), slot \(i\) costs \((\eta/r_0)^i\) at weight \(\eta\). The enlarged mesh .009 is used for the polynomial only. For scalar mesh at \(.005/m\), \(|h|\le1.001\eta\), and \(|h|<.0091\) on .009. The displacement at the critical time center is \(<.0065\) of its modulus and the derivative \(<.05\). This closes the .01 relative ball. Continue the logarithm from the critical root to avoid applying a principal log across a branch at remote negative sites. Compare the near-one shift at the same spatial argument. The state change includes the shift price \(5(.2\eta)\).

The [MultiAudit115](MultiAudit115.md) matrix changes are below .027 and .008. Thus the inverse costs below \(3/(1-3(.027))<4\), and the fast gain below \((1/6+3(.008))/(1-3(.027))<.21\). The inverted nonlinear charge \(<.005\) is compatible with \(5E+|b_{\rm next}|/4\). The inverse and fast-column tests use absolute coefficient bounds, essential for the jet comparison below. A pointwise inverse estimate at one argument would not suffice.

The first 15 mesh slots have a spatial zero of order at least 222. Cauchy at twice the working weight and Schwarz from .25 charge less than \(8.18\cdot10^{-50}\) in the weighted sum. The rest uses .009 at the smaller spatial argument, without a spatial zero. That costs \(<9.72\cdot10^{-45}\), decreasing as \(m^{-12.5}\) or faster. The sum is below \(10^{-43}\). Applying spatial cancellation to the entire truncated-chart residual would be invalid.

**Lines 32–39.** At \(2.5/\sqrt m<.040\) the omitted chart tail is bounded by \(.207(\eta/.007)^{15}/(1-\eta/.007)\). Each end conversion including weight costs \(<4.37\cdot10^{-47}\). The neighboring weight ratio is below 1.04, giving \(5/(1-1.04/4)=5/.74\) before converting to time. Even on the last \(m/20\) sites the actual increments \(O(10^{-17}m^{-3/2})\) fit the shrinking argument radius. The second derivative bound uses the central polynomial plus the small correction. Cauchy on a shrinking disk using only an order-one norm would be insufficient.

The final fast bound must be in the exact chart. The original discrepancy is multiplied by \(4^{-m/20}<W_m=(1.1/(.038\sqrt m))^{222}\) by the initial value and monotonicity of \(m^{111}4^{-m/20}\) above 5000. The new left row charges the terminal fast discrepancy once. All added outgoing rows use the full terminal time translation. With no second forcing on the solved rows the comparison costs \(10^{26}m^{5/2}W_m\) on the smaller disk. The forced time stays below \(10^{-14}\), so its Cauchy price on a line of radius \(8\cdot10^{-19}\) is below \(10^5\). At order 20 the first radius change costs \(2^{20}\), then the ratio is \(2^{5/2-111+20}<2^{-88}\). Identify each projected order at fixed order first, with loss \(O_k(m^{k+3})\) against \(O_k(m^{-111})\) for \(k\le20\). Move heights after the limit using the two-site translation and the interior strips. This never assumes periodicity of a finite cut.

**Lines 43–49.** The quotient by \(\epsilon^{16}\) retains slots 0 through 15. The chart generator in [jump125](../computations/jump125.py) stores that many, while the projected samples stop at 14. There is no extrapolation of a projected sample. The time tests \(.074<.1(1-.19)\) and \(.001<.01(1-.05)\) close the two regimes. The latter applies for \(|u_0|\le100\). Above that cutoff \(R_j\le .6|u_0|\), so \(1/\sqrt{.9|u_0|}\le .135\sqrt{56/R_j}\). The comparison with the critical inverse is at the same jet argument. With \(A_0=1200(1.3\cdot10^{-5})7+130(5\cdot10^{-6}),\ A_1=2400(1.3\cdot10^{-5})\), the inverse costs below five and the fast gain below .40. Including .007 gives \(6,1/2\). The summation denominator is \(1-1.04/2=.48\).

The .264 circle is a scalar spatial circle with values in the finite mesh algebra. Its shifted argument stays within .2784. The integral representation of the divided exponential is essential since a reciprocal-width estimate would fail with excess norm up to 1.02. Cancellation holds through degree 221 on every retained slot. Cauchy and \(1/(1-.135/.264)<3\) give
\[
 250\cdot56^{3/2}3000(.135/.264)^{222}<6.845\cdot10^{-57}.
\]
The time cost is below \(10^{-53}\). The final \(m/10-4\) steps use fast ratio one half. The end defect and fast error fit \(10^{-135}(5000/m)^{100}\) by the margins at 5000 and decay exponents. With the Cauchy losses the ratio at order 15 is \(2^{-82.5}\). Removing the \(10^{-5}\) weight and projecting gives
\[
 e^{56\pi}10^{75}\left(10^{-53}
       +\frac{10^{-99}2^{15}}{1-2^{-82}}\right)<2.542\cdot10^{98}.
\]
This verifies the sharper bound in the paper although the old checker only asserts \(3\cdot10^{98}\). Other factors multiplying order 15 in that coefficient have order zero. The stationary position at zero is real, giving a phase of modulus one. Since \(e^{20(1.39)}/2<10^{12}\), the amplitude price fits \(10^{113}\) with the lower-order contribution charged separately.

**Lines 50–57.** The finite length changes at the end of [Part 3](CollarReview128.md) use a chain independent of the quotient argument. [Section 591](../paper/Research118.tex) really does give the .040 bound through degree 641. At \(j\ge642\), inversion uses \(|h|=.1/j\), distinct from the spatial argument disk. The factor at odd \(j\) is bounded below by \(.05(641/642)-(e^{.05}-1-.05)>.04\). The only interior zero of that factor is at zero, already removed by normalization. The convolution bound with \(D_c=2\cdot10^{11}\) and \(v=200/D_c\) costs
\[
 32\cdot10^5\big(2v^2/(1-v)+32\cdot768/(D_c-768)\big)<.394 .
\]
Here the first term must start at a gap of two because the shift is odd in the spatial argument. On the final chain retain the \(n+1\) radius for the difference of approximants of orders \(n,n+1\). The all-orders version in Part 3 below tests this calculation independently. It confirms the numerical errors asserted in the paper at \(2^{-167}\). The derivative signs also use the actual lower boxes in [jetcheck126.log](../computations/jetcheck126.log). In particular \(|a_2|<740000\) alone would not fix its sign. The jump primitive is \(11G(u)/u^{11}=11\int_0^1 t^{10}q(tu)\,dt\), with no integration constant. The fallback without slot 15 retains the two signs of the jump and average but gives no useful density slope.

**Lines 59–68.** The two rates in the old comparison are distinct. Its closest test is \(6(2Ad)<240\,2^{-82}<256\,2^{-82}=2^{-56}r\), where \(r=2^{-18}\). In the physical estimate the midpoint product must precede division by the jump. In the analytic sum the finite telescope from \(S^9\) can be made only in the logarithmic multiplier, since only there does the moment height cancel. The old off-axis claim follows from the same scaled hull even after the increase of \(e_0\). With \(k_0=2^{177}S^{12}\), the budget in Section 541 is \(256S^{12}\), above the charged \(201S^{12}\). The printed shift \(1+k_0\) is correct. Parts 4–7 retain these distinctions on earlier disks.

## 2. Audit of Theorem 274 by lines of Tilt128

**Lines 76–95.** Here \(B_m\) denotes a center, distinct from the physical series coefficient. Use the original \(K_*=2^{245}S^{12}\) and the full moment hypotheses at integer \(m\). No earlier analytic start is substituted. For \(u(t)=(1-t)^{-1/2}-1\) the first derivatives at zero are \(1/2,3/4\). With \(f=W(u(t))/W(0)\) the derivative is \(c=a_2/(2a_1)\), and the second derivative is \((a_3+3a_2)/(4a_1)\). Lowering the exponent by \(\ell=c-zh\) requires multiplication by \((1-t)^\ell\). The second derivative of \(D_z=f(1-t)^\ell\) at zero is
\[
 f''(0)-2c\ell+\ell(\ell-1)=g+zh+(zh)^2 .
\]
In particular the linear part in \(zh\) has a plus sign. Independent interval substitution puts \(c\) in \((68.78109,68.78110)\) and \(-3g/2\) in \((113.72,113.74)\).

**Lines 96–110.** The error \(E=W'-P_W'\) vanishes to second order. Schwarz on \(2^{-167}\) and Cauchy on the circle with center and radius \(u\) give \(|E'(u)|\le4(.094)2^{334}u\). The point zero is included by continuity. On the required interval \(u\le13h\) the coefficient after dividing by \(a_1\) and multiplying by \(u'^2\) is below \(8.2\cdot10^{96}h\). In the other terms bound \(W'\) by \(10^6\), \(W''\) by \(1.01\cdot10^8\), and derivatives of the power by \(72^j\). The remaining changes are below \(10^{12}h\), including the constant perturbation of \(g\). Two integrations yield the \(10^6h^2\) bound. The constant extension at \(24h\) is only continuous there. The later secant proof takes no derivative across this seam.

**Lines 111–124.** For \(v=t/h\ge24\), \(.51\log v-.499v<-10\) by its value and negative derivative at 24. In coefficient normalization even the original tails times the density are dominated by \(10^4e^{-10T}\) together, \(T=mh\). Use the denominator \(e^{-8T}\) and positivity of the new integral to compare the numerator and denominator jointly by one division. A second full inverse denominator would overspend the budget. The maximum difference is below \(e^{-T}\), using also the Section 724 error. Only the pure Jacobi measure is continued in \(m_z=m-2\ell\). The old form comparisons still use integer \(m\). With the stated \(h\) range, \(m>10^{2000001}\) implies \(10^{82}/(m_zh)^{1/3}<h^3\) even at \(h=10^{-180000}\). This is why the pure root estimate in [JacobiReview127](JacobiReview127.md) suffices while an absolute allowance of \(10^{-10000}\) would fail. The Airy term changes by less than \(5(140h)/(3(m_zh)^{2/3})<h^3\). The integer restriction near the center gives \(|N-J_{m_z}|<2\).

**Lines 125–144.** At either maximizer the first variation makes \(U=(t-q)p\) orthogonal through \(d\) in its own measure. If \(\deg U\le d\) it would have zero norm. Hence \(\deg U=d+1\). In the ordinary case its mean of \(t\) equals the diagonal \(F(j+1)-F(j)\) of the shifted Jacobi recurrence for \(j=d+1,\ F(x)=x(x+\beta)/(2x+a_z+\beta)\). Differentiating gives the error from \((2x+\beta)/a_z\) bounded by \(((2x+\beta)^2+2x(x+\beta))/a_z^2<5h^2\). Its leading integral is \((N+2)/a_z\), within \(h^2\) of \(h\). For the weighted maximizer normalize in the ordinary norm. Its lower projection has norm at most \(10^6h^2\) by orthogonality and \(\|D_z-1\|_\infty\). Choosing the sign of the remaining ordinary basis vector gives distance \(\le2\cdot10^6h^2\). Multiplication by \(t\) is contractive, so the means differ by \(\le4\cdot10^6h^2\). The quotient changes by at most \(2\cdot10^6h^2/(1-10^6h^2)\). In particular \(q<3h\).

For \(t\le24h\) the error of the secant from \(zh+g(t+q)/2\) is at most \(10^{97}h(t+q)/2\). The tail has ordinary \(U^2\) mass below \(e^{-2T}\) after normalization. Its secant is bounded by \(2\cdot10^6h^2/(21h)\), so even with the linear model subtracted the tail costs less than \(h^2\). Thus the secant average has leading term \((z+3g/2)h\) and error below \(2\cdot10^{97}h^2\). The \(3/2\) uses both \(q\) and the \(U^2\)-mean.

**Lines 145–158.** Both test values \(z_\pm\) lie inside \([113,114]\). On adding \(D_{z_+}\) the trial polynomial is the ordinary maximizer. On removing \(D_{z_-}\) use the weighted one. Reusing the ordinary trial would give no upper bound on the perturbed maximum. The bracketing is in the direction \(\lambda_{z_+}-e^{-T}<\mu<\lambda_{z_-}+e^{-T}\). The residual width after the two tests is at least \((10^{97}-1)h^3\) in center units, so the rounding remains strict even at integer endpoints. The positive forms and the forms annihilating the atom must be used in their respective tests. With \(2\rho<.49h<.51h<1-2\rho\), the integer degree can advance by zero or one under any sequence of masses. A gain requires the same integer in \((B_m-\rho,B_m+\rho)\). Such intervals are disjoint and the next zero-mass degree already takes the higher value. The parity restriction comes from Theorem 264. This is a necessary location for a gain and makes no existence assertion.

## 3. A uniform estimate for the analytic jump germs

Use the approximants and all identifications of [PhysicalReview127, Parts 3–6](PhysicalReview127.md) with the revised constants of [CollarReview128, Part 3](CollarReview128.md). The change of estimate here is to charge **all finite comparisons** at the smallest radius of the finite part before charging the final infinite sum. Denote the amplitudes in [Section 560](../paper/FurtherReviewed116.tex) by \(J_{\pm A}\), to distinguish them from analytic remainders in the slit variable. For every \(j\ge0\),
\[
 |[\epsilon^j]J_{\pm A}|
 \le 10^{301+13j}+10^{-700+44j}+10^{-3500+44j}j! .                 \tag{1}
\]
To see this, the initial analytic approximant at mesh \(10^{-13}\) costs at most \(10^{300}\). The first 102 doublings from \(10^7\) have total price in displacement and position bounded by
\[
 10^{35}(10^7)^{5/2}10^{-1100}\sum_{i=0}^{101}2^{(5/2-321)i}
          <10^{-1040}.
\]
At \(M_c=10^7 2^{102}\) the equal-length chart change costs below \(10^{-3350}\). All these changes are holomorphic on the common smaller disk with reciprocal radius \(10^{13}2^{102}<10^{44}\). Multiplying the changes by \(10^{300}\) as in the cited amplitude proof and applying Cauchy gives the middle term. This argument requires a common disk only over the finite part.

On the remaining chain of lengths \(M_c n\) the price before the amplitude factor is below \(10^{-3850-5n}\). For instance the \(10^{-4(2n+1000)}\) end estimate pays \(n^{5/2}\le10^{3n}\), leaving the stated bound since \(10^{35}M_c^3\,10^{-4000}<10^{-3850}\). Each comparison now uses the reciprocal radius \(10^{44}(n+1)\). With \((n+1)^j\le j!e^{n+1}\), the sum costs below \(10^{-3500+44j}j!\) after the amplitude factor. This proves (1) order by order, with the same real stationary and higher-order identifications. No claim of an analytic mesh series on the last chain is necessary.

Use the old \(10^{113}\) for \(j=15\), \(10^{60+6j}\) for \(16\le j\le20\) and \(10^{98+13j}\) for \(21\le j\le29\), then (1) from \(j=30\). For \(q\) multiply by \(2\cdot20^j/(j-1)!\) and the power \(u^{j-11}\). For \(W\) add the factor \((j-1)!/((j-12)!10^{33})\) and use \(u^{j-12}\) instead. For either density derivative of order at most one, or jump derivative of order at most two, the ratio of consecutive terms from each family of (1) at radius \(\delta=2^{-159}\) is at most
\[
 20\cdot10^{44}\delta\,\frac{31}{18}<1/2 .
\]
Indeed the most expensive family has the factorial, and the ratio after differentiating reduces to \((j+1)/(j+1-b_0-i)\) times \(20\cdot10^{44}\delta\), with \(b_0=11,12\) here and \(b_0+i\le13\). Thus charging the term at 30 twice suffices. This proves convergence with room and gives the following absolute errors for both parities.

| Radius | \(q-P_3\) | \(q'-P_3'\) | \(q''-P_3''\) | \(W-P_W\) | \(W'-P_W'\) |
|---|---:|---:|---:|---:|---:|
| \(2^{-167}\) | \(7\cdot10^{-80}\) | \(5\cdot10^{-29}\) | \(3\cdot10^{22}\) | \(2\cdot10^{-52}\) | .094 |
| \(2^{-159}\) | \(3\cdot10^{-70}\) | \(8\cdot10^{-22}\) | \(2\cdot10^{27}\) | \(3\cdot10^{-45}\) | 6200 |

All four coefficients of \(P_3\) and all three of \(P_W\) are positive by the boxes in [jetcheck126.log](../computations/jetcheck126.log). Even the enlarged derivative errors are smaller than \(2q_2\) and \(a_2\), respectively, proving the six signs on the nonnegative real interval. For Theorem 274 keep the sharper first row.

**Individual low logarithmic coefficients.** Use the residue calculation in [Section 560, lines 53–58](../paper/FurtherReviewed116.tex). In the scaled outward coordinate \(v\) the modulus of the logarithmic coefficient is \(A^j|\Im[\epsilon^j]J_{\pm A}|/(\pi j!)\). Changing from \(1-t/a\) to \(v\) merely adds the factor \((-1)^j\). This is a separate estimate at each endpoint and requires no cancellation of two banks. By the low15 test in [collarcheck128.py](../computations/collarcheck128.py) the projected harmonic and its coefficientwise conjugate each have weighted sum below one through degree 14 at \(\eta=10^{-5}\). The inputs are the [projection balls](../computations/proj125.json) with the \(2\cdot10^{-11}\) unscaled allowance of Section 709. At that weight the stationary position through those orders costs below 3.01 by the finite bound on \(2^{-11}\), and \(|a-.5|<.001,\ \|\sigma-a\|<1.51,\ \|h/\epsilon\|<2\), with \(a=1/\epsilon-1/h\) here. Hence either analytic prefactor with or without the phase costs below \(2e^{20(1.51)+\pi(3.01)}<10^{19}\). The two products give
\[
 |[\epsilon^j]J_{\pm A}|<10^{20+5j},\qquad
 |[v^j]\Lambda_\pm|<\frac{20^j10^{20+5j}}{\pi j!}
 \qquad(0\le j\le14).                                             \tag{2}
\]
In particular each coefficient through degree three costs below \(10^{40}\). This estimate uses the low-order inputs separately from the arguments about the full physical contour.

## 4. Earlier mesh and stationary disks

Use the critical and analytic hypotheses of [Sections 716–717](../paper/Remote125.tex), including the graph construction of [Rim112](Rim112.md), fixed chart estimates, identification on the physical sectors and the stationary inverse. Follow [DistantReview125, Parts 2–4](DistantReview125.md) with the following values
\[
 M=S^{1000},\quad n_*=P^{117020}=S^{5851/1500},\quad Y_0=2^{74}n_*,
 \quad D=2^{13}A n_*,\quad d=2^{-78},\quad e_0=d^2/4,\quad R=1+d^2/8.
\]
The integer powers are exact. In particular \(Y_0<S^4\). The old \(c=2^{-12},r=2^{-18},p=2^{-24},\alpha=2^{-54}\) continue to denote contour parameters. Every comparison below with a small negative power of \(P\) has \(P>2^{4096}\) available.

On the central block \(|l|\le S\), including its real subinterval, each weight \(r_l^{3/2}\) in [ScaleCheck114, Part 2.1](ScaleCheck114.md) is at most \((2S)^{3/2}\). Here the heights are bounded by \(H+O(1)\ll S\). On \(|h|\le S^{-2.6}\) the weighted mesh error is at most
\[
 (2S+3)(2S)^{3/2}P^{10}S^{-2.6}
  <10S^{5/2}P^{10}S^{-2.6}=10P^{-2990}<10^{-20}.
\]
The rate variation \(2P^2|h|\) and derivative charge \(10^5P^{10}|h|\) still fit the old disks. The unforced critical error, adjacent weight ratio and summation denominator are unchanged. On the real input disk of radius \(S^{-2.6}\) in seed and mesh the seed's critical error \(<S^{-18}\) thus gives argument and fast prices below \(4\cdot10^8S^{-2.6}\), and time and weighted fast prices below \(4\cdot10^{10}S^{-1.1}\). These fit the original \(10^{-4},10^{-19}\) entry tests. Use the original spatial disk of radius \(2^{-24}\) about the stationary trial. The map to site 100 has norm below two, hence Lipschitz price \(10S^{2.6}\) on the half disk. At zero data displacement the old uniqueness proof identifies the physical solution.

The last regular steps cost at most \((2P)^{101}\) including mesh variation. Therefore the delayed functions at the final pair cost less than \(S^{2.61}\) per unit input. With data of size \(S^{-2.9}\), the delayed displacement is below \(S^{-.29}<P^{-6000}\). All intermediate steps fit their disks. Use \(Q=P^{300}\) only for the two final equations as in [DistantReview125, Part 2](DistantReview125.md), with their spatial Cauchy losses intact. The data fit \(Q^{-20}\) and the frozen Newton map on radius \(Q^{-10}\) has derivative bounded by \(Q^2(Q^{-10}+Q^{-20})<1/2\). The residual and data prices are \(2Q,2Q^2\). The full position and scalar response costs less than \(S^3\) since \(10P^3(2Q^2)S^{2.61}<S^3\). It keeps the position below ten and the scalar below \(S^3\).

**Fixed seed.** Take \(i_0=4096S\). At graph cost \(i\ge i_0\) the seed at \(S+w\), \(w\) within the fixed spatial disk, is admissible on \(|h|\le1/(8i)\). To verify this directly write \(Y_s=S+w,\ |w|\le10\), and use
\[
 W_s=(Y_s+\sigma\log u)/(1+h\sigma),\qquad
 u=E_h(W_s)=(e^{hW_s}-1)/h .
\]
On \(|u-Y_s|\le S/4\) the principal log costs less than \(2\log S\). The bounds \(|h|S\le2^{-15}\), \(|\sigma|\le P\) give \(|W_s-Y_s|\le4P\log S+4P|h|S<S/100\) and \(|E_h(W_s)-W_s|\le 3|h|S^2<S/100\). The derivative costs below \(10P/S\). Thus \(\Re W_s>H,\ |W_s|<2S\) and \(|hW_s|<1\). For the negative obstacle through \(i+5\), \(\Re w_0\le H\) and \(|h w_0|<1\) by its diameter. There is no nonzero period and the seed cannot coincide with an obstacle image. This uses the preimage test in [Rim112, Part 4](Rim112.md), independently of whether the small shrinking circle of the divided-residual estimate still reaches the fixed seed.

The state bound \(P\), tail \(P^{104}e^{-i}\) on common smaller disks and critical limit are unchanged. At \(l\ge n_*, |h|\le2c/l\), charge the fixed \(i_0\) input by Cauchy from zero and the two tails at their true arguments. Their sum is
\[
 2P^{104}e^{-i_0}+16Pi_0|h|< S^{-2.9}/4
\]
since \(P S/n_*=P^{-87019}\). Thus mesh and seed fit the stationary comparison. The position and scalar increments between \(l,l+1\) cost at most \(S^3P^{104}e^{-l}<M^{10}e^{-l}\) on \(|h|\le2c/(l+1)\).

## 5. Matching the high lines and the actual rays

Take \(n\ge n_*,\ j=\lfloor2^{-54}n\rfloor,\ |h|\le c/n\). In particular \(j>S^3\). The large-root, high-line and product estimates outside \([-S,S]\) in [DistantReview125, Part 3](DistantReview125.md) use \(|hZ|\le2c\), the unchanged source sum \(<P^{-100}\) and the entry disk \(P^{-22}\). On the last portions \(|l|\ge n/2+4\) still \(40/\sqrt n<1/(10\sqrt j)\), \(|h|<1/(8j)\), so the divided graph residual applies. On the last negative half of the central block the fast estimate improves relative to the needed entry precision since
\[
 4^{-S/2}+\frac{16}3\left(4\cdot10^{-25}(125/S)^{30}
                      +P^{10}c/n_*\right)<S^{-3.9}.
\]
Only for the two matching charts at \(\pm S\) enlarge to \(|h|\le S^{-2}\). This retains the root domain for fixed translation below .01. The common degree-60 prefix at zero and Cauchy for the moving chart bound the nontransverse discrepancy at the true mesh by
\[
 4P(20P/\sqrt S)^{61}+2PS^2|h|<S^{-1.9}.
\]
At \(+S\) add \(10^6P^{-21}S^{-3/2}\) for the transverse state. The argument inverse and \(100r_l^{3/2}\) conversion give both time and weighted fast costs below \(P^{-18}\). At \(-S\) freeze the entire outgoing time as a translation of the base grid, then compare at this translated argument. The state discrepancy is below \(S^{-1.9}+3S^{-3.9}<2S^{-1.9}\). Divide by \(|V|\ge1/(100S^{3/2})\) before applying the normalized chart inverse of cost \(P^3\). The resulting bound \(200P^3 S^{-.4}<P^{-22}\) is sufficient. A direct inverse on the whole time could fail.

On the two high lines the old small pairs remain below \(3P^{-22}\). Both constructions there have physical state size \(<P^{-2}\) since the heights are \(\pm H\), and the mean current derivative is invertible by the \(2^{1024}\) central inverse and \(2^{110}(P^{-2}+2P^2|h|)\) variation. Hence the states agree by induction. At \(-S\), converting the old small pair to the critical coordinates gives time \(<P^{-15}\) by the same incoming estimate. Injectivity on the \(10^{-24}\) argument and fast disk and the continued local log then identify the times. This is the step allowing the original fixed-coordinate translation identity on those lines. Reindex there before applying the identity theorem on the common open strip. The full outgoing time on a common interval is holomorphic in the incoming pair on radius \(P^{-22}\) with norm below one. This controls changes of the frozen translation. The end defects consequently cost \(P^{700}(2^{-n/3}+e^{-j/2})\) as in the cited argument. The vertical sides, with their \(10He^{\pi H}\) price, remain below one. Projection at bounded heights therefore gives the same \(e^{96}\) harmonic and \(e^{260}\) amplitude bounds.

Use the separate rates
\[
 \nu_a=3\cdot2^{-57},\qquad \nu_y=3\cdot2^{-75},\qquad
 \Delta_y=e^{-7\cdot2^{-76}y}.
\]
For every \(x\ge S^3\), the loss \(e^{100\pi(H+100)}M^{100}(1+x)^{20}\) is below \(e^{2^{-100}x}\). Indeed \(H=S^{1/3}\), and the logarithm of the loss is below \(2^{18}\sqrt{x}\). On common analytic disks the consecutive estimate and character reversal start at \(2^{-n/3}+e^{-j/2}\) with \(j/2\ge2^{-55}n-1\). Even twice the logarithmic loss leaves \(\nu_a\). The same bound applies to the analytic exponential of the position.

On the physical rays \(y\ge Y_0\), \(n=\lfloor ry\rfloor,\ j=\lfloor\alpha n\rfloor\) give \(j\ge 2^{-72}y-2\ge4n_*-2>n_*\). The slab and bottom tests \(100\sqrt{\alpha/p}<1/100,\ 2\sqrt c<1/10\), seed-to-probe corridor with \(|hY_{\rm site}|<4.8\) and \(|h(w-w_0)|<2\pi\), and product test \(10^{15}/\sqrt H+2^{300}/\sqrt y<P^{-100}\) remain strict. Use the same graph on both sides of a comparison, including the common value at the cycle and inversion of the mean. The two sector seeds differ from the corresponding finite graph by exponentially small errors, within the spare \(S^{-2.9}\) budget. In the translated frame the transverse errors and the stationary pair use the residual inverse above with the delayed functions fixed, as in [Rim112, Parts 6–7](Rim112.md).

Now \(j/2\ge2^{-73}y-1\), so the edge and high-line losses fit \(\Delta_y\). At midpoint \(10e^{2\pi(H+2)}v_{\rm mid}^2<v_{\rm mid}\Delta_y\) because \(v_{\rm mid}\le e^{2A-Apy/2}\) and \(Ap/2>2^{-22}\). The bounded-height fourth-power test \(10 e^{2\pi(H+100)}q_{\rm mid}^4<q_{\rm mid}^3\) holds for \(q_{\rm mid}=e^{-Apy/2}\). Keep the separate bottom mean \(100(1+y)e^{-cy/4}\) and the first derivative product with mean \(-i\pi L_nU_n E\). Other terms gain another midpoint factor or are paid by the bottom estimate. The error before dividing by \(q_{\rm mid}^2\) is then bounded by \(M^{100}(1+y)^3(q_{\rm mid}^2\Delta_y+q_{\rm mid}^3+e^{-cy/4})\), exactly the comparison of Sections 544–545. Each resulting rate \(7\cdot2^{-76},Ap/2,c/4-Ap\) exceeds \(\nu_y+2\cdot2^{-100}\). Thus the normalized physical error is bounded by \(e^{-\nu_y y}\). No unprojected error at the first midpoint scale has been divided by the jump.

## 6. Local decomposition in a full endpoint disk

Let \(a=\pm A,\ t=a(1+v)\). On the upper ray with unit parameter \(z_{\rm ray}=\pm p+i\sqrt{1-p^2}\) put \(\zeta=(a-t)/z_{\rm ray}\). Use the reflected ray as in [Onset112, Part 1](Onset112.md), with its conjugate prefactor. The log is chosen on the common inward wedge and continued to the slit, so \(\log(1-t/a)=\log(-v)\). Set \(\tau=1.1Ad\). The following inequalities give strict open neighborhoods:
\[
 \tau+2^{-77}<\min(\nu_y,r\nu_a),\quad
 \tau<c/2-Ap,\qquad 2^{13}Ad<\nu_a/2 .
\]
The last inequality also holds with \(1.1d\) in place of \(d\). In particular \(\tau\) covers all \(|v|\le d\). We never differentiate by Cauchy across the thin annulus between \(d\) and \(1.1d\).

Begin the annular comparison at the integer \(m_0=cY_0\), leaving the true lower limit \(Y_0\) on the entire terms. In the notation of [Section 539](../paper/Endpoints111.tex) the first radial input has index \(j_0=rY_0\) and height \(Y_{j_0}=Y_0\), then \(Y_j=j/r\) for \(j>j_0\). On the circle of radius \(b_0/j,\ b_0=c/2\) in inverse height the mesh factor costs \(e^{70}\), the amplitude costs \(e^{260}\) at first and the differences at most \(2e^{-\nu_a j}\). Integration and both sums interchange absolutely on the inward wedge since \(j/(b_0Y_j)=1/32\). For \(c_0=(E_1+\log)(0)\), \(|c_0|\le2\), the exact moment split is
\[
 E_{k+1}(x)=\frac{(-x)^k}{k!}\big(c_0+H_k-\log x\big)
             -\sum_{\substack{l\ge0\\l\ne k}}
                     \frac{(-x)^l}{l!(l-k)},\qquad
 H_k=\sum_{a'=1}^k\frac1{a'} .
\]
For \(k=0\) integrate the series of \((1-e^{-x})/x\). The recursion \(k E_{k+1}=e^{-x}-xE_k\) yields at \(l=k\) precisely the increment \(1/k\) in \(H_k\), and at \(l\ne k\) the coefficient \(1/((k-l)l!)\) in powers of \(-x\). Thus the entire sum needs **one** exponential, even at complex argument. The check of the finite recursion in the script is supplementary to this induction.

At \(x=\zeta Y_j\), split \(\log x=\log(-v)+\log(a/z_{\rm ray})+\log Y_j\) on the inward wedge. Here \(|\log(a/z_{\rm ray})|<7\). Each of the two analytic coefficients is bounded by \((12+k+\log Y_j)e^{\tau Y_j}\) for \(|\zeta|\le\tau\), using \(H_k\le k\) and \(1/|l-k|\le1\). The moment multiplier \(Y_j^{-k}\) leaves the geometric ratio \(1/32\). Summation over \(k\) costs at most \(2(13+\log Y_j)e^{\tau Y_j}\) times the analytic input. After the first term the remaining rate in \(j\) exceeds \(2^{-77}/r=2^{-59}\). The sum with the extra \(\log Y_j\le j/r\) is bounded by the first two geometric sums. The normalized physical integral costs at most \(2e^{70}/(\nu_y-\tau)\). The short arcs retain the Section 547 rate \(1/2\) per order. The initial term keeps \(e^{\tau Y_0}\). In particular it is not charged as a constant.

The initial circle costs at most \(e^{70}M^{10}Y_0e^{2AY_0}\) by [Section 547](../paper/Revised113.tex). All the preceding contributions combined, including the two orientations, are below \(e^{200Y_0}\). For example \(2A<40\), \(\log(M^{10}Y_0)<Y_0\), while the later geometric sums use \(S_0(s)\le2/s,S_1(s)\le4/s^2\) at \(s=2^{-59}\), where \(S_i(s)=\sum_{j\ge0}j^i e^{-sj}\) with the zeroth weight one. This proves the claimed bound on \(U_\pm\). The representations are common on both lips, by analytic continuation of one decomposition from the inward wedge.

Regroup only the logarithmic multiplier to start at \(n_*\). In every slot the logarithmic coefficient of \(Y_j^{-k}E_{k+1}(Y_j\zeta)\) equals \(-(-\zeta)^k/k!\), independent of \(Y_j\). Telescope the finite difference in initial indices in that slot. Cauchy on \(b_0/j\) and the factorial denominator now give
\[
 |\Lambda_\pm(v)|\le 10e^{70}
 \big(e^{260}e^{D|v|}+2\sum_{j>n_*}e^{-\nu_a j/2}\big)
 \le e^{350+D|v|}\qquad(|v|\le d).
\]
The inequality \(2^{13}A|v|<\nu_a/2\) ensures normal convergence with room. This estimate applies on the whole disk. It does not assume sector matching at heights below \(Y_0\).

## 7. Directional estimate, gluing and the coefficient test

For \(|x|\le R,\ |\Re x|\le1-e_0\) put \(\xi=x/R\). Use the mesh union \(|v|\le1/4\) or \(\Re(\xi/v)\ge\beta\) with zero added. Here \(v=Nh\) is a mesh variable, \(N=m+C_0,\ C_0=2^{200}S\). As in [Onset112, Parts 5–6](Onset112.md) take
\[
 \gamma=11/10,\quad\cos\theta=e_0/1000,\quad
 \beta=(1-e_0/2)/(2\pi R),\quad\lambda=\pi(1-e_0/8)
\]
and both width allowances \(e_0/10000\). Using \(|\xi|\le1\), rather than requiring equality, gives the interior estimate as well. Indeed
\[
 \max(|\Re\xi|,|\Im\xi|/\gamma)\le (1-e_0)/R.
\]
Before enlargement the extra fixed cost is \(2H+4S+40<(e_0/100)C_0\). Thus every relevant difference \(w\) in the enlarged hull satisfies \(|w|\le3N\) and \(|\Im(\xi w)|\le(2\pi\beta-e_0/4)N\), by the path estimate and the slack \(e_0/(2R)-4e_0/10000-e_0/100>e_0/4\). For \(|v|\ge1/4\) the projection of \(w-2\pi i l/h\), \(l\ne0\), gives \(|hw-2\pi i l|\ge e_0/16\) because \(|\Im(\xi z)|\le|z|\). For \(|v|\le1/4\) use \(|hw|\le3/4\). Everywhere \(|hw|\le21\), hence the same lower and upper Lipschitz bounds \(2^{-450},2^{35}\) apply. If \(\xi=0\) the centered disk suffices.

The seed-preimage proof in Part 4 applies with \(|h|S\le7\cdot2^{-200}<2^{-15}\). Only the original obstacle must exclude that preimage. The enlarged hull tests injectivity. In the contact and generator estimates of Onset112 replace \(7/S^3\) by \(7/C_0\). This is still \(<P^{-4900}\) and below \(1/(2^{-450}H)\). Thus the contact price \(2e^{24}P(2^{450}/H+7/C_0)\) fits \(2^{-450}e_0/10000\). The primitive constant \(2^{1500}/\sqrt H\), inverse ray price \(4/e_0\) and fast factor \(<3/4\) are valid since the collar fraction has increased and \(\pi\sin\theta-\lambda(\sin\theta+\gamma\cos\theta)>e_0/4\). The non-unary source still closes at \(P^{-4}\), giving seed increments below \(e^{-\lambda m}\). These are the same estimates for the original analytic branch.

On \(m\ge n_*\) split at the fixed \(J=S\). Now \(7/(m+C_0)<1/(8(J+C_0))\) and
\[
 \frac{2e^{-\lambda J}}{1-e^{-\lambda}}
       +\frac{56P(J+C_0)}{m+C_0}<S^{-2.9}/4 .
\]
Indeed the second price is at most \(56(1+2^{200})P^{-87019}\). Thus the Part 4 stationary comparison applies, with scalar bounds \(S^3\) and increments \(S^3e^{-\lambda m}\). The scaled perimeter is still at most \(8\pi\), and \(\Re(\xi/v)\le\beta\) on the boundary. The factor \(AR\beta<4\) and the slack \(\lambda-AR\beta=3\pi e_0/8>e_0\) give
\[
 |f(x)|\le64e^{70}S^3\left[(n_*+C_0)e^{4(n_*+C_0)}
 +e^{4(C_0+1)}\left(4/e_0^2+2(C_0+1)/e_0\right)\right]
 <e^{6n_*}.
\]
For identification hold this contour choice fixed on the segment from zero to \(x\). Its upper exponent bound applies there since scaling by a number in \([0,1]\) preserves the inequality with positive upper bound \(\beta\). The strict slack gives a neighborhood and normal convergence. Thus this continuation agrees with the physical germ by the original directional construction and uniqueness. No differentiation in a moving direction is involved.

Outside the endpoint disks \(|\Re x|\le(R^2+1-d^2)/2<1-e_0\) for \(|x|\le R\). The usual inward overlaps identify the two decompositions with the same germ. The directional estimate also covers \(x=\pm(1+v)\) on \(\Re v=-d^2/2,\ |\Im v|\le.95d\) since \((1-d^2/2)^2+(.95d)^2<1\). Here \(6n_*=(6\cdot2^{-74})Y_0=96dY_0\). In particular the exponent is below \(d S^4\), but one should **not** replace \(96dY_0\) by \(dY_0\).

The two standard logarithms on \(|x|=R\) have modulus below 200 since their distances are between \(\delta\) and 3. Thus the bound after removing the two constant logarithms is \(e^{201Y_0}\). On \(1/D<\delta\) use Cauchy in the endpoint disks. Derivatives along the cuts have price \(e^{351}De^{Du}\), and the degree \(j\) Taylor coefficient at zero costs below \(e^{351}D^j\). Even \(22\cdot200\cdot3^{10}e^{351}D^{10}<e^{Y_0}\) pays the subtractions through ten. The resulting outer bound is \(e^{202Y_0}\).

For the direct test in [Section 541](../paper/Revised113.tex) take \(k_0=2^{169}S^4\), keeping \(S^4\) here. Then \(k_0\delta/4=256 S^4>201Y_0,\ k_0>4D\) and
\[
 32e^{351}D+64/\delta^2<k_0 b .
\]
For example \(32e^{351}2^{13}A+64/\delta^2<2^{4096}<P\) and \(P n_*<S^4\). The signs follow from \(n=1+k_0\) on. Replacing \(S^4\) by \(Y_0\) in this particular test would lose the last inequality. The spare margin in the sign test costs nothing in the estimate of \(U_\pm\), whose actual physical start is \(Y_0\).

On the additional jet premises the primitive coefficient test of [PhysicalReview127, Part 7](PhysicalReview127.md) now has a positive integral over the full \([0,2^{-159}]\). The differentiation sign on the negative bank cancels the index shift. For the remaining angular coefficient the sufficient lower bound is still \(-b C_mR^{m+1}/(m+1)\), and the uniform tolerance \(b\,2^{-159}\) exceeds \(6.15\cdot10^{-39}\). Nothing here estimates that particular angular reading down to the end of the signed prefix. An arbitrary monomial added at an unconstrained order preserves the jumps and all earlier coefficients.

For the supplementary checks run with assertions enabled in the pinned package environment.

    python -B collartest129.py
