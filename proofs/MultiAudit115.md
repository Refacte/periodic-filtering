# Independent audit of the order-ten transport

This note records the estimates for the proposed [multi115](../computations/multi115.py) extension of [Slope114](Slope114.md). The estimates use the displayed strict tests in the program. A successful full run of those tests is separately required. The argument uses [Horn109](Horn109.md), [InfinityCheck114](InfinityCheck114.md), [JetReview115](JetReview115.md), and the high-line construction of [Endpoints111](../paper/Endpoints111.tex).

## 1. Time and two charts at the same argument

Let \(r=2^{-24}\), \(m\ge5000\), \(\eta=\eta_m=5000r/m\), and \(r_j=\max(56,|Y+j|/2)\) with \(|\Re Y|\le5,\ 56\le-\Im Y\le87\). Use \(\sum_{i=0}^{10}\eta^i|z_i|\) on the truncated algebra and maximum norms over a pair of states. The mesh parameters satisfy \(\|h\|\le1.001\eta,\ \|\sigma\|<2,\ \|\sigma-\sigma_0\|,\|\alpha-\alpha_0\|,\|\chi-\chi_0\|<2\eta\), by the tests at \(r\) and monotonicity after removal of the constant. The difference with a constant midpoint in a test bounds all the positive coefficients even without knowing the midpoint exactly.

For the unshifted critical time root \(u_0=Y+j+\sigma_0\log u_0\) one has \(r_j\le |u_0|\le4r_j\). The lower half-plane at height 56 is invariant under that iteration, giving the first part of the lower bound. For \(|j|\le m+2\), \(|u_0|\le 2.1m\) by the log bound. With \(\|d\|\le.01\), use the fixed point equation
\[
 u=Y+j+d +u-\log(1+hu)/h+\sigma\log u-\sigma\log(1+hu)
\]
using the removable power series and the log continued from \(u_0\). On \(\|u-u_0\|\le.005|u_0|\), \(\|hu\|<.00064\) and \(\|u^{-1}\|\le1/(.995|u_0|)\). The derivative \((hu+\sigma/u)/(1+hu)\) costs less than .037. At the center the discrepancy divided by \(|u_0|\) is below .001 by
\[
 \frac{.01+2\eta(\log|u_0|+\pi)+2(.00064)/(1-.00064)}{|u_0|}
 +\frac{.00064}{1-.00064}.
\]
This proves contraction. For arbitrarily distant negative cuts the relative ball may meet the principal log cut. The continued local log on this ball gives the desired constant branch, since its displacement under the constant time change is at most \(.01/(1-.037)\). The square root is continued in the same way. Consequently \(\|s\|\le1.005/\sqrt{r_j}<.135\). For \(.9m-3\le|j|\le2m+2\) at weight \(\eta_{2m}\), one can use
\[
 |u_0|\ge .9m-8-2(\log(4.04m)+\pi),\qquad \|s\|\le1.1/\sqrt m .
\]
All bounds continue at smaller weights. Adjacent time shifts agree first at constant order by the near-one ratio branch, then coefficientwise by invertibility of the time derivative.

In the ratio equation of InfinityCheck114 use \(\|w-1\|\le.1\). At a fixed \(w\) the two quantities \(D_h,D_0\) there have norms below 1.22 and difference below \(2.7\eta\). Since \(\|\operatorname{exprel}(hD_h)-1\|\le1.23\eta\), the right sides of the ratio equation differ by less than \(1.31\eta\) for the **same jet argument** \(\|s\|\le.135\). Division by \(1-.09\) gives \(\|w_h-w_0\|<1.45\eta\). Thus
\[
 \|X_h(s)\|<.143,\qquad
 \|X_h(s)-X_0(s)\|\le.135(1.45\eta)/(2\cdot.9^{3/2})<.2\eta .
\]
Comparison with the constant part of \(s\) in this estimate would unnecessarily introduce time derivatives.

## 2. Linear bounds and summation

The strict .15 chart tests give \(\|f_{199}-f_{60}\|\le10^{-7}\) and derivative difference at most \(10^{-6}\) up to that radius. For orders through 60 the constant cancels by the normalization identity. Higher spatial orders were charged in full. The delayed difference between evaluated states costs at most \(10^{-7}+5(.2\eta)<1.6\cdot10^{-7}\). The absolute coefficient tests for the critical determinant, entries, and adjugate times fast column in Horn109 give inverse and gain bounds \(3,1/6\) even when evaluated at \(s\) in the jet algebra.

Here are block constants on the .61 state disk, treating the rate and \(\chi\) as independent variables along the interpolation. The integral representation of \(g,b_*\) has exponent bounded by 2.22, so their state derivatives up to order two cost less than 10. One rate derivative and at most one state derivative cost less than 42.2 using the two possible prefactor powers. The bracket \(\chi\pm2-T\) costs less than 3.5. The prefactors \(\alpha^{-2}\) and \(-e^{-4\alpha}\alpha^{-2}\) cost at most 1.13 with derivatives below 2.4. Thus the state Jacobian row sums are below 130, each state-state second partial below 74, and each state-rate and state-\(\chi\) mixed partial below 396 and 12 respectively. For the rate bound use \(2.4(5.5)10+1.13(5.5)42.2<396\). The first rows satisfy the same bounds directly. A joint Lipschitz bound for the state Jacobian is \(2(2\cdot74+396+12)<1200\).

With \(\|e_f\|<2\) and spatial derivative below 5 the current and delayed fast matrix changes are bounded by
\[
 1200(1.2\cdot10^{-7})7+130\cdot10^{-6}<.0012,\qquad
 1200(1.6\cdot10^{-7})2<.0004.
\]
Hence the inverse costs less than 4 and the fast gain less than \((1/6+3(.0004))/(1-3(.0012))<.17\). The nonlinear estimate on the .01 polydisk in three increments uses the .15 chart sums, since \(.135+.01<.15\). The state can reach .62 on that auxiliary disk. The row bound \(10^5\) still holds there by the same exponential formula, giving nonlinear Lipschitz cost below .005 on the \(10^{-13}\) inner disk as in JetReview115.

The free residual vanishes through spatial degree 199 in the order-ten algebra. The spatial .2 circle test of InfinityCheck114 uses the .23 sums and the analytic near-one shift on that circle. Therefore its norm is below \(2\cdot10^5(5.025/\sqrt{r_j})^{200}\). The whole weighted residual sum is below
\[
 250\cdot56^{3/2}\cdot2\cdot10^5(5.025/\sqrt{56})^{200}<5.37\cdot10^{-25}.
\]
For 250, compare \(r_j\) to \(\max(56,|\Re Y+j|/2)\). There are at most 225 central points, and both decreasing tails cost at most \(2+224/97.5\) after normalization.

Put \(G(g)=\sum r_j^{3/2}\|g_j\|_\infty\) for external forcing. If \(E_j\) is the sum of the free and external residual norms, \(x_j\) the maximum of the argument increment and fast norm, the local estimate gives
\(x_j\le4E_j+.17\|b_{j+1}\|+.005\max(x_j,\|b_{j+1}\|)\), hence \(x_j\le5E_j+\|b_{j+1}\|/4\).
For \(G\le10^{-18}\) the sum of \(r_j^{3/2}x_j\) is below \(7\cdot10^{-18}\) by the neighbor ratio \(<1.04\). Time conversion costs less than \(100r_j^{3/2}\) since \(\partial_s Y=-2s^{-3}(1-\sigma/u)/(1+hu)\). The bound on every partial sum closes the smallness induction. For fixed terminal chart the finite return is holomorphic in the forcing vector in this **whole jet space**. Cauchy on lines of radius \(8\cdot10^{-19}\) gives Lipschitz cost less than \(10^4\) on \(G\le10^{-19}\). This avoids any successive differentiation of a scalar inequality.

## 3. Removing the cuts and identifying the high line

For \(m\le l\le2m\) use \(\eta_{2m}\), and \(W=(5.5/\sqrt m)^{200}\). The outgoing fast coefficient is bounded by \(2\cdot10^6W\) using the final \(m/10-4\) steps, \(4^{-m/10+4}<W\), and the force-free recurrence with \(5E_j\le10^6W\). At the extra left join the delayed fast error costs less than \(10^{11}W\). The right join has no such term. Translating the entire left chart by the time jet, the weighted external force is less than \(10^{14}m^{5/2}W\). Each step of the extended solution is on the same local branch by smallness of the corrections, or by constant uniqueness and triangular coefficient comparison. The time comparison \(10^{26}m^{5/2}W\) has spare room. The same proof compares two translated intervals in common cuts and yields the period and character interchange. Uniform convergence on compact sets follows at every fixed height at least 56 by taking the cuts sufficiently far out.

At a sufficiently high fixed line choose the proportionality constant in \(L=\lfloor\alpha m\rfloor\) as in JetReview115 Part 5. First compare the **analytic** degree-199 chart, retaining its exact mesh dependence, to the high graph on \(|\epsilon|\le b'/m\), reducing \(b'\) for composition with \(h\). [TreeAudit111](TreeAudit111.md) Part 7 gives an exponentially small graph error relative to the growing spatial chart. The bound \(P D^{i-1}\sqrt{i!}\) of [Identity-review105](Identity-review105.md) gives the spatial tail from 200 to \(L+3\) bounded by \(O(m^{-100})\), using majorant ratio below \(1/2\). This includes the translated outgoing argument of Section 537. The fast error there is exponentially small. Replacing the analytic degree-199 chart by its mesh truncation **before** this comparison would introduce terms of order \(m^{-11}\) on the disk.

Now retain coefficients 0 to 10. For this comparison alone use \(\eta'_m=\min(\eta_m,b'/(2m))\). The order-\(j\) Cauchy loss \((m/b')^j\) is absorbed by the weight. The translated time has norm at most twice its high-disk supremum, which can be made small by choosing the fixed height large as in Section 537. The incoming weighted force and the outgoing time inverse each lose at most \(O(m^{3/2})\). The latter inverse uses \([f'_{199},e_f]^{-1}=L^{-1}C'_h\) on the small disk, then the time conversion above. The constant states use the same local inverse in [Local112](Local112.md), and at every higher degree the constant Jacobian fixes the coefficient. Removing the smaller weight costs at most \(O(m^{10})\), leaving a vanishing discrepancy. This identifies the projected high-line limit through degree ten. The periodic limiting coefficients can be moved to height 68 by rectangle integration. This argument needs no lower numerical bound on \(b'\).

## 4. Numerical margins and transfer

For order \(j\le10\) the dyadic tail after projection is at most
\[
 \frac{e^{68\pi}10^{26}5000^{5/2}(5.5/\sqrt{5000})^{200}(2/r)^{10}}
 {1-2^{-87.5}} <2.88\cdot10^{-19}.
\]
The bounds also give \(|[\epsilon^j]D|\le r^{-j}\) over the strip using the \(m=5000\) estimate and unamplified tail. Ten samples alias modes \(1+10l\). The lower side of the height range bounds the positive modes and the upper side the negative modes. Even without using the small return bound, aliasing after extraction costs at most
\[
 r^{-10}e^{68\pi}\left(\frac{e^{-132\pi}}{1-e^{-120\pi}}
 +\frac{e^{-171\pi}}{1-e^{-190\pi}}\right)<8.46\cdot10^{-16}.
\]

The raw chart cap for \(K+1=11,L=199\) is 222, and the auxiliary multiplier has 115 slots. Losing 99 slots leaves 16, enough even for the extra reciprocal coefficient in the shift. The gauge uses two additional trial orders relative to the retained degree. For the retained position coefficients through 10, the errors of \(B_1,\ldots,B_{11}\) at radius \(r\) cost at most \(2\cdot10^{-96}\) per scaled coefficient before multiplication by \(\epsilon/h\), whose absolute sum is below 1.001. The stated inflation \(10^{-95}\) per scaled coefficient covers this.

At either terminal root the residual \(10^{-247}\), nonconstant norm below 10 and constant modulus in \((4500,5500)\) give an inverse cost below two by the time contraction on a tiny ball around the proposal. The constant root is on the lower branch and the higher coefficients are unique. Inflation \(10^{-240}\) in each scaled component suffices. At the tested sites the exact critical spatial tail is bounded by \((1/(.23\sqrt{68}))^{61}<10^{-15}\) at constant mesh. The checked distance \(10^{-11}\) to the critical chart and the critical inverse bound 7.5 therefore allow a \(10^{-10}\) state injectivity ball. First include the recentered input in the first force, then use equal delayed data at each step, identifying constants first and then all coefficients by the same Jacobian. No bound on the size of the proposal's higher coefficients is needed for this uniqueness step. The total weighted force from \(10^4\) equations, second-row normalization and right rounding is below \(4\cdot10^{-211}\) using \(r_j<2600\). At the final chart the tested state discrepancy \(10^{-215}\) costs at most \(10^6 r_{-m}^{3/2}\) in time. Even using the loose response \(10^{12}\) on the force, amplification \(e^{68\pi}r^{-10}\) leaves error below \(10^{-32}\). Thus \(10^{-11}\) in each unscaled projected coefficient is ample.

Finally, the shifted reciprocal in the program is \(1/\epsilon-1/h\). With \(l_j,u_j\) the imaginary coefficients of the negative and positive transformed amplitudes, respectively, the log contribution to \((-1)^n B_n\) has numerator \(h(n,j)=-(-1)^j l_j-(-1)^n u_j\), by the orientation in Section 539 and the moment identity of JetReview115. For the ratio of the retained positive factorial sum \(F_n\) to \(g_n=C R^{-n}n^{-3/2}\), the termwise growth multiplier is
\[
 \frac{R(n-1-j)}{A}\left(\frac{n+1}{n}\right)^{3/2}
 \frac{h(n+1,j)}{h(n,j)}.
\]
The tested \(229-j\) is automatically available for \(n\ge230\). At \(n=229\) use \((228-j)(230/229)^{3/2}>229-j\) for \(0\le j\le10\) by Bernoulli's inequality. This explains why the test covers both parities from 229. The doubling assertion concerns the ratio to the geometric model. These finite amplitude and model estimates leave the physical remainder to be controlled separately.

