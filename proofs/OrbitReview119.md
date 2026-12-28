# Theorem 170, identification at infinity and a finite replacement with explicit precision

[Paper source](../paper/Research118.tex) · [Detailed argument under audit](Orbit118.md) · [Derivative checker](../computations/local118.py) · [Additional scalar and spatial checks](../computations/orbitcheck119.py) · [Finite fold](FiniteWide118.md)

**Result.** Theorem 170 survives the audit with the earlier physical identification assumptions. The direct comparison with the exact degree-269 chart can be sharpened to \(8.75\cdot10^{-61}\). More significantly, changing the terminal site and spatial degree together gives a finite replacement for the infinite data at site 2450. Its error in each normalized readout is below \(2\cdot10^{-58}\), conditional on the analytic inputs and Theorem 173, when the new finite equations are solved exactly. The checks bound the error of replacement. They do not evaluate the new high-precision finite solution or assign a sign.

## 1. Audit by line

Line numbers refer to the unmodified edition 118 sources. Use the algebra \(\mathcal A=\mathbb C[\epsilon]/(\epsilon^{230})\), with weighted absolute coefficient sum norms indexed by radius. The finite jet identification is independent of convergence of the full series.

**Research118 lines 30–37 and Orbit118 lines 9–13.** The universal position is a jet of norm at most three at \(J\), so it stays in this ball at all later sites. The constant can be complex. The physical comparison on a real position interval identifies coefficient germs there. Their extension to the full complex ball is by the holomorphic construction below. There is no need to identify a physically meaningful trajectory at an arbitrary complex position. The terminal chart here has its exact coefficients through mesh degree 229 at each spatial degree. Replacing the chart by the 63 cached mesh slots would require a separate allowance.

**Research118 lines 41–51, Orbit118 lines 17–36 and local118 lines 86–92.** The signed mesh is \(\epsilon\), with \(h=-\log(1-\epsilon)\). Since \(j a_j=2450r\) and \(r\le 2^{-12}\), \(j\|h\|<.599\). From [the .002 disk estimates](../computations/gauge117.log), the nonconstant rate contribution at smaller radius \(a\) costs at most \(.002463 a/.002<1.24a\). The \(\sigma\) bound there is below 1.8912. Substitute \(u=(e^{hv}-1)/h\), so \(u/(1+hu)=v E(-hv)\) with \(E\) the exponential quotient. Take the quotient by analytic extension before truncating. The derivative in \(v\) of the logarithm is \(h/(e^{hv}-1)=1/u\). The two log terms after extracting \(\log j\) and the signed exponential term are bounded by \(-\log(.98)\) and \(-\log(2-\operatorname{sinhc}(.3055))\). Inverting the square root factor by factor is valid even when treating the entire correction as a single geometric series would lose the displayed estimate. The maximum displacement divided by \(j\) occurs at 2450, since the numerator is \(C+2\log j\) with \(C>3\). This verifies the ball and the uniform contraction. It gives uniqueness in that ball.

**Research118 lines 52–61, Orbit118 lines 38–50 and local118 lines 93–105.** The shift is checked by subtracting the two time equations, then exponentiating with \(w=u_{j+1}/u_j\). The constant term is on the correct branch. One way to see this without assuming equality of logarithms on different sheets is to use real \(y_0\) near the stationary position first. At mesh zero, on that real interval the step in \(u\) is between 1 and \(1/(1-2/(.98j))\), by the mean value theorem. Thus the ratio lies in the stated \(2.02/j\) ball and equals its unique fixed point. Holomorphy extends the constant identity to the disk. Higher orders agree by the invertible time derivative and analytic removal, or by Taylor expansion of this local identity. The algebraic identity does not yet bound reembedding an error from \(a_{j+1}\) at \(a_j\).

At a common \(w\), writing \(D_*=(1+\sigma\log w)\), the bound on \(|D-D_*|\) is \(2\|h\|\|D_*\|/(1-2\|h\|)\). Add \(\|h\|\|D\|^2 e^{\|h\|\|D\|}/2\) and the variation \(4\|\log w\|\) in \(D_*\). This gives the displayed \(4\|h\|+4\|\log w\|\). Multiplying by \(\|s\|^2\), adding \(1.003\|h\|\), and dividing by \(1-4.1/j\) gives the bound in line 47. The derivative of \(w^{-1/2}\) is bounded by .51 on this ball, giving line 48. Crucially, \(\|X_h(s_j)\|_{a_j}\le 1.187/(\sqrt j\sqrt{1-2.02/j})<.024\sqrt{J/j}\). This verifies the stronger delayed-input norm.

**Research118 lines 68–70, Orbit118 lines 54–72 and local118 lines 106–115, 125–130.** The input from Theorem 169 must be a sum of individual suprema, exactly as stated in Research118 lines 4–16. A supremum of the norm after cancellation of the spatial powers would not automatically give this input. The [composition argument](Wide118.md), lines 111–118, uses the same positive coefficient majorant on the whole mesh circle before applying removability to the individual regular slots. Cauchy in the mesh then gives the factor \(1/(1-a/.007)\). The slots through order 62 in the cache are scaled at \(2^{-16}\), hence the factor \(65536r\) in local118 line 110. The remaining slots below spatial degree 270 cost less than \(4\cdot10^{-93}\) at the larger radius, and scale at least linearly downwards. The current and shifted arguments meet the same weighted .024 bound above. The spatial tails beginning at degrees 61 and 270 have exponents \(61/2,135>1\) in \(j^{-1}\), so checking the \(10^{-40}/j\) bound at \(J\) suffices. The degree-60 critical derivative costs below \(.6/.27\) by direct summation. This proves the stated state estimates.

One potential incorrect shortcut is to use \(1/(1-.632)<2\). It is false. The proof in Orbit118 line 72 uses a smaller independent-disk residual before geometric summation. On the .038 disk the extra check verifies \(\|w-1\|\le .01\) and gain below .004 directly. Both chart values have norm at most .22, so each exponential and the removable quotient cost below \(e^{1.44}<5\). The current second row before subtracting its equilibrium value has norm bounded by \(1.06^2(5+3.02\cdot 5)\), and the delayed row has the additional factor \(\|e^{-4\alpha}\|<.03\). The first rows obey the same coarse bound of 100 on their sum including the equilibrium subtraction by direct multiplication. Thus \(100/(1-.632)<2\cdot10^5\). The exact spatial vanishing through degree 641, justified by Section 420, is essential here. Testing residual balls for inclusion of zero would not prove it.

**Research118 lines 72–81, Orbit118 lines 76–105 and local118 lines 5–84, 116–124.** The first-row derivatives in the two blocks are respectively \((2+\chi-T,-w)\) and \((2-\chi+T,w)\). If \(g=(p+q)/2,\ b=(p-q)/(2w)\) with \(p,q=e^{\alpha(T\pm w)}\), the second-row derivatives of \(g+vb\), \(v=\chi\pm2-T\), are \(\alpha wb+v(\alpha g-b)/w\) and \(\alpha(g+vb)-b\). Divide by \(\alpha^2\) and include \(-e^{-4\alpha}\) on the delayed side. This checks the width factors, rate derivative and sign in local118 lines 62–74. The scalar-center-plus-remainder operations on lines 18–55 are valid Banach bounds because the norm is submultiplicative, scalar centers are real and the denominator excludes zero. They avoid ordering complex jets. The sixth differentiated variable changes only the delayed frame. The other five are the rate and the two state coordinates at each site.

For the critical comparison use [Infinity100](Infinity100.md), lines 69–111 and [infinity100.py](../computations/infinity100.py), lines 26–58. The first row of \(Q_c^{-1}V_c\) differs from \((1,0)\) by the adjugate difference divided by the determinant. Its first two differences vanish by the tilted frame identity, and the sum of the order-two coefficient norms is below \(19/4<5\). The other row costs below \(1/4\). At .024 the lower determinant bound and upper adjugate bound in local118 lines 11–16 use the absolute Taylor tail, so they apply to the jet argument. Neither estimate assumes a matrix norm is determined by values on the real axis.

The derivative table gives \(20.9(1.24)+22.5(.052)<28\) and \(1.9(1.24)+4.6(.052)+1.4(.013)<3\). The remaining \(1/j\) terms, including .001 per \(j\) of perturbation allowance, fit .04 and .01. The transfer then follows from a Neumann inverse about the critical matrix. The very same argument works for derivatives **averaged along a segment**, since the estimates for \(Q-Q_c,V-V_c\) are convex at a fixed \(s_j\). It is the inverse of the averaged matrix that is required in a direct comparison, not an average of inverses.

**Research118 lines 83–87, Orbit118 lines 109–115.** The exponent \(p=320\) is \(642/2-1\). Reembedding costs \((1+1/j)^{229}\). The proof of the transport bound with 66 in [Radius118.lean](../lean/Radius118.lean) implies the weaker bound with 33. In particular, testing just \(J\) in local118 line 124 is unnecessary for the universal inequality. The residual after preconditioning costs at most \(.0006W_j/j\). Continuing the implicit solve by a straight line in the defect and delayed displacement gives a strict interior bound. Uniqueness inside the ball follows by applying the averaged inverse to the difference of two solutions with the same delayed value. This also glues the local analytic continuations. Cutoff differences at a fixed site tend uniformly to zero since \(W_m(m/j)^{262}=O_j(m^{-58})\). In fact the same induction starting from zero shows the selected solution is within \(10^{-4} W_j\) of \(F_{641}\), since \(10^{-4}\cdot10>.0006\).

**Orbit118 line 117 and [InfinityCheck114](InfinityCheck114.md), lines 91–150.** Two different cutoffs must be distinguished. In the real comparison take a sufficiently late auxiliary site, not necessarily 2450. For positive small \(h\) the derivative at the diagonalized equilibrium has the weak factor \(e^{h/2}\). The real terminal tube in lines 114–131 uses \(d_j=e^{-h(j+y)}\), \(\phi_j=(1-d_j)/h\) and radius \(D d_j\phi_j^{-320}\). The gain times the radius ratio has first-order terms \(-.4h+(6-320)T_j\). Thus the printed slack \(-.2h-40T_j\) is available here. The shorthand in Orbit118 line 117 that \(p>6\) is required must not be read as sufficient for that *particular* 40 margin. With \(6<p\le46\), the real slack coefficient would need to be decreased. For this theorem \(p=320\). The real germ is identified by its matching linear normalization and the eventual \(e^{.7h}\) gain applied to a difference \(O_h(e^{-hj})\). This is a fixed positive \(h\) argument.

On the shrinking complex disks the comparison is of two polynomial cutoffs, not an assertion of analytic continuation of the physical function to these disks. In the notation of lines 135–148 one has \(q=p-8=312\), and \(K+1=230<312\). The latter strict inequality gives the summable uniform Taylor remainder as well as convergence of the retained coefficients. This stronger check supplements the shorter numerical condition in Research118 line 87. The finite cutoffs at the auxiliary site agree in both frames by uniqueness of the scalar inverse near equilibrium followed by triangular substitution. Use real comparison to identify the asymptotic coefficients and locally uniform convergence in position to substitute position jets. The finitely many remaining steps to \(J=2450\) have the same branch by the small ball and inverse estimates. This procedure never uses an estimate of size \(1+8/j\) at the full large-radius bound \(j a_j=.598\ldots\).

**Research118 lines 89–94, Orbit118 lines 119–125 and local118 lines 128–136.** Since \(\|P_0^{-1}\|<2\), \(\|P_1\|<2\), the inverse frame costs below \(2/(1-4\cdot.024)<4\). The degree-269 truncation occurs at the exact unshifted argument. The additional check gives
\[
 W_J+4\frac{.207}{1-r/.007}\left(\frac{1.187}{.040\sqrt J}\right)^{270}
 <8.75\cdot10^{-61}.
\]
The weaker printed bound follows.

## 2. Recovering the terminal jets by finite replacement

Keep \(r=2^{-12}\), \(a_j=rJ/j\), \(J=2450\), mesh degree 229 and Theorem 170's hypotheses. For any row of the table start at \(m\) with the exact jet \(F_L(s_m)\) on the exact time at the prescribed position. Solve the original regular equations down to \(J\) on the selected branch. Call the new state \(\widehat x_J\). Write \(D,S\) for mesh and spatial radii of the chart estimate, \(C\) for its upper bound, and \(b\) for a smaller independent residual disk.

| Spatial degree \(L\) | Site \(m\) | \(D\) | \(S\) | \(C\) | \(b\) | Upper bound on \(\eta\) |
|---:|---:|---:|---:|---:|---:|---:|
|951|2400000|.006|.032|.149|.0318|\(4.17\cdot10^{-742}\)|
|2001|21000|.003|.026|.131|.0259|\(7.33\cdot10^{-744}\)|
|4001|13100|.0015|.018|.089|.0179|\(1.80\cdot10^{-745}\)|

The resulting law is holomorphic in the interior of the position ball, and uniformly
\[
 \|P(s_J)^{-1}(\widehat x_J-x_J)\|_r\le\eta,\qquad
 \eta=\left(\frac mJ\right)^{262}
 10^9 m\left(\frac{1.187}{b\sqrt m}\right)^{L+1}<10^{-740}.
\]
Only the first row uses the old degree-951 bound directly. The other two follow from exactly the same signed initialization and integer recurrence as Theorem 169. [The supplemental checker](../computations/orbitcheck119.py) reuses the digest-verified wide118.py formula, weakening **only** the independent minimum determinant guard from .005 to .003. All denominators in the recurrence retain their individually computed lower bounds. The second factor exceeds .54. The last row replays with minimum determinant above .00310. The rows give different viable lengths, with no claim of optimality.

**Step 1. Residual at distant sites.** For \(j\ge m\) the chart at radius \(S\) has absolute coefficient sum at most \(C/(1-a_j/D)<.22\). On the auxiliary disk \(b\) the shift equation maps \(\|w-1\|\le .003\) into itself with derivative norm below .004. Indeed use \((b^2+r/(1-r))1.03<.003\) and the derivative bound for the larger disk .038. The shifted argument is in \(S\) because \(b/\sqrt{1-.003}<S\). The exact residual vanishes through degree \(L\) by the finite identities in Section 420, with the same removability as in Theorem 169. Since \(1.187/(b\sqrt m)<.60\), its norm at the actual argument is bounded by
\[
 2\cdot10^5 b_j^*,\qquad b_j^*=(1.187/(b\sqrt j))^{L+1}.
\]
The state and derivative comparisons used in the original transport remain valid along segments joining the selected orbit to this longer polynomial. In detail, for both arguments in the norm at site \(j\), the extra part beyond degree 641 costs at most
\[
 .22\left(.61\sqrt{m/j}\right)^{642}<10^{-40}/j,
\]
by the checked bound at \(m\) and scaling. This error and the original \(W_j\) tubes fit the unused derivative reserve of \(.001/j\) in the two framed blocks. These are comparisons of the same spatial coefficients restricted to different disks. They do not assume convergence in the spatial degree.

**Step 2. Boundary condition at infinity.** Let \(D_j^*\) be the distance in the moving frame and norm \(a_j\) of the selected trajectory from \(F_L(s_j)\). From Theorem 170's moving tubes and the preceding higher spatial bound, \(D_j^*=O_m(j^{-320})\). The tail exponent \(321\) in the last display must be retained in this step. A bound only of order \(1/j\) would fail. Integrate the two block derivatives on the common segment and use the averaged inverse comparison of Part 1. Then
\[
 D_j^*\le (1+33/j)(1+1/j)^{229} D_{j+1}^*+ .0006\,W_j^*/j,\qquad
 W_j^*=10^9 j b_j^* .
\]
As \(W_j^*\) is proportional to \(j^{-(L-1)/2}\) with \((L-1)/2\ge320\), the old transport inequality applies. Subtract \(10^{-4}W_j^*\) from both sides in the comparison, taking positive parts. The resulting excess satisfies the homogeneous inequality. Its propagated value from site \(n\) is bounded by \((n/j)^{262}O_m(n^{-320})\), tending to zero. Thus \(D_m^*\le10^{-4} W_m^*\). This uses the actual infinite dynamics beyond \(m\).

**Step 3. Return to the finite problem.** The checker verifies \(W_m^*<W_m/100\). By the strict original \(10^{-4} W_m\) bound and the preceding step, the new terminal datum lies inside the original \(F_{641}\) tube. The same inverse branches therefore exist all the way down to \(J\). The homogeneous difference gains telescope using \(1+33/j\le(1+1/j)^{33}\). This proves the claimed \(\eta\) bound, even with room for an additional \(10^{-3} W_m^*\) error in the moving frame at \(m\), provided that error is uniform and the approximating law remains holomorphic. The comparison at \(J\) with \(F_{269}\) is still within \(10^{-58}\), using the sharper margin in Part 1. If derivatives of the terminal law are needed, Cauchy on any position line from the ball of norm at most two gives an error at most \(3\eta\,k!\,2^k\) for the ordinary \(k\)-th directional derivative in any direction of norm one, in physical coordinates. The factor three converts the frame before differentiation. Mixed derivatives can instead use a polydisk of radius \(1/(2k)\) in each of \(k\) unit directions.

## 3. Difference of the two actual stationary readouts

Use the full finite hypotheses and constants of [FiniteWide118](FiniteWide118.md), lines 45–105. The quantitative comparison just proved holds uniformly at displaced positions on the fold ball. At fixed fold displacement, conversion into the constant finite frame costs at most \(9\eta\) in the terminal equation. The same iteration about the same affine states works for both terminal laws since both meet the \(10^{-58}\) allowance. The regular forcing Lipschitz gain after propagation is at most \(3\cdot10^{-29}\). Thus the maximum framed state difference at fixed displacement is at most
\[
 \frac{190000\cdot9\eta}{1-3\cdot10^{-29}}<1.8\cdot10^6\eta .
\]
Both trajectories are inside half the state ball as \(2.7\cdot10^{-60}+.09d+\rho<V/2\). Cauchy on the state segment at fixed displacement bounds the Lipschitz constant of the nonlinear fold remainder by \(2A_0/V<10^{-23}\), using the full analytic fold remainder bound on that ball. With \(\|H\|<10\), inverse norm below eight and the fold contraction constant below .00033 on the half ball, the stationary difference costs at most
\[
 \frac{8\cdot11\cdot1.8\cdot10^6}{1-.00033}\eta<2\cdot10^8\eta .
\]
This compares two fixed points, not just the residuals at a common trial position. The two readout errors after multiplication by the stripped \(h_e/2\) and by the larger physical multiplier are therefore below
\[
 .501(1.2\cdot10^{674})(2\cdot10^8)10^{-740}<2\cdot10^{-58}.
\]
The constant gauge terms cancel. The surviving numerical task is to enclose the exact finite solve with sufficiently small arithmetic and local nonlinear errors. Theorem 177 remains valid for the larger class omitting the dynamics above \(J\). Here the terminal laws at \(J\) are obtained using those additional equations and a separate bound from infinity.

## 4. Optional finite sampling of the far chart

For the middle row, \(D=.003\), take \(\rho=.00015,\ N=768\) and the mesh nodes \(z_l=\rho e^{2\pi i l/N}\). These nodes are **only** for the regular spatial coefficients of the finite chart. Keep the time argument \(s_m\) frozen as a jet. In particular no time equation needs to be continued in the sampling variable. Write \(F_L(s;z)\) for the degree-\(L\) polynomial with exact regular coefficients at mesh value \(z\). Define
\[
 Z=\sum_{k=0}^{229}\epsilon^k\frac{1}{N}\sum_{l=0}^{N-1}
       z_l^{-k} F_L(s_m;z_l).
\]
Each regular coefficient at order \(k\) is recovered up to aliases at \(k+tN\), \(t\ge1\). The sum of the separate suprema on \(D\) is bounded by .131 at spatial radius .026, so the total alias error in norm \(a_m\) is at most
\[
 \frac{.131(\rho/D)^N}{(1-(\rho/D)^N)(1-a_m/D)}<10^{-999}.
\]
Conjugation applies to the sampled spatial coefficients before the position jet is substituted. Only 385 scalar mesh samples are distinct up to conjugation. For estimates with the full complex position ball, perform the reconstruction at the coefficient level and do not conjugate the position jet. At each node the required regular polynomial is finite. If the raw-to-regular composition is used, the ratio \(\|s_m\|^2/(2\rho+\log(1-\rho))\) is below .45.

If the error at each sampled chart in the summed spatial norm is at most \(10^{-995}\), its additional contribution is at most \(10^{-995}/(1-a_m/\rho)\). The combined error after multiplying by the inverse frame bound four is below \(10^{-3}W_m^*\). Thus this route fits the reserve in Step 3. The sample tolerances are sufficient conditions. The script verifies the alias and allowable error inequalities only. Actual nodal enclosures, rounding control for the returned trajectory, and final coefficient signs remain to be computed.
