# Order-ten endpoint transport under adversarial review

This review uses the line numbers of [Further115](Further115.tex), [MultiAudit115](MultiAudit115.md) and [multi115](../computations/multi115.py). The theorem survives the checks below, conditional on the analytic identifications explicitly retained in its statement. In particular, the jump law in Sections 537–539 is an input. Checking the link to that law and its orientations does not independently reprove the entire earlier nonlinear continuation theory.

[Alternative calculation](../computations/transport116.py) · [Transcript](../computations/transport116.log) · [Return data](../computations/proj115.json)

## 1. Normalization and indices

**Further115, lines 26–49.** Distinguish \(k=n-1\), the Taylor order in the Borel germ, from \(m=k-1\) and from the return half-length \(M\). For \(k>j\),
\[
 [x^k](1-x)^j\log(1-x)
      =\frac{(-1)^{j+1}j!}{k(k-1)\cdots(k-j)}.
\]
For example the formula follows from integrating \(-t^{k-j-1}(t-1)^j\) on the unit interval. The logarithm coefficients in Section 540 are multiplied by \(k\), by \(A^k\) and by \((-1)^n\) to obtain the normalization of Theorem 144. With \(J=11\) the error \(O(A^{-k}k^{-12})\) there becomes \(O(m^{-11})\). Thus the power after differentiating the Borel transform loses one order. This loss is included.

**Lines 52–58.** Set
\[
 P(h)=\frac{h^2e^{-h}}{(1-e^{-h})^2},\qquad
 D(h)=\frac{1}{1-e^{-h}}-\frac1h .
\]
Write \(C_a\) for the coefficientwise limit of the shrinking-disk analytic amplitudes and \(F_a(h)=C_a(h)P(h)e^{aD(h)}\). Only finitely many coefficients enter at any given order. In Section 539 the moment of order \(s\) contains \(-(-\zeta)^s\log\zeta/s!\) with \(\zeta=(a-t)/z\). Its Taylor coefficient in \(1/y\) carries \(z^s\) and these factors cancel. The lower endpoint \(Y_j\) in the moment also cancels from its logarithmic coefficient. The inward branch of \(\log\zeta-\log(1-t/a)\) is constant. Consequently the un-oriented coefficient at order \(j\), after separating the common minus sign and multiplying by \(j!\), is
\[
 M_{a,j}=\sum_{u=0}^j\binom ju[h^{j-u}]F_a(h)D(h)^u
         =\operatorname{Res}_{h=0}F_a(h)\left(\frac1h+D(h)\right)^j\frac{dh}{h}.
\]
Each fixed coefficient of the increments in [Endpoints111](../paper/Endpoints111.tex), lines 239–250, sums absolutely by the exponential bound times a fixed power of the increment index. The moment calculation uses that statement without requiring convergence of \(C_a\) on a common mesh disk. In \(\epsilon=1-e^{-h}\), \(P(h)dh/h=h\,d\epsilon/\epsilon^2\), so \(M_{a,j}=[\epsilon^j]J_a\). In particular both the denominator and the differential are essential.

On the upper right edge the radial orientation is inward, giving \(-1/(2\pi i)\) before the integral in [Jump109](Jump109.md), lines 85–89. On the upper left edge the orientation is outward, giving \(+1/(2\pi i)\) by [Endpoints111](../paper/Endpoints111.tex), line 121. Combining the moment minus sign with the reflected edge yields
\[
 j![(t-A)^j]\Lambda_A=+\Im M_{A,j}/\pi,\qquad
 j![(t+A)^j]\Lambda_{-A}=-\Im M_{-A,j}/\pi.
\]
Here coefficient notation refers to the expansion centered at the indicated endpoint. To convert to the basis of Section 540 multiply the respective Taylor coefficients by \((-a)^j\). In the negative contribution the remaining parity factor is \((-1)^n(A/(-A))^k=-1\). The combined numerator is therefore
\[
 -(-1)^j\,\Im M_{-A,j}-(-1)^n\,\Im M_{A,j}.
\]
At \(j=0\) this gives \(L+(-1)^nK\) after division by \(\pi\). At \(j=1\) it reproduces the sign of the negative endpoint correction in Theorem 142. The auxiliary function called \(J_{a_*}(t)\) in Section 539 is the regular part of the local Borel germ and is different from the transformed amplitude \(J_a(\epsilon)\) above.

## 2. Time map and signed unit step

**Further115, lines 61–65, MultiAudit115, lines 7–22.** The norm on \(\mathbb C[\epsilon]/(\epsilon^{11})\) is submultiplicative by convolution followed by deletion of the discarded coefficients. The radius \(\eta=5000\cdot2^{-24}/M\) is reduced when enlarging a window. The terms of positive order in every parameter then scale by at most the ratio of the radii. The constant root \(u_0\) of \(u=Y+i+\sigma_0\log u\) is on the lower branch with imaginary part at most \(-56\). Here \(i\) is a lattice index. The half-plane is invariant and the derivative is bounded by \(2/56\). Since \(2(\log|u_0|+\pi)<|u_0|/2\), \(r_i\le |u_0|\le4r_i\) with \(r_i=\max(56,|Y+i|/2)\), and \(|u_0|<2.1M\) on the required track.

The time function is
\[
 \Psi(u)=\log(1+hu)/h+\sigma(\log(1+hu)-\log u),\qquad
 \Psi'(u)=\frac{1-\sigma/u}{1+hu}.
\]
The first logarithm divided by \(h\) uses its removable power series, starting at \(u\). On the ball of relative radius .005 around \(u_0\), \(\|hu\|<.00064\) and \(\|u^{-1}\|\le1/(.995|u_0|)\). Hence \(u\mapsto Y+i+d+u-\Psi(u)\) has derivative below .037 in norm. The center error divided by \(|u_0|\) is below .001 by the bound in MultiAudit115, lines 14–17. For the logarithmic part it suffices to use \(|u_0|=56\) because \((\log t+\pi)/t\) decreases there and beyond. This closes the contraction for \(\|d\|\le.01\). Use \(\log u_0+\log(1+(u-u_0)/u_0)\) and the corresponding square root on this ball. At the constant term the shift costs at most \(.01/(1-.037)\), so no crossing of the critical lower branch is possible. The full relative ball need not avoid the principal cut.

**MultiAudit115, lines 24–29.** At the same algebra element \(s\), use the quotient step of [InfinityCheck114](InfinityCheck114.md), lines 32–38. On \(\|w-1\|\le.1\), \(\|\log w\|\le-\log(.9)\). The quantities \(D_h(w)\) and \(D_0(w)\) in that equation differ by at most \(2\eta(-\log .9)+2(1.001)\eta(1.22)<2.7\eta\). The change in the ratio-map right side is bounded by
\[
 1.001\eta(1.22)(1+1.23\eta)
 +.135^2(2.7+1.22\cdot1.23)\eta<1.31\eta.
\]
Divide by \(1-.09\) and differentiate \(w^{-1/2}\) on the same ball. This gives \(\|X_h(s)-X_0(s)\|<.2\eta\). Replacing the \(s\) on the right by its constant term would also incur the motion of the time coordinate. At a shifted lattice site the multiplier is the negative square root. Equality with the next signed time solution follows at the constant by continuity of the unit flow, then degree by degree by the invertible time derivative.

## 3. Matrix perturbation and the free residual

**Further115, lines 67–72, MultiAudit115, lines 33–48.** The norm estimates of [horn109.py](../computations/horn109.py), lines 9–24, apply at a jet argument because they are absolute coefficient sums with Cauchy remainder. In particular the determinant constant dominates all higher terms by more than 6. The inverse bound follows by geometric inversion in the algebra and the adjugate norm bound \(14/6<3\). The fast column bound \(1/6\) uses the delayed block at \(X_0(s)\). The constant fast vector is \(e_f=(1,\chi_0-2\alpha_0)^t\), exactly the one used in that program. The critical frame uses the zero-mesh chart through degree 60 by the normalization in [Identity-review105](Identity-review105.md), Part IV.

At radius .15 the chart comparison in multi115.py subtracts only the constant coefficients through degree 60 and charges the entire higher spatial tail. Changes in current and delayed states are at most \(10^{-7}\) and \(10^{-7}+5(.2\eta)<1.6\cdot10^{-7}\). The argument changes in the current state have already been included through using the same jet \(s\) in both frames.

The joint derivative bound 1200 can be checked on the state disk of radius .61 directly. Write the exponential arguments as \(\alpha(T\pm t(1+A))\), \(0\le t\le1\), and use the average and integral in InfinityCheck114. Take the rate and \(\chi\) as separate coordinates. The factors \(g,b_*\) and their first two state derivatives cost less than 10 since the rate norm is below one and \(e^{2.22}<10\). Their rate derivative, also after one state derivative, costs less than \(10(2+2.22)\). With the bracket bounded by 3.5 and the row scaling constants 1.13 and 2.4, a state derivative costs at most \(1.13(5.5)10\), a second state partial at most \(1.13(6.5)10<74\), a mixed rate partial at most \(2.4(5.5)10+1.13(5.5)42.2<396\), and a mixed \(\chi\) partial at most 12. The two columns therefore cost less than \(2(2\cdot74+396+12)<1200\) jointly. The polynomial first row is smaller. Hence the changes in the current matrix and delayed fast column cost less than .0012 and .0004 as stated. Neumann inversion gives a norm below 4 and delayed fast gain below .17.

On the .01 scalar polydisk in the argument increment and two fast variables the states stay below .62 and the row bound \(10^5\) suffices. For total degree \(p\) there are \(\binom{p+2}{2}\) monomials. After applying the inverse, the nonlinear Lipschitz cost on radius \(10^{-13}\) is bounded by
\[
 4\cdot10^7\sum_{p\ge2}p\binom{p+2}{2}(10^{-11})^{p-1}
 =12\cdot10^7((1-10^{-11})^{-4}-1)<.005.
\]
These scalar polydisk Cauchy estimates have values in the jet algebra. Absolute summation then allows increments that are themselves jets.

Vanishing through spatial degree 199 uses the exact chart identities, including removability before the divisions in the raw recurrence. On the independent scalar circle .2 the near-one shift lies in .22, hence inside .23. Each block costs far less than \(10^4\) there. The Cauchy tail for the jet argument has denominator \(1-5.025/\sqrt{r_i}>.32\). This accounts for the full substitution tail in the prefactor \(2\cdot10^5\). After applying \(r_i^{3/2}\), the summand decreases as \(r_i^{-98.5}\). The 225 central points and both integral tails together contribute fewer than 250 central maxima, giving the claimed \(5.37\cdot10^{-25}\).

**Further115, line 74, MultiAudit115, lines 50–52.** With the incoming fast coordinate fixed, the contraction above maps the ball of radius \(5E_i+\|b_{i+1}\|/4\) into itself. Indeed the estimate on that ball is \(4E_i+.17\|b_{i+1}\|+.005\max(5E_i+\|b_{i+1}\|/4,\|b_{i+1}\|)\). Every backward partial sum of the weighted maxima is bounded by
\[
 5(10^{-18}+5.37\cdot10^{-25})/(1-1.04/4)<7\cdot10^{-18}.
\]
Since \(s=u^{-1/2}\) up to sign, \(\|s^{-1}\|\le\sqrt{1.005\cdot4r_i}\). The local argument increments are tiny relative to the scalar center. Integrating \(-2s^{-3}(1-\sigma/u)/(1+hu)\) thus costs less than \(100r_i^{3/2}\) throughout each segment. These partial sums keep all corrections inside the assumed balls. The resulting displacement is holomorphic in the entire finite vector of jet forcings. With fixed right input, its norm is below \(7\cdot10^{-16}\), so Cauchy on lines of radius \(8\cdot10^{-19}\) gives the claimed \(10^4\) Lipschitz bound on the \(10^{-19}\) ball. This argument does not differentiate a pointwise solution estimate ten times.

## 4. The moving windows and the high-line match

**Further115, line 79, MultiAudit115, line 56.** For \(M\le M'\le2M\) use weight \(\eta_{2M}\). At indices \(.9M-3\le |i|\le2M+2\) the lower estimate on \(|u_0|\) in MultiAudit115, line 20, gives \(\|s\|\le1.1/\sqrt M\). Check the endpoint inequality at 5000, then use decrease of \(\log(4.04M)/M\) and \(1/M\). Write \(W=(5.5/\sqrt M)^{200}\). On the last tenth of the outgoing track the fast recurrence has source at most \(10^6W\). The transient satisfies \(4^{-M/10+4}<W\) at 5000, and the logarithmic derivative of the ratio is \(-(\log4)/10+100/M<0\). Thus the final fast norm is below \(2\cdot10^6W\). The inverse need not transport an uncharged terminal transverse discrepancy.

Extend to the common right cut by the unshifted chart and to the common left cut by the chart at the shorter return time. If the left cut is unchanged no outgoing adjustment is needed. Otherwise the first extra left row sees a delayed-state difference \(e_f b_{-M}\). With block derivative below 130 this costs less than \(10^{11}W\). Apart from this join every extra equation costs at most \(2\cdot10^5 W\). With \(r_i\le1.1M\) and at most \(4M+5\) terms, the extra weighted force is below \(10^{14}M^{5/2}W\). At a common cut the augmented state is exactly an orbit with this measured force. The local inverse selects it by smallness, or first by the constant injectivity ball around the chart followed by triangular inversion of each mesh equation. Applying the force response proves the (looser) \(10^{26}M^{5/2}W\) time bound.

For a unit translate use physical indices \(i\) on the window centered at \(Y\) and indices \(i-1\) on the window centered at \(Y+1\). The choices \(\chi\) and \(-\chi\) give identical signs at common sites. Extend both windows to the union as above and compare with a single force-free orbit there. The two resulting errors still tend to zero after extraction. Recursing the one-shift relation gives period two. These comparisons are uniform on every compact strip of fixed height at least 56, once \(M\) is large relative to that strip. The same unbounded-window estimates imply local uniform convergence of all retained coefficients and permit rectangle integration of the *limit*.

**Further115, line 81, MultiAudit115, lines 58–60.** On a high fixed line, use the graph \(D_J\) of Sections 536–537 with \(J=\lfloor\alpha M\rfloor\). Here \(\alpha\) denotes the small cutoff ratio, not the physical rate. Take \(b'>0\) small so \(|\epsilon|\le b'/M\) implies the analytic mesh and flow conditions there, with strict slack. To justify the analytic log contraction in Section 537 write \(Z=Y+i\), \(a=h/(1+h\sigma)\) and use
\[
  u=\frac{\exp(a(Z+\sigma\log u))-1}{h}.
\]
The derivative of this right side has norm \(O(|Z|^{-1})\) near the large root. For the additive fixed point of Section 561, the bound instead includes \(O(|hZ|)\), which need not decay at the moving cuts. The exponentiated equation is equivalent on the selected branch by continuity from \(h=0\). The local log of \(Z\) plus the small log of a quotient selects the same analytic germ as in Section 561. This distinction explains why both fixed-point arguments work.

The translated graph is essential. In the high-line coordinates (C) of [TreeAudit111](TreeAudit111.md), Part 8, the exact output is the calibrated graph at the time-translated argument plus a transverse state of size \(O(e^{-cM})\), by the fast estimate (D) on the last half-block. The signed flow commutes with the unit step. The time displacement on the small mesh disk can be made uniformly small by taking the fixed height sufficiently large. In detail, the starting corrections are \(O(J^{1-k_0/2})\), with \(k_0>2\). On a fixed smaller correction disk [Chart110](Chart110.md), lines 23–38, bounds each time increment by \(C|V|\) and the next fast coordinate by \(r_f|b|+C|V|\), \(r_f<1\). The sum of \(|V|\) over the track is \(O(H^{-1/2})\), since \(|V|\le C|Z|^{-3/2}\). These estimates close the disk by partial sums. Undoing the graph time at the left cut adds another \(O(J^{1-k_0/2})\). Increasing the fixed height and then \(M\) makes the time, for instance, below .001. Nothing here requires that \(b'\) equal the quantitative radius used for the later finite observation.

At both cuts, including bounded time translations, the argument is \(O(M^{-1/2})\). By the graph identity in Section 536 it suffices to compare \(F_{\le J+3,h}\) with \(F_{\le199,h}\). By [Identity-review105](Identity-review105.md), lines 138–172, the coefficient majorant is \(P D^{i-1}\sqrt{i!}\) on \(|h|\le\kappa/i\). Make the cutoff ratio small enough that \(D|s|\sqrt{J+3}<1/2\) and \(|h|\le\kappa/(J+3)\). The first omitted majorant is \(O(M^{-100})\) from degree 200. The remaining majorants form a geometric tail. Thus the actual state errors at **both** cuts are \(O(M^{-100})\) on the analytic disk, including the exponentially small discrepancies of the graph and fast variable.

Only now take the ten-jet at weight \(\eta'_M=\min(\eta_M,b'/(2M))\). Cauchy multiplies the state bound by at most \(\sum_{j=0}^{10}2^{-j}<2\). The incoming discrepancy costs \(O(M^{3/2-100})\) as external force at the first adjacent equation. At this high line, both constructions select constants in the same fixed inverse neighborhood of the equilibrium, by \(|s|=O(H^{-1/2})\), the small corrections above and the nonsingular current derivative. Once the first input change is charged as force, backward pointwise uniqueness identifies the constants. The constant Jacobian then identifies all higher coefficients. The output state-to-argument inverse has bounded derivative, since \([F'_{\le199},e_f]^{-1}=L^{-1}\mathcal C_h'\). On the smaller disk this inverse is uniform by the same matrix perturbation estimates as above. The time conversion loses \(O(M^{3/2})\) on the **separate state discrepancy at the left cut**. The perturbation from the right has already been measured in time by the force response. Removing the smaller weight therefore leaves an error \(O(M^{10+3/2-100})\), tending to zero. This identifies the first eleven coefficients of the two limiting projections. The lifted contour between this fixed high line and height 68 uses the periodic limit, so it introduces no error term from the vertical sides.

Two attempted simplifications would invalidate these estimates. Leaving out the outgoing translation shifts the state by order \(M^{-3/2}\) for a fixed small nonzero time and the inverse costs exactly that power in the opposite direction. Truncating an ordinary analytic mesh factor at degree ten before estimating the difference on the disk can leave \(O(M^{-11})\) there. The resulting crude \(M^{10+3/2-11}\) bound does not tend to zero. The order of comparison used above avoids both problems.

## 5. The finite orbits and Fourier projection

**Further115, line 84, multi115.py, lines 8–31 and 87–104.** For the input \(K+1=11\), \(L=199\), the raw cap in [prefix114.py](../computations/prefix114.py) is 222. The odd divisions through 199 remove 99 coefficients, leaving at least 123 upstream. The cycle multiplier uses \(m=114\) and 232 square-root slots before stripping the order-two factor. The 115-slot series after conversion to the mesh retains 16 slots after the final 99 losses, enough for the requested 12. The sign \((-1)^i\) converts the cycle variable \(Z=-\epsilon\). The critical chart identity before each pole removal is inherited from the fixed-order proof in Identity-review105. A ball containing zero alone would not justify this operation. The code explicitly checks precision and the spatial absolute sums, including the critical subtraction. The string serialization stores radii. Midpoints in the proposal loops are followed by separate residual bounds.

**multi115.py, lines 32–62.** Both terminal solves require \(\|\Psi(u)-z\|<10^{-247}\), the constant modulus in \((4500,5500)\), imaginary part below \(-56\), and positive-order norm below 10. On a ball of radius \(10^{-240}\) about the proposed solution the derivative of the fixed-point map is below .001, using \(\|hu\|<.00033\) and \(\|\sigma/u\|<2/4490\). Therefore adding \(10^{-240}\) to each real and imaginary scaled component covers all errors. At the scalar constant the lower log and the principal square root are on the intended branch. The endpoint at \(+5000\) has positive character. The other endpoint also has positive character. At intermediate sites the sign is \((-1)^i\), independent of propagation direction. The critical Newton test in [slope114.py](../computations/slope114.py), lines 28–31, gives scalar root error below \(2\cdot10^{-64}\) using the half-plane contraction. On this track the critical spatial tail is below \((1/(.23\sqrt{68}))^{61}<1.11\cdot10^{-17}\).

**Lines 63–85.** The two residuals use the signed current and delayed rows in [horn109.py](../computations/horn109.py), lines 30–38, with the second one multiplied by \(\alpha^2\). The inverse row normalization costs less than 2. The critical state derivative at the chart is invertible with inverse norm below 7.5 by the \(P,Q\) bounds in [infinity100.py](../computations/infinity100.py), lines 43–58. Its variation over the \(10^{-10}\) state ball after preconditioning is below \(7.5\cdot1200\cdot10^{-10}\). The proposal test \(10^{-11}\), the critical tail just estimated, and the time and fast increment bounds place both constant states inside this ball. Charge the input recentering at the very first residual. Counting both the recentering and the 10,000 measured equations, the whole weighted force is bounded by
\[
       2600^{3/2}(130+2\cdot10^4)10^{-220}<4\cdot10^{-211}.
\]
Matching the same force and delayed data first gives the same constant. Each higher coefficient follows by the same invertible Jacobian. This route does not need any convergence assumption on the midpoint Newton iterates. The final join is checked in both state coordinates, so the method used to propose its time is immaterial. The worst time conversion cost allowed is \(10^6 r_{-M}^{3/2}\), using the bounded argument inverse above and integrating the time derivative on the tiny state-correction ball. Including even \(10^{12}\) instead of \(10^4\) on the force, the amplified time discrepancy after extraction is below \(10^{-32}\).

**Lines 105–120.** The lower projection uses \(e^{+i\pi Y}\) at \(Y=j/5-68i\), giving the real amplification \(e^{68\pi}\). The ten offsets keep frequencies \(1+10l\) of the lower expansion in \(e^{-i\pi kY}\). A coefficient of order \(j\le10\) on the full strip costs at most \(r^{-j}\), from the \(M=5000\) solution and the unamplified dyadic tail. Positive retained aliases start at 11, gaining \(11(68-56)=132\) in the exponential. Negative aliases start at \(-9\), gaining \(9(87-68)=171\). Both signs must be charged. The projected dyadic allowance is below \(2.88\cdot10^{-19}\) and aliasing below \(8.46\cdot10^{-16}\), within the \(10^{-11}\) inflation of each unscaled component. At the same heights, using only nine offsets would make the first positive alias **bound** \(2^{240}e^{-52\pi}>19\) at the last coefficient. This tests the adequacy of the proof constants rather than the size of the actual alias.

The stationary gauge shifts by \(2(\log(\ell_*/\ell_*(0))+b\log(h/\epsilon)-\mathcal H)/h\). The position bound in [Prefix113](Prefix113.md), lines 120–125, costs at most \(2\cdot10^{-96}\) per scaled coefficient before multiplying by \(\epsilon/h\). For the reciprocal, \(\|h/\epsilon-1\|\le r/(1-r)\) gives \(\|\epsilon/h\|<1.001\). The code's \(10^{-95}\) per scaled coefficient is sufficient. The upper return is obtained by coefficientwise conjugation, which follows from the symmetry of the high-line equations and uniqueness of their chosen branches.

**Lines 121–151, Further115, line 86.** The factor named adj equals the scaled \(D(h)=1/\epsilon-1/h\), with the extra reciprocal coefficient read before decreasing the cap. The negative phase is \(+i\pi\Omega\) and the product term is \(+i\pi L U\) as in [TreeAudit111](TreeAudit111.md), lines 194–203. The positive phase is \(-i\pi\Omega\), with the overall minus sign there. For the ratios the term of index \(j\) gains
\[
 \frac{R(n-1-j)}{A}\left(\frac{n+1}{n}\right)^{3/2}
      \frac{h^*_{n+1,j}}{h^*_{n,j}}.
\]
For \(n\ge230\) the first factor alone contains \(n-1-j\ge229-j\). From 229 the extra geometric factor is needed. Bernoulli gives \((228-j)(230/229)^{3/2}\ge(228-j)(1+3/(2\cdot229))>229-j\) through \(j=10\). The two strict parity checks therefore cover every transition claimed.

## 6. Independent transfer calculation and scope

The [alternative checker](../computations/transport116.py) tests 1,331 rational coefficient identities. After removing the common \(e^{a/2}\), it takes \(C_a=h^m\) for \(0\le m\le10\) and compares both methods for every power \(a^v\) and output order \(j\) from zero through ten. Higher powers in \(a\) cannot contribute through order ten because \(D(0)=1/2\). This deliberately includes off-diagonal zero coefficients.

The interval calculation starts from the saved ten displacements, regenerates the gauge with spatial degree 11, substitutes \(\epsilon=1-e^{-h}\), and uses the binomial moment sum in the \(h\) variable. It checks all 22 printed intervals, the two parity envelopes, growth factors and three reported ratios. This second extraction shares the same underlying displacement data and interval arithmetic library. It does not replace the long-orbit replay or the analytic tail proof. Run from the [computations directory](../computations/README.md) with assertions enabled.

    python -B transport116.py

The resulting endpoint asymptotic and the geometric comparison do not bound the actual remainder at orders 229 or 230. The onset question needs separate physical information.
