# The first correction to the negative endpoint

This is a new computer-assisted argument for scrutiny. It concerns a coefficient of the asymptotic expansion. It gives no enclosure for an individual physical coefficient at order 233. The critical inputs are [Horn109](Horn109.md), [fresh110](../computations/fresh110.py), the finite analytic chart of Sections 420 and 521, the two-end construction of Sections 537–539, and the low-order physical enclosures in [Prefix113](Prefix113.md). The calculation is in [slope114](../computations/slope114.py). Only its checked inequalities enter, including when it calls the proposal routines in [harmonic114](../computations/harmonic114.py).

## 1. Which slope enters the transfer

Use \(a=\pm A,\ A=2\pi^2\). Let \(C_a(h)\) denote the formal coefficient limits of the amplitudes in Section 538. Only the first two coefficients are used. Write \(\lambda_a=\Lambda_a(a)\) and \(s_a=\Lambda_a'(a)/\lambda_a\), with derivative in the original Borel variable, not the normalized variable. If \(L_*(h)\) is the lower first harmonic, \(U_*\) its coefficientwise conjugate, and \(\Omega\) the stationary time, the relevant amplitudes are
\[
 C_+=-\tfrac12 L_*e^{-i\pi\Omega},\qquad
 C_-=\tfrac12 e^{A\sigma} U_*(e^{i\pi\Omega}+i\pi L_*).
\]
Here \(C_+\) uses \(-i\pi\Omega\), while \(C_-\) uses \(+i\pi\Omega\) and adds \(+i\pi L_*\).

For the upper integral in Section 539 the log factor left by the moment of degree \(j\) is proportional to \((t-a)^j/j!\). Indeed the power of the direction from the mesh coefficient cancels its inverse in the moment. The kernel in [Jump109](Jump109.md) is
\[
 A_\epsilon(t,h)=e^{t/2}(1+th/12+O(h^2)).
\]
Its prefactor before the exponential has zero linear coefficient. Taking the reflected difference and the orientation of each edge yields
\[
 s_a=\tfrac12+\tfrac a{12}+
             \frac{\Im C_a'(0)}{\Im C_a(0)} .
\]
Equivalently take the ratio of the linear and constant imaginary coefficients of
\[
 J_a(\epsilon)=\frac h\epsilon
 \exp\{a(1/\epsilon-1/h)\} C_a(h),\qquad h=-\log(1-\epsilon).
\]
At higher orders the formal rule \([ (t-a)^j]\Lambda_a=\pm\Im [\epsilon^j]J_a/(\pi j!)\) follows by the same moments. To check the variable change directly, multiply the log coefficient by \(j!\) and collect the coefficient of degree \(j\) after expanding \(A_\epsilon(t,h)\) about \(t=a\). This gives the residue of
\(C_a(h)h^{-1} A_\epsilon(a,h)(1/h+1/\epsilon-1/h)^j\,dh\).
Here the binomial expansion supplies \(j!/(j-l)!\) from the moment of order \(j-l\) after multiplication by \(j!\), including the \(1/l!\) from the exponential in the kernel. Changing the residue variable to \(\epsilon\) gives exactly \([\epsilon^j]J_a\).

In particular, for \(k=n-1>1\) the second term from endpoint \(a\) divided by its first term is
\[
                            \frac{a s_a}{k-1}.
\]
This follows equally from \(v_{a,1}=-a\Lambda'_a(a)\) in Section 540. The negative endpoint has positive relative correction. We next explain how to enclose \(L_*'(0)\). All estimates through Part 5 apply to a first-order jet only.

## 2. A finite return and its perturbation estimate

Take \(Y=x-iH,\ 27\le H\le60,\ |x|\le5\) and an integer \(m\ge5000\). Start at \(Y+m\) with the spatial chart \(f_{159}\) and character \((-1)^m\). Solve the actual equations backwards down to \(Y-m\). Read the last point as
\[
 f_{159}(t_{(-1)^m}(Y-m+d_m,\epsilon),\epsilon)+e_f b,\qquad
 e_f=(1,\chi_0-2\alpha_0)^t,
\]
using the time equation of Prefix113 with the lower log, and write \(D_m=d_m\). Use the jet algebra \(\epsilon^2=0\) with norm \(|z_0|+\eta_m|z_1|\), where \(\eta_m=10^{-27}m^{-4}\). The zeroth and first coefficients are intrinsic. Reducing the weight does not change either. At the left and right ends we use the signed chart and the exact analytic normalization, including its mesh derivative. Holding the chart fixed in the mesh could change the answer.

Here are quantitative details of the critical comparison. Put \(r_j=\max(26,|Y+j|/2)\) as in Horn109. For the critical degree-60 frame use coordinates \(d_j,r_j^{3/2}b_j\) of Part 2 there. A forcing \(g\) measured by \(G=\sum r_j^{3/2}|g_j|_\infty\le10^{-18}\) gives coordinates bounded by \(2\cdot10^{-15}\) at every intermediate step, by the same partial sum induction. One may start at \(m\) with the exact critical polynomial. Changing its state contributes the change of the delayed block at \(m-1\) as forcing. Thus the finite critical solution operator is holomorphic on this forcing ball. On the ball of radius \(10^{-19}\), first derivatives into the scaled coordinates cost less than \(10^4\) and second derivatives less than \(10^{23}\), by Cauchy on lines and polarization. These estimates handle jets without any claim that a pointwise modulus bound is automatically an absolute coefficient bound. For a jet input with norm at most \(10^{-20}\) the output norm is below \(4\cdot10^{-15}\), and the Lipschitz bound is \(10^5\). Indeed the extra term in the difference of first jets uses the second derivative times the weighted linear input. The state map in the critical frame costs at most 10 in these coordinates by \(|f'|<5\), \(|\partial_Y t|<1\), and the fast column. For jets, 20 suffices by Cauchy on the .001 time disk.

Replace the critical blocks by the mesh blocks by moving their differences to the forcing. Their norms and first state derivatives in this difference are below \(10^6\eta_m\). This follows by differentiating the two explicit rows of Infinity100 at zero mesh with \(|\alpha'(0)|<2,\ |A|,|T|\le.61,\ |1+A|<1.62\). The integral for the divided sinh removes any division by width. Exponential derivatives through order three cost at most \(e^3(1+3)^3\) before the row factors. With \(\sum r_j^{3/2}<3m^{5/2}\), the map from the scaled coordinates to the solution after changing the forcing has Lipschitz constant below \(10^5\cdot20\cdot 3m^{5/2}10^6\eta_m<1/4\). External forcing of weight at most \(10^{-21}\) is allowed.

To check the terminal change and the chart coordinates on either outer half, for \(m/2-2\le |j|\le m+2\) the zero-mesh root obeys
\[
 |u-(Y+j)|\le 2(\log(4r_j)+\pi)+.01,\qquad
 |t|\le1.5/\sqrt m
\]
also for time shifts below .001. At the endpoints \(1.1/\sqrt m\) suffices. Differentiate the time equation. At fixed \(u\), the first mesh coefficient is \(-u^2/2+\sigma_0u-\sigma_1\log u\), and the \(u\)-derivative is \(1-\sigma_0/u\). Hence \(|u_1|<10m^2,\ |t_1|<30\sqrt m\) at fixed time. The retained coefficient sums at .23 are at most 1 in mesh degree zero by the direct degree-159 test and independently by the degree-199 calculation, and at most \(10^6\) in degree one by slope114. Thus the endpoint state change is at most
\[
 (1.1/(.23\sqrt m))^{61}+10^6m\eta_m .
\]
The delayed derivative there costs less than \(10^4\). The resulting weighted forcing fits below \(10^{-21}\) even at 5000 and decreases thereafter. This and the preceding contraction keep total forcing below \(10^{-20}\). The same bounds hold with a smaller weight on a shorter interval.

On the outer halves the coordinate change from the critical frame to the moving chart is uniformly regular. Here are details for the deliberately loose constants used below. For \(|t|<.023\), the zero-mesh extension beyond degree 60 costs at most \((.023/.23)^{61}\), and its first derivative less than \(10^{-55}\) by the absolute sums. The fixed-time change costs at most \(10^6 m\eta_m\) as above. The inverse of \([f_{60}',e_f]\) costs at most \(3\cdot100\) by (1) of Horn109 and the block derivative on this smaller disk. In fact \(\|[f_{60}',e_f]^{-1}\|\le3\cdot 45\) by the small-state bound of InfinityCheck114. The change of \(t\) to time costs at most \(100r_j^{3/2}\). The forward derivative costs at most \(2r_j^{-3/2}\), directly from \(u-\sigma_0\log u=Y\). One can change coordinates by keeping the input \(d,b\) and solving for corrections in \(t,b\). The forcing just described multiplied by \(r_j^{3/2}\) is below \(10^{-25}\) (use \(1.5\) in place of \(1.1\) away from the endpoints). The perturbation of the derivative is below \(10^{-12}\), by the same sums differentiated on the .023 disk and the time formula, including at the smaller weight. Thus these solves are on the same local branch and the change of coordinates in scaled variables costs less than \(10^6\). Enlarging the combined Lipschitz estimate to \(10^{12}\), the **output time jet** responds by at most \(10^{12}\Delta G\) to external forcing. This includes conversion of the terminal position and all the implicit steps. It does not involve the length of a product of unframed Jacobians.

## 3. Removing the two ends quantitatively

Write \(W=(8/\sqrt m)^{160}\). In comparing to a longer return of length parameter \(l\in[m,2m]\), use weight \(\eta_{2m}\). The outer part \(|j|\ge m/2-2\) still satisfies the preceding small-argument bounds relative to \(m\). The signed shift of the chart is exact in the jet algebra. By the analytic-in-space residual estimate of Prefix113 on .2, and the exact degree-159 vanishing of both jet coefficients, the free residual there costs less than \(2\cdot10^5 W\). Indeed \(\|t\|<1.6/\sqrt m\), and the absolute sums at .23 cover the shift inside .22. For the residual bound, \(g,b\) and their first state derivatives are bounded by the exponential series with exponent below 4 since both chart norms are below 1.01. A common bound \(10^5\) includes the row factors and division by the rate squared.

The fast coefficient at the outgoing end cannot simply be discarded. On the last half of the negative track apply the moving version of (2) of Horn109. In detail, use the time of the delayed point as base, solve for a current argument increment and the fast coefficient, and use the same fast vector. At the unperturbed small argument the two linear bounds there are 3 and \(1/6\). The moving bounds are 4 and \(1/5\), since the higher chart and first mesh perturbations of the matrices are less than \(10^{-10}\) by Part 2, the signed shift and the absolute derivative sums. At that same argument \(t\), \(X_h(t)-X_0(t)\) costs at most \(100\eta_{2m}\) by the ratio equation of Prefix113. On argument and fast increments of norm at most \(10^{-13}\) the remaining Lipschitz constant is below .01. For example on the .01 polydisk the row bound \(10^5\) used in Horn109 still holds by the .23 sums, and \(4\cdot10^7\cdot3((1-10^{-11})^{-4}-1)<.01\). The increments are in these disks by the scaled bounds of Part 2, since the coordinate change is the identity plus the small correction there. Thus
\[
 |b_j|_{\eta_{2m}}\le |b_{j+1}|_{\eta_{2m}}/4+10^6 W .
\]
Iteration through at least \(m/2-3\) sites gives \(|b_{-m}|_{\eta_{2m}}\le 2\cdot10^6 W\), using \(4^{-m/2+3}<W\) for \(m\ge5000\).

Extend the shorter return by the unshifted chart on the right and by the chart with time \(D_m\) on the left. The only additional join error beyond the chart defects comes from \(b_{-m}\), costing less than \(10^{11}W\) in its equation. On the extended interval the external weighted forcing is at most \(10^{14}m^{5/2}W\). The first point is exactly the prescribed chart. At the last point the extracted time is exactly \(D_m\) when an extra point is present. These are the selected roots by the same local uniqueness. Part 2 now gives
\[
  \|D_l-D_m\|_{\eta_{2m}}\le10^{26}m^{5/2}(8/\sqrt m)^{160}.
\]
Use the same argument on a shifted window, aligning the characters and extending the shorter ends to common cuts. This gives period two and the sign interchange under one shift for the two limiting functions, including their first derivatives. Holomorphy in the base on the interior follows from uniform convergence on compact sets. Estimates at the stated heights can be taken by continuity.

Dyadic summation after extracting the first derivative costs the additional factor \(10^{27}(2m)^4\). The terms then fall as \(m^{-73.5}\). Starting at 5000, even after multiplication by \(e^{39\pi}\) the error is below \(10^{-18}\). The derivative limit has modulus less than \(10^{42}\) throughout the strip, using \(\|D_{5000}\|_{\eta_{5000}}<.001\).

### Identification with the amplitude in Section 538

The argument so far defines a limit using a fixed-degree chart. At any fixed sufficiently large height of Section 537, its first two coefficients equal those from the two moving ends there. To see this, fix the height and take \(m\) arbitrarily large relative to it. The critical comparison above still applies, since the bounds of Horn109 hold at every greater height and the outer estimates eventually hold at that fixed height. On the end disks of Section 536, both the high corrected incoming chart and the high chart at translated outgoing time agree with the formal chart through spatial degree 159 in the first jet for large \(m\). This follows from the weighted identity in TreeAudit111, Part 7, since the required weight is at most 161. The corrections and their translated versions are bounded on a spatial circle of radius \(c/\sqrt{\alpha m}\), strictly larger by a fixed factor than the arguments at the cuts. For a fixed-degree remainder one also needs decay in \(m\), which a fixed circle ratio alone would not provide.

For the needed decay, Part 7 of [TreeAudit111](TreeAudit111.md) gives an exponentially small difference from \(F_{\le L+3}\) on the common smaller disks, with \(L=\lfloor\alpha m\rfloor\) in that notation. Part IV of [Identity-review105](Identity-review105.md) majorizes spatial coefficient \(i\) by \(P D^{i-1}\sqrt{i!}\) for \(|h|\le\kappa/i\). Decrease the fixed \(\alpha>0\) so \(D|s|\sqrt{L+3}<1/2\) at both ends including bounded translations on \(|h|\le b'/m\), for some small fixed \(b'>0\). This is allowed in the construction of Section 537. The sum from degree 160 through \(L+3\) is bounded by twice the first majorant term, hence \(O(m^{-80})\). By Cauchy its derivative is \(O(m^{-79})\), harmless in the weighted norm. At the outgoing end use the exact chart translation and the exponentially small fast remainder of Section 537, including the derivative by Cauchy on a smaller mesh disk.

For equal input data on the chosen high line the two procedures select the same local inverse. Choose the fixed height sufficiently large that both sets of constant states lie in the unscaled injectivity ball near equilibrium in Local112. On one side this follows by the small chart and bounded corrections. On the other it follows by the critical chart bound \(t=O(H^{-1/2})\) and the scaled fast bound. The latter contributes \(O(H^{-3/2})\) to the state. A perturbation of \(O(m^{-80})\) at the rightmost point is absorbed into the critical forcing at the next site. Pointwise backward uniqueness identifies the constants and triangular inversion identifies the linear terms. Use the same local log in converting the translated output back to time. The weighted forcing cost or inverse time loss is at most \(O(m^{3/2})\). After removing the mesh weight both errors still vanish. The limiting periodic functions extend between the lines by applying the critical comparison at any fixed intermediate height, locally uniformly. Cauchy on a period rectangle now moves the first projection to height 39. At zero the first harmonic is the one of Horn109. No numerical height of entry into the general high-line argument is needed.

## 4. The six finite observations

The test [slope114.py](../computations/slope114.py) works in unscaled first jets. It requires the degree-zero spatial bound also used in [prefix114.py](../computations/prefix114.py) and tests it together with the separate degree-one bound. The chart factory has 172 raw slots for \(L=159,K=1\), with 79 discarded odd orders and a separate 85-slot multiplier. Division and the sign convention are as in InfinityCheck114. The time seed is evaluated by solving the constant and linear time equations. In the first jet \(h=\epsilon\). At a tested root the residual in each coefficient is below \(10^{-168}\). At the constant the inverse costs less than two by the log contraction. In the linear coefficient the only large change is in \(-u^2/2\) and the coefficient of the proposed derivative. With \(|u_1|<10^9\) and \(|u_0|<10^4\) (the latter follows from the log equation and residual), the \(10^{-145}\) inflation in the code covers both changes. The square root has the principal branch throughout these small boxes. Both endpoints have positive character since 5000 is even.

All internal points are midpoint proposals with both equation residuals separately bounded by \(10^{-131}\). Their constant coordinates are within \(10^{-15}\) of the critical polynomial and their linear coefficients cost less than \(10^6\). The branch check uses a scalar time residual below \(10^{-64}\) and the critical derivative bound at .21, which allows an additional \(10^{-62}\) in the distance. The right state was recentered after evaluation. To bound that rounding explicitly the replay must check the distance to the full endpoint ball. The final translated chart is checked in both components to \(10^{-128}\). The reported displacement is an affine proposal. In particular the inverse of the second chart component used to generate it need not be accepted on trust.

With a right rounding bound \(10^{-131}\), the total weighted forcing is below \(10^{-120}\) using \(r_j<2600\), the normalized second row factor below 2, and the delayed derivative bound 100 on the right. For clarity, use uniqueness in the **state** coordinates. The current derivative at the critical chart has inverse bounded by \(3\cdot2.5=7.5\) from the frame \(Q=C'P\) of Infinity100. Its state Lipschitz bound is below \(10^6\) on the .61 disk by the same row majorants. The orbit from the small scaled coordinates above is within \(20\cdot4\cdot10^{-15}\) of the chart. The tested proposals are within \(1.1\cdot10^{-15}\). The ball of radius \(10^{-12}\) is injective by preconditioning, with derivative variation below \(7.5\cdot10^{-6}\) after preconditioning. Include the initial rounding in the forcing at the first step. Induct downwards with identical delayed input and forcing to identify the constants, then use the invertible derivative to identify the first coefficients. The output discrepancy in the time jet is below \(10^{-108}\) by Part 2 and the final chart test (the latter costs at most \(10^6 r_{-m}^{3/2}\) times the state discrepancy). For clarity the weighted forcing estimate before rounding up is below \(4\cdot10^{-122}\). After division by \(\eta_{5000}\) and Fourier amplification the error is less than \(2\cdot10^{-13}\).

For the discrete first harmonic use the six sites \(Y_j=j/3-39i\) on one period, with multiplier \(e^{i\pi j/3}e^{39\pi}/6\). On taking the average, the unwanted frequencies are \(1+6l,\ l\ne0\). At the positive ones use the line at 27, at the negative ones the line at 60. The total error for either coefficient is at most
\[
 10^{42}e^{39\pi}
 \left(\frac{e^{-7\cdot12\pi}}{1-e^{-72\pi}}+
       \frac{e^{-5\cdot21\pi}}{1-e^{-126\pi}}\right)<10^{-18}.
\]
This does not assume there are no negative frequencies. The \(10^{-11}\) inflation of both components covers the finite and infinite calculations. The same inflation for the time jet follows at once from the gauge of Prefix113 and its bounds for \(B_1,B_2\) with \(r=2^{-24}\), including the division of the gauge by \(h\).

## 5. Interpretation

The code obtains \(s_-\) between \(-29.26\) and \(-29.24\). At \(k=232,233\) the first relative correction from this endpoint exceeds 2.48. This is a warning against the leading-amplitude fit. Neither the sign of the remaining terms at a specified order nor the part analytic across both slits is determined by this calculation.
