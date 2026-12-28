# Physical jets and their common interval of validity

[Original sections](../paper/Jets125.tex) · [Original order-14 computation](Jets125.md) · [Absolute estimate](Gevrey125.md) · [Independent arithmetic](../computations/jetcheck126.py) · [Transcript](../computations/jetcheck126.log)

Theorems 240 and 241 survive with the recorded branch, analytic and computer-assisted hypotheses. The branch identification must be made at fixed order before the cutoff is removed. In the shifted comparison the small fast coordinate at the exit is the one in the **long** chart. The corresponding fast coordinate of the degree-60 chart by itself has no exponentially small bound from this proof. Part 3 below gives a second route using the earlier finite inverse. It improves the excursion interval to \(0\le u\le10^{-820}\) on those additional premises. This remains a local result.

## 1. Theorem 240

References are to lines of [Jets125.tex](../paper/Jets125.tex) and, where indicated, [Jets125.md](Jets125.md). The arithmetic checker starts from the saved chart and observations. Those files alone cannot certify that the original branch and force tests passed. Regeneration of the underlying solves is a separate check using the original generator.

**Lines 4–16.** Section 540 uses the undifferentiated kernel at \(k=m+1\). The \(j\)-th log term contributes \((-1)^{j+1}j!\) divided by the falling product of \(j+1\) factors starting at \(k\). Differentiation for the weight in Section 560 cancels the leading \(k\). For \(j\ge11\) the remaining slit kernel satisfies
\[
 \int_0^\infty u^{j-1}(1+u)^{-m-1}\,du
   =(j-1)!/(m)_j,\qquad m\ge j.
\]
This applies to an individual subtracted term. It never extends the unknown physical jump to infinite distance. Thus \(s=j-11\) contributes \(A^jh^*_{n,j}/(\pi(j-1)!)\) to \(q_s\). In this discussion the \(J_a\) are always the *mesh amplitudes* of Section 560. The regular functions also called \(J_a(t)\) in Section 539 are different. The cut convention agrees with cancellation of the first eleven logarithms and with the sign of the endpoint constant from [endpoint111](../computations/endpoint111.log).

**Lines 18–29.** The four inequalities on \(a_s\) use the actual numerical enclosures alongside the broad positive bounds on \(q_s/10^s\). For example those broad bounds alone would not imply the narrow bracket at \(s=1\). Both parity combinations are needed. From the earlier endpoint enclosure \(4503063780.4878928094\pm5.57\cdot10^{-11}\) the larger \(b\)-interval in [coeff125](../computations/coeff125.py) is valid, and \(F=2\cdot246!/236!\). The new independent computation uses the two original endpoint intervals separately. Its \(a_1\) enclosure on both parities is contained in \(5340.94790\pm0.000005\). This easily keeps the stated strict inequalities.

**Lines 32–41 and Jets125.md 9–11.** The weight is \(\eta_l=5000\,2^{-24}/l\) on the quotient by degree 15. Only the nonconstant part gains the ratio of weights. At an input \(s\) in the quotient the comparison of shifts must use this same \(s\) on both sides. Each coefficient through degree 60 has exactly the critical constant in the selected gauge. Subtracting a constant midpoint in the test bounds all positive orders even if the precise constant is unknown. The critical polynomial, determinant and fast column estimates use absolute sums and hence pass to the quotient. On \(\|s\|\le.135\) the critical shifted argument and its perturbation stay inside .15. The two variations of the current and delayed projections are below .0012 and .0004 by [MultiAudit115, Parts 1–2](MultiAudit115.md). The inverse bound 4, gain .17 and Lipschitz bound .005 then apply. For the last one the sum begins with
\(4\cdot10^5(12\cdot10^{-11})/.01=.0048\) and the ratio for all subsequent terms is below \(10^{-9}\).

On .2 the quotient shift has norm less than .22, leaving both chart substitutions in the checked .23 disk. Exact cancellation through 221 follows in the quotient from the analytic coefficient equations and [Identity-review105, Part IV](Identity-review105.md). An interval containing zero is insufficient. The free defect has spatial order 222, so the summand after multiplying by the time weight decays as \(R_j^{-109.5}\). After normalization the number of middle sites is at most 225 and the two tails together cost at most \(2+224/108.5\). This validates the factor 250 and the \(10^{-27}\) bound. The weighted-increment sum is at most \(5(10^{-18}+10^{-27})/(1-1.04/4)<7\cdot10^{-18}\). Time conversion by \(100R_j^{3/2}\) and Cauchy on radius \(8\cdot10^{-19}\) give the advertised \(10^4\) bound in the full forcing space.

**Lines 46–56 and Jets125.md 11–17.** The end estimate requires \(1.1/\sqrt l\), stronger than one gets from merely replacing \(R_j\) by \(.45l\). At weight \(\eta_{2l}\) use \(|u_0|\ge.9l-8-2(\log(4.04l)+\pi)\) and the relative disk .005 of the time contraction. This also covers the two translated end sites. The logarithmic derivative of \(4^{-l/10+4}/W_l\) is \(-(\log4)/10+111/l<0\). After the last \(l/10-4\) steps the geometric fast remainder fits \(W_l\), and the accumulated defect is bounded by \(2\cdot10^6W_l\). Only the first added left equation sees this term. With the return translated by the entire computed time, the common-cut force costs at most \(10^{14}l^{5/2}W_l\). Multiplying by \(10^4\) fits \(10^{26}l^{5/2}W_l\) even with the join comparisons of MultiAudit115.

The degree-221 chart for this identification is analytic in the mesh before reducing it to the quotient. The first omitted term in the high graph comparison is order \(s^{222}=O(l^{-111})\) on a disk proportional to \(1/l\). Taking fixed jets at half the smaller disk price costs at most two in norm. Even charging both time conversions multiplicatively leaves \(O(l^{-111+3+14})\to0\). Taking the mesh projection first would only supply a truncation error of order \(l^{-15}\) before conversion and might invalidate this argument. The periodicity is obtained by comparing the two-site translates in the limit. Each finite projection alone has side errors. On dyadic lengths \(2^i5000\), using the smaller common weight gives factor \(2^{i(j+5/2-111)}\), with largest exponent \(-94.5\) at \(j=14\). The independent checker evaluates the bound at every \(0\le j\le14\).

**Lines 58–62.** With expansion in \(e^{-i\pi kY}\) the positive discrete phase selects \(k=1+12v\). At \(Y=x-68i\) use height 56 to bound positive modes and 87 for negative modes. For the limiting order-\(j\) coefficient the supremum on this strip is bounded by \(r^{-j}\) from the length-5000 displacement below \(7\cdot10^{-16}\) and the unamplified dyadic tail above. The two first exponents are \(13\cdot12\) and \(11\cdot19\), the ratios use \(12\cdot12\) and \(12\cdot19\). Including the common amplification \(e^{68\pi}\) gives the stated \(1.21\cdot10^{-19}\).

**Lines 64–70 and Jets125.md 26–32.** The [generator](../computations/jump125.py) starts with \(K+1=15\), \(L=221\). The raw recurrence of [prefix114](../computations/prefix114.py) has 248 slots before at most 110 odd losses. The multiplier begins with 262 square-root slots at \(m=129\) and uses 130 even slots, leaving 20 after the largest pole removal. The input to the shifted reciprocal has 16 slots. Computing the reciprocal after reducing to 15 would lose order 14. Only \(B_1,\ldots,B_{15}\) enter the retained position terms. The degree-24 check of Section 559 is sufficient for the scaled \(10^{-95}\) allowance, including the shift by one and multiplication by \(\epsilon/h\).

In checktail the \(u\)-residual, imaginary half-plane, modulus and nonconstant bounds identify the root on the continued lower branch. The inverse of the time equation has norm below two there, so the \(10^{-240}\) inflation per coordinate is ample. The midpoint Newton iterations in [harmonic114](../computations/harmonic114.py) supply proposals. The residual checks in jump125 use the unrounded constants and the actual proposed states. The constant-term branch test at each site fixes the local solution by the critical current inverse and the \(10^{-10}\) injectivity ball of [MultiAudit115, Part 4](MultiAudit115.md). At positive orders the triangular system has that same constant Jacobian, so the branch identification needs no estimate for a sequence of approximate Newton derivatives. At the final join the argument recovered by inversion of the center alone is a proposal. Re-solving the time equation and testing both state components is essential.

Even with row normalization two and an extra first-site allowance 260 for recentering the delayed input, the weighted cost is at most
\[
 (20000+260)2600^{3/2}10^{-229}<4\cdot10^{-220}.
\]
Near the left cut the argument-to-state inverse is bounded by \(4\cdot130\) from \(L^{-1}\mathcal C'\) for the perturbed chart. Its change in the tiny inverse ball is bounded by the .15 chart sums and Cauchy at the cut. Even doubling the price and multiplying by the time price \(100R_j^{3/2}\) fits \(10^6R_j^{3/2}\). Both descriptions lie in that branch by the small displacement and accumulated drift. This justifies applying the price to the \(10^{-225}\) state discrepancy. The projected total fits \(1.15\cdot10^{-20}\), without an averaging gain from independent randomness.

**Lines 72–81.** The new [checker](../computations/jetcheck126.py) does not import the paper's projection routines. It uses the exact twelfth root in the form \((\sqrt3+i)/2\), subtracts opposite samples in pairs, unscales before convolution, computes exponentials by their differentiated recurrence and splits the mean-product term from the direct term. The shifted reciprocal is recomputed from the exact coefficients of \(h/\epsilon\). With \(c\) the lower harmonic and \(\bar c\) its conjugate-coefficient series, Section 538 gives
\[
 J_{-A}=\tfrac12(h/\epsilon)e^{A(\sigma-\mathrm{adj})}\bar c
         (e^{i\pi y}+i\pi c),\qquad
 J_A=-\tfrac12(h/\epsilon)e^{A\,\mathrm{adj}}c e^{-i\pi y},
 \qquad \mathrm{adj}=1/\epsilon-1/h .
\]
The outer signs are \(-(-1)^j\) and \(-(-1)^n\) on the imaginary parts. The smaller \(J_A\) coefficient at degree fourteen is used as an interval regardless of its sign. No diagnostic amplitude from the prior decimal model enters this verification.

## 2. Theorem 241

**Lines 86–105 and [Gevrey125.md](Gevrey125.md) 7–9.** The numerical assertion about the derivative is a consequence of the absolute estimates *and* both enclosures of Theorem 240. The signed-angle scalar functions of [GaugeReview116](GaugeReview116.md) are even in the original auxiliary variable. Passing to \(u\) uses the actual analytic square variable and a radius exceeding one. For \(|h|\le10^{-9}\) the selected square root obeys \(|u|\le10|h|\) from its rationalized form and \(R>.2\). The Wiener estimate bounds a difference from the constant by \(100|h|\). Division in \(\sigma=(2\beta-1)/h\) is removable. The change of this bounded analytic function at \(10^{-14}\) is at most \(200\cdot10^{-5}/(1-10^{-5})\), so \(|\sigma|<2.01\) by \(\sigma(0)<2\). The square-root normalization and the linear row give the advertised first bound.

**Lines 106–118 and Gevrey125.md 11–20.** At \(x=0\) the raw block has determinant \(d_0\) with \(|d_0|>2\) in the critical bracket. The two roots in \(x\) have product \(e^{4\alpha}\). This follows by expanding the determinant in [GaugeReview116](GaugeReview116.md), with \(d_2=e^{-4\alpha}d_0\). For \(j\ge2\) and \(|h|=\kappa/j\) use \(x/z=(-1)^{j-1}e^{-(j-1)h/2}\). In odd degrees the exponential minus one costs at least \((j-1)\kappa/(4j)\) in modulus, and in even degrees its sum with one is larger than 1. The other factor has modulus greater than .9. With the lower bound .01 and the adjugate bound \(10^3\) the price \(10^{22}\) includes both columns. The singularity at zero is removable by the fixed-order normalization, independently of the boundary bound.

For the shift, writing \(D_h(w)=(1+\sigma\log w)/(1+h\sigma)\), the fixed point map is \(1+(h+s^2)D_h(w)\operatorname{exprel}(hD_h(w))\). Its value at \(s=0,w=e^h\) is \(e^h\). For \(|s|=.01/\sqrt j,\ |w-1|\le.1\) the derivative is \((h+s^2)D_h'(w)e^{hD_h(w)}\), of modulus below .001. The perturbation bound \(1.24|s|^2\) follows. Raising the ratio \(X_h/s\) to powers \(k\le j\) costs below two, including at \(j=2\). The off-diagonal estimate starts at \(j-k=2\) by parity. The factor \(12800\) in the nonlinear series equals \(8\cdot4\cdot(4\cdot100)\) by dilation, shifted coefficient bound and the convolution estimate in [Identity-review105](Identity-review105.md). The denominator margin is large after the inverse. This proves the induction for all \(j\), not merely a finite recurrence test.

**Lines 120–130 and Gevrey125.md 24–52.** For the short chart the smallest mesh circle used for Cauchy is \(\kappa/60\). The finite spatial absolute sum and derivative on .25 from the stated majorant are bounded together by \(10^{3110}\), leaving room for Cauchy in \(10^{3150}\). At .2 the ratio equation stays in the same \(w\)-disk, now with derivative below .09. The shifted argument stays below .22 in modulus. Use the derivative bound for \(\sigma\) just obtained and compare the shift at the same argument. Both residuals vanish through degree 60. Schwarz therefore applies to their difference with the full gain \((5|s|)^{61}\).

On the circle \(1/(4D\sqrt L)\) for the long chart, the shifted radius at worst doubles. The majorant ratio is at most \(1/2\), so the states are far inside the bidisk and the residual bound \(10^5\) is valid. For endpoints use \(8D\sqrt{L/m}\) for the ratio, with the extra order \(L+1\) from exact vanishings. For the difference of charts use the two omitted terms directly, allowing \(L+2\) instead of \(L\) in the ratio. The looser \(10^{-130L}\) still holds. No convergence of a spatial infinite series on a fixed nonzero disk follows.

**Lines 131–140 and Gevrey125.md 56–62.** The real orbit has a positive large time root, with the near-zero logarithm of the ratio selected as in the complex case. Since the minimum weight is 50 in place of 56, use a derivative price .042 rather than .037 for the real time contraction, retaining the same relative disk. The weighted short defect is below \(10^{-23}\). The constant 5 in the increment recurrence survives the nonlinear bound less than .005. The \(1.04\) neighboring-weight ratio gives a geometric coefficient below .26, hence the stated partial-sum estimates with room for the inlet error. A forcing perturbation is measured in the whole weighted norm.

The end chart comparison is valid on \(3/\sqrt m\) by summing from spatial degree 61. This gives first and second derivative differences at most \(10^{3120}m^{-30}\) and \(2\cdot10^{3120}m^{-59/2}\) on \(2/\sqrt m\). In the long chart take increments of modulus at most \(\min(10^{-13},1/(4\sqrt m))\), using the short chart Lipschitz bound **on the \(10^{-13}\) subdisk**, perturbed by those two derivatives. Cauchy on a fixed .01 disk of the long chart would not be valid. In the change of basis at an end, the difference in fast coordinates is negligible even in the weighted norm, by applying the frame inverse to \(F_L-F_{60}\) at the actual short time. The weighted partial sums keep subsequent increments in the smaller disk. On the force-free final segment in long coordinates the fast component is at most
\[
 4^{-\lfloor m/20\rfloor}|b_{\rm in}|+
             5\Delta_n/(1-1/4)<10\Delta_n .
\]
For the return derivative in external forcing it suffices to solve with the short chart and change to the long chart at the exit only. The terminal inverse is holomorphic on the forced solutions and its time is bounded by two. The uniform Cauchy estimate on the forcing ball then costs below \(10^{20}\). On extending an unforced shorter segment, the two right states may differ only by the chart change at the new inlet. On the left continue at the **translated** time including the full displacement. Only the first new left equation incurs the old fast error. Together these give \(G<10^{15}m^{5/2}\Delta_n\). The prescribed branch follows by local inverse uniqueness on the extension, since these charts and the small weighted corrections are in the same coordinate neighborhoods. The estimate \(10^{-120000-200n}\) includes both the polynomial loss and the Cauchy charge.

**Lines 141–148 and Gevrey125.md 66–68.** At fixed mesh zero the critical omitted inlet state \(O(m^{-20})\) costs \(O(m^{-20+3/2})\) after the delayed input and weights. This identifies the limiting critical orbit uniformly on the disk in position. The quantitative comparison at zero then follows by summing successive differences, with no unknown constant from the big-O comparison. The added cost on \(r_n\) is at most \(4r_n/\rho_m=4\cdot10^{-31100}\). The [regular chain](Local112.md) bound \(2^{30}\cdot2^{100}\) still fits \(10^{45}\) allowing two state components, inverse perturbation and rate factors. With fewer than 100 solves the accumulated price fits \(10^{5000}\). At the fold the residual variation with frozen inverse is bounded by \(2^{220+300}10^{-1000}\) up to harmless fixed factors, within \(10^{-800}\). The derivative variation from the \(10^{-400}\) disk has contraction gain below one half. Use the partial center derivative of the eliminated pair with the delayed function held fixed. The price \(10^{200}\) on delayed data suffices by the same contraction. The unscaled harmonic projection at height 68 costs below \(10^{94}\). Multiplying the two factors and the exponential in the negative-end amplitude costs below \(10^{300}\). Projection of the finite approximants does not assert their periodicity.

**Lines 149–155 and Gevrey125.md 70–72.** For each fixed \(k\) use the analytic polynomial of degree \(2k+221\) and a common disk of radius \(c_k/m\) for the high graph and growing chart. Cauchy on its half-radius gives a uniform bound in the order-\(k\) quotient before removing the weight. Both \(m^{3/2}\) charges and the \(m^k\) loss leave a decaying difference. Two-site periodicity of the limit follows by comparing the two extra sites and geometric decay at the other end. For each fixed finite height range above 56, eventually the cut length dominates the height. This suffices for uniform convergence on compact substrips. One may move the harmonic after taking the periodic limit. For the real identification, [InfinityCheck114, Parts 3–5](InfinityCheck114.md) gives \(p=k+110\) with charge \(O(m^{-p+8})\) before removing the weight. Use the same even cut sequence and the same terminal state, continuing through the fixed regular chain by the local inverses. The coefficient comparison is on the smaller disk for each fixed order. It does not identify different truncations as functions on an open mesh set.

**Lines 157–165 and Gevrey125.md 76–98.** Each successive difference is evaluated on disk \(r_{n+1}\), not \(r_n\). The term \(10^{-100000-200n}(n+1)^j\) can be summed by \((n+1)^j\le j!e^{n+1}\) uniformly in \(j\). The initial bound \(10^{300}\) and the sum fit \(10^{350+35001j}j!\). Dividing by \((j-1)!\) in the oriented logarithmic jump leaves a factor \(j\), absorbed using \(j\le2^j\). With \(j=s+11\) the first uncomputed \(s=4\) hence costs below \(10^{526000}\). The ratio for the differentiated tail starts at most \((5/4)10^{35003}u\). The bound \(10^{526001}u^3\) leaves ample slack for the slope test. At this stage positivity applies to the actual jump because the original analytical identification includes a bank wider than this entire real interval.

## 3. A larger physical excursion interval by reusing the finite inverse

**Claim.** Add the inputs of [Section 591](../paper/Research118.tex), [Sections 638–641](../paper/Transfer121.tex) and the common stationary-branch identification of Sections 605–608. Then the derivative and positivity assertion of Theorem 241 holds on
\[
                       0\le u\le h_1=10^{-820}.
\]
The bounds on \(W\) and \(W'\) in Theorem 247 hold on \([0,h_1]\) and \([0,r_1]\) respectively, with \(r_1=10^{-1250}\). One may take \(h_1\) in place of \(10^{-180000}\) in Theorem 249 under the other inputs of that theorem. These conclusions do not require a second large stationary-grid run.

**Choice of disks.** Use the spatial majorant proved in Part 2 with the same \(D=10^{50}\) and \(\kappa=10^{-14}\). For positive integers \(n\) choose
\[
 m=10^{130}n,\qquad L=2n+1000,\qquad
 \rho_n=10^{-5}/m=10^{-135}/n,\qquad
 \Delta_n=10^{-12L}.
\]
Use \(|\epsilon|\le\rho_n\) throughout, including the fold. The projections and real positions need different terminal arguments but now use exactly the same mesh disk. The unchanging Section 591 estimate supplies the small variation of the first 60 spatial coefficients on this larger disk. The assembled stationary inverse at site 2450 avoids the long product of local Lipschitz prices from site 100.

**The short chart.** On \(|s|\le.25\), Section 591 gives
\[
 |F_{60}(s,\epsilon)-F_{60}(s,0)|_\infty+
 |\partial_s F_{60}(s,\epsilon)-\partial_s F_{60}(s,0)|_\infty
 \le .207( .25/.040 )^{60}\,241\,(2/.007)|\epsilon|
 <10^{55}|\epsilon|.
\]
Here and below a spatial polynomial with argument \(\epsilon\) means its exact analytic dependence on \(h=-\log(1-\epsilon)\). The estimate follows termwise on the fixed scalar mesh circle .007. The derivative price \(60/.25\) applies after taking absolute sums at .25. It uses no numerical continuation of a computed finite mesh jet. On the spatial .2 circle the shift lies inside .22 and changes by at most \(10^{14}|\epsilon|\). Indeed \(|h|\le2|\epsilon|\), \(|\sigma-\sigma_0|\le10^{12}|\epsilon|\) by Part 2, and the ratio contraction gives the claim by comparing the two maps at the critical fixed point. The critical sums through .27 and differentiation there allow a factor 134 for this argument variation. With the .61 state disk block and rate bounds of MultiAudit115, \(10^{60}|\epsilon|\) therefore suffices for the change in the whole defect. The difference vanishes through spatial degree 60. Thus by Schwarz
\[
           |\mathrm{defect}(s)|_\infty
                 \le5\cdot10^{-25}(5|s|)^{61}
                 \qquad (|s|\le.2).
\]
The same comparison on the smaller spatial disk gives the inverse 4 and fast gain .17 as above. The extra variation is below \(10^{-75}\) at the largest mesh.

**Long charts and identifications.** At each end \(8D\sqrt{(L+2)/m}<10^{-12}\), and \(|h|\le2\rho_n<\kappa/(L+2)\). The spatial Schwarz and omitted-term estimates in Part 2 give end errors below \(\Delta_n\), including the comparison at the translated time. On \(3/\sqrt m\) the previous majorant \(10^{3120}m^{-61/2}\) still bounds the chart difference. Even the second derivative error and the weighted frame changes are below \(10^{-400}\). No coordinate increment leaves the shrinking disk. On \(|j|\le m+2\) the scalar time contraction remains valid, since the .005 relative disk now has \(|hu|<.0001\) for the original strip. At doubled length use the smaller mesh radius. Both the complex return through the other end and the incoming real solution down to site \(J=2450\) have the same weighted forcing bounds as before. In particular consecutive return displacements, and consecutive real terminal states at the same position, differ on the smaller disk by at most
\[
                 10^{35}m^{5/2}\Delta_n < 10^{-11000-20n}.
\]
The fast damping still suffices because \(4^{-\lfloor m/20\rfloor}<\Delta_n\). Use the short chart for the forced interval and the long chart for both end comparisons. The high-line identification with the fixed truncation at every fixed degree is unchanged. The disk widths remain proportional to \(1/m\). The real branch before the stationary solve is the incoming solution on \(j\ge J\), with scalar position \(Y\) varying holomorphically on \(|Y|<3\).

**A uniform estimate at the real interface.** For \(j\ge J\) with \(|Y|\le3\), use the positive large root at zero mesh extended to its complex neighborhood. The chosen fixed point at zero has \(|u_0|\le2.1j\) by the logarithm bound, hence
\[
 |u_0|\ge j-3-2(\log(2.1j)+\pi)>.988j.
\]
The estimate improves with \(j\). The .005 relative disk, including the shifted times, now gives \(|s_j|\le1.02/\sqrt j\), in particular \(|s_J|<.021\). With \(R_j=\max(50,|Y+j|/2)\le j\), the weighted short defect down to \(J\) costs at most
\[
 5\cdot10^{-25}
 (5.1/\sqrt J)^{61}J^{3/2}(1+J/28)<10^{-76},
\]
by summing \(j^{-29}\) from \(J\). Adding the negligible weighted inlet change and summing \(x_j\le5E_j+|b_{j+1}|/4\) gives weighted increments below \(10^{-74}\) and total time change below \(10^{-72}\). The transported state at \(J\) therefore differs from the short chart at the unshifted \(s_J\) by less than \(10^{-67}\). For example the time-to-argument derivative has modulus below one by the time equation on the stated neighborhood, and the critical derivative bound 134 persists with price 135.

At the *same* argument \(s_J\), compare the short chart with \(F_{641}\). At zero mesh through spatial order 221 use the checked absolute sums of the critical coefficients at .23. For the remaining orders use Section 591. The total difference at zero is bounded by
\[
       (.021/.23)^{61}+.207(.021/.040)^{222}<10^{-60}.
\]
The change in this difference with the mesh at fixed argument costs below \(10^{-120}\) by Section 591 and Cauchy at .007. This use of the critical sums avoids estimating the whole difference by the inadequate factor \((.021/.040)^{61}\). The short time here is the one in Section 638 by equality of the large root at zero and local analytic uniqueness. Section 638 prices its own finite return against \(F_{641}\) by \(10^{-65}\). We conclude that replacing the finite terminal in Section 639 by the actual incoming trajectory of length \(m\) used in this proof changes the preconditioned equations by less than
\[
          3(10^{-67}+10^{-60}+10^{-120}+10^{-65})<10^{-58}
\]
uniformly on the .001 trial ball. All regular and fold rows are unchanged. The position belongs to \(|Y|<3\) on this ball by the trial bound of that section, also immediate on our much smaller mesh disk from the position at zero below two and the bound on the original trial disk.

**The stationary pair.** Denote this modified map by \(\mathcal F_n\). On the \(10^{-36}\) ball the terminal replacement changes \(D\mathcal F B\) by at most \(2\cdot10^{-58}(1.4\cdot10^{10})/.001\), by Cauchy in a direction of norm one. Thus \(\|D\mathcal F_n B-I\|<2\cdot10^{-9}\). Section 641 at the trial gives \(\|\mathcal F_n(0)\|<4\cdot10^{-48}+10^{-58}\). Use the inverse of \(D\mathcal F_n(0)\), of norm less than \(1.5\cdot10^{10}\), for the frozen contraction. Indeed \(\|(D\mathcal F_n(z)-D\mathcal F_n(0)) B\|<4\cdot10^{-9}\) controls the inverse on the right, and for the contraction with the inverse on the left use the mixed Cauchy bound \(16\cdot(2\cdot10^9)10^{-36}/.001^2\) on the unmultiplied derivative variation. The contraction gain is below \(10^{-8}\). The step at zero costs below \(8\cdot10^{-38}\), so the root is in the same ball, holomorphically in the mesh. The averaged inverse has price below \(1.5\cdot10^{10}\). Consecutive positions consequently differ by less than \(10^{-10980-20n}\) on the smaller disk, allowing for the frame factor three. These steps use \(B\) on the right in the inverse defect without commuting the factors.

The critical limit of the incoming state at \(J\) is the selected state by the critical seed estimate and the summable forcing comparison. Its fold is in the same trial ball by the true branch estimate at zero in Sections 607–608. The limiting lower equations there are regular and the stationary derivative invertible, by the same inverse bound or by the critical branch assumptions. For each fixed mesh degree compare along the even dyadic subsequence with the fixed spatial truncation as in Part 2. On a smaller spatial disk about the critical position, the jets at \(J\) converge uniformly. Cauchy controls the required position derivatives. Implicit differentiation through the fixed lower system now identifies the limiting position jets, one order at a time. This also explains why comparing to the Section 638 finite solution with only a *constant* uniform error does not by itself identify all of the coefficients.

**Amplitude and excursion.** The return projection costs below \(10^{94}\) and the position is bounded by three. Consequently the two analytic amplitude approximants cost below \(10^{300}\), with differences bounded by \(10^{-10000-20n}\), including the projection factor and product variation. Cauchy on \(\rho_{n+1}\) and \((n+1)^j\le j!e^{n+1}\) yield
\[
 |[\epsilon^j]J_{\pm A}|\le 10^{350+136j}j!,\qquad
 |q_s|\le10^{350+138(11+s)}.
\]
Thus for \(0\le u\le h_1\) and \(P_3=\sum_{s=0}^3q_su^s\),
\[
 |q-P_3|\le2\cdot10^{2420}u^4,\quad
 |q'-P_3'|\le10^{2421}u^3.
\]
Theorem 240 gives \(8.1256\cdot10^{29}<q'(u)<8.126\cdot10^{29}\) and \(q(u)>0\) there. In the series for \(W,W'\) in [Section 719](../paper/Moments125.tex) the two tails starting at \(s=4\) cost at most \(10^{2440}h_1^3\) and \(10^{2440}r_1^2\). Both costs are below one, since the majorant ratios are at most \(5\cdot10^{138}h_1<1/2\). This proves the two density bounds with the new radii. The long-arc charges are unchanged. All scalar uses of the radii in Sections 719–722 hold, including \(h_1\log(2/h_1)/1000<\delta/30\), \(m>r_1^{-4}\) on the stated remote range and \(\log(200(N+1)/h_1)<.01mh_1\). This proves the extension of the moment window for \(N\le10^{-823}m\).

The improvement uses no assumption of continuation to .10 and supplies no bound there. Its usefulness is in controlling a larger range of remote moments. The adverse-moment input at 249 remains a separate question.
