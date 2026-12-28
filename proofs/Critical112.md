# Adversarial audit of Theorems 112–115

Line numbers below refer to the edition 107 sources. The four statements survive this review under the stated hypotheses. This audit checks their use of the fixed-prefix estimates of Sections 421 and 431, the coarse estimate and wedge bounds of StripOrbit107.md, the regular and stationary Jacobian identities of Ray106.md and the critical equations of Section 353. It does not independently certify every earlier numerical enclosure or the initial identification of the physical branch.

## Theorem 112 — SharpOrbit107.tex

**3–19.** The vector transform uses \((j-1)!\) and the spatial norm uses \(n!\). Their root rates agree since \(n^{1/n}\to1\). The order of taking the spatial supremum and the coefficient limsup is indispensable. A claim at fixed position would require a different argument.

**22–28.** Given a compact subset and an error tolerance, choose each local slope with strict slack both below the determinant threshold and above the desired directional lower slope. Continuity gives neighborhoods with the required accuracy. The strip margin allows finitely many on a closed annulus. For the origin, split the series at \(j=x\). Up to \(x\) sum \((2Cx)^j |t|^{j-1}/(j-1)!\). Beyond \(x\) use \((2Cj)^j/(j-1)!\le j(2C\mathrm e)^j\) on a sufficiently small fixed disk. For a specified tolerance shrink this disk before sending \(x\) to infinity. One fixed nonzero disk with only the latter coarse estimate would leave a residual \(C|t|\).

**32–40.** The power saving has to be uniform even at \(x=H^{10}\). For either sign the boundary of the union has length \(O(H)\) and modulus at least 1. Outside the diameter disk, \(\operatorname{sgn}(t)\Re v\le |v|^2/H\), giving the required upper bound on \(\Re(t/v)\). The enlarged diameter disk has center \(\pm H\), so its distance from the nearest nonzero imaginary lattice point is \(\sqrt{H^2+4\pi^2}-H\asymp H^{-1}\). The disk about zero of radius 2 causes no closer approach. Near zero treat \(g\) by its removable value. On the remainder of \(|\Re v|\le1\) the numerator of \(g\) has modulus at least \(c/H\), by periodicity and simplicity of the lattice zeros. Off that band its modulus is bounded below and the logarithmic derivative of the numerator is bounded. Hence \(|g|\ge c H^{-2}\), \(|g'/g|\le CH\). The union is star-shaped so the radial log is single-valued and has modulus \(O(H^2)\).

**42–46.** For \(m=\lfloor x/H^4\rfloor\), \(N=\lfloor\eta m\rfloor\), the factorial majorant for the shift has consecutive ratio \(O(NH/x)=O(H^{-3})\) on \(K\). This gives \(O(H/x)\) after the constant. Also \(xh-v=O(H^2/x)\). With \(\log u=\log x+\log g(v)+w\), the stated estimates give
\[
 |V-v|\le C H(H^2+\log x)/x=o(H^{-1}),\qquad |V_w|\le CH/x .
\]
These bounds are uniform for all \(x\ge H^{10}\), since \(\log x/x\) decreases there. The joining segment really does stay in the enlarged domain. For \(|v|\le1\) use the central radius 2. Otherwise \(2H\operatorname{sgn}(t)\Re v-|v|^2\ge |v|^2\ge1\) in the original diameter disk. The variation of this expression under an \(o(1/H)\) displacement is \(o(1)\). This resolves the possible difficulty near the points of tangency to a vertical direction.

**50–54.** The quotient \(V/(hx)\) is
\((1+(\Omega_{\le N}+\sigma\log u)/x)/(1+h\sigma)\), removable at zero. Its log has \(w\)-derivative \(O(1/x)\). The second logarithmic difference is \(O(H^2(H^2+\log x)/x)=o(1)\), with derivative \(O(H^2/x)\). The fixed point in the unit \(w\)-disk exists holomorphically on an open neighborhood by the strict margins, with the branch fixed at zero. Hence \(|\xi|\le CH/\sqrt x\), \(\sqrt m|\xi|\le C/H\), \(m|h|\le C/H^3\). These are inside the small chart regime for all large \(H\). The majorant of Section 421 starts at \(O(|\xi|)\) and the successive ratios are uniformly below one. The proposal is analytic on the large domain. No transport on that domain is needed.

**56–60.** Uniformity of the error exponent matters here. Use only disks of radius \(d/(\ell+x+N+1)\) in \(\epsilon\) for the comparisons with degree \(\ell\ge m\). The direct degree-\(m\) proposal has defect ratio bounded by \(C\sqrt{m/x}\le C/H^2\) along its comparison segment, within the fixed-prefix tubes. The later nested differences have the same fixed exponential bound from the common terminal construction as in Part 2 of StripOrbit107.md. The transfer loss is polynomial in the terminal distance and is absorbed by decreasing the exponent. The factor \(N/x\le\eta\) is harmless in the Cauchy cost. For \(j\le N\), use
\[
 [C_0(1+\ell/x)]^j
 \le \exp\{\eta\ell(\log\max(1,C_0)+1)\}.
\]
Choose \(\eta\) small once. Then \(x|t|/m\le 2H^{-6}\) for large \(H\), so the transformed low discrepancy is at most \(Cx\). For \(j>N\), \(x\le C H^4 j\). The Cauchy bound on \(|v|=1\) uses the factor \(H/\sqrt x\le1\). Both tails are dominated after transformation by \(C H^4\sum_{j\ge1} j(C' H^4 |t|)^{j-1}=O(H^4)\). Finally the contour formula on the union costs at most \(C\sqrt x H^2\exp(x|t|/H)\). The polynomial factors cost \(O(\log(2x))\). This also covers the equality \(|t|=1/x\), while smaller arguments use line 22.

**62–71.** The first zeros of \(g\) are simple and \(g^{-1/2}\) has Taylor radius \(2\pi\). If the derivative Borel transform had a smaller exponential type than \(\tau\), Cauchy on radius \((j-1)/\tau'\) and Stirling would give original coefficient root rate at most \(\tau'<\tau\). In the comparison on \(|v|=\rho<2\pi\) use a common truncation and fixed small chart fraction, independent of \(x\). The coordinate correction after multiplying the proposal by \(\sqrt x\) is \(O_\rho((1+\log x)/x)\), and the remaining powers cost \(O_\rho(x^{-1/2})\). The contour supplies the factor \(x\), giving the division by \(\sqrt x\) on the transform side. For \(|w|=T\log x\), the low discrepancy is \(O(x e^{-c x}e^{|w|})\), and the tails above \(c'x\) are bounded by a polynomial factor times \((C|w|/x)^{c'x}\) for large \(x\). Even an additional factor \(\sqrt x\) is harmless for Section 471.

**73–79.** Real coefficients allow reflection before taking an upper-half disk. For the vector one can use the maximum norm, whose logarithm is the maximum of finitely many subharmonic logarithms. A norm change costs \(O(1/x)\). The regularized tail suprema are locally bounded above by the compact indicator estimate. They decrease, and strict negativity persists on a smaller open disk even after regularization. Their limit cannot attain zero anywhere in the connected upper half-strip by the maximum principle. On a compact set, nested closed level sets then give an eventual uniform negative bound, including the case of a limit identically minus infinity. The top edge of the rectangle is such a compact set. Its harmonic comparison vanishes on the sides and bottom, and a sufficiently small positive multiple of \(\cos(\pi\Re t/(2R))\sinh(\pi y/(2R))\) dominates \(D y\) on an inner half-disk for a sufficiently small \(D>0\).

**83–95.** A bare uniform \(o(1)\) would indeed fail at \(|t|\asymp\log x/x\). For the remedy, use the right-half-plane branch of \((-it)^{1+\delta}\). Division by the negative cosine gives exactly the specified values at both ends of the real diameter. On the arc the scaled first term is positive near both ends, and the negative portion lies where \(\sin\theta\) has a positive lower bound. The added linear term therefore works with \(C_\delta\) independent of \(r_1\). Direct calculation gives
\[
 J(t)=\frac{2r_1 y(r_1^2+|t|^2)}{|r_1^2-t^2|^2}.
\]
It equals \(1/\sin\theta\) on the open arc, is nonnegative in the interior, and costs \(O(y/r_1)\) on the inner half-disk. At either corner the upper limit after subtracting the nonnegative multiple of \(J\) is controlled by upper semicontinuity and the diameter value. First choose \(r_1\) after the fixed \(D\), then send \(k\) to infinity. Reversing those choices without uniformity could leave an uncontrolled \(o(1)/r_1\) term.

**97–100.** On the shrinking circle the extra term \(x|t|^{1+\delta}=o(1)\). Choose \(T\) to absorb the logarithmic cost. Then \(x^{-1/2}e^{|w|/\rho}\le e^{(\tau-1/(4T))|w|}\) after choosing \(\rho\) as specified. Thus a fixed strict deficit in type follows on the circles, absorbing constants by a further small decrease of the saving. The type used as an upper bound may be chosen positive. Consecutive radii \(T\log x\) have gap \(o(1)\) along the full integer sequence, so the maximum principle fills the gaps. This argument alone would fail for arbitrary sparse subsequences. Theorem 113 adds the necessary pointwise lower bound.

**104–118.** Componentwise Cauchy estimates give convergence in the weighted supremum norm on every smaller disk. For the reverse bound take the smaller disk a positive distance above \(2\pi b\) in the overlap. Uniform convergence there would force the strict deficit throughout that disk. The overlap is connected. The control example gives the same weighted exponent by optimizing the real \(x\) first, with nearest-integer log loss \(O(1/n)\), and then applying Stirling along a subsequence of maximal Taylor root growth. It excludes any inference of ordinary divergence at a fixed position from the weighted radius alone.

## Theorem 113 — Zeros107.tex

**3–16 and 19–30.** With \(w=z/4\), \(g(iz)=e^{2iw}\sin(2w)/(2w)\), and the normalized square root gives the stated odd part. The sine product yields \((1-2/4^m)\zeta(2m)/(2m)\) in the log coefficient at \((\tau z)^{2m}\). At \(m=1\) the numerical factor before \(\zeta\) is \(1/4\), and thereafter it is at least \(1/(4m)\). Exponentiation preserves these lower bounds because all those log coefficients are positive.

**34–41.** The transform of \(f(i\,\cdot)\) is \(iP(iR)\), with the extra \(i\) from the derivative convention. The odd contribution to its imaginary part has one sign, so a single term gives \(1/(16m)\) times the indicated factorial quotient. Stirling at a nearest even integer to \(\tau R\) gives the claimed \(R^{-3/2}\) prefactor. The resulting contradiction works separately on every sparse subsequence, including one with changing character sign. The absolute value removes that sign. The transforms are nonzero as functions for all sufficiently large indices.

**43–47.** At fixed small \(r_0\), a finite cover gives uniform errors only after fixing the radius. The new center lies in the inner half, so its disk of radius \(2r_0\) contains the original and lies inside its concentric triple. Subharmonicity bounds the area average from below by the value at the new center. The Lipschitz constant of \(h\) is \(\tau\). Adding back the uniformly small opposite positive part gives exactly \(4\pi r_0^2(2\tau r_0+o(1))\). The logarithmic poles at isolated zeros are locally integrable. Sum, send \(k\) to infinity and only then let \(r_0\) decrease.

**51–64.** The distributional identity is \(\Delta(\tau|y|)=2\tau\,du\otimes\delta_0(dy)\). Division by \(2\pi\) gives \(1/(2\pi^2)\), including multiplicity. The vertical sides meet the real line in two points and the horizontal sides miss it, so the limit gives zero boundary mass. The argument proves neither reality of the zeros nor their individual spacing. A shrinking rectangle would need an additional uniform estimate.

## Theorem 114 — Transverse107.tex

**3–17.** The first-degree shift is negative, but the quadratic coefficient of a product of two first-degree terms is unchanged in the delayed block. There is no quadratic term in the character shift. The first row at degree two therefore gives four times the excess width coefficient. For the second row of Section 353 at equal state the prefactor in line 14 comes from \(((1-r)U-V)/\alpha^2\). Its constant multiplier is nonzero, and \(4/(1-r)-2-\chi=1/\chi\). With \(w=A\xi\) its logarithmic derivative is \(\alpha(\chi+1/\chi)-1=1\). The bracket has a nonzero linear term in this equal-state computation, so the prefactor derivative must be retained. Direct differentiation gives
\[
 H'(1)=1/\chi-\alpha\,\mathrm{csch}^2\alpha,\quad
 H''(1)/2=(-\alpha+\alpha^2/\chi)\,\mathrm{csch}^2\alpha .
\]
Using \(1/\chi-\chi=\chi\,\mathrm{csch}^2\alpha\) yields the displayed positive value of \(B\). The two coefficient vectors really are independent.

**19–27.** The exceptional row annihilates \(f_1(0)\), and \(x O(h)\xi=O_\rho(x^{-1/2})\). The signed square \(\xi^2\) is independent of character. The quadratic coefficient changes by \(O(h)\), its coordinate error costs \(O_\rho((1+\log x)/x)\), and the remaining powers cost \(O_\rho(x^{-1/2})\). Thus multiplying the proposal by \(x\) is correct. The transformed quantity then has no remaining power of \(x\). The previous low and high tail estimates tolerate this stronger scaling.

**29–42.** The even Taylor coefficients of \(iz/(e^{iz}-1)\) have one sign by the partial fractions of the cotangent. The odd term is purely imaginary after transforming in real \(z\). Taking the real part leaves at least \(2\tau(\tau R)^{2m-1}/(2m-1)!\), with exponent \(2m-1\) dictated by derivative Borel normalization. Stirling gives \(R^{-1/2}\) at a nearest odd integer. The subsequence and weighted-radius proofs apply unchanged to the fixed row. The argument does not require lower bounds uniform over rows depending on \(k\).

## Theorem 115 — Location107.tex

**3–25 and 30–34.** On \(x/n\ge1/b+\eta\), the comparison factor from \(b-s\) is \(e^{-s(1/b+\eta)}\) after taking roots. On the lower tail the factor from \(b+s\) is \(e^{s(1/b-\eta)}\). Both logarithmic derivatives including the reciprocal weight denominator equal \(-\eta\) at zero. Empty restrictions cause no difficulty. Maximizers here are subsequential at the exponential scale. No attainment at every large order is needed.

**36.** At \(a\), monotonicity gives only the upper bound. The entries chosen at \(b<a\) retain rate \(e^{-(a-b)/b}/(2\pi b)\) at \(a\). For a diagonal subsequence take \(b\) going to \(a\), then one index beyond the preceding index with each rate and position error tending to zero. This proves existence at \(1/a\), with no uniqueness at the endpoint asserted in edition 107.

**38–41.** The tangent is bounded and \(t_0\ne0\). Its contribution to the two-component weighted rate is exactly \(1/H_*\) and on \(x/n\ge\eta\) at most \(e^{-b\eta}/H_*\). Unequal rates separate by the direct and reverse triangle inequalities, and at equality a moving centered sequence retains its rate because the tangent term is exponentially smaller there. The argument also handles \(H_*=\infty\). A plateau below \(2\pi a\) would imply ordinary divergence. The absence of such a plateau alone would not decide the question.

## Additions after review

AllWeights108.md gives a forward proof beyond the original determinant threshold and the fixed-observation arguments. OtherScales108.md proves window estimates even below the factorial scale. These are additional arguments. They do not convert the high-order midpoint tests into rigorous lower bounds, nor do they settle the ordinary radius of the physical series.

