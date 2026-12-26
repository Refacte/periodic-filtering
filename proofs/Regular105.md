# The regular part after subtraction of the logarithm

This is the proof of Theorem 100. The two-cycle multiplier determines the complete logarithmic part of the physical asymptotic expansion. There is a stronger estimate for what remains. This proof establishes Gevrey order at most one, including a uniform bound on the error when the order increases. It does not establish ordinary convergence. The comparison in [Model105](Model105.md) explains a real obstacle to deducing convergence from this method.

## 1. Statement and normalization

Use the physical normalization, the forward multiplier of Theorem 96 and
\[
 h=-\log(1-\epsilon),\quad b(h)=\beta(-\epsilon)=h/\log M(h),
 \quad \sigma(h)=(2b(h)-1)/h,\quad
 \ell_*(h)^2=\frac{b(h)}{h t_3(h)} .
\]
Take the square root positive at zero. These functions are analytic at zero, with \(b(0)=1/2\). Put
\[
 \mathscr B(\epsilon)=\log\frac{R_\epsilon}{\ell\sqrt\epsilon}
   -(1/2-b(h))\log(1/\epsilon).
\]
The logarithmic coefficient here is the actual analytic sum, not a truncation. At the fold in this coordinate,
\[
 \mathscr B=\log(\ell_*/\ell)+b(h)\log(h/\epsilon)-h\Omega_*(h)/2.        \tag{1}
\]
Indeed the linear coefficient in the exponential argument \(e^{-hy/2}\) is \(\ell_* h^b\), by the same right-germ computation as in Section 403. Consequently the true fold is the translate of the degree-60 fold by \(2\log(\ell_*/\ell_{30})/h+2(b-b_{30})\log h/h\). This tends to zero. The solution obtained below agrees with that germ for small positive mesh.

For each fixed \(\theta<\pi/2\), with \(\theta\ge0\), there are constants \(C,D,\epsilon_0>0\) such that on \(0<|\epsilon|<\epsilon_0,\ |\arg\epsilon|\le\theta\) the regular part admits holomorphic continuation from the physical ray, with
\[
 \left|\mathscr B(\epsilon)-\sum_{n=1}^{p-1} B_n\epsilon^n\right|
 \le C D^p p! |\epsilon|^p\qquad(p\ge1).                               \tag{2}
\]
Holomorphic continuation concerns the selected stationary point and expression (1). No ordering of complex singularities or meaning for a complex minimax radius is required. Work in a slightly larger sector in \(h\), still strictly within the right half-plane. This is possible since \(h/\epsilon\to1\). Constants below can depend on that sector but not on the truncation order or small mesh. Existence of the constants in (2) is proved here. They are not evaluated numerically.

In particular the series \(\sum B_n t^n/n!\) has positive radius and stopping before \(p=\lfloor1/(2D|\epsilon|)\rfloor\) gives error at most \(C\,2^{-p}\) for small mesh. The same result for the physical logarithm follows on adding back the known analytic logarithmic factor. If that factor is also truncated, use Theorem 98 or the convergent series tail and retain its factor \(\log(1/\epsilon)\).

## 2. Exact chart and uniform finite polynomials

We use Part IV of [Identity-review105](Identity-review105.md) with the exact analytic \(\sigma,\ell_*\) above. It proves that for every degree \(k\) the chart coefficient \(f_k(h)\) is holomorphic on \(|h|\le\kappa/k\), with
\[
 \|f_k(h)\|\le P D_0^{k-1}\sqrt{k!}.
\]
This uses comparison to arbitrarily long finite charts for **removability**, followed by a circle estimate for the degree-\(k\) equation. The constant kernel at criticality would invalidate a bound by inversion across the entire disk without that removal. The proof supplies both the shifted estimate and the following usable consequence. For \(F_m=\sum_{k=1}^m f_k(h)\xi^k\), the residual for a single step satisfies
\[
 \|\mathcal C_h(F_m(\xi))+\mathcal B_h(F_m(X_h(\xi)))\|
 \le C m^{-1/2}(\sqrt m\,|\xi|/a_*)^{m+1}
 \quad\left(|h|\le\kappa/m,\quad |\xi|\le a_*/\sqrt m\right).          \tag{3}
\]
The coefficients on common degrees agree exactly. On these disks with \(a_*\) sufficiently small, successive majorant terms have ratio at most \(1/2\). Thus \(F_{m'}-F_m\) for \(m'>m\) is exponentially small in \(m\) on the smaller disk for \(m'\), and the difference from any fixed initial degree \(L\le m\) is \(O_L(|\xi|^{L+1})\). Below we take the ratio \(\sqrt m\,|\xi|/a_*\) strictly below \(1/2\) at long-chain endpoints. Only a single finite polynomial, independent of the growing degree, is used to control the Jacobians.

## 3. The sectorial orbit on a distant strip

Take \(x=\Re y\ge X\) with imaginary part bounded by a fixed large height. In this part let \(a=\Re h>0,\ |h|\le C_\theta a\), and
\[
 d=e^{-ax},\quad \phi=(1-d)/a,\quad T=d/\phi\le1/x,\quad
 p_0=(1-e^{-hy})/h .
\]
For sufficiently large \(X\) and small mesh, \(|p_0|\ge c_\theta\phi\), \(|p_0|\le 2/|h|\). Indeed \(\Re(hy)\ge ax/2\), and \((1-e^{-ax/2})/(1-e^{-ax})\ge1/2\). The argument of \(p_0\) stays a fixed distance from the negative real ray because \(1-e^{-hy}\) has positive real part and \(|\arg h|\) is bounded away from \(\pi/2\). Thus
\[
 U=p_0+\{\exp(h\sigma(h)\log U/(1+h\sigma(h)))-1\}/h,
 \qquad \xi_\pm=\pm e^{-hy/2}U^{-1/2}
\]
selects a holomorphic root by contraction on \(|U-p_0|\le C\log(2|p_0|)\). The correction is \(O(\log(2|p_0|))\) since \(|h|\log(2|p_0|)\to0\) uniformly, and its derivative is \(O(1/|p_0|)\). Increase \(X\) to ensure the disk misses the cut. Hence \(|\xi|^2\le C_\theta T\). The substitution to the shifted point agrees by the real construction of Chart102 and analytic continuation. Both characters are included, alternating in successive steps.

For \(|h|x\le c_0\) we also have the analytic coordinate on a **full parameter disk** \(|h|\le c_0/x\), including zero, with \(|\xi|^2\le1.02/x\). Apply the scaled comparison in Section 404 with the fixed analytic \(\sigma\). The argument bound is uniform on translates of each fixed seed disk. The two choices agree on their overlap by the positive-ray identity. They serve different purposes below.

Choose an integer \(\nu\) sufficiently large depending on the sector and then a fixed degree \(L\ge2\nu+5\). Use \(F_L\) as reference and use the moving frame of Section 402. Define a step as the local implicit map from the delayed input correction to the current one, in that frame. The current Jacobian is invertible near the equilibrium. Its norm and that of the frame and inverse remain bounded. The fixed-degree estimate for the step derivative in a delayed correction \(w\) is
\[
 \|\partial_w\Psi\|\le e^{a/2}+ C_0 |\xi|^2+
 O_L(|\xi|^3+|h||\xi|+\|w\|).
\]
Indeed at zero coordinate and zero correction the norm is the larger of \(|e^{h/2}|\) and \(|r(h)e^{-h/2}|\), equal to \(e^{a/2}\) on this sector. Estimate by rows. The second row sum stays strictly below one by continuity since its critical diagonal entry is below .03. In the first row keep the actual constant of modulus \(e^{a/2}\), use the vanishing of the critical linear row, and bound only the mixed difference by \(O_L(|h||\xi|)\). Bounding the whole constant change by \(O(|h|)\) instead would lose the required coefficient on wide sectors. The critical quadratic norm bound follows from the frame cancellation of Section 402. The coefficient \(C_0\) can be fixed before choosing \(L\) because all charts agree at criticality in those degrees. In particular on corrections of size \(E(x+1)=d(x+1)\phi(x+1)^{-\nu}\) the bound becomes \(1+.6a+K T\) with \(K\) fixed by the sector and the critical quadratic estimate. Enlarge \(X\) and decrease the mesh **after** fixing \(L\) to absorb the remaining terms. The same estimate holds on a fixed multiple of this tube.

Choose \(\nu>K+10\) and \(\nu\ge20\). In the separate radii \(E(x)\) the gain is at most
\[
 (1+.6a+KT)e^{-a}(1+T\phi_a(1))^{-\nu}\le1-.2a-2T.
\]
Both first derivative inequalities at \(a=T=0\) are strict. The free term divided by \(E T\) is \(O_L(d^{(L+1)/2-2}\phi^{\nu+1-(L+1)/2})\), arbitrarily small on the distant strip. This gives a holomorphic solution by iteration with convergence uniform on compact subsets of the punctured sector. The construction at zero uses the vanishing product as in Section 403 and identifies the earlier critical solution by the same comparison with an \(O(x^{-20})\) discrepancy and gain \(1+6/x\) at criticality. For real positive mesh the coordinate bound holds also at all imaginary heights, since \(\Re p_0\ge\phi\) there. The same iteration then gives the right germ with the claimed coefficient in (1), by the period exchange and the \(O_h(e^{-hx})\) error. Thus the sectorial solution on the strip is the continuation of the physical solution.

## 4. Terminal truncation at a distance proportional to degree

Fix a seed disk sufficiently far right and a large positive integer \(A\). Let \(N_m=Am\) and use the proposal \(F_m\) at the shifted seed \(y+N_m\), with the corresponding sign. Take all \(m\ge m_0>L\), and \(|h|\le c/m\). Choose \(A\) so large that (3) holds with ratio below \(1/2\) at every later point in the sector, using \(T\le1/x\), and on the terminal block of length \(A\) for degrees \(m,m+1\) in the full disks. Then choose \(c>0\) so small that \(|h|\le\kappa/(m+1)\) for \(m\ge m_0\) under this bound and the disk coordinate is available for the first \(N_m+A\) steps. At the terminal point and beyond, the difference from \(F_L\) is \(O_L(|\xi|^{L+1})=o(E)\), uniformly. Local implicit inversion converts (3) to a bound for the error in a single step by a fixed factor, by evaluating the inverse between the two close right sides.

Here is the estimate for the **infinite** terminal tail. Write \(x=\Re y+N_m\), \(\gamma=(m+1)/2\), and increase \(A\) if necessary so that \(C_\theta m T(x)/a_*^2\le1/4\). For \(j\ge0\),
\[
 \prod_{i<j}(1+.6a+K T(x+i))
 \le e^{.6aj}(1+j/x)^{K'},\qquad
 \frac{T(x+j)}{T(x)}\le\min(e^{-aj},x/(x+j)),
\]
where \(K'\) is an integer at least \(K\). Use Bernoulli for the product and monotonicity of \((e^v-1)/v\) for the ratio. Allocate one power of the ratio to the exponential gain and the remaining \(\gamma-1\) to the polynomial gain. Summing the transported local defects costs at most
\[
 C m^{-1/2}2^{-(m+1)}
 \sum_{j\ge0}(1+j/x)^{K'+1-\gamma}
 \le C m^{-1/2}2^{-(m+1)}\left(1+\frac{x}{\gamma-K'-2}\right).
\]
The parenthesis stays bounded since \(x=Am+O(1)\). The remote boundary term tends to zero for each fixed \(a>0\), by the \(O_h(e^{-aj})\) tube against \(e^{.6aj}\) times polynomial growth. This order of limits is sufficient. At \(a=h=0\) one can use the sharper critical gain \(1+6/x\) and \(O(x^{-20})\) discrepancy. The terminal error is therefore exponentially small in \(m\), uniformly over the indicated sector and seed.

## 5. Finite analytic folds with exponentially small differences

For the first \(N_m\) steps on the full disk \(|h|\le c/m\) use the tube \(x^{-18}\) relative to \(F_L\) in the moving frame. Here \(x\) denotes the real part at the current step. The derivative bound is \(1+7/x\) after reducing \(c\) and increasing the seed location. Indeed the critical quadratic bound is at most \((19/4)1.02/x\), the constant change is \(O(|h|)\), and \(x|h|\le c(A+O(1))\). The gain between consecutive tube radii leaves a gap of order \(1/x\) by Bernoulli. The free term is \(O_L(x^{-(L+1)/2})\), more than sufficient. The terminal proposals lie in these tubes by the fixed-prefix estimate, as does the true sector solution because \(\phi(x)\ge x/2\) in this range. For seed disks use the extreme real parts in uniform choices of \(c\) and \(A\), or the pointwise inequalities on each ray. The implicit step is holomorphic throughout.

Transport the terminal polynomial to the seed. This defines a finite analytic approximation \(G_m\). At parameter values common to levels \(m,m+1\), first transport the latter proposal through the extra \(A\) steps. Its difference from the former at the shared terminal position is exponentially small by (3) on this fixed-length block and the nested-polynomial estimate. The first \(N_m\) steps cost at most \(((\Re y+N_m)/\Re y)^7\). This polynomial loss is absorbed by decreasing the exponential rate. The true sector terminal comparison in Part 4 has the same property. Thus, with constants \(a_1,c_1,C>0\) independent of \(m\),
\[
 \begin{array}{ll}
 \|G_{m+1}-G_m\|\le C e^{-a_1 m} & (|h|\le c_1/(m+1)),\\
 \|G_*-G_m\|\le C e^{-a_1 m} & (|h|\le c_1/m,\ h\text{ in sector}).
 \end{array}                                                         \tag{4}
\]
Both bounds are uniform on the seed, including its prescribed character. At zero \(G_m\) converges to the critical solution.

Continue from a seed disk centered at a fixed integer translate of the delayed collar. The remaining regular path is finite. To justify a common neighborhood for all \(m\), use the uniform boundedness of \(G_m\) on its full disk and Cauchy to get \(\|G_m(h)-G_m(0)\|\le C m |h|\) on half the disk. Using the derivative bound from the original radius, reduce \(c_1\) to at most a quarter of its original value and sufficiently far that every approximant is close to the critical solution there. For the true sector solution take \(m=\lfloor c_1/|h|\rfloor\), or a smaller fixed multiple, in (4). The fixed regular local inverses now preserve both bounds with a uniform factor. Cauchy on smaller spatial disks does the same for the necessary derivatives. At the collar the map taking the delayed data to the simultaneous zero of \((F,F_T)\) is analytic and locally Lipschitz in these disk norms. Indeed the inverse of the limiting Jacobian exists since \(F_y F_{TT}\ne0\), and the preconditioned map has derivative bounded by \(1/2\) in a small fixed neighborhood. Apply this to \(G_m\) and to the true sector solution. This step never differentiates a simple-root selection across a collision. The resulting finite analytic folds \(\Omega_m^{\rm fin}\) satisfy (4) relative to one another and to the physical fold in the exact gauge.

Replace \(\Omega_*\) in (1) by these finite folds and compose with \(h(\epsilon)\). This yields bounded holomorphic \(P_m(\epsilon)\) with the same two estimates, now in \(\epsilon\), after one further reduction of \(c_1\). All \(P_m(0)=0\).

## 6. Passing from shrinking disks to factorial errors

Write \(\Delta_m=P_{m+1}-P_m\). The Taylor coefficient of degree \(j\) costs at most
\[
 C e^{-a_1m}((m+1)/c_1)^j.                                         \tag{5}
\]
For every \(j\) these bounds sum absolutely. The sum is at most \(C' D_1^j j!\) since \(x^j e^{-a_1 x/2}\le j!(2/a_1)^j\), leaving a geometric series. The same estimate holds with \(a_1/2\) in place of \(a_1\) after adjusting \(D_1\).

For small \(t=|\epsilon|>0\) take \(M=\lfloor c_1/(2t)\rfloor\), past the starting index. Telescope \(P_M\) from the fixed first term. Each retained increment is evaluated on half its own disk. Thus its Taylor error before degree \(p\) is bounded by twice (5) at \(j=p\) times \(t^p\). For a missing increment \(m\ge M\) set \(z=(m+1)t/c_1>1/2\). The missing polynomial costs at most
\[
 C e^{-a_1m}\sum_{0\le j<p}z^j\le C e^{-a_1m}(4z)^p
\]
since \(p2^p\le4^p\). The discrepancy between \(P_M\) and \(\mathscr B\) is \(O(e^{-a_1 M})\), bounded by \(C'e^{-a_1c_1/(2t)}\), itself bounded by \(C'p!(2t/(a_1c_1))^p\). Summing proves (2). The coefficients coincide with the \(B_n\) by uniqueness in Theorem 95 and the convergent logarithmic factor. There is no extra factor of \(\log(1/\epsilon)\) in (2).

**A finite approximation criterion.** The same estimates give a concrete sequence which tests the ordinary radius, independently of any choices in the asymptotic series. Put \(b_n^*=[\epsilon^n]P_{m_0+n^2}\). Then
\[
 |B_n-b_n^*|\le C' D_2^n n!e^{-a_1 n^2/2},
 \qquad \limsup |B_n|^{1/n}=\limsup |b_n^*|^{1/n}.                    \tag{6}
\]
Indeed split the exponential in (5) in two and sum one half as above. The error has zero root limit. Only a finite analytic chain, a terminal polynomial, and the stationary solve are needed for each coefficient on the right. Their local branches are those established in Part 5. This is an equivalence of growth questions, not a finite test of a limsup. No quantitative values of the admissible starting constants or uniform geometric majorant follow. By (1), ordinary convergence is also equivalent to convergence of the formal exact-gauge fold after changing variables back to \(h\). Even then an exponentially small difference between the physical function and the convergent sum would require separate analysis.

## 7. Finite calculations and limits of the evidence

[fold105.py](../computations/fold105.py) and its [transcript](../computations/fold105.log) are **diagnostic**. They use the scaled raw recurrences in [rawlog103.py](../computations/rawlog103.py), retain both arrays, and compute the multiplier parameter by the proposal routine of [signs104.py](../computations/signs104.py). With \(i+2k=j\), the contribution of raw degree \(i\) in the exact chart is
\[
 (\epsilon^{\lfloor(i-1)/2\rfloor}t_i)\ell_*^i
 \binom{-i b}{k}(\epsilon/h)^k\,\epsilon^{-\lfloor(j-1)/2\rfloor}.
\]
Use the same formula for width. The negative powers cancel in the sum by the analytic chart lemma. The code recenters the series, discarding rounding radii. It uses the terms through 113 and shifts 150, 230 and 340. At the terminal point solve the coordinate by Newton iteration, use the implicit derivative \(u_y=(1+hu)/(1-\sigma/u)\) and transport input derivatives toward the delayed fold. At the last step solve stationarity in the current center and then correct the spatial argument using its first derivative. At stationarity the center variation drops out. The corrections are iterated at doubling series lengths. The reported relative spreads compare the three finite results after conversion to ordinary floating point. They do not measure the true error.

The calculation recovers the independently certified \(B_2=K\). It suggests \(B_3\approx .35783350548\), \(B_4\approx-1.45640096154\) and the opposite alternation to \(A_n\) from 3 through 40. The successive absolute ratios near 40 are around 4.75. This pattern is compatible with geometric growth on the tested range. In a longer stress run with degree 145 and shifts 85, 135 and 210, the apparent large-order blowup moved substantially with the cutoff. In particular degree 60 of the regular part was unstable. That observation cannot be used to infer divergence. Formula (6) requires increasing distance and degree with the order. The short numerical runs are not an implementation of a proved error tolerance in (6).

**Context.** Dudko and Sauzin, [The resurgent character of the Fatou coordinates of a simple parabolic germ](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2013.12.005/), study the coordinate of a one-dimensional parabolic germ. Kristiansen, [Analytic weak-stable manifolds in unfoldings of saddle-nodes](https://arxiv.org/abs/2403.01488), studies manifolds in a differential-equation unfolding. These provide related examples of the importance of asymptotic estimates and resonances. Neither result is invoked to infer convergence or divergence of the scalar moving fold considered here.
