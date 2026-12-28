# Earlier cuts, signed moments and the support edge

[Earlier contour](../paper/Remote125.tex) · [Window proof](../paper/Moments125.tex) · [New edge theorem](../paper/Edge126.tex) · [Independent checks](../computations/tailcheck126.py) · [Transcript](../computations/tailcheck126.log)

Theorems 246–249 survive this review with their stated proof inputs. The sign normalization and the two large starting orders are essential. These results establish no continuation to the proposed radius 1.10. Theorem 250 gives a sharp limitation on the length of a window when the supporting interval is prescribed. It does not obstruct a measure on a larger interval. A quantitative strengthening of its Airy approximation appears at the end of this note.

## 1. Theorem 246

The line references are to [Remote125](../paper/Remote125.tex) and [DistantReview125](DistantReview125.md). The checks use the original analytic construction in [Rim112](Rim112.md), [Onset112](Onset112.md), [ScaleCheck114](ScaleCheck114.md), [Local112](Local112.md) and the original critical inputs from [Horn109](Horn109.md).

**Lines 4–19.** The domain for \(v\) is a disk in the variable \(x=\pm(1+v)\). The logarithmic multiplier is defined there as a single analytic function, whereas the transform itself has two limiting values along the cut. In particular an analytic bound for the multiplier alone cannot bound the other part of the coefficient contour. Use \(n_*=S^9\) for the analytic amplitudes and \(Y_*=S^{12}\) for the physical annuli. The second index is not being used merely to pay for the first. At \(A=2\pi^2\), \(2^{13} A (2\delta)<2^{-91}\) and \(1/D<\delta\).

**Lines 21–29, supplement 56–67.** On the complex middle portion retain the critical, unscaled fast column. The nonlinearity estimates use the difference between .01 and .02 for the preconditioned derivative. The full weighted mesh charge is bounded by \(10S^3P^{10} S^{-4}=10P^{-29990}\), below \(10^{-20}\). At the last negative half the actual mesh is smaller, bounded by \(S^{-9}\). There \(r_l\ge S/5\). Summation with the geometric factor \(1/4\) gives \(4^{-S/2}+(16/3)(4\cdot10^{-25}(125/S)^{30}+P^{10}S^{-9})<S^{-8}\). The large seed disk cannot be used for this last inequality. At the real inlet, \(S^{-18}+S^{-4}\) multiplied by \(2\cdot10^8\) bounds both corrections in the state chart. Only then multiply by the time or fast weight, at most \(100 S^{3/2}\). These estimates fit the incoming ball in ScaleCheck114, Part 2.1. Taking Cauchy on the half input disk gives the claimed \(10S^4\) cost. The factor for the last 100 regular equations satisfies \(10(2P)^{101}<S^{.01}\).

**Lines 31–37, supplement 69–73.** On \(S^{-5}\) the delayed data cost less than \(S^{-.99}\), inside \(Q^{-20}=S^{-.2}\) for \(Q=P^{300}\). One must work with the two stationary equations before elimination and treat those delayed functions as fixed data when differentiating in the center. The existing fixed-disk bounds \(2^{300}\) and \(2^{220}\) fit \(Q\), even after the separate mesh differentiation and fixed spatial shrink. Inverse movement for the two residuals costs \(2Q\). Including their dependence on delayed data it costs \(2Q^2\). The gauge and position together fit \(10P^3(2Q^2)S^{4.01}<S^5\). Substituting the entire chain in place of \(Q\) would invalidate the gain estimate.

**Lines 42–49, supplement 75–84.** At a fixed seed use the common preimage and the vanishing of the terminal discrepancy at zero mesh in Rim112, Part 4. Compare the two truncations at the same mesh before applying the stationary solve. At cost \(i_0\in(S^2,2S^2)\) the centered disk has radius \(1/(8i_0)\) and \(|h|\le2c/l<1/(16i_0)\). The bound \(16Pi_0|h|\) follows by summing the Cauchy coefficients beyond the constant. The correction-to-state factor is included in \(P^{104}\). Both tails fit with the mesh term since \(16Pi_0|h|\le64cP S^{-7}\). This use of a fixed cost is important. Applying the Cauchy estimate with \(i_0=l\) would lose the necessary smallness in \(l\).

**Lines 50–59, supplement 86–107.** At \(j=\lfloor 2^{-54}n\rfloor\) one has \(S^8<j\le2^{-54}n\) and \(40/\sqrt n<1/(10\sqrt j)\). Use the large \(S^{-2}\) disk only at the matching sites. There the composed charts are bounded by \(P\), share their zero-mesh spatial prefix, and differ by at most \(4P(20P/\sqrt S)^{61}+2PS^2|h|<S^{-6}\) at the actual mesh. The separate incoming transverse error must still be multiplied by the state inverse and the time conversion. The outgoing transverse error uses \(S^{-8}\). With the whole displacement frozen, division by the generator costs \(100S^{3/2}\), and the remaining inverse costs \(P^3\), fitting \(S^{-4}\). Translating this base is distinct from inverting at an unshifted base with a displacement of size .001.

On the interior high lines the state identity follows from current-derivative uniqueness, then the time identity follows from the argument inverse and the same logarithm. The high-line shift is less than \(P^{-15}\) there. Continue the resulting identity to the common strip. Cauchy at the incoming common cut applies to the **total** displacement to the outgoing cut. In the two extra outgoing steps use the fast damping from at least \(n/3\) previous sites. For \(x\ge S^8\),
\[
 100\pi(H+100)+100\log M+20\log(1+x)
 < 2^{18}\sqrt x < 2^{-100}x
\]
with \(M=S^{1000}\). Thus the exponential harmonic weight fits on the vertical errors even though \(e^{\pi H}\) alone exceeds \(M\). This leaves the shifted horizontal integral and yields \(1+e^{30\pi}<e^{96}\). The displacement estimates must precede identification of the finite harmonic.

**Lines 59–62, supplement 107–132.** The absolute harmonic price in the products fits \(e^{60+96}(e^{32}+4e^{96})/2<e^{260}\). The unit reindexing requires the character convention from Rim112. The rates \(2^{-55}\) for analytic graph error and \(2^{-73}\) for physical graph error, up to floors, are distinct. In the inverse-height integral the coefficient of the logarithm contains the exact cancellation \(Y_j^{-k}Y_j^k=1\). It is legal to telescope only that coefficient down to \(n_*\). The first term and the normally convergent series of differences cost at most
\[
 10e^{70}\left(e^{260+D|v|}+4/\nu\right)\le e^{350+D|v|}.
\]
The derivative estimate at any point of the closed segment uses the whole Cauchy circle of radius \(1/D\). Taylor's integral remainder retains the factor \(e^{Du}\) at the far end of each subsegment.

**Lines 64–70, supplement 134–142.** At \(Y_*\) both \(cY_*\) and \(rY_*\) are integers, and \(2^{-72}Y_*-2>S^9\). The seed, cycle, probe and bottom track comparisons remain inside the stated domains. For the cycle and equilibrium calibrations the bounds \(100\sqrt{\alpha/p}=100/32768\) and \(2\sqrt c=1/32\) meet the small graph requirements. The sector seed is compared to the actual branch on both sides. At the middle line the harmonic error is \(O(v_{\rm mid}\Delta)\), too large to divide alone by \(q^2\). First use the separate fast mean from the bottom, obtain the small absolute displacement by averaging, and pair that error with a second small mode. The derivative product has mean \(-i\pi L_n U_n E\) since the character squares to one. The opposite mean has the opposite sign. The error at the stationary point uses the residual after translation with delayed data held fixed. The three rates after division by \(q^2\) exceed \(2^{-82}\). This gives the claimed \(e^{-\nu y}\) after the losses.

For the entire contribution keep \(e^{3\tau Y_*}\). The tightest scalar margin is \(6\tau<240\cdot2^{-116}<2^{-108}=\nu r\). The Taylor ratio \(r/b_0=1/32\) is independent of \(Y_*\). The first circle uses \(2A<40\), and all fixed polynomial allowances, including those in \(M\), fit inside the difference to the exponent \(200Y_*\).

**Lines 70–76, supplement 144–166.** The contact, primitive and fast-contraction geometry on the other arcs uses the original \(H\) and \(e_0=2^{-234}\). It does not use the choice \(J=S^{12}\) of an earlier edition. With \(J=S^4,m_*=S^{10}\) the bound \(7/(m+S^3)<1/(8(J+S^3))\) gives the fixed Cauchy split and the mesh contribution at most \(112P S^{-6}\). The two geometric tails fit \(S^{-5}/8\). The perimeter and series terms cost at most \(e^{S^{11}}\), strictly below the endpoint allowance. The remaining high logarithmic subtractions contribute below \(S^{136}\). The sign transfer uses \(T=e^{351}D\), \(w=201Y_*\), \(K_*\delta/4=256Y_*\) against the **constant** subtractions. The outer budget after all ten additional degrees is the larger \(e^{202Y_*}\). The smaller leading parity amplitude is \(L-K\) with \(k=n-1\), so positivity starts at \(1+K_*\).

## 2. Theorems 247–249

The line references are to [Moments125.tex](../paper/Moments125.tex), with [the earlier independent routes](Moments125.md) and DistantReview125, lines 168–178.

**247, lines 4–31.** Put \(H(z)=-B_\epsilon(-Az)\) after the eleven matched logarithmic subtractions and allow low polynomials. By Section 566 the derivative gives \(D_*\) after adding the geometric correction, whose jump is zero. To fix signs, at endpoint \(e=\pm1\) set \(z=e(1+u)\). Let \(g_e\) be the jump of \(H\) in that radial coordinate divided by \(2\pi i\), upper minus lower in the coordinate. At degree \(k\) the substitution gives \(e^k g_e\), including \(dz\). For the derivative, the factor is \(e^{k-1}e^{-1} g_e'=e^k g_e'\). This accounts for the reversal at the negative endpoint. Thus \(G=\sum_e e^k g_e\) in the chosen parity, with \(G(0)=0\), \(G'=u^{10}q\). For example a unit term \((1-ez)^j\log(1-ez)\) gives \(g_e=-(-1)^j u^j\). Its exact coefficient is
\[
 e^k(-1)^{j+1} j!/(k)_{j+1}\quad (k>j).
\]
The checker obtains this by finite differences for both endpoints. Terms of both parities give the same primitive rule. For \(k=m+1\), passing to \(Z_m\) multiplies by \(k(m)_{11}/(bF)\) and keeps the separate geometric term.

**Lines 32–42.** Write \(T=(1+u)^{-m+10}\). Then \(T^{(12)}=(m+1)_{12}(1+u)^{-m-2}\). The boundary terms are \(\sum_{j=0}^{11}(-1)^j[G^{(j)}T^{(11-j)}]_0^\delta\). The signs on the upper end are all minus after evaluating the powers. At zero \(G^{(11)}(0)=10!q_0\) supplies \(+a_0\), and the other terms vanish. The integral left over has positive sign. In particular \(G^{(12)}(0)=11!q_1\).

**Lines 47–66.** A radius-\(1/D\) circle around every point in the segment lies in \(|v|<2\delta\). For the two subtractions the estimate follows from \(\sum_{i=0}^{10}(1+Du)^i\le(2+Du)^{10}\le10!e^{2+Du}\). Thus \(e^{400+Du}\) suffices before Cauchy. On the delayed site \(k\ge K_*-1\) gives \(k\delta>1020Y_*\). The exponent \(202Y_*-k\delta/2\) is strictly less than \(-k\delta/4\). The endpoint term also fits since \(D<m/16\). All polynomial factors fit the difference between \(m\delta/4\) and \(m\delta/5\) using \(m>10^{1200000}\). The geometric error decays even faster. Retain \(u\ge r\) in the comparison along the remaining cuts. The cost \(500+12\log k+10\delta<mr/16\) would not be absorbed uniformly down to zero.

**Lines 67–79.** Direct differentiation of \(q_su^{11+s}/(11+s)\) gives \(a_su^{s-1}/(s-1)!\) for the contribution to \(W\) when \(s\ge1\). For \(s\ge4\), the derivative operation changes the ratio. The exact derivative term is \((s+10)! q_s u^{s-2}/((s-2)!bF)\), so the ratio has **\(s-1\)** in the denominator. Its maximum factor is 5, consistent with Section 719. For the undifferentiated series the denominator is \(s\). The two remainder exponents are \(526020-3\cdot180000<0\) and \(526020-2\cdot300000<0\). The displayed proof only needs the first subinterval for \(W\), the shorter one for \(W'\).

**248, lines 84–118.** Each parity uses exactly the same \(a_0,W\) at \(m\) and \(m-2\). The kernel difference is negative, with factor \(2u+u^2\). Integrating the constant density over the extended half-line gives \(1/(m-11)-1/(m-13)\). The error of the local replacement is bounded by the two beta integrals in Section 720. For the rest the two integrals of the actual density are each at most \(\delta\exp(-3(m-2)r/8)\), and the constant difference is below \(6000(1+r)^{-m+13}/(m-13)\). With the two outer errors their sum is below \(m^{-3}\) since \((m-2)r>1000\log m\). For \(m\ge1000\), the beta terms after multiplying by \(m^3\) cost at most \(10^6(4\cdot 8+6\cdot16/1000)\). The reciprocal correction uses \((24m-143)m\le26(m-11)(m-13)\). The upper and lower enclosures of \(a_1\) leave room for the claimed two strict inequalities. The limiting integral vanishes by boundedness of \(W\) on the fixed collar and dominated convergence. A limit at a single parity would be insufficient for the physical sign claim, so both readings of \(a_1\) are needed.

**Lines 120–123 and independent routes.** The missing bound starts at \(m=249\) and thus first affects \(n=251\). The remote comparison permits a strict upper truncation at \(K_*\). In the older contour route one must return to the disk estimate of Section 703 itself and take derivative 15. A thirteenth-order estimate alone would not determine the sign. The two newly subtracted orders give the exterior charge \(4\cdot200\cdot3^{14}M^{75}\) and two cut errors together at most \(4M^{80}15!(4/k)^{16}\). In the second route the constant in front of \(1/l^4\) uses \(S^{136}\) since \(9\cdot15+1=136\). After subtracting the two sites and multiplying by \(m^2\), these remainders cost \(17M^{81}/m^2\) or \(17S^{136}/m^2\) by \(m-2\ge m/2\). The first is at most \(17M^{-9}\) from \(K_0\), the second at most \(17S^{-8}\) from \(S^{72}\). Both costs permit the stated sign. The two routes still need the new degree-14 data.

**249, lines 132–168.** For a fixed polynomial the normalization is made in \(z=(1-x)/h\), not in \(x\). On \([h/100,h/50]\), \(1/h<dz/du\le2/h\), so the new interval has length \(\ell>1/100\) and lies in \([0,1]\). Every selected cell has nonnegative integrand. Pick points of value at most the cell average and bound that average using the integral over the entire subinterval. Points of selected cells separated by \(k\) selected steps have distance at least \(k\ell/(2(N+1))\). With \(\sum_{i=0}^N1/(i!(N-i)!)=2^N/N!\) the product of the interpolation and binomial factors is \((8(N+1)/\ell)^N/N!\). The asserted bound follows also for \(N=0\), where one bypasses the factorial estimate.

**Lines 173–194.** On the favorable subinterval \(W>5000\), and the Jacobian supplies \(h/2\). The loss from integration and interpolation in logarithms is at most \(.02mh+.009mh+.01mh<.05mh\). The common signed integral beyond \(h\) costs at most \(\delta e^{-mh/3}\) by \(\log(2v)\le v\) for \(v\ge1\). The independent coefficient errors cost at most \((2/h)^N e^{-m\delta/5}\) by the binomial expansion, below \(e^{-m\delta/6}\). These two charges have different norms. Moving the cutting point of the independent errors down to \(h\) before estimating them would lose the claimed window length.

**Lines 196–210.** Compactness holds on the mass-one slice by finite convex reduction. The mass coordinate tends to zero only when all coordinates do, since \(0\le x\le1\). This proves closedness of the cone. The dual is identified by evaluating on point masses. Strict positivity on each nonzero dual vector gives interior membership by compactness of its unit slice. For the shifted Hankel test the nonzero square times \(x^s\) is nonnegative and has degree at most \(N\). The window conclusion gives no index-independent representing measure.

## 3. Theorem 250 and its dependence on the supporting interval

The statement and proof in [Sections 723–728](../paper/Edge126.tex) are self-contained with the estimates already available from Sections 718–719. In particular the Jacobi recurrence and the Airy selection are derived there. Here are additional checks and strengthened versions.

**Uniformity of the weight estimate.** The proof uses the local Taylor estimate on an interval a thousand times the prescribed support width in the \(u\) coordinate. Section 719's geometric ratio for the tail still holds throughout that larger interval, by the explicit bound in Section 711. At the original \(h=10^{-180000}\), the bounds for \(W\) and \(hW'\) from the omitted terms are \(10^{526020}(1000h)^3\) and \(10^{526020}h(1000h)^2\), smaller than \(10^{-13000}\). The retained derivatives are bounded by \(740000+10^8(1000h)\). Time conversion here is simply \(du/dt=(1+u)^3/2<1\).

On the additional hypotheses of [JetReview126, Part 3](JetReview126.md) one may take **any fixed** \(10^{-180000}\le h\le10^{-820}\) throughout Theorem 250. In fact the new geometric ratio \(5\cdot10^{138}(1000h)\) is below \(1/2\), and the corresponding bounds are
\[
      10^{2440}(1000h)^3\le10^{-11},\qquad
      10^{2440}h(1000h)^2\le10^{-14}.
\]
Thus in both versions \(h\,{\rm Lip}(\omega)<10^{-13}\). The constant extension in Section 724 preserves this property, independently of \(m\). Use \(10^{1200000}<m\) and the old \(r=10^{-300000}\) in the absorption estimate beyond \(1000h\). The outer cost works throughout the interval since \(h\log(2/h)\) increases there and \(10^{-820}\log(2\cdot10^{820})<\delta/30\). The Airy limit here fixes \(h\) before taking the large-\(m\) limit.

**The two strict forms.** Multiplication by \(t\) is compressed on the polynomials through degree \(d\) in Section 723. Its quadratic form gives the functional on \(tp^2\). The moments through \(2d\) follow by pairing two powers each at most \(d\). The next moment uses the compressed multiplication between two powers of degree \(d\). The spectral theorem in finite dimension gives the measure. Strict inequalities are open in the original moment vector since both quadratic forms are positive definite. For \(N\) below the odd truncation one projects onto the initial coordinates, a surjective linear map and therefore open. For failure above the first forbidden degree no second estimate at large \(d\) is required. A measure for more moments would restrict to a measure for every shorter prefix on that same interval.

**Relative errors and the two spectral edges.** It is important to use the same scaling of \(p\) at each of the integral and independent charges. With coefficient norm one in \(t/h\) the favorable square integral is at least \(h^2 e^{-T}/(8(d+1)96^{2d})>e^{-8T}\) when the measure contains one factor \(t\). The outer and adverse terms together cost below \(e^{-200T}\) on the same scale. Changing to norm one in the beta integral afterwards is harmless by homogeneity. The comparison at Section 726 needs the ambient degree \(d+1\), since the norm of \(tp\) is only obtained by acting on the larger space. The zero row at the high end in the gradient calculation is the appended boundary value. Dropping its edge changes the estimate.

For the gradient lower bound write \(w_{d+1}=0\), then
\[
 |w_j|^2\le (d+1-j)\sum_{k=j}^d|w_k-w_{k+1}|^2 .
\]
Summation in the last \(\ell\) entries gives the \(\ell^2\) loss. The trial with entries \(\min(i,\ell+1-i)\) has all products nonnegative, needed when replacing the off-diagonal coefficients by lower bounds. The edge-square sum including both boundaries is at most \(\ell+1\). These checks establish an explicit finite window with a correction of order \((mh)^{1/3}\) in both directions. The coefficient of this correction is determined by the following limit calculation.

## 4. Sharper asymptotic rounding of the window limit

Here \(h\) is fixed in either version above, \(T=mh\), \(\sigma=T^{1/3}\) and \(a\) is defined as in Section 728. Set
\[
 C(h)=a\left(\frac{(2+h)(1+h)}4\right)^{1/3},\qquad
 J_m=T/2+C(h)\sigma-2-13h/2 .
\]
For all sufficiently large \(m\) the vector in Theorem 250 is interior when \(N\le J_m-10^{-12}\), and has no positive representation on \(I\) when \(N\ge J_m+10^{-12}\). In particular
\[
 \lfloor J_m-10^{-12}\rfloor\le N_m
       \le \lceil J_m+10^{-12}\rceil-1 .
\]
This leaves an undecided integer only if the displayed dividing value is extremely close to an integer. The assertion here is asymptotic. The explicit finite bounds of Theorem 250 still apply before this argument becomes accurate.

### Both parities of the truncation

Let \(\beta=0\) for \(N=2d+1\), \(\beta=1\) for \(N=2d+2\). For the second case take the compressed quotient with measure \(t\,d\mathcal Y\), meaning the functional \(f\mapsto\mathcal Y(tf)\). Use \(d\nu_\beta=t^\beta(1-t)^\alpha dt\), \(\alpha=(m-13)/2\). The estimates of Section 724 continue to apply with \(i=2\), since the extra lower factor \(h/2\) is absorbed within \(e^{-8T}\) by the same proof using \(\log(16(d+1)/h^3)<T\). They also hold in degree \(d+1\) around the transition. This gives strict positivity of the mass form on degrees through \(d+1\) and of the two required forms with factor \(t^\beta\) on degrees through \(d\).

For \(\beta=1\), when the compressed quotient is below \(L\), use the spectral measure of the shifted functional, of weights \(c_i>0\) at distinct \(0<t_i<L\), matching its moments through \(2d+1\). The measure with masses \(c_i/t_i\) matches the original moments of orders 1 through \(2d+2\). Add the residual mass at zero. It equals \(\mathcal Y(\prod_i(1-t/t_i)^2)>0\), since there are at most \(d+1\) nodes and the original mass form on these degrees is strictly positive. The strict form inequalities persist under perturbation. If the compressed quotient exceeds \(L\), some \(t(L-t)p(t)^2\) gives the excluded sign. This proves the required decision rule for either parity using exactly the supplied moments.

### Controlling the price of the true density

The Rodrigues expression with the extra factor \(t^\beta\) uses \(t^{j+\beta}\) under the derivative, \(t^{-\beta}\) outside and denominator \((2j+\alpha+\beta)_j\). The same leading-term and norm calculation gives the diagonal \(D(j+1)-D(j)\) and subdiagonal \(B_j\), with
\[
 D(j)=\frac{j(j+\beta)}{2j+\alpha+\beta},\quad
 B_j^2=\frac{j(j+\beta)(j+\alpha)(j+\alpha+\beta)}
 {(2j+\alpha+\beta)^2((2j+\alpha+\beta)^2-1)} .
\]
The differential operator has the coefficient \(-[(1+\beta)-(\alpha+\beta+2)t]\) on its first derivative and eigenvalue \(n(n+\alpha+\beta+1)\).

For \(0\le j\le d+2<\alpha/10\), \(D(j)-j^2/(2j+\alpha)=\beta j(j+\alpha)/((2j+\alpha)(2j+\alpha+\beta))\). The derivative of this correction in \(j\) costs less than \(3/\alpha\) by differentiation. In \(B_j\) the square root of the numerator lies between \(j(j+\alpha)\) and \((j+1)(j+1+\alpha)\). The product in the denominator after the square root lies between \((2j+\alpha)^2-1\) and \((2j+\alpha+1)^2\). Thus \(|B_j-v(j)|<4/\alpha\). Each absolute row sum of differences against the original beta-zero matrix is below \(12/\alpha\). By Section 725 the largest eigenvalues satisfy
\[
 \lambda_{d+1}<4h,\qquad 0\le\lambda_{d+1}-\lambda_d\le100/\alpha .
\]
These inequalities concern the current \(\beta\) on all degree spaces.

Normalize \(p\) in \(L^2(\nu_\beta)\), take \(q=\int tp^2\,d\nu_\beta\), \(\lambda=\lambda_{d+1}\). The variance \(\int(t-q)^2p^2\,d\nu_\beta\) is at most \(\lambda^2-q^2\). Subtracting \(\omega(q)\) from the weight when integrating \(t-q\) gives
\[
 \left|\frac{\int tp^2\omega\,d\nu_\beta}{\int p^2\omega\,d\nu_\beta}-q\right|
  \le\frac{8h\,{\rm Lip}(\omega)}{2500}(\lambda-q)
  \le 4\cdot10^{-16}(\lambda-q).
\]
Maximize both comparison bounds. Their slopes in \(q\) are positive, so the error in the maximum is at most \(4\cdot10^{-14}/\alpha\). Restoring the physical errors contributes less than \(e^{-190T}\). In particular the physical maximum differs from the unweighted Jacobi edge by less than \(10^{-13}/\alpha\). This small bound still matters for a rounding decision.

### Quantitative selection of the Airy zero

Set \(n=d+1\), \(k=2n+\alpha+\beta+1=N+\alpha+2\), \(b=1-\alpha^2/k^2\) and \(\epsilon=(4b(1-b)^2/k^2)^{1/3}\). For the monic polynomial with this \(\beta\) remove the first derivative using \(y=t^{(\beta+1)/2}(1-t)^{(\alpha+1)/2}P_n\). The exact equation has numerator
\[
 k^2 t(t-b)-(1-t+t^2)+\beta^2(1-t)
\]
over \(4t^2(1-t)^2\). The compression is symmetric positive with spectrum strictly below one. Its determinant recurrence agrees with the monic polynomial recurrence, so the largest eigenvalue is the largest zero. The signs near one select the decreasing branch exactly as in Section 728.

In the variable \(z=(t-b)/\epsilon\), write the equation as \(Y''=Q(z)Y\). For \(1\le z\le R=\epsilon^{-1/2}\), \(b\to L\in(0,1)\), \(t=b+O(\sqrt\epsilon)\), so
\[
 |Q(z)-z|\le C_h\epsilon(1+z^2).
\]
Indeed the leading term is \(z b(1-b)^2/(t(1-t)^2)\), and the rest is \(O_h(\epsilon^2)\). The same estimate holds on each fixed compact interval with the corresponding fixed constant. Let \(U\) be the normalized limiting decaying solution, \(Y(1)=U(1)=1\). Since \(U''\ge U\) for \(z\ge1\), one has \(U'+U\le0\), by differentiating \(e^{-z}(U'+U)\) and using its limit zero. Thus \(U(z)\le e^{1-z}\) and \(|U'(z)|\le(z+1)e^{1-z}\) by integration. The finite \(Y\) is positive decreasing convex through \(R\). It is bounded by one, and its derivative is bounded by the uniform bound at 1 in Section 728.

Apply the Wronskian identity
\[
 (Y'U-YU')'=(Q-z)YU .
\]
The right endpoint contributes \(O_h((R+1)e^{-R})\). The integral is \(O_h(\epsilon)\) by the decaying majorant. Hence \(Y'(1)-U'(1)=O_h(\epsilon)\). The first-order integral equation on any fixed compact interval and Gronwall give \(C^1\) error \(O_h(\epsilon)\) there. The first zero is simple. Consequently
\[
                      \lambda_d=b-a\epsilon+O_h(\epsilon^2).
\]
For the basic existence proof in Section 728, a positive concave solution on a whole negative half-line would have to have nonpositive derivative everywhere, or its tangent would be negative far enough left. Thus it would be bounded below by its value at the right endpoint. The inequality \(U''\le-U\) would then force positive derivative sufficiently far left. This proves existence of the first zero without invoking numerical Airy tables.

For \(N=T/2+C(h)\sigma+O(1)\) the exact degree shift is \(k=(1+h)\alpha+(N-T/2+2+13h/2)\), independent of the parity case. Taylor expansion gives
\[
 \lambda_d-L=\frac{4}{m(1+h)^3}
       \left(N-\frac T2-C(h)\sigma+2+\frac{13h}2\right)
       +O_h(m^{-4/3}).
\]
The constants implicit here can depend on the fixed width. The positive and negative tests at the two integer bounds consequently have strict opposite signs in the physical quotient, since \(10^{-13}/\alpha<3\cdot10^{-13}/m\) and \(4\cdot10^{-12}/(1+h)^3>3\cdot10^{-12}\). Project shorter windows and restrict any proposed longer ones as before. This proves the stronger rounding estimate. It also explains the use of both parities of the degree, which are independent of the original coefficient parity.

## 5. Reproduction and scope

Run `python -B tailcheck126.py` with assertions enabled. The checker uses exact rational decisions, independent direct logarithmic coefficient extraction, beta moments and Jacobi differential equations at finite sample degrees. It verifies several symbolic budget reductions and tests signs and normalizations. The scale-dependent analytic domains, source hypotheses and convergence proofs remain mathematical inputs. The support-edge theorem concerns \(Z_{m+2j}-a_0\). Subtracting the point mass at 1 is necessary for this particular edge calculation. The full sequence with that mass restored requires its own support test for any impossibility claim.
