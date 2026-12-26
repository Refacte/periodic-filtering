# Independent-feedback hierarchy

Review of the research proposal in [Literature93 §3](Literature93.md), counting blank lines. The proposal survives the tests below. This review supplies two nonvanishing arguments at the tie, a proof of infinitely many nonzero coefficients at every fixed subcritical rate, and a direct extraction of the optimized pole displacements. All rates below are strictly positive. The unit-shift order is fixed before the budget tends to infinity.

## Model, scaling and lower bound

* **Lines 45–58.** A monic real polynomial of degree at most two may have repeated or nonreal roots, or degree zero. The zero polynomial is excluded. In forward-shift notation \(P(S)\beta_j=0\) starts at \(j=B+1\), and the largest free index for degree two is \(B+2\). For a scalar feedback at stride two the characteristic polynomial has form \(x^2-c\). This restriction is consequential since the two required roots \(r,rz\) have sum \(r(1+z)>0\). Line 58 should specify the common comparison. At common last lag the rate is strictly better for degree two than for one delayed coefficient. The coefficients of the two asymptotic equivalents have different normalizations. The strict improvement in the constant is the comparison between free and prescribed roots at a common degree.
* **Lines 60–74.** For every fixed \(0<\lambda<2h_c\), §§147,197 give convergence without finite contact, \(0<\mu<1\), and \(b>(1+r)a\). The second implicit-function argument in §212 applies at this stationary rate by strict diagonal dominance in \(c_0\). Finite Taylor jets suffice. Write \(n_0=0\), and let \(n_1=1<n_2<\dots\) enumerate the nonzero coefficients of the centered orbit \(\phi\) with linear coefficient one. The list is infinite by the argument below. For \(D_*=n_d\), use the jet through degree \(D_*\) and its local inverse at \(\delta=y_B\), so \(v/\delta\to1\). Iterating the residual of this jet gives the claimed uniform estimate with the substitutions
\[
 \alpha_j=z^{n_j},\quad h_j=s\alpha_j,\quad C_0=A,\quad
 C_j=-\gamma_{n_j}v^{n_j},\quad
 \text{remainder }O(|v|^{D_*+1}).
\]
The one-step error is bounded by a constant times \(|z|^{i(D_*+1)}|v|^{D_*+1}\), and the actual suffix map contracts locally. No convergence of the full linearizing series is needed.
* **Line 75.** The physical polygon is \(P_j=\sum_{k\ge1}k\beta_{j+k}\). Absolute moments justify the finite combination of these sums. Each recurrence point \(j\ge B\) uses only tap equations starting at \(j+1\). Conversely \(\beta_{j}=P_{j-1}-2P_j+P_{j+1}\) for \(j\ge1\). Padding by a zero root advances the starting equation one index, still valid. For a monic physical polynomial of degree \(d\), divide its evaluation at \(rx\) by \(r^d\) to obtain the normalized monic polynomial. This accounts for the \(r\) in every physical root.
* **Lines 77–81.** The truncation gives the scale \(p_B|v|^{2D_*}\). In a finite window all site errors are \(O(|v|^{D_*})\) by the truncated strong convexity estimate. Testing the recurrence in the first \(d\) rows uses at most sites \(0,\ldots,2d-1\). Multiplication by its coefficient norm is essential until absorption. The Vandermonde inverse exists since the \(\alpha_j\) have strictly decreasing moduli. Monicity gives
\[
 \|P\|\le C\left(1+\max_{j<d}|P(\alpha_j)|\right)
 \le C'(1+|v|^{D_*-n_{d-1}}\|P\|).
\]
The last exponent is at least one. Small disjoint intervals around the simple limiting real roots have opposite signs at each pair of endpoints for all sufficiently large \(B\), catching all \(d\) roots even when the original competitor was allowed nonreal or repeated roots. No padded zero can remain. The rate is \(t_j-\alpha_j=O(|v|^{D_*-n_j})\).
* **Lines 83–87.** Amplitude estimation on the first \(d\) sites is stable at these distinct limiting roots. Write \(a_j\) for the limit of \((\widetilde C_j-C_j)/v^{D_*}\) and \(b_j\) for the limit of \(C_j(t_j-\alpha_j)/(\alpha_j v^{D_*})\), including the factor \(\alpha_j\). A second-order error in the power expansion on any fixed window is \(O(|v|^{2D_*-n_j})=o(|v|^{D_*})\). This supplies the claimed tangent space for all free poles independently. The fixed poles omit the \(b_j\) directions. Fatou on nonnegative tangent remainders gives a lower bound on the whole line after diagonal extraction. The reflection \(g_{-\ell}=(-\xi)^\ell g_0\) removes the left square, not the seam mass. In particular the remaining cost is \(U\|(I+\xi S^*)g\|^2\) for the right sequence including coordinate zero.
* **Lines 89–100.** For the upper construction take \(t_j=\alpha_j+b_j\alpha_j v^{D_*}/C_j\) and \(\widetilde C_j=C_j+a_jv^{D_*}\). Free changes are small since \(n_j<D_*\). On the left the weighted square of the reflected displacement is geometric with ratio \(rz^2<1\). The fixed origin uses the right-only Hessian on cell zero. On the right fix \(M>1\) with \(rM^2<1\) before the budget is sent to infinity. The growth bound in line 94 produces a summable majorant \(C(1+i)^2(rM^2)^i\). The tap formula uses the index \(i-1\). After dividing by the positive leading base to that power, all other terms are \(O(|v|)\) uniformly in \(i\ge1\). Hence positivity holds beyond every fixed window. At the seam and earlier sites the box bounds apply since the suffix approaches a strictly interior point and the earlier positive sites form a finite set after removing that tail. The origin height and decay ensure the two moments. Both the nonnegative lower correction and zero upper correction are uniform in the noise width.
* **Lines 102–120.** I reran the directed integer check with Python assertions enabled. It gives \(2.3487256550657<C_{\mathrm{pres}}<2.3487256550658\), \(0.0919376295667<C_{\mathrm{free}}<0.0919376295668\) and \(0.0391436221460<C_{\mathrm{free}}/C_{\mathrm{pres}}<0.0391436221461\) at the threshold. The separate finite Gauss–Newton experiment has no globality guarantee.

## Mixed freedoms and individual optimized shifts

For a subset \(J\) of the \(d\) limiting roots allow those poles to move and pin the others. Equivalently require the characteristic polynomial to contain the fixed factors. Put \(m_j=1+\mathbf1_{j\in J}\). For \(h=h_d\), \(\gamma=\gamma_{D_*}\), define
\[
 \Theta(x)=\prod_{j<d}\left(\frac{x-h_j}{1-h_j x}\right)^{m_j}.
\]
The allowed coefficient directions have generating functions \(k_{h_j}\) and, for \(j\in J\), \(h_jx/(1-h_j x)^2\). By partial fractions these span the model space. Since \(T=I+\xi S^*\) and its inverse preserve that space, the unique optimal limiting error has
\[
 Tg=\gamma(1+\xi h)\Theta(h)\Theta k_h,\qquad
 \lim \frac{L_B}{p_B\delta^{2D_*}}
 = U\gamma^2\frac{(1+\xi h)^2}{1-h^2}\Theta(h)^2.
\]
The right side is strictly positive. Every newly freed pole multiplies the constant by a number strictly between zero and one. A specified number of free poles among the prescribed ones is therefore allocated by choosing the smallest factors \(|(h-h_j)/(1-h_jh)|\). This statement concerns freedom to move individual roots.

For every leading-order minimizing sequence compactness and uniqueness imply convergence to the same normalized amplitudes and displacements. Indeed any limit found by extraction must minimize the right cost, and partial fractions are unique. For \(j\in J\), multiply the identity for \(Tg\) by \((1-h_jx)^2\) and evaluate the resulting rational functions at \(x=1/h_j\). This gives
\[
 \lim\frac{C_j(t_j-\alpha_j)}{\alpha_j v^{D_*}}=b_j
 =\frac{\gamma(1+\xi h)\Theta(h)(1/h_j-h_j)^2}
 {(1+\xi h_j)(1-h/h_j)}
 \prod_{\ell\ne j}\left(\frac{1/h_j-h_\ell}{1-h_\ell/h_j}\right)^{m_\ell}.
\]
Here \(T(i h_j^i)=(1+\xi h_j)i h_j^i+\xi h_j h_j^i\). None of these shifts vanishes. In the fully free problem they all have the sign of \(\gamma\) in the displayed normalization. This is a sharp inverse statement in addition to the sharp price.

## Algebraicity of the formal coefficients and the exact tie

Use \(x=(X-q)/A\), \(r=s^2\), \(\lambda=2h\), and \(u_-=[2(1+s)]^{-1}\), \(u_+=u_-+1/2\). Write \(L_u=1-(1-r)u\). A switch shift \(w_u\) in cell \((x,y)\) satisfies
\[
 L_u(e^{-2h w_u}-1)+(1-r)w_u+(1-u-w_u)x+r(u+w_u)y=0.
\]
This follows by subtracting the stationary kernel equation and dividing by \(A\). With cells \((x(t),x(zt))\) and \((x(zt),x(z^2t))\), the centered stationarity equation is
\[
 \sum_{u=u_-,u_+}\epsilon_u
 \left[u w_u(t)+\tfrac12 w_u(t)^2+
 (1-u)w_u(zt)-\tfrac12 w_u(zt)^2\right]=0,
 \qquad \epsilon_{u_\pm}=\pm1 .
\]
The four terms are the changes in the two incident hat integrals. The coefficient of a new unknown in degree \(n\) is proportional to \(a+bz^n+ra z^{2n}\), nonzero for every \(n\ge2\) since the other root has modulus greater than one. All normalized coefficients are in \(\mathbb Q(h,s,z)\), with any fixed nonzero rational linear coefficient. The physical coefficients differ by nonzero scaling factors. In particular the unknown exponential in \(A\) is irrelevant for vanishing.

At the tie substitute
\[
 h=\frac{(1-s^2)(s^2+4s-1)}{s(s^2+3)},\qquad z=-\frac1{1+\sqrt{1-s^2}}.
\]
The actual \(s\) is transcendental by Hermite–Lindemann. If it were algebraic, the nonzero \(h\) in the first identity would be algebraic with \(e^{-h}=s\). Evaluation at this \(s\) gives a field embedding of \(\mathbb Q(s,\sqrt{1-s^2})\) since \(1-s^2\) is not a square in the rational function field. For nonvanishing it suffices to find one regular place where every coefficient is nonzero. This is a specialization in the symbolic formulas, without claiming the exponential relation \(e^{-h}=s\) along the formal curve.

Take \(s\to0\) on the branch \(\sqrt{1-s^2}\to1\). Put \(w_u=sW_u\), divide the upper switch and stationary equations by \(s\), and leave the lower switch equation unscaled. The limits use \(hs\to-1/3\), \(L_-=(1+s)/2\), \(L_+=s(1+s)/2\), \(z\to-1/2\). With \(H(t)=\log(1-x(t))\), the two limiting switches and the stationarity equation read
\[
 W_-=\tfrac32H,\qquad e^{2W_+/3}=(1-2W_+)(1-x),\qquad
 W_+=\tfrac34(H(t)+H(-t/2)).
\]
The limiting switch slopes are nonzero (\(1/3,4/3\)). Eliminating them leaves
\[
 \exp\left(\tfrac12[H(-t/2)-H(t)]\right)
   =1-\tfrac32[H(t)+H(-t/2)] .
\]
The linear divisor \(1+2(-1/2)^n\) is nonzero for \(n\ge2\). The recursive formal coefficients therefore remain regular to every finite order at this place. The vanishing of the linear equation along the symbolic curve follows either by substituting the tie identity into the linear row or by transcendence of the actual \(s\).

**First proof, by binary valuations.** Use exponential generating functions with \(H_1=1\). Write \(B(t)=(H(-t/2)-H(t))/2\). Then
\[
 v_2(H_n)=3-3n,\qquad v_2(B_n)=2-4n
\]
for the respective coefficients of \(t^n/n!\). The base case is direct. The recurrence for \(H_n\) has divisor \(1+2(-1/2)^n\) of valuation \(1-n\) for \(n>1\). The forcing is the negative sum of products of \(B_{|C|}\) over all set partitions of \(n\) labeled objects into \(k\ge2\) blocks \(C\). The products have valuation \(2k-4n\) by induction. There are exactly \(2^{n-1}-1\) two-block partitions, an odd number. Therefore the forcing has valuation exactly \(4-4n\). Division gives the required induction and the formula for \(B_n\). In \(e^H\) the sole one-block term has strictly least valuation \(3-3n\). Thus all positive-degree coefficients of \(x=1-e^H\) are nonzero.

**Independent proof, by ternary valuations.** Take \(W=2W_+\), normalize the ordinary linear coefficient \(W_1=1\), so the initial scale differs from the previous proof. Then
\[
 H=W/3-\log(1-W),\qquad H(-t/2)=W/3+\log(1-W).
\]
For \(n>1\), put \(z=-1/2\). The ordinary coefficients satisfy
\[
 W_n=-\frac{3(1+z^n)}{2+4z^n}
       [t^n]\sum_{k\ge2}W^k/k.
\]
The prefactor has 3-adic valuation \(1+v_3(n)-v_3(n-1)\), since \(v_3((-2)^j-1)=1+v_3(j)\) by cubing and then exponentiating by an integer prime to three. By induction
\[
 v_3(W_n)\ge-v_3((n-1)!)-(n-1)/2.
\]
Indeed in each product with \(n_1+\cdots+n_k=n\) the sum of \(n_i-1\) is \(n-k\le n-2\), so the product of their factorials divides \((n-2)!\). Use \(v_3(k)\le(k-1)/2\) to absorb the factor \(1/k\), and the loss \(v_3(n-1)\) for the last factorial step. For \(n>1\) this lower bound is strictly greater than \(-(n-1)\) by the geometric upper bound for the factorial valuation. In \(e^H=e^{W/3}/(1-W)\), the coefficient of \(t^n\) has a unique term of lowest valuation from \(W_1^n/(3^n n!)\). Indeed for \(W^j\) with \(j<n\) the powers supply valuation strictly greater than \(-(n-j)\) and the exponential denominator costs at most \(j+v_3(j!)\). For \(j=n\), using any positive number of factors from the geometric series also increases the valuation. This proves nonvanishing again.

Consequently \(n_j=j\) at the exact tie for every finite degree. More generally each fixed physical coefficient is real analytic throughout the open subcritical band by the switch formulas and the simple stationary linear root. Its zeros are isolated since the tie value is nonzero. At the endpoints the formulas extend meromorphically. At rate zero use the original unscaled kernel with its removable singularity and simple stationary roots, with \(z=-1/3\). At onset \(z=-1\) is still a simple root of the spatial quadratic since \(r<1\). Individual finite-order jet denominators may vanish there but only to finite order. Thus only finitely many exceptional rates are possible at each given degree. This argument alone does not prove that the exceptional sets are empty.

## Why the nonzero mode list is infinite at every subcritical rate

The following is the differential-forms argument behind the one-derivation case of Ax's differential Schanuel theorem, included here so that its formal-series application can be checked directly. Only the special case of affine exponential equations in the shifts is needed.

Suppose \(x(t)\) above were a polynomial with zero constant term and nonzero derivative. Each of the four formal switch shifts \(w_i=w_u(t)\) or \(w_u(zt)\) has zero constant term. They obey
\[
 R_i=e^{-\lambda w_i}=A_i(t)+B_i(t)w_i,\qquad
 A_i(0)=1,\quad B_i(0)=-(1-r)/L_u\ne0 .
\]
The coefficients are polynomials by the assumed polynomial orbit. The two shifts of the first cell cannot both vanish. Otherwise \((1-u)x(t)+ru x(zt)=0\) at two distinct \(u\), contradicting the nonzero linear coefficient. Discard any zero shifts in what follows.

First take a maximal rationally independent subset \(w_1,\ldots,w_e\). The field \(K=\mathbb C(t,w_1,\ldots,w_e)\subset\mathbb C((t))\) is closed under \(D=d/dt\). Implicit differentiation gives
\[
 (-\lambda R_i-B_i) D w_i = A_i'+B_i'w_i
\]
and the divisor at zero is nonzero by simplicity of the switch. The constants are precisely \(\mathbb C\). I claim \(\operatorname{trdeg}_{\mathbb C}K=e+1\). Indeed if it were at most \(e\), the \(e\) closed rational differentials
\[
 \omega_i=dR_i/R_i+\lambda\,dw_i
\]
would be dependent, since they annihilate the nonzero \(D\) and the space of differentials over \(\mathbb C\) has dimension equal to the transcendence degree. Take a shortest dependence and normalize the last coefficient to one. Exterior differentiation followed by contraction with \(D\) gives \(\sum_i(Dc_i)\omega_i=0\) with last coefficient zero. Minimality implies each \(c_i\) is constant.

It follows that \(\sum c_i\,dR_i/R_i=df\) for \(f=-\lambda\sum c_iw_i\). Choose a rational basis of the constants \(c_i\) and clear denominators to obtain
\[
 \sum_{\ell=1}^k \kappa_\ell\,dM_\ell/M_\ell=df,
 \qquad M_\ell=\prod_i R_i^{a_{\ell i}},
 \qquad a_{\ell i}\in\mathbb Z
\]
with \(\kappa_\ell\) rationally independent and no zero row in the integer matrix. Each \(M_\ell\) is nonconstant, since a constant would give \(\sum_i a_{\ell i}w_i=0\) by differentiation and the zero constant terms. Extend \(M_1\) to a transcendence basis and take the trace down to the rational field \(L\) on that basis. In characteristic zero this finite extension is separable. Summing the conjugates sends each logarithmic differential to \(d\operatorname{Norm}(M_\ell)/\operatorname{Norm}(M_\ell)\) and the exact term to \(d\operatorname{Tr}(f)\). Hold the other basis variables fixed and take the coefficient of \(dM_1/M_1\) at \(M_1=0\). The exact derivative has zero residue, and the logarithmic residues are integer orders. The first is \([K:L]>0\), contradicting rational independence. This proves the transcendence-degree claim.

Thus \(t,w_1,\ldots,w_e\) are algebraically independent. Represent all nonzero shifts by rational linear forms in the \(w_j\). Two proportional shifts must be identical. Indeed \(w_i=(a/b)w_j\), \(b>0\), gives \(R_i^b=R_j^a\). As polynomials in the basis variables over \(\mathbb C(t)\), both \(R_i,R_j\) are nonconstant affine linear forms. A negative \(a\) is impossible, and degrees force \(a=b\). Equal shifts would give identical affine forms. Distinct labels have distinct \(B_i(0)\), and equal labels across cells would imply \(w_u(t)=w_u(zt)\), impossible for a nonzero centered series with \(0<|z|<1\). Hence no nonzero shifts are proportional. Their affine factors are therefore pairwise nonassociate irreducibles. A rational dependence of the nonzero shifts would give a multiplicative relation of these factors, which unique factorization forbids. They are all rationally independent, and hence algebraically independent by the proved claim.

Finally the stationary identity displayed above is a nontrivial polynomial relation between these same nonzero shifts. Each has a separate square with coefficient \(1/2\) or \(-1/2\). This contradiction proves infinitely many nonzero orbit coefficients without any nonvanishing assumption on a prescribed finite jet. The proof excludes an exactly polynomial formal orbit. It gives no numerical bound on the gap to the next nonzero coefficient and does not license a joint limit in the order and budget.

