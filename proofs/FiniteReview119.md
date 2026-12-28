# The finite equations and the exact response to unresolved high orders

[Theorems 171–177](../paper/Research118.tex) · [Finite proof](FiniteOther118.md) · [Larger radius](FiniteWide118.md) · [Power filtration](Layers118.md) · [Scalar checks](../computations/finitecheck119.py)

The references are to the original edition 118 files, counting blank lines. The conclusions survive with the dependencies below. The new estimates in Parts 5–7 use the **physical** terminal law as the base. Read the audited assumptions in [Orbit118](Orbit118.md) with the companion review of Theorem 170. In particular the estimate needed in Part 5 is the unrounded two-term estimate in Orbit118, lines 119–125, before changing to the moving frame. The original norm bound alone cannot yield the stronger conclusions.

## 1. Theorems 171–172

**Research118, lines 101–127.** With \(e_i=x_i-y_i\),
\(R_i^L e_i-R_{i+1}^L e_{i+1}=R_i^L z_i\).
Summing gives the stated boundary term, including when the sum is empty. Norm control applies to the actual projected terms. No assumption of a bounded operator is needed for this finite identity. The order of composition is essential for noncommuting matrices. The convolution statement in line 125 concerns an output given by multiplication in the jet ring. For an arbitrary real-linear map it need not hold. The expansion and discrepancy in [Transpose118](../lean/Transpose118.lean) use exactly this composition order and no special case of the terminal constraint.

**Lines 132–159.** Substitution gives \((G+R_n^H D)t=f-\sum R_i^H z_i-R_n^H z_B\) and \(R_i^{AH}=A R_i^H\) by induction starting at \(i=0\). Applying \(A\) and the stated row condition gives the second formula and its triangle bound. The row condition can hold even when the square operator has no inverse. [Eliminate118](../lean/Eliminate118.lean) uses each hypothesis. In the application, \(n=J-1\), mathematical index zero means site one and the boundary map sends \((\delta,\tau)\) to \(p_J\delta\). The targets \(f\) and \(L\) are respectively \(-f_0-\eta_0\) and \((h_e/2)(1,0)\). Hence the contribution of each regular forcing has a minus sign in its row definition.

## 2. Theorem 173, analytic data and site equations

**Lines 164–173 and transwide118.py, lines 1–42.** The three digests bind the trial, the original chart, and the decompressed trajectory. In [chain117](../computations/chain117.py), lines 20–25, unpack sets 1350 bits and a 63-slot cap. The subsequent code uses 340 bits and 230 slots. The rate, time parameter and chart use the full input balls after rescaling by \((2^{16}r)^j\). Only the proposals use midpoints and \((2^{18}r)^j\). A tiny enclosure around a proposal is unnecessary because its defining residual is recomputed. All algebraic expressions involving the parameters must still be evaluated with the ball enclosures. The four Cauchy tail inequalities at both radii pass independently in [finitecheck119](../computations/finitecheck119.py). They use the sum of separate chart suprema and the bounds on the .01 parameter disk. Line 42 tests both retained chart components on .026, larger than the .024 disk required by the time argument.

**Time equation, lines 43–64.** On \(\|v-J\|\le.02J\), \(\|hv\|<.611\) gives \(\|\operatorname{exprel}(\pm hv)-1\|<.379\). The logarithmic bound in [FiniteWide118](FiniteWide118.md), lines 15–25, is below .009 after division by \(J\). The sharper inverse square root uses two separate binomial series. The derivative of \(\log(v\operatorname{exprel}(-hv))\) is exactly \(1/u\). In the Newton residual the numerator \(\log(1+hu)\) requires one more slot. Its coefficient at 230 uses only the first 230 slots of \(h_e\) and \(u\) because \(h=r\xi h_e\). The zero constant term follows from the exact factor \(\xi\). The code reconstructs the extra-cap series before taking its logarithm. Agreement of the discarded interval with zero is only a consistency check.

The Newton condition \(\|\widehat u-J\|<.45J\) does not by itself prove membership in the smaller contraction ball for \(v\). The residual estimate supplies the missing step. Indeed \(\|h\widehat u\|<.87\) and the logarithm norm is below 11. Hence \(\widehat v=\log(1+h\widehat u)/h\) differs from \(J\) by less than \(3+22+2\cdot10^{-80}<.02J\). With the true \(\sigma\) the residual is an additive position shift \(\rho_t\) of norm below \(2\cdot10^{-80}\). Use \(F'_\sigma(u)=(1-\sigma/u)/(1+hu)\) to obtain \(s_y=-s(1+hu)/(2(u-\sigma))\). The omitted parameter changes that slope at the same \(u\) by less than \(10^{-107}\) using both reciprocal bounds. This handles the distinction between the .026 numerical guard and the .024 analytic disk. The smaller-radius solve has the separate .12 relative ball in [FiniteOther118](FiniteOther118.md), lines 20–40. Its displacement and gain bounds also pass.

**Regular derivative, lines 175–186 and transwide118.py, lines 65–91.** In [prefix114](../computations/prefix114.py), lines 113–120, the first current component is \((2+\chi)A-wT\), and the first delayed one is \((2-\chi)A+wT\), where \(w=1+A\). The second current and delayed expressions are \(f_-\) and \(e^{-4\alpha}f_+\), with
\[
 f_\pm=g+(\chi-T\pm2)b_*,\quad
 g=e^{\alpha T}\cosh(\alpha w),\qquad b_*=e^{\alpha T}\sinh(\alpha w)/w.
\]
Thus the residual rows have signs \(+,+\) and \(+,-\). The transfer is \(P^{-1}C^{-1}\operatorname{diag}(-1,1)DP\), not its negative. The scalar helper actually used is [fold105](../computations/fold105.py), lines 74–82, installed by chain117 line 8. It has no midpoint operations in either derivative. Its derivative in \(w\) uses \((b_*)_w=(\alpha g-b_*)/w\), and its derivative in \(T\) uses \((b_*)_T=\alpha b_*\). Use the exponential integral at any removable width zero when taking uniform bounds.

Both components of every proposal have norm below one. For the allowed perturbations the simple bounds \(\|T\|<1.1,\|w\|<2.1\) apply. The four entries of the Hessian of either second row have absolute sum below \(4e^{5.2}(1+4.9+2)<10^4\) by the same integral. The first rows are quadratic. Thus after preconditioning the two blocks cost at most \(3000\cdot2\cdot10^4(3V)^2<10^9 V^2\) and their Lipschitz constant is below \(2\cdot10^9 V\) before varying the rate. On the .001 rate disk each block and derivative costs below \(10^5\). The .00132 total rate displacement and geometric inverse in FiniteWide118 give \(\|\chi\|<.8\) and \(\|e^{-4\alpha}\|<.03\). The omitted parameter after preconditioning contributes below \(2\cdot10^{-90}\) per block. The larger Lipschitz floor covers both frame multiplications. The strict determinant, width and center checks keep the scalar branches of the earlier physical identification. No ordering of complex jets is assumed.

**Block gains, line 188 and transwide118.py, lines 92–104.** With a previously accumulated suffix of gain \(P_o,C_o\), prepend a block with product \(L\) and forcing cost \(c\). The resulting pair is \(\|L\|P_o,c+\|L\|C_o\). Prepending a site inside the block updates \(L\) on the left and \(c\) by \(1+\|U_i\|c\). The script takes the maximum before each reset. In particular the first, last and incomplete blocks are all included. Signed propagation of \(b_1\) gives an additional inequality independent of the absolute block bounds. The maximum slope test inside the loop omits \(J\), which has already been checked on line 62.

## 3. Theorem 173, fold and projected error

**Lines 193–202 and transwide118.py, lines 105–113.** Put \(p=\chi-T,\ v=2+p,\ w=(2+\chi-G)/v\) at the fold. With \(H_0=\alpha g-b_*\),
\[
 D_0=v(f_-)_T+w(f_-)_w=2pH_0+\alpha b_*(p^2+w^2-4).
\]
The delayed pair enters through \(G,F\) with derivatives \((- (f_-)_w/v,-(D_0)_w/v)^t\) and \((-1,0)^t\). At fixed \(G\), \(w_T=w/v\), so the second center derivative is \((D_0)_T|_w+(D_0)_w w/v\), as in prefix114 lines 130–137. The resulting inverse is the inverse for the affine model. A bound on the **actual** Jacobian is proved separately in Part 6.

For the independent rate disk at the fold one must also vary \(\chi\). On a \(10^{-7}\) radius about the retained rate its variation is below \(2\cdot10^{-7}\), using \(1-\chi^2\) and the .8 bound. With simultaneous physical state and center increments at most \(10^{-7}\), the first delayed component changes by less than \(10^{-6}\) from its two explicit products, the numerator by less than \(1.2\cdot10^{-6}\), and \(v\) by less than \(3\cdot10^{-7}\). Thus \(v^{-1}\) stays below two and \(w\) changes by at most \(2(1.2\cdot10^{-6}+2.1\cdot3\cdot10^{-7})<4\cdot10^{-6}\). Hence \(\|w\|<2.2,\|T\|<1.1,\|p\|<1.9\). The exponential integral gives \(\|g\|,\|b_*\|<28\) and both fold residuals are below \(10^4\). Cauchy on a complex line gives the stated quadratic allowance for \(3V+d\le10^{-8}\). The rate contribution \(10^4(6\cdot10^{-102})/(10^{-7}-6\cdot10^{-102})\) is below \(10^{-90}\).

First freeze the state remainders and solve the linear triangular problem at fixed displacement \(t\). The terminal input is independent of the stacked state. The state map has gain \(C_*L\) and displacement from its affine center at most \(P_*E+C_*A\). Holomorphic dependence follows by iteration after translating each state ball by its affine center. Then eliminate the state and solve the fold on the half ball. The norm bound on the full complex ball gives gain at most twice this bound divided by \(d\) by Cauchy on lines. This avoids any assumption that the approximate terminal slope is exact.

**Lines 204–221 and transwide118.py, lines 114–144.** With \(u=(1,0)\) and the rows in Section 597 the exact stripped discrepancy is
\[
 D-D_{\rm aff}=\sum_{i=1}^{J-1}R_i\eta_i+R_J\eta_J
       -\tfrac12 h_e u I_0\eta_0,\qquad
 D_{\rm aff}=\tfrac12 h_e y+D_* .
\]
The loop adds each local term before propagating the row to the right. It includes \(R_Jz_J\) exactly once. The signed coefficient multipliers at \(j=n-1\) have sign \((-1)^{n+1}=(-1)^j\). The factor \(s_n\) is \((j-1)(j-2)/(227\cdot226)\), while stripping \(h\) accounts for \(r^{-j}\). The subtracted terms are less than 40 by the [gauge bounds](../computations/gauge117.log). [layers118.py](../computations/layers118.py), lines 8–34, verifies the last scalar implications. The affine values cannot settle either sign.

## 4. Theorems 174–177

**Theorem 174, lines 228–250.** The argument requires no nesting of the subgroups. Their first member contains zero and both iterates. The order improvement can be applied successively with \(i=1,2,3\) because the previous difference is in \(F_i\). Applying \(T^3(v)=T^3(0)\) first at \(v=T(0)\) and next at any fixed point gives precisely [Layers118](../lean/Layers118.lean). For the example with the extra factor \(m=1+\epsilon^{39}\), \(T^3(0)-T^2(0)=2m^2\epsilon^{189}\), whose degree 228 coefficient is four. Thus omitting the third iterate can fail at the requested output.

**Theorem 175, lines 255–276.** The ring structure in the hypothesis is essential. For example the holomorphic linear functional taking the top coefficient to a constant does not preserve order. In the stated Taylor substitution setting \(A^{-1}\) preserves every power of the mesh ideal. Its action is needed only on right hand sides of order at least 63. Let \(a,b\) be the first two corrections, and \(c=A^{-1}(2Q(a,b)+C(a,a,a))\). The orders are at least 63, 126 and 189. In \(Q(a+b+c,a+b+c)\) only \(Q(a,a)+2Q(a,b)\) survives. In \(C\) only \(C(a,a,a)\) survives. This substitution proves the formula, and the difference argument gives uniqueness. The top kernel slots \(166,103,40\) all can contribute at degree 229. They are limits on the restricted maps, not the entire unrestricted dual row. The test cases in layers118.py lines 35–80 check exact polynomial substitution, a reversed convolution and the nonzero counterterm above. The exact lower data remain a numerical requirement. Part 6 verifies the constant Jacobian hypothesis for those exact data.

**Theorem 176, lines 283–294.** The interval starts at \(-1\), so the upper bound at the left endpoint is \(-58000+7001=-50999\) and the lower bound at the right is \(50999\). The two independent applications of the intermediate value theorem work at the endpoints as well. [Box118](../lean/Box118.lean) imposes continuity only in the variable actually used in each step.

**Theorem 177, lines 296–329 and Layers118, lines 31–61.** The constant frame \(P\) is distinct from the critical moving frame \(P(s_J)\). The former sends the perturbation to physical coordinates, and the latter's inverse measures the norm required by the comparison. The cost is at most \(12(10^{-61}+10^{-60})\), valid also for the smaller radius where the same physical monomials are shrunk by \(4^{-228}\) and \(4^{-229}\). Keep this forcing inside \(E\) for existence. In the output formula remove it explicitly and charge the remaining terminal uncertainty without the infinite-orbit term. The remainder bound \(4\cdot10^{-76}\) gives a projected error below \(10^{-69}\).

The first readout is independent of the parameter multiplying \(\xi^{229}\) since the two iterations for this specific family commute with truncation at 228. This would not follow from bare holomorphy of an arbitrary terminal law. For the constructed family it follows at each iterate from the algebra operations and passes to uniform limits. Dividing the second output by the negative multiplier is necessary. The two normalized errors beyond the diagonal are bounded by 1 and \(1+.1\cdot70000\), respectively. This proves the rectangle with the signs in the manuscript. Its base law was the truncated chart and need not agree with the lower terms of the selected physical solution. Part 7 removes this freedom through degree 227.

## 5. Stronger direct physical bounds

In the remainder let \(r=2^{-12}\), \(R=\mathbb C[\xi]/(\xi^{230})\), \(\epsilon=r\xi\), and use the sum norm in \(R\) and maximum norm on products. Let \(X(w)\) be the true selected terminal state at position \(w\), and \(\bar F\) the degree-269 chart retaining mesh orders through 62. Define
\[
 U(w)=P^{-1}\bar F(s_J(w)),\qquad
 W(w)=P^{-1}X(w)-U(w).
\]
For \(\|w\|\le3\) one has \(\|U\|<3\) by the checked .026 coefficient estimate. The last estimate of [Orbit118](Orbit118.md) gives a truncation error \(2.19\cdot10^{-61}\) already in physical coordinates. Only the \(2\cdot10^{-116}\) error around the degree-641 chart requires the extra frame conversion. Hence
\[
 \|W\|\le 3(2.19\cdot10^{-61}+3\cdot2\cdot10^{-116}
             +4\cdot10^{-93})<6.58\cdot10^{-61}.
\]
The Newton shift and quadratic remainder cost at most \(3(10^{-76}+5d^2)\). Thus in the original proof with \(d=10^{-46}\) we may replace \(E\) by \(6.6\cdot10^{-61}\). The projected error drops below \(4.63\cdot10^{-56}\). Keeping the same affine, comparison and multiplier guards yields
\[
 \boxed{|S_{225}|<1.44\cdot10^{616},\qquad |S_{226}|<5.56\cdot10^{618}.}
\]
This is an estimate for the selected law. It is not a new requirement in the comparison class of Section 600.

## 6. True differential and exact high-order response

Perturb the physical terminal law to \(X(w)+Pq\), with \(q\in R^2,\ \|q\|\le Q_*=10^{-59}\). Write \(y\) for the trial position, \(\delta(q)\) for the solved displacement and \(D(q)=h_e(y+\delta(q))/2\). Thus \(D(0)\) is the stripped physical output before applying signs and multipliers. Use the smaller state and position radii
\[
 d=V=6\cdot10^{-52},\qquad E=1.07\cdot10^{-59},
 \qquad \rho=2.1\cdot10^{-54}.
\]
The previous terminal bound plus \(Q_*\) fits \(E\). With \(A,L,A_0\) as in FiniteWide118, lines 53–59, the new bounds are
\[
\begin{aligned}
 190000 E+1.3\cdot10^8 A&<\rho,\quad
 2.7\cdot10^{-60}+.09d+\rho<V,\quad
 1.3\cdot10^8 L<2\cdot10^{-34},\\
 8(14\cdot10^{-80}+10\rho+A_0)&<1.69\cdot10^{-52}<d/2 .
\end{aligned}
\]
The fold gain on the half ball is below .57. Both iterations therefore give a solution holomorphic in \(q\) in the open ball and continuous up to the boundary. At \(q=0\) the smaller solution lies in the previous uniqueness neighborhoods.

**The exact linearization is invertible.** At the solution, the state fixed point equation after translation by its affine center has derivative in the states of the form \(I-K\) with \(\|K\|<1\), and its residual is obtained from the original state residual by an invertible frozen linear map. Indeed the frozen current preconditioners and the block triangular inverse have invertible diagonals. After solving this system the eliminated fold equation likewise has derivative \(I-K_0\) with \(\|K_0\|<1\), after multiplication of its residual by the invertible \(I_0\). These are the state block and the Schur complement, respectively. Thus the full original residual derivative is invertible.

All the derivatives of the exact terminal law are multilinear over \(R\), since the finite-cutoff time and state solves are obtained by analytic Taylor substitution in \(R\). This property follows for an implicit solve by differentiating its defining equations, using that an invertible \(R\)-linear map has \(R\)-linear inverse. For the limiting orbit it passes by locally uniform convergence and Cauchy's formula on the position ball. Thus the full residual derivative and its inverse are \(R\)-linear and reduce to inverse matrices modulo \(\xi\). The same constant matrix is obtained at the zero-padded exact solution through degree 62. To see this explicitly, varying a position or any component by an element of \((\xi)\) changes the derivative matrix only by elements of \((\xi)\), by integrating its \(R\)-bilinear second derivative on the segment. The position stays in the ball because truncation does not increase the sum norm. This supplies the invertibility hypothesis of Theorem 175 independently of the approximate slope. It does not produce the low coefficients.

**Sharp derivative comparison.** Write \(\eta_J(\delta)\) for the terminal remainder before adding \(q\). For the trial time shift and the approximate slope from Section 596,
\[
 \eta_J(\delta)=W(y+\delta)+U(y+\delta)-U(y+\rho_t)-p_J\delta .
\]
The Cauchy bound for \(W'\) on circles of radius \(1/2\) is \(2\sup\|W\|\). For \(U''\) use two independent circles of radius \(1/3\), giving bound 27 in arbitrary unit directions. Both fit because \(\|y\|<2\) and the added shifts are tiny. At \(y+\rho_t\), \(p_J\) differs from the coefficient of the \(R\)-linear derivative \(U'\) by at most \(3\cdot500\cdot10^{-107}\) from the slope calculation. It follows that
\[
 \|U'(y)-p_J\|<10^{-77},\qquad
 \|\eta_J(\delta)-\eta_J(0)\|
 \le 2\sup\|W\|d+10^{-77}d+15d^2<10^{-101}.
\]
Here \(\eta_J(0)\) is evaluated at **zero position displacement**, not at the solved position for zero forcing. Subtract this fixed term before applying Cauchy. The transposed identity gives
\[
 \|D(q)-D_{\rm aff}-R_J\eta_J(0)-R_J q\|
 \le 7\cdot10^7 A+70000\cdot10^{-101}+.501\cdot8 A_0
 <10^{-80}.
\]
In particular a single value of the true terminal law at the trial position now captures the entire terminal contribution up to this last error. Differentiation on complex lines of radius increasing to \(Q_*\) yields
\[
 \boxed{\ \|T-R_J\|_{\rm op}<10^{-21},\qquad T=D'(0).\ }
\]
In this formula \(R_J\) acts by row multiplication. For each slot separately the coefficient row of the difference has absolute sum below \(10^{-21}\) by taking a constant input vector of the maximizing signs. A sum over all slots with independent signs is not asserted.

**Exactness on the high ideal.** The full solved tuple depends holomorphically on \(q\) with \(R\)-multilinear derivatives, by the same implicit differentiation argument. If \(q\in\xi^{115}R^2\), then any bilinear derivative acting on \(q,q\) vanishes because \(\xi^{230}=0\) in \(R\). Integrating on the line segment from zero to \(q\) gives, for \(\|q\|\le Q_*\),
\[
 D(q)-D(0)=Tq
\]
exactly. State and position differences also lie in \((\xi^{115})\). The cutoff 115 is sharp for this general algebraic reason since \((\xi^{114})^2\ne0\).

More generally, replace the law by \(X(w)+PZ(w)\) with \(\|Z(w)\|\le Q_*\) on the position ball, \(Z\) holomorphic with \(R\)-linear derivative and values in \(\xi^{115}R^2\). Take \(q=Z(y+\delta(0))\). Each derivative column of \(Z\) belongs to this same ideal by closedness, and its product with a position shift in \((\xi^{115})\) vanishes. Therefore \(Z(y+\delta(q))=q\) by integration. The constant-forcing solution solves the new law, and uniqueness in the common balls identifies it. The value of \(Z\) needed here depends only on the base position through degree 114. The row \(T\) also enters only through order 114 in this case.

## 7. Ambiguity with the entire physical lower solution held fixed

Let \(T_i=[\xi^i]T\). The constant coefficient sum in [the transposed transcript](../computations/transwide118.log) is in \([58732.86\ \pm 0.00197]\). Combined with the derivative estimate this gives
\[
 58732.857<\|T_0\|_1<58732.863,\qquad
 \|T_1\|_1<11268
\]
because the total absolute sum of \(R_J\) is below 70000. For a pure degree \(j=228,229\) input with real vector coefficient bounded by \(\gamma\) in maximum norm, the largest absolute change of the corresponding normalized output is exactly \(\gamma\lambda_j\|T_0\|_1\) for \(0\le\gamma\le Q_*\). Choose the two signs of the scalar row to attain it. The radii giving one unit are respectively in
\[
 (5.51648,5.51649)\,10^{-677},\qquad
 (1.54198,1.54200)\,10^{-679}.
\]
These are finite-frame input sizes in the scaled variable \(\xi\).

Now choose a real sign vector \(v\) with \(a=T_0v=\|T_0\|_1\), put \(b=T_1v\) and take
\[
 q=v(hx\xi^{228}+ky\xi^{229}),\quad
 h=3.6\cdot10^{-60},\quad k=4.6\cdot10^{-60},\quad |x|,|y|\le1 .
\]
Use \(X(w)+Pq\), so the terminal coefficients agree with the **physical law through 227 at every position**. The same physical polynomial in \(\epsilon\) meets the second radius as well. Indeed at either radius the comparison against the degree-269 chart in the moving frame costs at most
\[
 12(h+k)+4\cdot2.19\cdot10^{-61}+2\cdot10^{-116}<10^{-58}.
\]
The entire finite solution agrees through 227 by the exact response. Both constraints of Section 600 have been retained. The equations selecting the terminal law above site \(J\) are still omitted.

The actual changes from the physical outputs are exactly
\[
 \Delta S_{225}=\lambda_{228} ahx,\qquad
 \Delta S_{226}=-\lambda_{229}(aky+bhx).
\]
First choose \(x\). For every such \(x\) the second changes cover the centered interval of radius at least \(\lambda_{229}(ak-|b|h)\). By Part 5 and the lower guards for the two multipliers, the available radii after recentering at zero exceed
\[
 \begin{aligned}
 3\cdot10^{671}\,58732h-1.44\cdot10^{616}&>4.9\cdot10^{616},\\
 10^{674}(58732 k-11268 h)-5.56\cdot10^{618}&>1.7\cdot10^{619}.
 \end{aligned}
\]
Hence the entire origin-centered rectangle with these last two half-widths occurs even with the physical terminal data through 227 fixed. This strengthens Theorem 177 in its stated information class. No competing law constructed here is asserted to satisfy the infinite orbit selection.

Run python -B finitecheck119.py with python-flint 0.9.0 after replaying the edition 118 calculations. The small script checks the scalar estimates, including the outward interval from the constant row transcript. It does not replace the site computation or prove the analytic branch identification.

## 8. A signed recurrence from infinity for the last pair

Here the positions are prescribed. Fix a jet of the position \(w\) with \(\|w\|_r\le3\) at \(J=2450\). Use \(\epsilon\), the radii \(a_j=rJ/j\), the moving frames \(P_j=P(s_j)\), and the degree-641 chart and error allowances \(W_j=W_J(J/j)^{320}\) of [Orbit118](Orbit118.md). Write
\[
 X_j=P_j^{-1}(x_j-F_{641}(s_j)),\qquad
 l_j=\pi_{<228}X_j,\qquad h_j=X_j-l_j.
\]
The projection keeps precisely degrees zero through 227. The following estimate assumes the exact lower jets \(l_j\) are available at the sites used. It applies to a **terminal computation at a fixed position** and does not assume the stationary position has already been determined.

Let \(\mathcal G_j(X,Y)=0\) be the two normalized site equations with current and delayed physical states \(F_{641}(s_j)+P_j X\) and \(F_{641}(s_{j+1})+P_{j+1}Y\). The sign of the delayed second row is included in \(\mathcal G_j\). Use the exact time, rate, frame and chart jets through 229. Form
\[
 f_j=\mathcal G_j(l_j,l_{j+1}),\qquad
 Q_j=\partial_1\mathcal G_j(l_j,l_{j+1}),\qquad
 V_j=\partial_2\mathcal G_j(l_j,l_{j+1}).
\]
Then \(f_j\) starts at degree 228. Every product of two increments in \((\epsilon^{228})\) vanishes modulo \(\epsilon^{230}\). Therefore the exact high-pair recurrence is
\[
 h_j=z_j+U_j h_{j+1},\qquad
 z_j=-Q_j^{-1}f_j,\qquad U_j=-Q_j^{-1}V_j .
\]
Only the first two slots of each derivative and inverse enter these products. Those slots are unchanged by restoring the true high pair to both states. Hence when estimating the row we can use the transfer at the true states, with its full bound \(1+33/j\) in radius \(a_j\). The lower-state residual itself must be recomputed in the full ring. Extending a previously computed low residual by zero would lose the forcing.

For the constant coefficient the transfer is smaller. At zero mesh \(|s_{j,0}|\le1.02/\sqrt j\) by the .02 relative time ball, since \(u=v\) at zero mesh. Restricting the same estimates in Orbit118 to the constant coefficient drops the terms proportional to \(a_j\). The actual state is still in the reserved tube, and the derivative comparison gives
\[
 \|U_{j,0}\|\le
 \frac{1+(5\cdot1.02^2+1.1\cdot.01)/j}{1-1.1\cdot.04/j}
 \le 1+6/j .
\]
The second inequality follows by multiplication since \(5\cdot1.02^2+.011+.044(1+6/J)<6\).

For a scalar high pair use the norm
\[
 |v|_{j,\theta}=|v_{228}|a_j^{228}+\theta |v_{229}|a_j^{229},\qquad
 0<\theta\le1 ,
\]
and take the maximum for the two components. For a scalar multiplier \(u\), the norm of the product is at most \((|u_0|+\theta a_j|u_1|)|v|_{j,\theta}\), by the two convolution equations. After summing in rows and taking the maximum the transfer gain is at most
\[
 (1-\theta)\|U_{j,0}\|+\theta\|U_j\|_{a_j}
 \le 1+(6+27\theta)/j .
\]
The change from \(j+1\) to \(j\) costs at most \((1+1/j)^{229}\) with the same \(\theta\). Take \(\theta=1/27\), so \(1+7/j\le(1+1/j)^7\).

Writing \(\Phi_{J,j}=U_J\cdots U_{j-1}\), with empty product the identity, gives the exact signed expansion through a cutoff \(m\ge J\),
\[
 h_J=\sum_{j=J}^{m-1}\Phi_{J,j}z_j+\Phi_{J,m}h_m .
\]
The terminal pair has weighted norm at most \(W_m\) because it is a projection of \(X_m\). Return to the ordinary norm only at \(J\). This proves
\[
 \boxed{\displaystyle
 \left\|h_J-\sum_{j=J}^{m-1}\Phi_{J,j}z_j\right\|_r
 \le 27(m/J)^{236} W_m=27W_J(J/m)^{84}.}
\]
The series converges absolutely as well. Indeed \(z_j=h_j-U_jh_{j+1}\) costs at most \(W_j+(1+1/j)^{236}W_{j+1}\le2W_j\) in the weighted norm. Its transported term costs at most \(54 W_J(J/j)^{84}\). The displayed residual bound is stronger than summing these estimated absolute values. For the two physical terminal components multiply the framed remainder by at most three and restore the exact chart and low jets. Errors in any computed lower data, chart slots, time or transfer evaluations must be paid separately.

**A full-jet comparison without supplied lower data.** For two exact cutoff trajectories in the same tubes, the derivative estimate at each site also applies on the segment of delayed inputs used to compare them. The arguments in Orbit118, Parts 3–4, keep the local solves in the tube along that segment. In the common radius \(a_m\) the ratio to the site radius \(a_j\) is \(j/m\). Each positive degree acquires at least one power of that ratio, giving
\[
 \|U_j\|_{a_m}\le(1-j/m)\|U_{j,0}\|+(j/m)\|U_j\|_{a_j}
 \le 1+6/j+27/m.
\]
The same bound after integration controls the difference of the local solves. The product to \(m\) costs at most \((m/J)^6e^{27}\) by \(1+6/j\le(1+1/j)^6\). Start the approximate trajectory at zero framed discrepancy from the exact degree-641 chart at \(m\) and use exact solves down to \(J\). The physical trajectory differs by at most \(W_m\) there. Reembedding the difference in radius \(r\) once at \(J\) costs \((m/J)^{229}\). Thus the full-jet error at \(J\), in the moving frame, is at most \(e^{27}W_J(J/m)^{85}\). This alternative estimate requires recomputing the whole trajectory at order 229.
