# Finite certificate for Theorem 140

This audit addresses [Bounds113.tex](../paper/Bounds113.tex), lines 116–137, [Prefix113.md](Prefix113.md), lines 78–126, and [prefix113.py](../computations/prefix113.py), including its use of [fold105.py](../computations/fold105.py), lines 74–82. Line numbers include blanks. All inequalities here concern exact operations on the jet algebra except where explicitly enclosed by real balls. The input at the infinite end is the uniform **state** error \(P(s_N)e\), with \(\|e\|\le W_N\) and \(\|P(s_N)\|\le3\). Its identification with the selected physical solution and its holomorphic continuation in the position are necessary hypotheses for the finite proof. A pair of large finite truncations cannot replace them.

## Chart, gauge and center factory

**Python 7–20, 73–92.** The coefficients in the finite calculation use the scaled variable \(\varepsilon/r\). The sum norm on each component and maximum row sum for matrices are submultiplicative under truncated products. The series precision check precedes each norm and conversion. The scalar upper endpoints used by the max operations are point values. The min at a paired step may take either of two valid bounds when they overlap. The inverse formula is over a commutative algebra and requires the constant determinant to exclude zero. A midpoint is a new proposal, and requires a separate error check unless the residual of the equations at that very point is checked.

**21–61.** In this instance \(K=14,L=129\). The raw recurrence receives \(N_{\rm raw}=63\) and precision 155, ending at spatial degree \(2N_{\rm raw}+3=129\). The direct cycle receives \(m=82\), with \(Z=t^2=-\varepsilon\). The factor \((-1)^i\) in each even coefficient \(t^{2i}\) is required. The constant of the reversion argument is zero by the critical equation. The strip operation at spatial degree \(i+2k\) discards \(\lfloor (i-1)/2\rfloor+k\) entries. These cancellations need [Identity-review105.md](Identity-review105.md), Part IV. Checking for interval overlap with zero is only a consistency test. The raw \(T[3]\) includes the factor \(\varepsilon\), so dividing the chart numerator \(b\) by \((h/\varepsilon)T[3]\) gives exactly \(\ell_*^2\). The recurrence for the factor of \(s^{i+2k}\) multiplies successively by \((-ib-k+1)/(k(h/\varepsilon))\) as required. At degree 129 the nominal 83 cycle entries leave 19 after stripping 64, sufficient for all 15 entries requested. The cycle and raw sources use the same critical bracket and the branch with positive leading center.

**62–71.** For the exact decimal polynomial \(B^{\rm trial}\) with zero constant define
\[
 y_0=\frac{2}{h}\left(\log(\ell_*/\ell_*(0))+b\log(h/\varepsilon)-B^{\rm trial}\right).
\]
The initial part through degree \(K+1\) precedes the strip by one power. The candidate decimal values are treated as numbers defining the proposal. The gauge formula is Part V of Identity-review105. The factor \(1/2\) matters in the eventual reverse substitution.

**93–111, 138–156.** The Horner loop for the quotient gives \(\sum_{k=0}^K(-hu)^k/(k+1)\). Multiplication by \(u\) is exact modulo \(\varepsilon^{K+1}\). The derivative of the whole time expression is \((1-\sigma/u)/(1+hu)\), giving both the Newton slope and the stated derivative of \(s\). A convenient way to handle the final Newton residual \(\rho\) is to regard the proposed \(u\) as the *exact* large root at input \(y_0+\rho\). It is in the tested contraction ball and \(\|\rho\|<10^{-130}\). The computed slope belongs to that shifted point. At positions within \(1/2\) of the proposal the polynomial has norm below one, by the absolute sum at .23. On a ball of radius \(1/4\) about either position, Cauchy on complex lines bounds both the linear term and the quadratic remainder, with room inside \(10^4\). This covers the position shift in values and slopes. For \(d=0\) and \(d=10^{-50}\), the bound \(10W_N+10^{-120}+10^6d^2\) includes the two frame costs \(3\cdot3\), the shifted input, the tested midpoint losses \(<10^{-125}\), and the quadratic remainder. No differentiation of the tail estimate is needed.

For a change of parameters, keep \(L\) odd for this raw loop and \(N\) even for the pairing loop, or modify those loops. Check the scaled \(h\) bound directly by \(Nr\|h/\varepsilon\|\) before reusing the moving-radius argument. At the old parameters \(2450\cdot2^{-24}\cdot1.001<.00015\). The test using Python's N/50 is exact at 2450, where the result is 49. For other choices use an Arb division. Keep \(K+1\) input decimal lines in consecutive order.

## Transfer and signs

**113–129, 157–171.** Put \(w=1+A\), \(p=\chi-T\), \(g=e^{\alpha T}\cosh(\alpha w)\), \(b=e^{\alpha T}\sinh(\alpha w)/w\) in this part. The symbol \(b\) here is the block function. At \(w=1,T=0\), the undelayed second component is \(\cosh(\alpha)(1-\chi)^2\) and the unweighted delayed one is \(\cosh(\alpha)(1+\chi)^2\). Their ratio is \(e^{-4\alpha}\), including off the critical mesh. Thus the two undivided rows have the equilibrium cancellation used in the code. With \(J=g+(p\pm2)b\),
\[
 J_w=\alpha wb+(p\pm2)(\alpha g-b)/w,\qquad J_T=\alpha J-b .
\]
The first rows have gradients \((2+\chi-T,-w)\) and \((2-\chi+T,w)\). In the residual \(C-\operatorname{diag}(-1,1)D\) the delayed first row adds. Hence the transfer \(U=P_f^{-1}C'^{-1}\operatorname{diag}(-1,1)D'P_f\) has the sign implemented at line 164. Each proposed current pair is dyadic after the two midpoint operations in prev. The Newton exit test has no certification role. The residual at that point is evaluated on the original pair of equations. The new slope is obtained with the same sign pattern, then recentered. Its recentering cost is assessed in state units, before applying \(P_f^{-1}\). The initial seed already has norm below one before perturbation, by the .23 test.

**172–184.** This supplies details of the self-map even when the constant term in the error budget matters. Write
\[
 a=10^{-119},\quad u=v+d,\quad E=a+10^{19}u^2,\qquad
 e_i=U_i e_{i+1}+\eta .
\]
For fixed incoming remainder \(\|e_{i+1}\|\le v\), iterate in \(\eta\) on \(\|\eta\|\le 2E\). Both \(v\) and \(d\) are at most \(10^{-30}\), by induction and the tested one-step bounds. With \(\|U_i\|\le1000\), \(\|P_f\|\le3\) and each slope norm below 2, the physical perturbation in either argument has norm at most
\[
 2d+3000v+6E\le4000u+6a .
\]
This bound includes the additive floor even for tiny \(u\). The state disks \(\|w\|\le3.1,\|T\|\le2.1\) hold. The rate and hyperbolic tangent have norms below 1 and .8 respectively by the critical bracket, the measured variation below \(2r\) and the exponential formula. For example the perturbation of \(e^{2\alpha}\) from its critical value is \(<2\cdot10^{-6}\), and inversion of \(1+e^{2\alpha}\) is regular. The factor \(e^{-4\alpha}\) has norm below .03. The integral for \(b\) removes any apparent division singularity. The norms of all partials of \(g,b\) through order two are below \(e^{5.2}<190\). Each second partial of \(J\) is bounded by \(190(1+4.9+2)\), allowing summed Hessian bounds \(10^4\) per block.

The center residual costs at most \(3000\cdot10^{-125}\) after preconditioning. The discrepancy of the recentered slope costs at most \(3\cdot10^{-125}d\). The two nonlinear terms together, even dropping the Taylor factor \(1/2\), cost at most
\[
 3000\cdot 2\cdot10^4(4000u+6a)^2
 \le 1.92\cdot10^{15}u^2+4.32\cdot10^9a^2.
\]
These costs sum to less than \(E\). The iteration derivative has norm at most \(3000\cdot10^4\cdot3(4000u+6a)<1/2\), since only the current block varies with \(\eta\). This proves the claimed inclusion and uniqueness, without needing \(2E\le u\). The same proof applies to a smaller additive floor when the preconditioned equation and recentering errors still fit it.

The first index is odd. There the stored incoming radius is for site \(i+1\). At the next even index \(i-1\) it is exactly the two-sites-ahead radius. Substitution of the preceding affine formula gives error \(\|U_{i-1}U_i\|v+2\|U_{i-1}\|E_i+2E_{i-1}\). The second remainder uses an incoming bound already established for the odd site. Taking the smaller bound here is legitimate. The coefficient balls enclose the product *before* taking any row sum. Regrouping the same perturbations as independent norms earlier would generally lose this advantage.

The center and negative determinant margins at the proposed constant roots are safe under the state perturbations above. Even bounding first and second derivatives by \(10^4\), the resulting change to the determinant is below \(10^{-15}\). The branch criterion in [InspectHorn110.md](InspectHorn110.md) applies to the real constant term at each regular delayed site, since its argument is above 2.8. In that criterion \(6-(16+4\cdot .62)\alpha/3>0\) still holds at .958, so the strict convexity test has the required sign. The complex neighborhood is obtained by unique local continuation. Determinant signs apply only on the real axis.

## The last two equations

**130–137, 185–200.** Eliminate the first equation at the fold by \(v=2+\chi-T,\ w=(2+\chi-G)/v\). Here \(G,F\) are the two delayed quantities. Write \(Z=g+(p-2)b-F,\ H_0=\alpha g-b,\ Q=p^2+w^2-4\). The derivative in \(T\) after elimination is \(D_0/v\), since \(w_T=w/v\) and
\[
 D_0=vZ_T|_w+w Z_w=2p H_0+\alpha b Q.
\]
The two partial derivatives needed in the code are
\[
 (D_0)_w=2p(\alpha^2 wb-H_0/w)+\alpha(H_0Q/w+2wb),\qquad
 (D_0)_T|_w=-2H_0+2p\alpha H_0+\alpha^2 bQ-2p\alpha b.
\]
The additional term \((D_0)_w w/v\) in line 136 supplies the derivative along the eliminated width. In the other column the signs come from \(w_G=-1/v\) and \(Z_F=-1\). Thus the proposed Jacobian \(M\) is the derivative of the **affine input model** with the delayed state \(x_1+\dot x_1 z\). The bound \(H\) on line 198 includes both delayed components, omitting neither the factor \(e^{-4\alpha}\) nor the dependence through \(w\). The position slope uncertainty belongs in the propagated remainder. No exact derivative of the infinite orbit is being presumed.

Here are explicit constants for the fold error. Use the product maximum norm in the delayed state and the current center, measured from their proposals. On the radius \(10^{-7}\) ball, \(v^{-1}\) has norm below 2 by the geometric series about the measured inverse. The first delayed component changes by at most \(8\cdot10^{-7}\), as its two first derivatives have total norm at most \(2+.8+2.1+3.1\). From the proposed width bound 2.1 the change in the eliminated width is at most \(2(8+2.1)10^{-7}\). Thus \(\|w\|<2.2\), \(\|T\|<1.1\), and \(\|p\|<1.9\). The exponential integral bounds for the current \(g,b\) are now below 28. The delayed argument still uses 190 before the small exponential prefactor. The displayed formulas give an upper bound \(10^4\) for both residuals. Cauchy on a complex line of radius \(10^{-7}\) therefore bounds the nonlinear Taylor remainder at displacement \(q\le10^{-8}\) by \(10^{20}q^2\). This use of Cauchy is valid in all jet directions, including those with nonzero constant term.

Let \(R(\delta)\) be the true eliminated pair and \(R_0=(f,D)\) the residual at the proposed data, with \(\delta=(z,\Delta T)\). Set
\[
 E(\delta)=R(\delta)-R_0-M\delta.
\]
If the frame error at site one is bounded by \(e_d\) for \(\|\delta\|\le d\), the last calculation gives
\[
 \sup_{\|\delta\|\le d}\|E(\delta)\|\le
 Q_d:=3\|H\|e_d+10^{20}(2d+3e_d)^2.
\]
At \(d=0\) this gives the center bound \(Q_0\). With the original \(e_d<10^{-63}, e_0<10^{-101}, d=10^{-50}, \|H\|<1000\) we have \(Q_d<10^{-58}, Q_0<3.1\cdot10^{-98}\). The center residual itself is below \(4\cdot10^{-98}\). The derivative of the affine defect is bounded by \(2Q_d/d\) on the half ball, by Cauchy in arbitrary unit directions. Uniform convergence of the tail on that position neighborhood and the finite local contractions give the needed holomorphy. Consequently \(-M^{-1}(R_0+E(\delta))\) contracts with gain below \(2\cdot10^{-7}\), maps the half ball into itself, and has a unique fixed point with norm below \(10^{-96}\). The constant-term tests on \(y_0,T\) leave strict room inside the collar \(|y-233/128|<3/256,\ |T-.88|<.05\) of [Contour100.md](Contour100.md). In particular the solution is the selected stationary collision. Higher jet coefficients are unique by the invertible stationary pair.

**201–212.** The position correction enters with multiplier \(-h/2\), whose stripped norm is below .5005. Extracting the \((n-1)\)-st coefficient of the stripped error thus justifies \(10^{-96}r^{1-n}\), with slack. The procedure tests signs before output formatting. The last opposite sign at 15 proves only \(N_{\rm alt}\ge16\). Pairwise strict alternation from 15 onward would propagate that phase forever, contradicting the eventual law.

## Supplementary stress checks

An instrumented replay at the unchanged \(N,K,L,r\) tested at every step that the proposed current jet is its own midpoint, both \(2E_i\le v+d\) tests hold, and
\[
 \|C'\dot t-\operatorname{diag}(-1,1)D'\dot x\|<10^{-125},\qquad
 \|C'P_f U-\operatorname{diag}(-1,1)D'P_f\|<10^{-125}.
\]
Here \(\dot t\) is the computed slope before recentering. The expanded formula \(D_0=2pH_0+\alpha b Q\) agreed with the directly differentiated expression to the same tolerance. The computed bounds were \(e_0<9.15\cdot10^{-103},e_d<2.64\cdot10^{-66},\|R_0\|<6.82\cdot10^{-107},\|M^{-1}\|<7.88,\|H\|<6.90\). Printing the final lower and upper endpoints separately gave \(17{,}800{,}651<B_{15}<18{,}080{,}620\), still using the original \(10^{-96}\) error allowance. These extra diagnostics reuse the original implementation and require no changes to the published tolerances.

## A sharper way to transfer high orders

For any rerun with the same regularity tests, let \(\kappa=\|M^{-1}\|\) and \(g=2\kappa Q_d/d<1\). If \(b_*=\kappa(\|R_0\|+Q_0)/(1-g)<d/2\), the solution satisfies \(\|\delta\|\le b_*\). Subtract the explicitly computable first correction \(-M^{-1}R_0\). The **plus** sign in the regular series is then required. The norm error in the stripped expression
\[
 \frac{B-B^{\rm trial}}{\varepsilon}
 -\frac{h}{2\varepsilon}[M^{-1}R_0]_1
\]
is at most
\[
 .5005\,\kappa\min\{Q_d,\ Q_0+2Q_d b_*/d\}.
\]
This follows by substituting the exact fixed point and bounding \(E(\delta)\) either uniformly or by integration from the center. The measured center no longer has to be as accurate as the final coefficient.

For example, the **sufficient input conditions** \(d=10^{-100},e_0<10^{-168},e_d<10^{-162},\kappa<10,\|H\|<1000,\|R_0\|<10^{-104}\) imply \(Q_0<4\cdot10^{-165},Q_d<4\cdot10^{-159},g<8\cdot10^{-58},b_*<1.1\cdot10^{-103}\). The stripped error is below \(5\cdot10^{-161}\). These conditions illustrate the sharper estimate and must be verified afresh at any enlarged jet degree. The chart, the moving-radius tail and the powers in the finite computation must all reach that degree before this transfer can be used.
