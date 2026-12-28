# Theorem 126 under independent reconstruction

I found no counterexample to Theorem 126. Its two original scripts share the same underlying arithmetic. The independent [fresh110.py](../computations/fresh110.py) uses no functions, files, coefficient tables or cached results from either implementation. It works from the two analytic equations and uses the same interval library, python-flint 0.9.0. The [transcript](../computations/fresh110.log) gives
\[
\begin{aligned}
 |\Re c_1-.1060943454443164712792|&<7\cdot10^{-23},\\
 |\Im c_1-.0260907204060988287429|&<7\cdot10^{-23},\\
 \left|-\frac{e^{\pi^2}}{\pi}\Im(-c_1e^{-i\pi\omega}/2)
                   -241.725963176696733517\right|&<10^{-18}.
\end{aligned}
\]
The last number is the scaled amplitude. Its identification with the physical logarithm needs the nonzero-mesh junction of Theorem 127 and the oriented contour in Theorem 125. The interval does not estimate the full coefficient limsup from above.

## Audit of Sections 506–507 and [Horn109.md](Horn109.md)

Line numbers are one-based. The statements in [Return109.tex](../paper/Return109.tex), lines 46–100, summarize these steps. The supplementary argument supplies the inverse neighborhoods, forcing sensitivity and tail treatment.

**7–17.** The two constants in the second row cancel because \((1-r)/(1+r)=\alpha=2\chi/(1+\chi^2)\) for \(r=e^{-4\alpha},\ \chi=\tanh\alpha\). The second column of the critical frame in [Infinity100.md](Infinity100.md) reduces to \((1,\chi-2\alpha)^t\) for the same reason. The exact-gauge substitution in [Identity-review105.md](Identity-review105.md), Part IV, fixes a positive linear center and zero cubic center. Its critical chart obeys the zero-mesh recurrence. The interpolation below proves uniqueness of the critical prefix and of the shift coefficient with precisely those conditions. Replacing the gauge by an arbitrary shift would alter the phase.

For complex \(Y\) in the stated half-plane, \(u\mapsto Y+j+d+\rho_c\log u\) preserves \(\Im u\le-26\) with gain at most \(2/26\). The logarithm has negative imaginary part. For \(z\ge26\), \(z/2-2(\log z+\pi)-.01\) is positive at 26 and increasing. Thus \(|Y+j|\) lies between \(|u|/2\) and \(3|u|/2\), giving the stated two-sided bound for \(r_j=\max(26,|Y+j|/2)\). Adjacent \(r_j\) differ by at most \(1/2\). The continuous segment from \(Y+j+d\) to \(Y+j+1+d\) lies in a common contraction half-plane. The change in \(u\) has modulus at most \(26/24\), so the log difference agrees with the small log of the quotient \(w=u_{j+1}/u_j\). Consequently \(w=1+t^2(1+\rho_c\log w)\) with \(t=s u_j^{-1/2}\), and \(X(t)=-t/\sqrt w\). In particular there is no additional sign from the square root.

**19–29.** The matrix is \(L=C(t)[f'(t),e_f]\). When the delayed input moves only in \(e_f\), the determinant test must use \(B(X(t))e_f\). Both scripts test the adjugate with this shifted column. In [horn109.py](../computations/horn109.py) lines 6–25, the entries H[1], H[3] select the second column, which is constant before application of the delayed Jacobian. With entry modulus below 7 and determinant modulus above 6 the inverse row sums are below \(14/6<3\). The other two numerator bounds give gain below \(1/6\).

On \(|t|\le1/4\) the map defining \(w\) contracts \(|w-1|\le1/8\) with gain at most \(1/7\). Also \(|t/\sqrt w|\le(1/4)\sqrt{8/7}<.27\). The coefficient norms of each component at .27 are below .6, giving derivative cost at most \(60(.6)/.27<134\). After perturbing either input by at most \(1/4\), the width has modulus below 1.85 and the center below .85. The analytic extension \(\sinh(\alpha w)/w=\alpha\int_0^1\cosh(s\alpha w)\,ds\) avoids a division estimate near zero. Substituting these bounds gives residual modulus below \(10^5\), including any equilibrium subtraction. A Jacobian entry costs at most \(4\cdot10^5\), so even a determinant of two product columns costs at most \(2(2\cdot134\cdot4\cdot10^5)^2<10^{21}\). The original program sums through 419. Its residual uses the sharper \(10^5\) bound for the tail in [infinity100.py](../computations/infinity100.py). The fresh program uses \(10^{21}\) for every test but takes more terms. The \(61\) power uses exact low-degree cancellation proved below.

**33–51.** At the current site the base time must be the *delayed* translation. The free error then comprises the chart defect and prescribed row residual. Since \(5|t|\le\sqrt{25/r_j}<1\), replacing the power \(61\) by \(60\) in the bound is safe. On the polydisk in the three variables \(\delta,b_j,b_{j+1}\) with radius .01, the current chart argument stays inside .21 and the delayed one inside .27. The perturbations in state coordinates are less than \(1/4\). After preconditioning by \(L^{-1}\) the nonlinear gain on radius \(10^{-13}\) is bounded by
\[
   (3\cdot10^5/.01)\,3\left[(1-10^{-11})^{-4}-1\right]<.01 .
\]
For \(b=|b_{j+1}|\), the image radius at \(v=b/4+4E_j\) is bounded by \(b/6+3E_j+.01\max(b,v)<v\) unless \(v=0\), in which case the origin is fixed. The local time inverse has derivative \(-2t^{-3}+2\rho_c/t\). Initially \(|t|\ge1/(2\sqrt{r_j})\), and the tiny change with \(r_j^{3/2}|\delta|\le10^{-6}\) keeps the derivative below \(100r_j^{3/2}\). The integrated displacement is below \(10^{-4}\) locally, within the chart overlap.

**53–59.** With the nonlinear term already absorbed, the weighted gain is at most \(1.04/4=.26\). The free weighted sum is bounded by
\[
 4\cdot10^{-25}\,26^{3/2}(25/26)^{30}
                    (108+104/27.5)<10^{-20}.
\]
The central window counts the lattice indices with \(|\Re(Y+j)|\le52\). Two additional first terms and their decreasing integrals bound the tails. Even with forcing and terminal allowance, \(4(2\cdot10^{-18})/(1-.26)\) plus the weighted terminal contribution is below \(2\cdot10^{-17}\). This closes the induction within both tiny radii. Bounding a holomorphic finite return in a fixed scaled terminal polydisk gives a length-independent Lipschitz bound by Cauchy on a smaller polydisk. The factors \(r_j^{3/2}\) are *fixed positive scalars* for this argument. No holomorphy of the norm itself is required. Tails going to zero from the right therefore suffice for convergence and local uniqueness. On the left use absolute summability of the time increments. The same majorant is uniform on compact sets. Uniform decay at negative imaginary infinity follows by splitting the sum at \(|\Re(Y+j)|=|\Im Y|\), giving \(O(|\Im Y|^{-27.5})\). All estimates admit a small enlargement at the real boundary of the strip.

**63–75.** The one-unit shift exchanges characters, hence the sign \(s^l\) in the Fourier expansion. At the lower end \(|e^{-i\pi Y}|\to0\), so it is the negative Fourier exponent that occurs. The sharper coefficient bound \(|c_l|\le 2\cdot10^{-15}e^{27\pi l}\) follows by Cauchy from the same displacement bound. In (4), for \(0<G\le10^{-19}\), the sum of positive Taylor degrees is at most \(2\cdot10^{-15}G/(10^{-18}-G)<10^5G\). When \(G=0\), no division is needed. This estimate compares entire prescribed residual sequences in the specified local branch.

**79–83 and horn109.py 26–92.** Solving for the current pair from the delayed one eliminates the first row using \(w=(2+\chi-G)/(2+\chi-T)\). In the scalar proposal, \(w'=w/(2+\chi-T)\), so the derivative in the denominator has the correct plus sign. The proposed points use dyadic midpoints. Independent evaluation of the residual with both original equations is essential. At both ends \(N\) is even. In the right join only the *delayed* input belongs to the infinite chart. In the left join the *current* input belongs to the translated chart. The inverse log formula at the left is used only to propose a dyadic translation. No rounding in the Newton iteration or in that proposal is treated as an enclosure.

For each tested coordinate, residual \(e\) with \(\Im u<-26\) implies absolute error at most \(e/(1-2/26)<2e\). Every interior point lies within \(10^{-16}\) of the unforced chart. The orbit produced with the prescribed residual lies within \(10^{-12}\) there by (2) and the chart derivative bound. The inverse Jacobian norm is below \((5+2)3=21\). On a state box of radius \(10^{-12}\) the Jacobian changes by less than .001 using the same radius-\(1/4\) Cauchy bound. For example, each of the four second partials per row costs at most \(2\cdot10^5/(.24)^2\) on that box. The integrated Jacobian is invertible on any segment in the box by the Neumann bound. Starting on the right from uniqueness among solutions with tending-to-zero weighted coordinates identifies each proposed point by induction, and then the translated left tail. This step precludes an unintended root selected by a small residual alone.

**85–114 and horn109.py 93–111.** For \(Y=-44i\), \(r_j\ge |j|/2\). The decreasing integral of the resulting power \(-28.5\) gives \(1+N/27.5\) including the first term. The shifted test [shift109.py](../computations/shift109.py) uses \(|Y+j|\ge |j|-1/4\) and a smaller lower endpoint \((N-2)/2\). The central weights and both join weights are bounded by \((N+1)^2\) in the first calculation and \((N+3)^2\) in the second. The half difference of the two signs removes every even frequency. At height \(H\), the loose bound on the odd remainder after multiplication by \(e^{\pi H}\) is \(e^{(81-2H)\pi}/(1-e^{-2(H-27)\pi})\). A horizontal offset \(1/4\) requires the phase \(e^{i\pi/4}\), which is in the shifted script. The \(6.1\cdot10^{-8}\) half-width includes the first midpoint box radius \(5\cdot10^{-8}\) and the analytic error \(10^{-8}\). Both use [Constant103.md](Constant103.md) with a looser position bracket. The real-axis test below checks a new bracket using only qualitative prior branch information.


## Reconstructing the chart independently

The script [fresh110.py](../computations/fresh110.py) has no project imports. Its sign bracket at lines 11–25 uses the unique positive root of \(\tanh(2\alpha)-\alpha=0\), by strict concavity. The endpoint formulas in lines 27–52 use \(w=1+A,\ v=(\chi+2d-T)/w\), \(d=-1\) current and \(d=+1\) delayed. With \(E_\pm=e^{\alpha(T\pm w)}\), write
\[
  g=\tfrac12((1+v)E_++(1-v)E_-),\qquad b=(E_+-E_-)/(2w).
\]
The first row is \((2-d\chi)A+d(1+A)T\). The second row is \(g/\alpha^2\) or \(-rg/\alpha^2\). Its two derivatives use \(g_T=\alpha g-b\) and \(g_A=\alpha((1+v)E_+-(1-v)E_-)/2-vb\). The constants cancel between signs.

**Lines 54–113.** For the formal shift solve \(w=1+\xi^2(1+\rho_c\log w)\) by Newton division with invertible constant. The initial \(1+\xi^2\) has error of order four. Ten Newton updates suffice through every order used. Let \(C,B\) be the two Jacobians at the origin. Odd degrees have matrix \(O=C-B\) and even degrees \(M=C+B\). The nonzero first row of \(O\) is \((2\chi,-2)\). Its kernel contains \((1,\chi)^t\) in both rows. For the second row, divide by \((1+r)\cosh\alpha/\alpha^2\) to reduce the dot product to
\[
 \alpha\chi + (2\chi-2\alpha)(\alpha-\chi)
                    +(\chi-2\alpha)\alpha\chi^2=0,
\]
using \(\alpha=2\chi/(1+\chi^2)\). The determinant of \(M\) is bounded away from zero in the test. Therefore the exact compatibility for an odd-degree residual \(v\) is \(O_{11}v_2-O_{21}v_1=0\).

At odd \(n\), choose a trial \(T_n\), solve the first row for \(A_n\), solve both rows at \(n+1\), then project the defect at \(n+2\). The projected degree-three defect with \(T_1=z\) is \(g z+h z^3\). Indeed degree two is homogeneous quadratic in \(z\) and the cubic shift correction is linear in \(z\), independent of \(\rho_c\). Interpolate at 1 and 2. The test verifies \(h\ne0,\ -g/h>0\), so take the positive square root. At \(n=3\) set \(T_3=0\). The degree-five defect is affine in \(\rho_c\), since it first occurs in the fifth power of \(\xi\) in \(X\). At all further odd \(n\ge5\), two factors of the trial degree cannot contribute through \(n+2\) since \(2n>n+2\). The even intermediate solve preserves this affine dependence. In each case the two endpoint trials give a strictly nonzero slope by interval arithmetic. This proves the claimed unique choice of the critical coefficients.

Inductively, each projected odd equation vanishes by construction at the true enclosed root of the preceding affine or cubic equation. With compatibility guaranteed, the first row sets the remaining component, and the even equations are solved by invertible linear algebra. Hence the defect vanishes exactly through degree 60. Degree 61 is used for the obstruction determining \(T_{59}\), not assumed to vanish as a vector for the truncated chart. Every interval inclusion of zero in this test is only an implementation check.

**Lines 118–157.** Form the two shifted inputs *before* taking the delayed Jacobian. For tangent column \(p\), current fast column \(q\) and delayed fast column \(l\), Cramer's rule uses \(\det(l,q)\) and \(\det(p,l)\). The majorants include degrees 0 through 549, and one \(5\cdot10^{21}(.8)^{550}\) allowance per series. This uses the larger-circle bounds established above. It also recertifies the value \(4\cdot10^{-25}\) in the degree-61 defect and the auxiliary coordinate and nonlinear constants.

## A four-point projection

**Lines 160–226.** Work at height \(H=35.5\), with four distinct real parts \(m/2\), \(0\le m<4\), and character plus at lattice zero. Take \(N=4712\). At each site use a two-dimensional Newton proposal starting at that site's own chart. Evaluate the two-row residual of the final rounded proposal with the actual rounded delayed pair. Both rows must pass at every site. The prior scripts instead eliminate one variable in the proposal. The new translation proposal uses the inverse of the center polynomial alone. Only the direct two-component join inequality validates it.

There are \(4(2N)=37,696\) interior tests, all below \(10^{-106}\), and eight joins below \(10^{-85}\). The same chart neighborhood and contraction prove branch selection. On the two tails \(r_j\ge(|j|-2)/2\), since the largest real offset is \(3/2\). An upper bound on the total residual norm of *each* orbit is, with \(J=N-2\),
\[
 G=10^{-24}(J/2)^{3/2}(50/J)^{30}(1+J/27.5)
             +(N+2)^2(2\cdot10^{-85}+2N\cdot10^{-106})
 <2\cdot10^{-76}.
\]
For the proposed displacements \(d_m\) take
\[
 P=\frac{e^{\pi H}}4(d_0+i d_1-d_2-i d_3).
\]
Only frequencies \(l\equiv1\bmod4\) survive in the corresponding exact sum. The sum after the first frequency is bounded using the sharper estimate for \(|c_l|\) above. Hence
\[
 |c_1-P|\le 10^5 G e^{\pi H}
 +2\cdot10^{-15}\frac{e^{(135-4H)\pi}}{1-e^{-4(H-27)\pi}}
 <10^{-21}.
\]
The script uses the actual interval upper bound, below \(3.4\cdot10^{-23}\), to inflate both coordinates before testing the stated \(7\cdot10^{-23}\) decimal enclosures.

## A separate real-axis branch test

The qualitative inputs here are the identification with the germ at positive infinity in [Infinity100.md](Infinity100.md), the continued regular real pair for arguments at least 2.8 with \(|T|<1.36\), and the real stationary collar and unique simple collision from [Contour100.md](Contour100.md), Parts 2–3. In particular the continued real Jacobian has negative determinant, since it does at infinity and stays invertible on the real regular segment. At the equilibrium this sign also follows from the formula below with \(w=1,T=0\) and \(0<\chi<1\). The earlier compact tiles have center bound \(1.35+10^{-8}\) and a contracting correction, which implies invertibility. We do not reuse any tile data, transport coefficients or derivative calculations from constant103.py. No claim of independently reproving the entire complex continuation is needed.

**Uniqueness at fixed delayed data.** For fixed delayed first component \(G\), elimination gives \(w=(2+\chi-G)/k,\ x=\chi-T,\ k=x+2\). Denote the second scalar residual after this elimination by \(F(T)\), now with the \(1/\alpha^2\) normalization. Define
\[
 H(w)=w\coth(\alpha w)-1/\alpha,\qquad
 \Theta=x^2+w^2-4+2xH(w).
\]
With \(b=e^{\alpha T}\sinh(\alpha w)/w>0\), direct differentiation gives
\[
 F_T=\frac{b}{\alpha k}\Theta,\qquad
 \det \mathcal C' = k F_T .
\]
All quotients use their analytic extensions at zero. As a function of \(k>0\), \(w'=-w/k\) and
\[
 \frac{d^2\Theta}{dk^2}
   =2+\frac{6w^2-8wH'(w)+2xw^2 H''(w)}{k^2}.
\]
One has \(0\le H''\le2\alpha/3\). Indeed for \(t=\alpha|w|\), \(H''=2\alpha(t\coth t-1)/\sinh^2 t\), and \(3(t\cosh t-\sinh t)\le\sinh^3 t\) by differentiating and using \(t\le\sinh t\cosh t\). Thus \(wH'(w)\le2\alpha w^2/3\). On \(|T|\le1.36\), \(x>-.62\) and \(\alpha<.958\), so \(6-(16+4\cdot.62)\alpha/3>0\). This proves strict convexity. The set \(\Theta<0\) is an interval. On it the eliminated residual is strictly decreasing in \(T\), hence there is at most one real root with negative determinant in the whole allowed center range. This eliminates any ambiguity in identifying the enclosed backward solutions with the selected branch.

**Lines 229–281.** At each endpoint near the target stationary argument \(y\), start from \(X=y+100\). Apply (2) of Horn109 on the real right tail with \(r_j=X+j\). The real coordinate satisfies \(u\ge r_j\) even with translations of modulus at most .01, since \(\rho_c\log(r_j)>.01\). The contraction interval and positive real square root supply the same inverse estimates. The real unforced orbit constructed this way agrees with the physical right germ, since its scaled corrections tend to zero and the known analytic solution has discrepancy \(O(X^{-20})\) in the fixed chart. Here a local time inverse costs \(O(X^{3/2})\). The sum of weighted defects is bounded by
\[
 B=X^{3/2}\,4\cdot10^{-25}(25/X)^{30}(1+X/27.5).
\]
The weighted sum of the maxima in (2) is below \(6 B\), the time shift below \(600B\), and the fast shift below \(6B/X^{3/2}\). With \(t'=1/(2\sqrt{X-.01}(X-.01-2))\) a bound for the absolute coordinate derivative, the script uses initial radius \(6B(500t'+2/X^{3/2})+10^{-90}\). The final term covers rounding of the chart proposal.

For a delayed input ball of radius \(e\) and center \(z\), take any proposed current center \(w_0\). Use \(P=\mathcal C'(w_0)^{-1}\), and let \(v\) bound the preconditioned residual at the midpoint pair plus \(e\sup\|P\mathcal B'\|_\infty\) over the delayed box. The test takes new radius \(1.001v\) rounded upward and verifies gain below .0009 on the full current box, using both columns of \(P(\mathcal C'-\mathcal C'(w_0))\). Since \((1-.0009)1.001>1\), the preconditioned correction maps that box into itself and contracts. The verified negative determinant and center bound then identify the solution by the preceding real uniqueness argument. All computations use real balls here. The last delayed radius is below \(10^{-29}\).

**Lines 282–314.** At each argument endpoint, evaluate the stationary residual using a power series of degree two in the remaining current center. Its second derivative exceeds 2 on the interval \(.88\pm.0021\), and the first derivative changes sign between .878 and .882. The approximate center has first derivative below \(10^{-20}\) in modulus. Moving to the actual stationary point changes the value by at most half the square of that derivative by monotonicity and the curvature bound. The test charges the full square and verifies opposite signs, positive on the left. The previous collar uniqueness identifies this zero with \(\omega\). The result is a bracket of radius \(10^{-26}\) about \(1.821343053479276515829064037730827029239002918\). This suffices for the phase and scaled amplitude tests.

The calculation was run with python-flint 0.9.0, using 1,980 bits initially, 800 bits for the frame and 450 bits for the orbit and stationary checks. To reproduce the stand-alone test run

~~~text
python -B fresh110.py
~~~

