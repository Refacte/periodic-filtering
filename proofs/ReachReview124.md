# Auditing the scalar disk, propagated residual and recovery limit

[Theorem 223](../paper/Reach123.tex) · [Theorem 229](../paper/Center123.tex) · [New independent calculations](../computations/reachcheck124.py) · [Output](../computations/reachcheck124.log) · [Previous disk argument](JetReview123.md) · [Midpoint discussion](Center123.md)

The analytical argument in 223 survives the checks below. Section 687 in the proof of 229 needs a small frame clarification. The inverse used in [larger119](../computations/larger119.py) was computed with a dyadic constant frame. Rechecking at this very frame gives ample slack. The additional center assumption in 229 is independent of the frame check.

At the end I propose and prove a stronger conditional accuracy statement through **order 264**. It needs substantially tighter node enclosures. The calculation does not use the assumed availability of those observations to infer any physical coefficient sign.

The line numbers below refer to the unchanged edition 123 inputs. The new script reruns the specific numerical inequalities, independent of the two edition 123 checkers, using the earlier verified chart data, the held polynomials and the earlier analytical estimates. It reuses the Banach ball derivative formulas in [local118](../computations/local118.py). It assumes the previous chart and selected-branch results. Run python -B reachcheck124.py in this directory with python-flint 0.9.0 and assertions enabled.

## 1. Theorem 223

**Lines 4–14.** Use \(r=2^{-12}\), \(R=2r,\ r_1=\gamma r,\ \gamma=1.033\), \(J=2450,\ M=21000\). The domain is a disk in \(w=\epsilon/r\) for the stripped finite correction \(P\). The physical solution enters by its selected finite jets. Extending the scalar finite correction to \(|w|>1\) does not require the convergence of the physical Taylor series on that disk.

**Lines 17–21.** The largest \(t=(j+32)r_1/(1-r_1)\) is below \(5.306<2\pi\). On the ball \(|v-j|\le32\) the logarithm is defined by its value at zero mesh, using the analytic logarithm of the exponential quotient. The expression
\[
 3+2\left\{\log M-\log(1-32/J)+t_M/2-\log\frac{\sin(t_M/2)}{t_M/2}\right\}
\]
is below 31.69945. This is close to the printed 31.70. It uses the coefficient sum of Section 621. The contraction bound uses \(d\log(vE(-hv))/dv=1/(vE(hv))\). The shift of the position is fixed during this calculation.

**Lines 22–39.** The two candidate squared denominators have ratio \(e^{2x}\). On the circle \(x^2+y^2=t^2\), the derivative of the smaller one is \(2e^{-x}(\cos y-e^{-x}-x\sin(y)/y)\), with its continuous value at zero sine argument. For \(0\le y\le\pi\), use \(\sin y-y\cos y\ge0\), then \((1-x)\sin(y)/y\le e^{-x}\), splitting the cases \(x\le1\) and \(x>1\). This arc always runs up to \(x=t\). For \(\pi<y\le t_M\), complete the square in \(e^{-x}\) after replacing \(\cos y\) by \(\cos t_M\). This gives the modulus bound \(-\sin t_M>.82\). Apply the maximum principle to \(1/E\), which is holomorphic across zero. Both functions \(t/(j-32)\) and \(1/(1-e^{-t})\) decrease. Checking the ends \(J,M\) gives the two spatial radii .0236 and .0176. The gain is below .0012, giving the unique holomorphic large time in the ball. No assertion about the principal argument of \(e^{hv}-1\) on the entire disk is required.

**Lines 44–52.** The weaker estimate \(1.24r_1\) would not fit the rate disk of radius .00031. The direct rate series with tail at .01 gives a bound below .00030986. The nonconstant spatial mesh cost through degree 269 uses the 63 recorded slots and adds the tail from .007. On the .024 spatial disk the cost is below \(.02r_1\) per component. The spatial terms beyond degree 269 cost less than \(.22(.024/.040)^{270}\). The critical truncation beyond degree 60 costs at most \((.024/.23)^{61}\). Together these are below \(10^{-40}/J\).

Using [Sections 592–593](../paper/Research118.tex) and [Section 626](../paper/Descent120.tex), hold the current argument fixed in both rate derivatives. In the shift equation the disk \(|w-1|\le2.02/J\) has gain below \(4.1/J\). Its square-root substitution stays in .024. The variation of the shifted argument costs at most \(.013r_1+.0001/J\). Take the critical signed derivative of the transfer first, then estimate the two remaining charges \(L_\alpha,L_s\). This gives \((.48d+1.1(L_\alpha+L_s))/.99<1.75r_1+.05/J\) with \(d=.00031\). The product majorant is \(<3.690\cdot10^{14}\). These estimates retain the same independent position in the terminal and delayed states.

**Lines 53–56.** The homotopy starts at the degree-641 chart. Only the endpoint charge gets the improved argument .0176. The intermediate defects retain \(.024/.038\). The bound before the terminal frame conversion is
\[
 3G\left\{.6(.0176/.026)^{642}+2(M-J)\,2\cdot10^5(.024/.038)^{642}\right\}<10^{-82}.
\]
Each partial product is bounded by the full positive majorant. This strict bound gives continuation by the same first-exit argument as in Section 627. The terminal comparison includes three times the sum of this bound, \(.22(.0236/.040)^{270}\) and the mesh tail. It is below \(8.905\cdot10^{-63}\). The regular and fold rate change costs less than \(10^{-88}\) by Cauchy on the extra .001 rate disk of [Section 643](../paper/Newton121.tex).

**Lines 58–73.** The scalar evaluation of the inverse is a right inverse estimate with the full product tail bounded at \(R\). The defect bound in [Section 641](../paper/Transfer121.tex) remains below \(10^{-9}\) and the stripped correction debit remains below eight after the replacement \(2^{-229}\mapsto (\gamma/2)^{230}/(1-\gamma/2)\). Check the preconditioner order. In the quotient the inverse of \(Q_i=P^{-1}C_i^{-1}\) is \(C_iP\), so \([U_i]=[C_iP[Q_i U_i]]\). The sum norm of the two-row derivative times the constant frame is below 3000 by the integral estimates, including the frame cost three. The first part of the high residual is a product of two finite polynomials, with total omitted degree at least 230. This gives the factor \((\gamma/2)^{230}\) once. The second is \(Q_i(U_i-[U_i])\). Here use the held state bounds at \(4r\) and the retained rate variation below .002 on that disk. The two-sided exponential integral representation is entire at zero width. Thus the raw residual has a sufficiently large disk even though the inverse is controlled only at \(R\). The bound in line 70 is below \(10^{-96}\).

**Lines 78–92.** The ordinary row input comes from [transwide118](../computations/transwide118.log) with the same held dyadics and retained rate. Its norm through 229 is below \(2\cdot10^{-68}\) at \(r\). Paying nine for possible frame changes is safe. The terminal and fold slots use the estimate from Section 643. The degrees gain at most \(\gamma^{229}\). The three new residual bounds in order are below \(3.050\cdot10^{-64}\), \(1.571\cdot10^{-62}\) and \(2.105\cdot10^{-60}\) if one keeps the actual computed comparison and tails instead of rounding them separately. Using the paper's rounded prices also suffices, as checked in [jetcheck123](../computations/jetcheck123.py). The inverse times the largest cost is below \(10^{-37}\). The defect controls the Jacobian on the ball of radius \(10^{-36}\). This supplies the common contraction, uniqueness on the overlap and continuation of the selected branch. The stripped estimate with unrounded prices is \(<2.489\cdot10^{-56}\).

**Lines 94–105.** The alias argument alone uses the enlarged disk. For the physical comparison restore the moving norms \(a_j=rJ/j\). At these radii the independent derivative comparison uses \(d=1.24a_j\) inside .00031. After multiplication by \(j\), the linear state and shift costs are bounded by their values at \(J\), and the quadratic charge decreases. The reserve in the state bounds covers the original shrinking error tubes. For two trajectories at the same position, integration on their common segment preserves the signed linear rate term. Reembedding a degree-\(K\) delayed jet costs \((1+1/j)^K\) in addition to the factor \(1+5/j\). Bernoulli therefore gives a product at most \((M/J)^{K+5}\). The old homogeneous exponent 33 remains sufficient beyond \(M\), since \(K+33-320\le -32\) for \(K\le255\).

**Lines 107–116.** Use slot \(k=n-1\). The \(\ell\)-th alias pays \(a^{429\ell}\gamma^{-k-429\ell}\) for \(a=4096(6381510)10^{-12}\), while rectangular coordinate error pays at most \(4/\pi\) by Section 668. In the remote residual only, Section 667 permits 1.156. The independent calculation checks every slot 228 to 255. At slot 255 the cutoff costs \(<3.0\cdot10^{-20}\), the alias \(<.000143394\), and the coordinate price \(<.000031105\). This proves the stated conditional accuracy. It does not validate the stronger observations.

## 2. Theorem 229, analytical part

**Lines 4–12.** For the small disk \(w_*=2^{-17}\), the series bound from [Section 655](../paper/Lift122.tex) gives \(|s_i|^2\le1.10/(i-32)\), using \(1/(2-E(b_M))<1.10\). Apply the rate surcharge at \(w_*\). Each raw regular perturbation generated at \(j\) passes through its own current inverse exactly once, then through the factors with indices \(J\) to \(j-1\). The terminal perturbation passes through every factor. In the new check, start with terminal values 0 and 1 and descend using the maps \(x\mapsto1+L_i x\) and \(x\mapsto L_i x\), respectively. Ceiling division after scaling by \(10^{60}\) gives
\[
 \sum_{j=J}^{M-1}G_j\le2788296.4418229,\qquad G_M\le559.9209321 .
\]
The empty product at \(J\) contributes one to the first expression. Including \(G_M\) in it would charge a second source at the terminal site.

**Lines 13–21.** Along the previously validated homotopy at the same proposed position, the current inverse bound is \(1.1/(1-1.1(28w_*+.04/J))<1.11\). This uses \(J\) as the lower limit of the fixed-radius comparison, including the state and shift reserves. The input of [fast122](../computations/fast122.py) consists of raw equation errors, so the second coordinate still requires the separate \(1/|\alpha|^2<1.11\). The two factors cannot be identified. At the last site there is only the factor four for conversion of the physical state to the moving frame. The motion of the position enters later through the full averaged stationary derivative.

**Lines 21–27, a small omission.** The constant frame written in [Center123](Center123.md) has analytic second-row entries \(c=\tanh\alpha_c,\ c-2\alpha_c\). Both [larger119](../computations/larger119.py) and [transwide118](../computations/transwide118.py) use 340-bit midpoints of the corresponding expressions. These are the actual frame entries under which the output rows were certified. In the new check both calculations give exactly the same dyadics. The matrix difference from the analytic frame costs below \(10^{-98}\). The following direct calculation uses the actual rounded frame \(\widehat P\).

Write \(P_0+sP_1\) for the spatial frame of [infinity100](../computations/infinity100.py). I reconstructed the two matrices by differentiating \(e^{aT}(\cosh(aw)+(c\pm2-T)\sinh(aw)/w)\) at \((w,T)=(1,0)\) in the direction of the first spatial coefficients of the verified chart. For \(v=c\pm2,\ z=a\cosh a-\sinh a\), the derivatives needed are
\[
 f_{ww}=a^2\cosh a+v(a^2\sinh a-2z),\quad
 f_{wT}=a f_w-z,\quad
 f_{TT}=a^2(\cosh a+v\sinh a)-2a\sinh a.
\]
Let \(C\) be the constant current normalized matrix, \(C_1,D_1\) the two linear matrix terms before the delayed argument's substitution, and \(d=e^{-4a}\). The two entries of the first row of \(P_0^{-1}P_1\) are the first components of
\[
 -(CP_0)^{-1}(D_1+\lambda C_1)P_0e_i/(1+\lambda),
 \quad (i,\lambda)=(1,1),(2,d).
\]
The second row vanishes. This is the cancellation defining the tilted frame. With the exact dyadic finite frame the converted norm
\[
 \|\widehat P^{-1}P_0\|+.024\|\widehat P^{-1}P_1\|<1.361197
\]
is still safely below 1.4.

**Lines 29–41.** Use the direct conversion only once after summing the propagated prices. The ordinary rows and fold prices are unchanged. [The fold formula](../computations/prefix114.py) uses the two raw rows \(f-F,(2+c-T)f_T+w f_w\). The eightfold debit in Section 641 uses the maximum over all three groups. The checker obtains a stripped discrepancy below \(7.626\cdot10^{-1119}\), or below \(8\cdot10^{-1119}\) with the rounded factors in Section 687.

**Lines 46–85.** The comparison so far controls the difference from the exact value at the mathematical proposal. It gives no automatic bound at the level of the displayed decimal centers. If their errors are bounded by \(10^{-1121}\) per component, their addition to the previous price fits \(8.01\cdot10^{-1119}\). Section 667 covers the cutoff through the next inconclusive slot \(k=250\). A least onset from 231 through 251 would automatically extend backwards to 230 when orders 230–250 are positive, while failure at 229 precludes an earlier onset. The arithmetic premise and actual sign reconstruction are a separate part of the audit.

**Lines 88–127.** The subscripts in the new anchor table are \(m=n-2\). Starting from 246 and 247 consumes the observations through \(n=249\). The new parity test begins at \(m=248\), corresponding to \(n=250\). A positive observation at 250 therefore overlaps the test. Neither that overlap nor the nineteen finite differences imply the required bound on every remaining difference.

## 3. A proposed stronger result for the same 429 sites

**Claim under the premises of Section 659.** The stripped finite correction extends to the closed disk of radius \(\gamma=1.102\) in \(w\) with modulus \(<1.45\cdot10^{-56}\). If each coordinate of each observation on the original small circle has error \(\le1.02\cdot10^{-1180}\), the reconstruction in Theorem 223 has error below .00029 simultaneously for \(229\le n\le264\). Replacing 1180 by 1181 makes the bound .00016. These precisions are absolute accuracy requirements on observations. Neither follows from working at that many decimal digits.

In the comparison class of real-coefficient functions bounded by \(2\cdot10^{-56}\) on this enlarged disk, 1180 is the least integer \(p\) at coordinate error \(1.02\cdot10^{-p}\) for tolerance .00054 over this window. Even exact observations cannot guarantee tolerance .00054 at order 265. The lower statements permit exact observations at the four larger sites and knowledge of all preceding Taylor coefficients of the particular target in the lower test. The comparison functions need not solve the physical problem.

### 3.1 Enlarging the scalar return

Set \(r_2=\gamma r\) with this new \(\gamma\). Use the 63 retained parameter slots as before. The true rate increment is below .00034 and \(|\sigma|<1.89\), including the omitted series with bound \(2(r_2/.01)^{63}/(1-r_2/.01)\) per parameter. The sharper bound on \(\sigma\) in the estimate of Section 676 gives displacement \(<31.385\). We have \(\pi<t_M<2\pi,\ -\sin t_M>.583\). The same two-arc comparison now gives
\[
 |s_j|<.02382,\qquad |s_M|<.02152 .
\]
The first bound is uniform. It uses the decreasing quantity
\[
 \frac{t_j}{j-32}\max\{(1-e^{-t_j})^{-1},1/.583\}.
\]
The time and its shifted version agree on the overlapping smaller disk and therefore throughout by holomorphic uniqueness.

Use .0239 for the current argument. The new disk for the shift variable is \(|w-1|\le2.1/J\) with gain \(4.25/J\). Here temporarily \(w\) denotes the shift variable of Section 592. To check these bounds let \(y=2.1/J,\ h_0=r_2/(1-r_2), D_0=(1-2\log(1-y))/(1-2h_0)\). The displacement and gain are bounded, respectively, by
\[
 (.0239^2+h_0)D_0e^{D_0 h_0},\qquad
 (.0239^2+h_0)\frac{2e^{D_0 h_0}}{(1-y)(1-2h_0)}.
\]
The delayed spatial argument stays in .024. Comparing with the critical shift at the same input, using the argument in [Orbit118](Orbit118.md), the two parts of the bound on \(|w_h-w_0|\) are
\[
 \frac{D_0e^{D_0 h_0}+4(.0239)^2}{(1-r_2)(1-4.25/J)}r_2,
 \qquad \frac{4(.0239)^2 y}{(1-y)(1-4.25/J)}.
\]
These are at most \(1.02r_2,12/J^2\). The spatial shift charge \(.013r_2+.0001/J\) follows by the square-root derivative. The same nonconstant chart bound \(.02r_2\) holds from the direct series and geometric remainder. For the larger rate disk, the new check re-evaluates all six partial derivative bounds in [Orbit118](Orbit118.md) with .00034 in place of .00031. The original critical and .05 rate derivative estimates are unchanged. The inverse perturbation is bounded by \(1.1(20.9(.00034)+22.5(.02r_2+.001/J))<.01\). Inserting the new data in Section 626 gives the same surcharge \(1.75r_2+.05/J\). Thus
\[
 G=(1+2.4(.0239)^2+1.75r_2+.05/J)^{M-J}<9.73\cdot10^{14}.
\]

The endpoint difference between spatial degrees 641 and 2001 can now be split at **degree 951**. These are restrictions of the same finite coefficient identities. The intermediate disk has spatial radius .032 and mesh radius .006 with norm below .149 from [wide118](../computations/wide118.log). The degree-2001 disk has radii .026 and .003 with norm below .131 by Section 605. After the mesh geometric sums the respective allowances are .175 and .15. Consequently the physical homotopy bound is
\[
 H=3G\left\{.7(.02152/.032)^{642}+.6(.02152/.026)^{952}
   +2(M-J)\,2\cdot10^5(.024/.038)^{642}\right\}
    <1.2\cdot10^{-63}.
\]
As in Section 627, the homotopy starts on the degree-641 trajectory. Intermediate normalized residuals use the independent .038 spatial disk with shift variation below .01, so their spatial inputs remain in .040 and the same charge applies. The bound prevents exit on every subinterval. The terminal comparison to the degree-269 reference in the finite frame is
\[
 c_J=3\left\{H+.22(.02382/.040)^{270}
 +\frac{.207(r_2/.007)^{63}}{1-r_2/.007}\right\}<1.2\cdot10^{-61}.
\]
Write \(c_\alpha\) for the change in the other rows from the omitted rate. On the extra .001 disk Section 643 gives \(c_\alpha<10^{-86}\).

### 3.2 Keeping the residuals small

Applying the factor \(\gamma^{229}\) indiscriminately would spend too much here. Instead, for a degree-229 polynomial \(U\) in the mesh, let \(N_U(t)\) denote its absolute coefficient sum at radius \(t\), with maximum over rows. By Hölder, for \(p=\log\gamma/\log 2\),
\[
 N_U(r_2)\le N_U(r)^{1-p}N_U(2r)^p.
\]
The polynomial in this comparison must be the same at both radii. The script checks equality of the dyadic finite frames. The held states use identical 340-bit coefficient midpoints multiplied only by powers of two at the original two radii. The regular preconditioner is the unique quotient inverse at the same retained parameters and held states. The time for the reference chart at \(J\) is the exact selected time in both cases. The two center corrections for approximating that time have already been charged in Sections 640 and 643.

Using the residual outputs in [transwide118](../computations/transwide118.log) and [larger119](../computations/larger119.log), upper bounds for the low ordinary slots at the two radii are \(1.8\cdot10^{-67}\) and \(1.2\cdot10^{-49}\). The factor nine on the former may be retained. For the low terminal slots we use \(4\cdot10^{-66}\) and \(3.5\cdot10^{-48}\). For the fold slots use the direct \(4\cdot10^{-80}\) at the larger radius.

For the high ordinary residual use the argument of Section 677 with the new \(\gamma\), retaining the preconditioner at \(R\). For the high terminal residual use only the reference equation at the trial state. Its time at \(J\) extends to \(3r\). Indeed on \(|v-J|\le32\) the same displacement estimate is below 32, \(t_J<\pi\), and the spatial bound is below .034. The held position has norm below two even at \(4r\). The retained degree-269 chart at \(3r\) has norm at most \(.207/(1-3r/.007)<.24\) on .034. The norm of the terminal reference residual on \(3r\) therefore costs below ten. For the raw fold equations at zero use \(4r\). Both held state coordinates and the fold center have norm below 1.01. The retained rate varies by less than .002, so \(\Re c>.72,\ |c|<.8\) for \(c=\tanh\alpha\). The denominator of the eliminated width has modulus above 1.71, and the width has modulus below 5.2. The same integral estimates as in Section 643 give \(10^6\) on these rows. Neither argument extends the full stationary map to \(3r\) or \(4r\).

For \(I(x,y)=x^{1-p}y^p\) we thus have
\[
\begin{aligned}
 d_O&=I(1.8\cdot10^{-67},1.2\cdot10^{-49})+c_\alpha\\
 &\quad+3000\left\{3000(3.5\cdot10^{-48})(\gamma/2)^{230}
 +1000\frac{(\gamma/4)^{230}}{1-\gamma/4}\right\},\\
 d_J&=I(4\cdot10^{-66},3.5\cdot10^{-48})+c_J+
 10\frac{(\gamma/3)^{230}}{1-\gamma/3},\\
 d_F&=4\cdot10^{-80}+c_\alpha+10^6\frac{(\gamma/4)^{230}}{1-\gamma/4}.
\end{aligned}
\]
The respective prices are below \(5.7\cdot10^{-65},1.3\cdot10^{-61},5\cdot10^{-80}\). For the defect, the original reference disk \(R\) suffices. Use \((\gamma/2)^{230}/(1-\gamma/2)\) for the product tail and \(10^{-60}\) for the map change on the .001 state ball. Both the \(10^{-9}\) defect test and the eightfold correction hold. The same frozen contraction is valid, and the solution is the analytic continuation of the previous one by uniqueness. The projected estimate of Section 641 evaluated before rounding the three prices up to the displayed bounds gives
\[
 |P|<1.437\cdot10^{-56}<1.45\cdot10^{-56}
 \qquad (|w|\le1.102).
\]

### 3.3 Tightening the distant comparison

Return to \(a_j=rJ/j\) at the original \(r\) and let \(K\le263\). The original spatial tube survives since \(320-K-33\ge24\) and \(K+1<312\). At \(j\ge M\), use the smaller relative time ball \(\delta=.0012\) in Section 667. For \(u=(1+\delta)2450/(4\cdot4095)\), \(C=\sqrt{u/\tan u}\) the self-map displacement is below \(\delta M\) at \(M\) and grows with derivative \(2/j<\delta\). The time gain is below .001 and \((2-C+u/C)/\sqrt{1-\delta}<1.155\). Hence \(\|s_j\|\le1.155/\sqrt j\).

For the degree-2001 chart use an independent residual disk of radius \(b=.02598\). At \(j\ge M\) the mesh radius is at most \(rJ/M\). The shift displacement is below .001 with gain below .002 on the .001 disk about one, by the same two shift estimates as in Part 3.1. This gives \(b/\sqrt{.999}<.026\). The chart coefficient sum here is below \(.131/(1-a_M/.003)<.14\). The normalized rows have norm below 100 by the exponential integral bounds of [Orbit118](Orbit118.md), even with the older .22 state bound. Their spatial coefficients vanish through degree 2001. At the actual argument the spatial ratio is below .31. Thus, writing
\[
 q_j=(1.155/(b\sqrt j))^{2002},
\]
the residual is bounded by \(100q_j/(1-.31)\) in the mesh algebra. This uses Cauchy in the independent spatial variable before substituting the mesh jet.

Let \(D_j\) be the discrepancy in the moving frame from the degree-2001 chart. The transfer to this chart still satisfies Section 605, since both the actual current and delayed arguments lie in the same state comparison regions. In particular the discrepancy beyond spatial degree 641 is bounded by \(.22(.61\sqrt{M/j})^{642}\) at either argument. The earlier spatial tube and this last estimate give \(D_j=O_M(j^{-320})\). Hence, with \(W_j=2j q_j\),
\[
 D_j\le(1+33/j)(1+1/j)^K D_{j+1}+2\cdot100q_j/(1-.31).
\]
The two is the current inverse norm allowance. Since \(W_j\) scales as \(j^{-1000}\),
\[
 (1+33/j)(1+1/j)^K W_{j+1}\le(1+704/j)^{-1} W_j
 \le(1-600/j)W_j\qquad(j\ge M).
\]
The spare \(1200q_j\) exceeds the forcing. The positive part of \(D_j-W_j\) propagates homogeneously, and the boundary term at infinity vanishes since \(K+33-320\le-24\). Thus \(D_M\le W_M\). The new \(W_M\) is below a hundredth of the old spatial tube of Section 593. This puts the replacement in the old continuation region at \(M\).

As in Section 678, the remaining homogeneous transfer uses \(1+5/j\) before changing the norm. Consequently the new moving-frame discrepancy at \(J\) costs at most
\[
 \eta_k=(M/J)^{k+5}\,2M\left(\frac{1.155}{.02598\sqrt M}\right)^{2002}
 \qquad (K=k).
\]
The two-forcing fixed point in Sections 660–661 still has \(L_k(1.5\cdot10^{10})<10^{13}\), \(9\eta_k<10^{-56}\) and gain below \(10^{-600}\). This step supplies the comparison with the physical jets.

### 3.4 Accuracy and the limits of the comparison class

Put \(a=4096(6381510)10^{-12}\) and use \(m_k\) from Section 659. For each \(228\le k\le263\) the check gives
\[
 m_k\left(
 9 L_k(88008)\eta_k+
 \frac{2\cdot10^{-56}a^{429}}{\gamma^{k+429}(1-(a/\gamma)^{429})}
 +\frac{4(1.02)10^{-1180}}{\pi a^k}
 \right)<.00029.
\]
At the last slot the three summands after scaling are below .00006457, .00007971 and .00013916. Reducing the last term by ten gives total cost below .00016 at every slot. The stronger observations are not supplied by the saved decimal strings.

For the obstructions use \(u=w/\gamma,\ b_0=a/\gamma,\ q=.6144/\gamma\), and the degree-four Blaschke product \(A\) whose zeros are the scaled four larger nodes as in [Section 650](../paper/Sampling121.tex). Its modulus is at most one, it has real coefficients, \(|A(0)|=q^4\), and on \(|u|=b_0\) we have \(6|A(u)|\le6((q+b_0)/(1-qb_0))^4<1\). The actual finite correction has at least \(5.5\cdot10^{-57}\) of room in the disk class. At \(p=1179\), add either sign of
\[
 6(1.02\cdot10^{-1179})b_0^{-263}u^{263}A(u).
\]
The changes preserve all preceding Taylor coefficients, use less than the available room, and fit identical observations. Their scaled half separation at order 264 exceeds .000633. This proves the precision obstruction, including all lower integer \(p\). For the next order use either sign of
\[
 5.5\cdot10^{-57}u^{264}A(u)
   \frac{u^{429}-b_0^{429}}{1-b_0^{429}u^{429}} .
\]
All sampled values and preceding Taylor coefficients agree. The scaled half separation at slot 264 exceeds .000595. This proves the exact-data obstruction in the stated disk class. Neither construction asserts a second solution of the stationary equations.
