# Higher jet order and an extension beyond the comparison class

[Simultaneous correction](../paper/Lift122.tex) · [Higher slot substitution](../paper/Window122.tex) · [Precision theorem](../paper/Sharper122.tex) · [Physical extension](../paper/Reach123.tex) · [New checks](../computations/jetcheck123.py) · [Numerical output](../computations/jetcheck123.log)

Lines refer to the preserved edition 122 inputs. I found no counterexample to Theorems 212, 213, 214 or 218 under their stated assumptions. The physical hypotheses enter the comparison with infinity. The scalar extension below concerns only the finite branch. Its extra precision is a sufficient condition for a possible future computation. No additional physical observations are used or asserted.

## 1. Theorems 212 and 213

**Lift122, lines 4–20.** At site \(J\) the state is still \(x_J+P_0 e_J\) in the constant frame. A second independent state at \(J\) would introduce an extra unknown. The appended variables start at \(J+1\). The normalized high equations begin at \(J\), leaving the regular equations below \(J\) and both fold equations unscaled. All residuals in either test are evaluated for those equations and the actual changes, including the effects of rounding. The solution being approached uses the selected finite return at its own position.

**Lines 22–39.** For \(|z|\le b\), \(|E(z)-1|\le E(b)-1\) by the positive scalar coefficients. The lower modulus \(2-E(b)\) stays positive throughout the stated smaller disk. Use \(b_M\) for the global bound on the reciprocal and \(b_J\) for the local estimate at \(J\). The terminal .008 bound only reduces the initial chart discrepancy. Intermediate defects still use .024. In [liftcheck122](../computations/liftcheck122.py), slicing the code of [larger119](../computations/larger119.py) at the output row retains the terminal computation, every ordinary residual and the two fold residuals. The cap change discards mesh orders above 18. It does not recompute a new spatial trajectory. The 340-bit dyadic midpoints are held fixed by the power-of-two rescaling. The extra slot for stripping the logarithm is retained. The largest folded residual is below \(3.14\cdot10^{-80}\) in [the replay](../computations/liftcheck122.log). The omitted orders 19 through 229 use the full bound at \(R\) multiplied by \((w_*/R)^{19}\), since it is already a sum norm. For the higher orders use the geometric series from 230 with the scalar bound \(10^6\). Reversing these two tail rules would require an unavailable sum bound for the entire function at \(R\).

**Lines 44–52.** The position-to-state derivative bound .108 follows from Cauchy on a disk of radius .5 in position. In particular it need not be inferred by propagating the absolute norm of a terminal slope down the entire chain. The old transfer \(3(4.68\cdot10^{10})(4+2(M-J))<5.21\cdot10^{15}\) is sufficient on the trial start. Multiplying by \(10^{-85}\) and adding \(.108(5\cdot10^{-69})\) gives less than \(10^{-68}\). The existence and guard assumptions of Section 627 are essential here. A terminal guess alone does not imply this.

**Lines 54–68.** The critical comparison must be performed at the common spatial argument. In the rate variation use the norm of the signed difference in Section 626, since the sum of the separate derivative bounds would be much larger. For \(x_j=2.64/(j-32)+1.75w_*+.05/J\), [the new checker](../computations/jetcheck123.py) independently uses
\[
  \prod_j(1+x_j)\le\exp\sum_j(x_j-x_j^2/2+x_j^3/3)<559.921.
\]
The small slack to 560 is real. The product bound applies to each subinterval since all factors are at least one. In the forced upper response each normalized residual pays the inverse cost two, the physical endpoint pays four to enter the moving frame, and every output pays up to three to restore physical variables. At \(J\) pay an additional three for \(P_0^{-1}\). The positional response is the derivative of the selected upper return. Substituting this derivative in the remaining equations gives exactly the previously bounded finite stationary inverse. The term \(C_*h\) is forced even if the position does not change.

**Lines 69–87.** At order \(k\) the low-row Cauchy estimate uses distinct directional variables of radius \(.01/(k+1)\). The mixed monomial has coefficient one times the multilinear derivative, so no additional factorial belongs in that estimate. On the high rows each input at \(J\) may have norm three. The exponential argument changes by at most twice the physical norm in one direction. The linear prefactor in the hyperbolic integral can be differentiated at most once. Its size is below four, and it gives at most \(k\) further terms. This yields the stated \(2^k(3^k+1)(4+k)e^{1.2}/.94^2\), with the delay factor bounded by one. A .4 position disk suffices for the initialization. For the operator bounds insert these estimates as right-hand sides into the eliminated inverse, rather than multiplying the worst scalings for every row. The inverse bounds before perturbation are \(2.806\cdot10^{18},2.806\cdot10^{21},9.615\cdot10^{23}\) rounded upward or taken exactly.

**Lines 89–96.** Multiplication by \(D_*^{-1}\) is on the left. Integration of the second derivative along a segment of length \(10^{-37}\) costs \(3\cdot10^{-16}\). Thus the geometric perturbation of the inverse is valid. In the Newton error recurrence one can use \(L/2=1.55\cdot10^{21}\) instead of \(1.6\cdot10^{21}\). The sharper recurrence bounds the final state error by \(3.11\cdot10^{-1150}\) and the raw residual by \(6.22\cdot10^{-1142}\), again conditional on every specified test.

**Lines 98–114.** The second residual is that of the cumulative update. It cannot be replaced by the residual of an independent second solve while dropping the first residual. With \(d=X_*-X\), symmetry of the second differential or a two-term telescoping difference gives
\[
 \|D^{-1}D^2U(X)[d,d]-D^{-1}D^2U(X)[s,s]\|
 \le L(\|d\|+\|s\|)\|d-s\|\le L(2a+b)b .
\]
The Taylor factor \(1/2\) applies to this whole difference. Bound the third-order remainder on the segment from \(X\) to \(X_*\), with the inverse still at \(X\). The same sharper final bounds follow. The implementation in [Speed122](../paper/Speed122.tex) uses the final residual certificate independently of either schedule. In the chart recurrence there are \(\sum_{i=1}^{2001}\lfloor(2001-i)/2\rfloor=1000^2\) noninitial paired updates. In the affine solve a nonzero delayed mismatch contributes to the intercept while the parameter variation contributes to the slope. Both must be carried to the two fold rows.

## 2. Theorem 214

**Window122, lines 4–22.** The scalar variable is \(w=\epsilon/r\), with \(r=2^{-12}\). The small sampling radius is \(a=4096(6381510)10^{-12}\) in this variable. The \(r^{-k}\) already belongs to \(m_k\). The assertion uses the finite stripped correction, exact analytic additions and bounds for the difference from the selected physical jets. The high-precision samples are certified separately. No assumption of convergence of the physical Taylor series is needed.

**Lines 24–40.** At degree \(K\) one changes the norm of the delayed jet by at most \((1+1/j)^K\). Cancellation in the time equation and exact regular chart equations is formal before projection. The absolute majorants for their analytic coefficients still apply at larger \(K\), since [Orbit118](Orbit118.md) treats all omitted mesh slots from 63 onward by geometric bounds. The inverse estimates use those majorants in a finite submultiplicative algebra. The positive-power error tube is \(W_j\propto j^{-320}\). With \(q=320-K-33\),
\[
 (1+33/j)(1+1/j)^{K-320}\le(1+1/j)^{-q}
 \le(1+q/j)^{-1}\le1-10/j
\]
when \(q(j-10)\ge10j\). This covers \(q\ge42\) and the later extensions down to \(q=32\). The product between two cutoffs still carries the full reembedding factor. A claim of \(O(m^{-320})\) after transport back to a fixed site would generally be unjustified.

The identification with the physical branch is a distinct use of [InfinityCheck114](InfinityCheck114.md), Parts 3–5. There \(p=(641-1)/2=320\) and the exponent 8 applies after shrinking to the auxiliary complex disks \(|\epsilon|\le c/m\) and starting sufficiently far out. A dyadic increment with bound \(O(m^{-312})\) on its disk has a coefficient of order \(i\) bounded by \(O_i(m^{i-312})\). Summability of the uniform Taylor remainder requires \(K+1<312\). This holds for every \(K\le255\) below. Take first a fixed position, then use locally uniform convergence in position and Cauchy on smaller disks to substitute the finite jets. The real comparison with the selected branch is made before composing the stationary solution. The complex cutoffs never assert that the physical function is holomorphic on a mesh disk centered at zero.

**Lines 45–62.** For spatial degree 2001, \(W_j^*\) is proportional to \(j^{-1000}\). The discrepancy from that polynomial at a remote site is known only to be \(O(j^{-320})\) from the 641 tube and the \(j^{-321}\) chart difference. After subtracting \(10^{-4}W_j^*\), the positive part satisfies the homogeneous transfer inequality, since the spare debit is \(.001 W_j^*/j\) and the forcing is below \(.0006W_j^*/j\). The propagated excess from infinity vanishes because \(K+33-320<0\). This avoids assuming the stronger remote decay one is trying to prove. At \(M\) both laws fit the original tube by [OrbitReview119](OrbitReview119.md), Part 2. The homogeneous comparison from \(M\) to \(J\) costs \((M/J)^{K+33}\). At \(J\) the moving and constant frames incur up to three each, hence nine. Scalar and jet versions of the finite return share their constant branch. The current Jacobians at that branch determine all later slots by triangular substitution.

**Lines 64–83.** The new parameter is a pair of right-hand sides of the preconditioned terminal equations. The solution with this pair held fixed is jointly holomorphic by the frozen contraction and uniqueness in the common ball. For two nearby parameters the difference of the two exact solutions is solved using the averaged derivative. In Section 641 its projected terminal cost is \(88000+8=88008\) since the other right-hand sides vanish. This already includes multiplication by \(h_e/2\). Each derivative in a parameter coordinate with scalar bound \(H\) has coefficients of \(w^n v_1^i v_2^j\) bounded by \(H(10^{55})^{i+j}\), taking radii from the interior if necessary. The coefficient sum after substitution therefore pays \(K+1\) mesh slots and \((1-.1)^{-2}\) for the two forcing series. Summing the two derivative columns and integrating gives \(L_K(H)\). A jet \(T\) may have a nonzero constant term. The geometric convergence in the two parameters is essential for that reason.

**Lines 88–107.** If \(\Delta=P_0^{-1}(\text{infinite return}-\text{finite return})\), then \(\mathcal F_J=\Delta\) is exactly the desired physical terminal row. Reversing this sign would solve a different problem. Because \(Y(T)\) has norm below two, each complex position line of radius \(1/2\) stays in the domain of the uniform discrepancy estimate. Its derivative cost \(18\eta_K\) yields the claimed contraction after composition. The constant coefficient of the substitution fixed point is fixed by the same contraction restricted to constants. The older stationary root belongs to this neighborhood by the physical estimates of Sections 597 and 606. The finite Jacobian is invertible there and its perturbation has norm below the reciprocal inverse bound. At every higher order the coefficient multiplying the unknown slot is precisely this perturbed constant Jacobian. The proof does not reuse a degree-229 matrix inverse as though it were an inverse modulo a higher power.

**Lines 109–126.** With \(k=n-1\), the position sign is \((-1)^{k+1}(-1)=(-1)^k\). The gauge and trial contributions have to be restored in common units. The alias series starts at \(k+429\), leaving \(a^{429}\) after division by \(a^k\). The independent calculation gives a total charge below .00053842 at slot 245 with the coarser \(2\delta\) noise bound. At slot 246 the same charge is about 6.72324. That bound cannot establish tolerance .00054 for order 247. It is compatible with the direct sign check using the true interval in Theorem 221. The same arithmetic check covers every lower slot down to 3.

## 3. Theorem 218

**Sharper122, lines 4–25.** A readout at order \(n\) uses slot \(n-1\). The first excluded readout uses slot \(n\). The two sides of the result concern a sufficient physical precision and a worst-case impossibility for a comparison class. The old moving tube admits \(K=251\) by the \(q=36\) inequality above.

**Lines 26–43.** In the terminal region \(j\ge M\) the exact series sums of Section 621 apply with \(z=(1+.002)2450/4095\). The self-map displacement is below 23.539 at \(M\), its majorant grows as \(2\log(j/M)\), and \(2/M<.002\). The time gain is below one there. The smaller ball lies within the old ball, so the branch agrees. The improvement to 1.156 enters only the residual at and beyond \(M\). The older transfer from \(M\) to \(J\) does not require that sharper argument bound.

**Lines 48–61.** The direct check sums the absolute real and imaginary weights for each distinct reduced odd length \(h\). Exact reduction of phases modulo \(\pi\) is a permutation since 2 is a unit modulo \(h\). The reflected pair has exactly twice the absolute weights at a single site. The \(k=247\) case with \(p=1114\) has upper charge near .000539438, very close to the tolerance. Charging \(2\delta\) throughout this table would fail.

**Lines 63–84.** The slack \(2.2\cdot10^{-56}\) follows using the separate ordinary and terminal residual prices in [More122](More122.md). All factors have real coefficients collectively by conjugation, modulus at most one on the disk, and the displayed zeros at the prescribed sites. Multiplication by \(w^n\) protects every lower Taylor coefficient. At slot 252 the second factor has constant \(-a^{429}\). The computed half separation exceeds .00059336, larger than .00054. This lower bound is valid even with exact small-circle data and exact large-circle values. The perturbations need not solve the stationary equations. The next section uses the equations to obtain a stronger physical guarantee.

## 4. Detailed proof of the physical extension in Reach123

Take \(\gamma=1.033,\ r_1=\gamma r\). In this section \(P_0\) is the constant frame and \(P\) is the finite stripped output as in Section 650. The larger scalar mesh disk controls the Fourier aliases of the finite output. All estimates comparing the physical jets to that output remain on the original moving disks.

### 4.1. Uniform scalar time estimate

Use the time equation from Section 592. With \(|v-j|\le32,\ t=(j+32)r_1/(1-r_1)\) the absolute logarithmic sum of Section 621 gives the bound
\[
 3+2\{\log M-\log(1-32/J)+t_M/2
               -\log(\sin(t_M/2)/(t_M/2))\}<31.70 .
\]
In particular the chosen logarithm is holomorphic with the stipulated branch since \(t_M<5.306<2\pi\). To control the inverse of \(E\), the entire function \(E\) is nonzero up to this radius. On the circle \(|\zeta|=t\) take \(x=|\Re\zeta|,\ y=\sqrt{t^2-x^2}\). The two squared exponential denominators differ by the factor \(e^{2x}\), the smaller one at \(-x\). For \(y\le\pi\), the derivative formula in Section 676 is nonpositive, since \(\sin y-y\cos y\) has derivative \(y\sin y\ge0\), and \((1-x)\sin(y)/y\le e^{-x}\) for \(0\le x\le1\) and for \(x>1\) separately. The interval along which \(y\le\pi\) includes the endpoint \(x=t\). When \(y>\pi\), use
\[
 1-2u\cos y+u^2\ge (u-\cos t_M)^2+\sin^2 t_M,\qquad u\ge0 .
\]
The maximum principle for \(1/E\) and \(|v|\ge j-32\) give the scalar argument estimate. Both \(t/(j-32)\) and \(1/(1-e^{-t})\) are decreasing. The terminal endpoint \(M\) is tested separately. These two constants apply to the full complex mesh and position disks. The derivative in \(v\) has modulus at most \(2|s_j|^2\) throughout the starting ball. Holomorphic dependence and uniqueness follow by contraction.

### 4.2. Transfer on the enlarged disk

The enlarged mesh bound for the rate requires a new check. Simply using \(1.24r_1\) would exceed the .00031 disk of [local118](../computations/local118.py). [jetcheck123](../computations/jetcheck123.py) uses the 63 retained coefficients of the actual rate and exponent from the digest-verified [chart data](../computations/chain117.json) and adds the .01-disk geometric remainder \(2(r_1/.01)^{63}/(1-r_1/.01)\). Likewise, at spatial weight .024 it sums all the retained nonconstant terms through spatial degree 269, with the .007-disk geometric remainder. The resulting bounds are precisely those in Section 677. The contribution from degrees 270 through 641 and the critical tail from degree 61 satisfy
\[
 \frac{.207(.024/.040)^{270}}{1-r_1/.007}+(.024/.23)^{61}<10^{-40}/J.
\]
These powers only control the state comparison. They do not replace the independent spatial residual estimate.

Use the shift equation of Section 592, \(J\) as the minimum index, and .0237 as an upper bound for the argument. The checks give invariance of \(|w-1|\le2.02/J\) for the shift parameter, gain at most \(4.1/J\) and
\[
 |w_h-w_0|\le1.02r_1+12/J^2,\qquad
 |X_h-X_0|\le.013r_1+.0001/J .
\]
As in [TailReview120](TailReview120.md), the current and delayed state changes cost at most \(.02r_1+.001/J\) and \(.052r_1+.001/J\), including the \(10^{-11}\) frame tube. The absolute estimates on the derivatives of both blocks apply on these state balls. For the signed rate difference retain the common critical spatial input. Insert \(d=.00031\) into the quadratic rate charge of Section 626 and \(r_1\) into the state charge. The total increase is below \(1.75r_1+.05/J\), including the current inverse factor. The constant product allowance in Section 677 follows by applying this bound to every subinterval.

For the homotopy, the starting error from the change of spatial charts is at most \(4(.15)(.0176/.026)^{642}\) after moving to the frame. The local defects are evaluated on the independent spatial disk .038. The shift stays inside .040 on that disk since \((.038^2+r_1/(1-r_1))1.03<.01\) and \(.038/\sqrt{.99}<.040\). The geometric summation at .024 with the explicit normalized block bound below 100 from [Orbit118](Orbit118.md) gives the old residual price \(2\cdot10^5(.024/.038)^{642}\) with slack. Thus the physical displacement anywhere in the homotopy costs at most
\[
 H=3G\left\{.6(.0176/.026)^{642}
      +2(M-J)\,2\cdot10^5(.024/.038)^{642}\right\}<10^{-82}.
\]
This strict bound prevents first exit. Uniqueness on the tube and the invertible current derivatives give the same selected scalar return extended to \(r_1\). Comparing with the degree-269 reference at \(J\), including the omitted mesh tail \(T=.207(r_1/.007)^{63}/(1-r_1/.007)\), now costs
\[
 3\{H+.22(.0236/.040)^{270}+T\}<10^{-62}.
\]
The omitted rate charge in every other equation is below \(10^{-88}\) by the extra .001 rate disk, using the \(10^6\) bound of Section 643.

### 4.3. Estimating the high residual before preconditioning

The matrix \(B\) of Section 640 has norm below \(L=1.4\cdot10^{10}\) at \(R=2r\). Let \(x=r_1/R\), \(v=x^{230}/(1-x)\). In the right defect bound of Section 641 replace \(2^{-229}\) by \(v\) from Cauchy on the whole product. The checker uses the coarser changed-equation price \(10^{-60}\) in the derivative estimate. It verifies both defect below \(10^{-9}\) and \(.501L(v+10^{-9}/(1-10^{-9}))<8\). The directional derivative variation on the contraction ball still has the same bound. The low signed output row from Section 608 was computed in the sum norm at \(R\), so the ordinary \(7.7\cdot10^7\), terminal 88000, and fold 4.008 allowances remain valid.

Bounding all residual tails merely by \(10^6v\) would spend too much on the ordinary rows. For those rows write \(U_i\) for the raw reference residual at \(z=0\) and \(Q_i\) for the degree-229 representative of its preconditioner. At \(R\), the induced sum norm of \([C_iP_0]\) is below 3000. Indeed the integral formula of Section 639 applies in the jet algebra by absolute summation, with \(\|\chi\|<.8,\ \|\alpha\|<1\), state norms below 1.1 and \(\|P_0\|<3\). Each partial of the second row costs at most \(6e^{3.2}\), and the first row is quadratic. In the quotient \([C_iP_0 Q_i]=I\). Therefore the sum norm of \([U_i]\) at \(R\) is below \(3000(3.5\cdot10^{-48})\). In the polynomial product \(Q_i[U_i]\), all terms of order above 229 evaluated at \(r_1\) gain \(x^{230}\) against the full product of sum norms at \(R\).

The remaining terms are \(Q_i(U_i-[U_i])\). Only here use the disk of radius \(4r\). The 340-bit held state midpoints are the same as those of [larger119](../computations/larger119.py), with the exact weight \(2^{8i}\) at degree \(i\). Their state norms are below 1.01. The retained rate variation below .002 on this disk gives \(|\chi|<.8\) by the same exponential quotient at the critical rate in \((.95,.958)\). The integrals for \(g,b_*\) and the polynomial first row now give \(|U_i|<1000\). In particular the apparent reciprocal of \(1+A\) in the second row is harmless because the integral representation is entire in \(1+A\). Thus the remaining tail costs \(3000\cdot1000(x/2)^{230}/(1-x/2)\). The use of \(4r\) requires no enlargement of the upper trajectory domain or of the radius for \(Q_i\).

At \(r\) the low ordinary jet residual bound from Section 597 is \(2\cdot10^{-68}\), see [transwide118](../computations/transwide118.log). Even allowing a frame change by nine and paying \(\gamma^{229}\) gives the ordinary price in Section 678 after adding the product tail and changed rate. The other two low slots use the \(4\cdot10^{-66}\) group bound of Section 643, again scaled by \(\gamma^{229}\). At \(R\) the terminal reference residual at zero is bounded by ten from the state bound, the retained chart norm and the inverse frame. Use the old \(10^6\) for the fold. The maximum residual times \(1.5\cdot10^{10}\) is less than \(10^{-37}\). This closes the frozen contraction, and applying the projected output estimate to the three separate costs gives \(|P|<2.5\cdot10^{-56}\) on the extended disk. Section 676 uses the weaker \(10^{-55}\).

### 4.4. Moving jets and aliases

For the homogeneous comparison on \(J\le j\le M\), work again at \(a_j=rJ/j\) in the moving norm. Here all state and shift bounds are those of [Orbit118](Orbit118.md). Section 626 applies to the signed difference at the common argument in this algebra, as it uses absolutely summable coefficients and the same rate disk. Its variation bound is at most \(1.75a_j+.05/j\). To check all sites it suffices to multiply the terms by \(j\) and test at \(j=J\). The state charge becomes constant, the quadratic rate charge decreases and the inverse perturbation decreases. This yields \(1+5/j\) before changing radius. The original \(1+33/j\) proof already guarantees both trajectories lie in the same tubes. Apply the smaller bound to the averaged blocks on the segment. The resulting homogeneous transport costs \((M/J)^{K+5}\). In the remote residual only use the 1.156 calculation of Section 667. Dropping that refinement while keeping the full barrier price would spoil the numerical conclusion at slot 254.

The discrepancy fixed point and the real identification in Section 2 apply unchanged. In particular \(2(256)(1.5\cdot10^{10})/.81<10^{13}\). At slot \(k\), an alias from degree \(k+429l\) pays \(a^{429l}\gamma^{-(k+429l)}\) after sampling and unscaling. Its coefficient is that of the finite correction, so the larger radius is valid. The physical cutoff and observation noise are charged separately. At \(k=255\), using the weaker cap \(10^{-55}\), the alias costs below .0001434, the coordinate noise below .00003111 and the full moving cutoff below \(3\cdot10^{-20}\). Every slot from 228 through 255 is checked. No further inference about the physical tail follows from the data in this precision theorem. The same finite-location impossibility in Theorem 218 survives in the original information class because the arbitrary perturbed functions need not satisfy the new cap on the larger disk.

### 4.5. A sharp stopping point for the extended comparison class

There is a second precision conclusion at the original tolerance .00054. At the same 429 nodes, \(p=1147\) already gives total cost below .000455 for orders 229 through 256, by multiplying only the noise term by ten. In the information class of real-coefficient functions bounded by \(10^{-55}\) on \(|w|\le\gamma\), this is the smallest integer \(p\) with real coordinate allowance \(\delta=1.02\cdot10^{-p}\) sufficient for this window. Even exact data fail to guarantee tolerance .00054 at order 257 in that class. These minimax obstructions allow **all lower Taylor coefficients** and the four samples on the larger circle to be exact. The other known additions to the slot can be held fixed.

Indeed let \(u=w/\gamma,\ b=a/\gamma,\ q=.6144/\gamma\), and let \(A(u)\) be the four-factor Blaschke product with the large sample sites divided by \(\gamma\) as zeros. It has real coefficients, norm at most one and \(|A(0)|=q^4\). The actual finite solution has norm below \(2.5\cdot10^{-56}\) by Section 4.3, leaving \(s=7.5\cdot10^{-56}\) of slack. At \(|u|=b\),
\[
 |A(u)|\le\left(\frac{q+b}{1-qb}\right)^4<.158 .
\]
For \(p=1146\) perturb the actual solution by either sign of
\[
 5\delta\,b^{-255}u^{255}A(u).
\]
Its norm costs less than \(8\cdot10^{-739}\) and at every observation on the small circle its modulus costs less than \(\delta\). The original finite samples are feasible common data. Both functions retain every slot through 254 and the four larger samples. The scaled half separation at slot 255 is
\[
 5\delta m_{255}a^{-255}q^4>.001528.
\]
A smaller integer precision exponent only enlarges the uncertainty. For order 257 use instead either sign of
\[
 s\,u^{256}A(u)\frac{u^{429}-b^{429}}{1-b^{429}u^{429}} .
\]
This preserves all slots through 255 and vanishes at every node of both circles. The scaled half separation is
\[
 s\,m_{256}a^{429}\gamma^{-(256+429)}q^4>.004163.
\]
Thus the new disk shifts the exact threshold from 252 to 256 for the same fixed sites and .00054 criterion. The new sufficiency bound includes the physical cutoff. The impossibility assertions concern the extended analytic class alone. In particular, the perturbations are not claimed to be stationary solutions. The last assertions of [jetcheck123](../computations/jetcheck123.py) check the changed precision and both strict obstructions.
