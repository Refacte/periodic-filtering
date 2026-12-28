# The remote cutoff, with a fixed-radius transfer certificate

[Statements under review](../paper/Far119.tex) · [Original orbit comparison](OrbitReview119.md) · [New bound checker](../computations/tailcheck120.py)

Theorems 178–180 and 189 survive this review under the cited analytic assumptions. The comparison of Theorem 180 can be used with much larger input errors by changing how they are propagated. At the middle cutoff \(M=21000\) an additional terminal error measured in the **full** \(r=2^{-12}\) norm has a transfer bound below \(4.68\cdot10^{10}\), in the moving frames from \(M\) to \(J=2450\). The old transport from radius \(a_M=rJ/M\) gave a factor \((M/J)^{262}\). The inputs to these bounds differ. Their different precision costs can be compared on actual sample circles. The new comparisons include the analytic assumptions of Theorems 170 and 173. They establish sufficient tolerances. The nodal computations themselves are separate.

## 1. Review by line

**178, Far119 lines 21–36.** This is the free class of Section 590. The variable caps are finite, oriented and one-sided. Each can be achieved separately because adjusting the Taylor slot \(j+3\) affects only the indicated residue, has nonzero reading coefficient and costs nothing in the projected outer norm. These slots end at 2050. The polynomial adjustments are analytic across the slit and preserve the log coefficients. A further constraint on the admissible analytic part, or an independently selected dynamical solution, would invalidate this free fitting step.

**Lines 39–43.** For \(x=kt>0\), the replacement \(u=e^v-1\) gives \(k(e^v-1)e^{-kv}dv\). Convexity gives the chord slope \(\delta/t\). After dividing by \(\delta\), integration yields exactly the stated upper bound. The cubic coefficient of \((3-x)e^x-3(1+x)\) vanishes. Terms of degree at least four are negative, and \(-1+x/2-x^3/24\) is at most \(-1/3\) on the positive axis. The nearest even representative to \(1/t\) lies above the first admissible even frequency. With \(kt=1+s,\ |s|\le t\), integration of \(-s/(1+s)\) gives \(\log(1+s)-s\ge-t^2/(2(1-t))\). Thus the jump and odd-frequency normalized costs are both strictly below the maximizing even one. For the inverse implication the leading contribution at the chosen even \(k\) is \(-b/k\) in the original series. The positive monomial kills it at cost \(e^{kt}/(kt)\), after which all caps can be fitted. This gives a zero at a strictly positive required sign.

**Line 45 and [slitscheck119](../computations/slitscheck119.py).** The head inequality follows from the exact alias decomposition in [SlitsReview119](SlitsReview119.md). The sign of the alias term is adverse with orientation \(-\sigma_j\). Cauchy–Schwarz gives its supremum, and taking finite projections of that row realizes arbitrarily close values with zero jump debit. Equality of the supremum and a margin still gives a strict favorable inequality at every admissible input because the budget is open and the row norm is positive. A single strictly failing row suffices for necessity. In the squared row sum use \(\sum_{\ell\ge1}\binom{\ell-1}{h}v^\ell=(v/(1-v))^{h+1}\) for \(v=q^2e^{-2Nt}\), through \(h=6\). The quadratically growing second alias factors obey the geometric test with ratio below .05 from alias 13 on. The geometric comparison at index 500 and monotonicity beyond it bound the discarded analytic contribution. The new checker binds both source transcripts and tests opposite signs at the two claimed endpoints. Uniqueness and isolation of that row use the monotonicity and other-row tests from Section 590.

**179, lines 50–66.** The powers multiply after applying Bernoulli to the single inverse factor. The hypotheses permit coincident endpoints, zero exponents and vanishing errors. The proof in [Cutoff119](../lean/Cutoff119.lean) multiplies in the correct direction by a nonnegative next error and divides only by a positive power of the starting site.

**Lines 68–74.** Here \(p=33,\ K=229\). The comparison with \(W_{i+1}\) follows from \((1+1/i)^{58}\ge1+58/i\ge1+10/(i-10)\). The positive-part inequality uses \(10^{-4}\cdot10>.0006\). Even for the new faster \(W^*\), the positive part at the far boundary costs \(O(m^{-320})\), sufficient after multiplication by \(m^{262}\). Requiring a priori decay at the faster rate would have been circular.

**180, lines 79–91.** The prescribed position must be common when comparing two terminal laws. The solved positions can differ. The three numerical inputs are separate finite chart estimates, including the sum of individual suprema. In [orbitcheck119](../computations/orbitcheck119.py) only the post hoc determinant floor was relaxed in the hash-checked chart program. Each Cramer estimate still divides by its own lower bound. The .003 and .0015 mesh radii keep the first resonant-angle test strictly below \(\pi\). The new checker verifies each printed error cap, as distinct from checking the common \(10^{-740}\) target alone.

**Lines 95–103.** The shift disk is independent of the argument at the actual site. The .003 ball uses \((.032^2+r/(1-r))1.03<.003\). Its shift costs at most \(b/\sqrt{.997}<S\). The residual at a current argument inherits the vanishing through \(L\) from exact spatial identities. Its norm on the independent disk is below 100 as in [OrbitReview119](OrbitReview119.md), so the geometric factor \(1/(1-.60)\) fits \(2\cdot10^5\). The extra terms starting at degree 642 in both the current and delayed polynomials cost \(O_m(j^{-321})\) in the common site norm. This exponent, together with the already selected \(O_m(j^{-320})\) error, justifies taking the upper endpoint to infinity in the weighted comparison. For transfer one integrates the current and delayed derivatives on the same segment, then inverts the averaged current matrix. The Neumann bounds are convex before inversion. The residual factor .0006 includes the inverse. The slack in the state comparison covers the extra terms as well as the old tube.

**Lines 108–113.** The shorter chart's tube contains the terminal point by the triangle inequality through the true solution, using \(W_M^*<W_M/100\), the old spare factor, and the allowed new error. Continuation back to \(J\) uses the previously established local branches. Reembedding of errors costs the factor \((M/J)^{229}\) before the inverse factors are included. The available holomorphic perturbation must obey the uniform bound over the stated inputs if it is used to solve a modified system.

**Lines 115–119.** The two changes of frame at \(J\) together cost nine. At fixed displacement divide the propagated terminal discrepancy by \(1-3\cdot10^{-29}\) to account for the dependence on the states. The two state solutions fit in the inner half by the affine bound, leaving radius \(V/2\) for Cauchy in the state alone. In [FiniteWide118](FiniteWide118.md) this gives \(2A_0/V<10^{-23}\). The fold residual change is bounded using \(10+10^{-23}<11\). The factor \(1/(1-.00033)\) then pays for the shift of the fold fixed point. The resulting multiplier from moving-frame discrepancy at \(J\) to either readout is at most
\[
 C_F=.501(1.2\cdot10^{674})(2\cdot10^8).
\]
All three printed caps give less than \(6\cdot10^{-60}\) after this multiplication.

**Lines 122–127.** The sample variable belongs to the spatial coefficients. Conjugate pairing is applied before a complex time jet is introduced. The alias sum starts with the first positive shift by \(N\), since the requested slots end below \(N\). A uniform weighted error at the nodes is multiplied by the geometric sum of \((a_M/\rho)^i\) for \(0\le i\le229\). The .00015 option in that section passes the arithmetic checks. The text there correctly separates this inequality from actual sample evaluation.

**189, lines 389–413.** The lower polynomials in moving coordinates require the true time and exact degree-641 chart. Their residual is computed through the full order 229. Higher increments affect neither the first two derivative slots nor the first two inverse slots, and products of two increments vanish. This gives the signed recurrence with the negative signs specified there. On the two-slot weighted sum the scalar multiplier norm is at most \(|u_0|+\theta a_j|u_1|\). Summing entry bounds in rows and then taking maxima gives the stated convex combination. Only one factor \(1/\theta\) is paid at restoration. The terminal term uses the actual projection bound. The identity \(z_i=h_i-U_i h_{i+1}\) gives the summable source majorant after transport, including when the finite sum is empty. One does not need to sum those coarser bounds to certify the displayed remainder. Part 3 below sharpens it.

## 2. A common radius for the entire descent at site 21000

Keep the notation of [Orbit118](Orbit118.md). In this section \(M=21000,\ J=2450,\ r=2^{-12}\). Consider any of the fixed radii \(a\) in the table below. Work first in the degree-229 mesh algebra. All state vector norms are component maxima of absolute coefficient sums. The same time calculation works in the scalar complex disk or the full algebra of absolutely convergent series. Assume \(\|y\|_r\le3\).

For \(J\le j\le M\), define
\[
 u_j=\frac{(j+32)a}{4(1-a)},\qquad
 x_j^*=\sqrt{u_j\cot u_j},\qquad
 b_j(a)=\frac{2-x_j^*+u_j/x_j^*}{\sqrt{j-32}}.
\]
Then \(\|s_j\|_a\le b_j(a)<.023972\). This is the step allowing the **full radius** to be used even at site 21000.

To see this, take \(\|v-j\|\le32,\ z=hv,\ E(z)=(e^z-1)/z\). Then \(\|z\|\le4u_j<2\pi\). From Theorem 188 the absolute sum of the series \(E(z)^{-1/2}\) at radius \(4u\) is \(2-\sqrt{u\cot u}+u/\sqrt{u\cot u}\). This follows by summing even and odd parts separately at \(4iu\). Likewise \(\log E(-z)=-z/2+\log\operatorname{sinhc}(z/2)\) has absolute sum
\[
 2u-\log\left(\frac{\sin(2u)}{2u}\right).
\]
For the even part integrate \(1-w\cot w\) divided by \(w\), whose coefficients are positive by Section 616. The functions are taken on the branches at zero. The bound
\[
 3+2\{\log M-\log(1-32/J)+2u_M-\log(\sin(2u_M)/(2u_M))\}<32
\]
makes the exponential time map invariant. The derivative in \(v\) has norm at most \(2 b_j^2<.0012\), by \((vE(hv))^{-1}=s_j^2\). Contraction and multiplication by the binomial bound for \(v^{-1/2}\) give the claimed inequality. [tailcheck120](../computations/tailcheck120.py) checks all sites. The scalar constant and the triangular time derivative identify the roots with the previous branches. In the scalar disk this identity continues from a neighborhood of zero by holomorphy.

### Comparison with the critical states

The delayed argument is still \(X_h(s_j)\). For the shift estimates in [Orbit118](Orbit118.md), use \(J\) throughout in place of a variable site, \(.024^2\) as the bound on \(\|s\|^2\), and \(a\) for the mesh radius. The checks give invariance of the \(2.02/J\) ball, gain \(4.1/J\), and
\[
 \|X_h-X_0\|\le .013a+.0001/J .
\]
Both \(X_0(s_j)\) and \(X_h(s_j)\) have norms below .024 by \(.023972/\sqrt{1-2.02/J}<.024\). The bounds on the nonconstant mesh terms of the 641 chart on .024 remain \(.02a\) plus the old spatial tail. The terms starting at degree 270 cost at most \(.207(.024/.040)^{270}/(1-r/.007)\). The critical terms of degrees 61 through 269 cost at most \((.024/.23)^{61}\). Together they cost less than \(10^{-40}/J\).

For the transfer proof it suffices that both states lie within \(10^{-11}\) in moving coordinates of the respective 641 chart. This holds for any of the original tube trajectories, since on changing the norm at site \(j\) one pays at most \((j/J)^{229}\) against \(W_j=W_J(J/j)^{320}\). The physical error in the larger \(10^{-11}\) tube costs at most \(3\cdot10^{-11}\). The current state differs from the critical degree-60 polynomial at \(s_j\) by at most \(.02a+.001/J\). The delayed one differs from its critical polynomial at \(X_0(s_j)\) by at most \(.052a+.001/J\), using the critical derivative \(2.23\). Each component costs below .054.

## 3. Rate cancellation in the transfer

Let \(Q,V\) denote the two derivative blocks including frames as in Section 593. Write \(Q_c,V_c\) for their critical versions at the common argument \(s=s_j\). Use \(T_c=Q_c^{-1}V_c\), with the minus sign of the actual transfer immaterial in these estimates. Denote partial differentiation in the rate alone at the critical data by a dot. Both states and both frame inputs are kept fixed in this differentiation. At \(\|s\|\le.024\) we obtain
\[
 \|T_c\|\le1+2.4\|s\|^2,\qquad
 \|Q_c^{-1}(\dot V_c-\dot Q_cT_c)\|<.48.
\]
The second inequality preserves cancellation that would be lost by taking absolute values of the block derivatives first.

For the first inequality repeat the adjugate comparison of [Infinity100](Infinity100.md) using .024 in the absolute sums and the same \(10^{16}\) tail constant on .25. The constant and linear terms in the first row difference vanish by the exact tilted frame. For the derivative calculation the initial 32 series coefficients are evaluated directly. With \(W=1+A,\ p=e^{\alpha(T+W)}, q=e^{\alpha(T-W)}, g=(p+q)/2,\ b=(p-q)/(2W), v=\chi\pm2-T\), the unscaled second row is
\[
 d_w=\alpha Wb+v(\alpha g-b)/W,\qquad d_t=\alpha(g+vb)-b.
\]
Thus \(\dot p=p(T+W),\ \dot q=q(T-W),\ \dot v=1-\chi^2\). Differentiate the row by the product rule and include the logarithmic derivative \(-2/\alpha\) of the current scaling or \(-4-2/\alpha\) for the delayed one. The first row contributes \(\pm(1-\chi^2)\) to its width derivative's rate change. This gives the function named diff in the checker.

On the scalar spatial disk .2 the critical bounds give \(\|Q_c^{-1}\|\le2.5,\ \|T_c\|\le1.2\), both physical polynomials bounded by .6 and both frame norms below three. With \(|W|\ge .4,\ |T\pm W|\le2.2,\ |\alpha|>.95,\ |\alpha|<1\), the displayed formulas bound each dotted block by \(10^6\), already with ample slack. Hence a per-entry tail of \(10^{16}(5\cdot.024)^{32}/(1-5\cdot.024)\) suffices after the inverse and difference. The certificate checks the absolute sum including the tail, allowing substitution of an algebra argument \(s\).

For the high pair in Theorem 189 this improved critical comparison alone reduces the zero-mesh bound to \(1+3/j\) since
\[
 2.4(1.02)^2+.011+.044(1+3/J)<3.
\]
Here use the original sitewise estimates at zero mesh, including the terms \(.04/j,.01/j\). Take \(\theta=1/30\) to obtain \(1+4/j\) before reembedding. The selected solution has error at most \(10^{-4}W_m\) by Section 604. Thus with the same exact lower data as in Theorem 189 a strengthened remainder is
\[
 \boxed{\displaystyle .003 W_J(J/m)^{87}.}
\]

### Full fixed-radius transfer

On the rate disk \(|\alpha-\alpha_c|\le.05\), keeping the critical states fixed, the same Banach ball derivatives as [local118](../computations/local118.py) give 41.4 and 4.4 as upper bounds for \(\partial_\alpha Q\) and \(\partial_\alpha V\). The check changes just the radius of the rate ball. For \(d=1.24a\) the contribution of quadratic and higher rate changes to \(\Delta V-\Delta Q T_c\) is therefore at most
\[
 L_\alpha=(4.4+41.4\cdot1.002)d^2/(2(.05-d)).
\]
Indeed Cauchy on the rate derivative and integration give the factor \(1/2\) for terms starting in degree two. Next vary the states and delayed frame at the actual rate using Section 593. Their combined cost is
\[
 L_s=22.5(1.002)(.02a+.001/J)
       +4.6(.052a+.001/J)+1.4(.013a+.0001/J).
\]
The sign-free estimate \(\|Q_c^{-1}\Delta Q\|<.01\) follows from \(1.1(28r+.04/J)<.01\). The exact identity
\[
 Q^{-1}V-T_c=(I+Q_c^{-1}\Delta Q)^{-1}
 Q_c^{-1}(\Delta V-\Delta Q T_c)
\]
now gives
\[
 \|Q^{-1}V-T_c\|\le
 \frac{.48d+1.1(L_\alpha+L_s)}{.99}<1.75a+.05/J .
\]
These bounds also hold with both derivative blocks averaged along the common segment of two states in the tube. The linear comparison uses the same critical argument, states and rate increment throughout. All other error bounds are convex before inverting the averaged matrix.

Consequently for two exact trajectories in these tubes at a common position the discrepancy in the moving frame at \(J\), measured at \(r\), is at most \(P(a)\) times their discrepancy at \(M\), measured at \(a\), where
\[
 P(a)=(r/a)^{229}\prod_{j=J}^{M-1}
 (1+2.4 b_j(a)^2+1.75a+.05/J).
\]
There is just one change of norm at the end. The finite product is bounded by outward arithmetic.

| \(a\) | Upper bound for \(\|s_M\|_a\) | Upper bound for \(P(a)\) |
|---:|---:|---:|
| \(2^{-12}\) | .023972 | \(4.68\cdot10^{10}\) |
| .000210 | .018892 | \(7.85\cdot10^{23}\) |
| .000180 | .016027 | \(9.68\cdot10^{37}\) |
| .000115 | .011817 | \(2.24\cdot10^{80}\) |

For \(r\), the stated product bound applies also to every subproduct. Each bounding factor exceeds one.

## 4. Consequences for sampling the degree-2001 chart

At each of \(N>229\) equally spaced mesh nodes on radius \(\rho<D=.003\), let \(\epsilon_s\) be an absolute error bound for the computed spatial polynomial, in the sum of the two absolute coefficient norms weighted by the argument cap in Part 3. This cap can be smaller than the chart disk .026. Carry out the finite Fourier projection into mesh slots 0 through 229, and substitute the exact time at the position under consideration. Here this projection and substitution are understood exactly. Their own rounding must be charged if used numerically. Put
\[
 A(a,\rho,N)=\frac{.131(\rho/D)^N}{(1-(\rho/D)^N)(1-a/D)},
 \qquad K(a,\rho)=\sum_{i=0}^{229}(a/\rho)^i .
\]
The error in the frame at the remote site is at most
\[
 e=4(A(a,\rho,N)+\epsilon_s K(a,\rho)).
\]
The factor four is the inverse frame allowance. The finite sum \(K\) matters when \(a>\rho\). There is no infinite geometric extension for that rounding term in this case. The alias bound follows frequency by frequency from the sum of individual regular chart suprema. Conjugating the coefficients at real-symmetric input is allowed before inserting the time jet.

All following choices satisfy \(e<W_M/100\) and \(a\ge rJ/M\). Thus the replacement law still starts in the original moving tube, as the exact degree-2001 chart has the much smaller discrepancy of Theorem 180. Both trajectories stay in the required neighborhoods. Let \(\eta\) be the middle-row bound using the unrounded expression in Section 606. At \(J\) the moving-frame discrepancy from the selected orbit is at most
\[
 \eta+P(a)e.
\]
For a holomorphic implementation uniform in the specified positions, the change of either stationary readout after solving the modified finite system exactly is at most \(C_F(\eta+P(a)e)<10^{-59}\). The same comparison at a fixed position bounds the returned terminal discrepancy there, without requiring a solver. A computed table of spatial coefficients independent of the position gives such a holomorphic approximation on substitution.

| Fixed radius \(a\) | Sampling radius \(\rho\) | Nodes \(N\) | Sufficient nodal error \(\epsilon_s\) |
|---:|---:|---:|---:|
| \(2^{-12}\) | .000375 | 864 | \(10^{-753}\) |
| \(2^{-12}\) | .00015 | 640 | \(10^{-802}\) |
| .000210 | .000375 | 864 | \(10^{-766}\) |
| .000180 | .000375 | 864 | \(10^{-780}\) |
| .000115 | .00015 | 640 | \(10^{-823}\) |

The larger argument cap can increase the precision needed **inside** the chart calculation. In particular the raw binomial ratio at \(a=r,\rho=.000375\) is larger than one if estimated solely with the displayed spatial bound. The finite binomial sum is still well defined. An implementation relying on an infinite positive majorant in that ratio should use one of the smaller argument caps that passes its geometric test.

## 5. Alternative sampling of a whole finite descent

There is also a purely scalar option for the 18550 regular steps. Prescribe the position polynomial \(y\) in the same ball. For each scalar mesh on the closed disk \(r\), use the exact analytic time solution of Part 2, start with the exact \(F_{2001}(s_M)\), and solve back to \(J\). The resulting function of the scalar mesh is analytic in the disk and has both components bounded by .054 at every site. Its Taylor projection at \(J\) is the exact finite substitute from Theorem 180.

To prove this assertion begin with the degree-641 chart at all sites. The physical discrepancy at the remote site is bounded by
\[
 .15(.023972/.026)^{642}<3.42\cdot10^{-24}
\]
by the .003 disk estimate. On the scalar mesh disk the defect of the 641 chart at every site is at most
\[
 B_*=2\cdot10^5(.024/.038)^{642}.
\]
The independent spatial residual argument of [Orbit118](Orbit118.md) only needs \(|s|\le.024,\ |\epsilon|\le r\) and the exact shift, so it applies even though the product \(j r\) now exceeds .6. Interpolate the terminal discrepancy from zero and all defect rows to zero. In the \(10^{-11}\) tube Part 3 bounds every transport subproduct by \(G=4.68\cdot10^{10}\). The inverse current block has norm below two. The moving-frame change anywhere in the descent thus costs at most
\[
 G\left(4(.15)(.023972/.026)^{642}+2(M-J)B_*\right)<10^{-12}.
\]
The strict bound excludes first exit. The finite triangular Jacobian is invertible and the bounded path has a limit at a putative endpoint. Holomorphic continuation and uniqueness in the tube follow from the implicit function theorem and the averaged block inverse. At mesh zero the trajectory is the selected finite branch by the common tube and uniqueness. Triangular substitution then gives the claimed Taylor identity. This scalar analytic domain is asserted only for the **finite** substitute.

Here is one test allowing local residuals at scalar nodes. Suppose the approximate terminal state differs from the exact degree-2001 value by at most \(\epsilon_s\), and the normalized residual of each subsequent site evaluated at the approximate current and delayed values costs at most \(\epsilon_s\). Both bounds use the exact rate and time inputs or include their evaluation errors. At each approximate current site require the two components to have moduli below .054 and to differ in maximum norm by less than .01 from the first spatial term of the critical polynomial at \(s_j\).

Apply the preceding continuation once more, from the exact substitute to the given terminal displacement and residuals. The small solution has physical discrepancy at every site bounded by
\[
 e_X=3G\{4+2(M-J)\}\epsilon_s.
\]
For the tolerances below this is much smaller than the remaining margin in the tube. To identify the computed approximations with that small solution, start at the terminal site and work backwards. For identical delayed data the current equations have identical residuals. The critical polynomial's terms above degree one have norm at most \(.6(.024/.27)^2\). On the segment joining the computed and continued states, the averaged current block is invertible by
\[
 1.1\left(20.9(.00031)+22.5\{.01+.6(.024/.27)^2\}\right)<.4 .
\]
Both states meet the norm and linear-term guard since the continued state is within the closer bounds of Part 2. Equality follows at each step. This argument uses a coarse check to identify the branch, while the error estimate itself uses the sharper small tube.

For \(N\) scalar samples of the full descent on \(|\epsilon|=\rho<r\) the Fourier reconstruction of the 230 slots has physical error in norm \(r\) bounded by
\[
 e_X K(r,\rho)+230(.054)\frac{(\rho/r)^N}{1-(\rho/r)^N}.
\]
Each normalized Fourier coefficient has the same geometric alias allowance by Cauchy. Multiplying by four converts this error at \(J\) to the moving frame. In every row below, adding \(\eta\) and multiplying by \(C_F\) gives less than \(10^{-59}\).

| \(\rho\) | Number of nodes | Sufficient terminal error and per-step residual |
|---:|---:|---:|
| .000075 | 1536 | \(10^{-876}\) |
| .0001 | 2048 | \(10^{-848}\) |
| .000115 | 2304 | \(10^{-834}\) |
| .00015 | 3584 | \(10^{-808}\) |

A single prescribed position yields a certificate for that terminal evaluation. As before, inferring a bound on the stationary solution from a modified terminal law requires a uniform holomorphic approximation or a separate residual argument at a candidate stationary solution. The reconstruction arithmetic is additional. No row of this table asserts that a numerical solution was attained.

Run python -B tailcheck120.py beside the edition 119 files. The supplemental checks use those earlier analytic and computational inputs and the ordinary python-flint interval operations. They neither republish a trusted copy of the physical selection argument nor establish the onset at 230.
