# Checking the transfer and closing the scalar stationary system

[Previous statements](../paper/Descent120.tex) · [New checks](../computations/transfercheck121.py) · [Transcript](../computations/transfercheck121.log) · [Finite rows](FiniteOther118.md) · [Larger jet disk](Rebase119.md)

Theorems 192–196 survive under their cited hypotheses. The new result in Parts 3–7 gives one holomorphic **finite stationary solution** throughout \(|\epsilon|\le 2^{-12}\). Its position is an unknown in the solve. This separates the branch question from the remaining computation of two very small Fourier coefficients. No convergence of the infinite physical series is assumed or inferred.

## 1. Theorems 192–194

Line numbers refer to Descent120.tex including blank lines. The input constants use the prior interval checks and the existing physical selection.

**Lines 10–16, 21–30.** For \(0<x<2\pi\), with \(u=x/4\), \(C=\sqrt{u\cot u}\), the even and odd parts at \(ix\) are \(C\) and \(-iu/C\). All positive-degree even terms of \(C\) have negative sign, so the absolute sum includes \(1+(1-C)\). The \(\log E(-z)\) formula uses the linear term separately and the integral of \((1-w\cot w)/w\). Both expressions have removable values at zero. The stripped displacement includes \(h_e/2\). Its inverse costs at most \(2/.999\), and adding the tiny affine term before multiplying yields the advertised position bound.

**Lines 32–43.** For \(a=rJ/j\) one has \(ja/(1-a)\le Jr/(1-r)\). On the larger disk only the trial position is used. Its norm passes the rescaling test in [foldrow120.py](../computations/foldrow120.py). The self-map at the smallest site and the decreasing log bound after division by \(j\) prove the time statement. In the independent residual disk of radius .03995, division by \(\sqrt{.998}\) still gives less than .040. Thus all delayed chart evaluations stay in the spatial disk. The exponent of the barrier is \(1-642/2=-320\). After transporting one step the ratio is at most
\[
 (1+33/j)(1+1/j)^{-91}\le(1+1/j)^{-58}\le 1-50/j .
\]
This justifies the exponent 58 in the text. The forcing charge 600 lies below \(20\cdot50\). The old \(O(j^{-320})\) suffices since the remote positive part pays only \(O(j^{262})\) in transport. The physical frame factor three is taken before paying \(2^{229}\) on the difference.

**Lines 48–55.** The intercept test requires the maximum at every site. The enlarged row replay includes the terminal before the first update. Its signed maximum and doubled row are about \(3.341\cdot10^{-48}\) and \(152488.4\), respectively. In using the resulting \(V\) the state displacement depends on the position through the slope. The fold-center displacement still uses \(3.21\cdot10^{-41}\). Substituting \(d_y\) for that center without another estimate would be unjustified. For regular remainders, the two blocks consume the Taylor factor \(1/2\). The width and center derivatives through order two of the quotient are bounded by the exponential integral, including at removable zero width. Hence the regular coefficient \(3000\cdot800\cdot9<3\cdot10^7\). The fold line disk varies only states and center. The separate rate estimate uses the full change in \(\tanh\alpha\). The time perturbation of \(H\) is on the \(10^{-5}\) circle and the mesh omission through spatial degree 269 uses .009. The two charges are separate.

**Lines 57–67.** Doubling the mesh radius is permitted only on the already computed row paired with the omission at the trial input. Truncated products are compatible with dyadic reweighting. Restoring slot \(k\) costs \(2^{-k}\) and 228 covers both slots. The last line of [foldcheck120.py](../computations/foldcheck120.py) checks the two distinct multipliers. Its replay gives a stripped error below \(2.401\cdot10^{-69}\). Both sign intervals remain unresolved.

**Lines 72–90.** The omitted terms of the second product equal \(e^{230}(qb+za+zbe)\). Commutativity suffices. For the telescope use the transported terms in a single additive group, with subtraction in the order stated. Passing to the limit needs \(h_n\to0\). It gives convergence without an absolute convergence assertion. The two Lean files have these hypotheses.

**Lines 92–101.** At zero mesh, replacing five by 2.4 in the old critical estimate leaves room under three. Interpolation applies to each row sum after weighting the last slot. The bound is \((29/30)3+(1/30)33=4\) on the growth coefficient. With 229 for reembedding the exponent remaining is \(320-233=87\). Restoring the weight once costs \(30\cdot10^{-4}=.003\). This still assumes exact lower data.

## 2. Theorems 195 and 196

**Lines 106–111.** In the full disk use the .002 absolute parameter sum, where the rate error is below .002463. Scaling nonconstant terms gives \(1.24r\). The time contraction is checked for every site through \(M\), including the terminal. The endpoints \(M\) and \(J\) need separate treatment in the time self-map bound, using \(\log M\) and \(-\log(1-32/J)\). The shift uses the \(2.02/J\) ball and the \(4.1/J\) gain with \(s^2\) bounded by \(.024^2\). Its delayed cap \(.023972/\sqrt{1-2.02/J}<.024\) is close. A common position and common time are essential. The theorem pays for boundary differences on already controlled segments.

**Lines 113–118.** The critical tilted frame in [Infinity100](Infinity100.md) gives \(T_c(0)=\operatorname{diag}(1,e^{-4\alpha_c})\) and exact cancellation of the first-row linear terms. Overlap of computed intervals with zero alone cannot remove those terms. The original adjugate calculation gives 2.347467 as a valid upper bound for the quadratic charge. The new check uses the first 44 coefficients of \(Q_c^{-1}V_c\) directly and the bound two on the .2 disk from that earlier proof. It gives a bound below 2.254.

For an independent rate calculation consider the unscaled second residual \(f=g+vb\) with \(v=\chi+i-T\), \(i=\pm2\), \(w=1+A\), and \(b,g\) as in Part 3 of [TailReview120](TailReview120.md). Differentiating in the rate first gives
\[
 \partial_\alpha f=(\chi+i)g+(w^2+vT+1-\chi^2)b .
\]
Differentiate this in \(w,T\), then include the logarithmic derivatives of the row scales, \(-2/\alpha\) and \(-4-2/\alpha\). The first row changes by \(\pm(1-\chi^2)\) in its width entry. The frame arguments, state and spatial argument stay fixed. The script takes the signed difference before norms. On .2 the polynomials are bounded by .6, \(|w|\ge.4\), \(|\alpha|\in(.95,1)\), and frames cost below three. The differentiated blocks cost below \(10^6\) by the same exponential bounds. Together with the earlier inverse and transfer bounds this validates the \(10^{16}\) Cauchy cap. The independent value .478164895 to displayed precision leaves the .48 claim intact.

**Lines 123–136.** The derivative majorants 41.4 and 4.4 use the larger .05 disk, while the state changes are at the actual rate. The linear rate term is common to both endpoints and the entire segment. For coefficients of degree \(k\ge2\), integrating the derivative expansion gives \(1/k\le1/2\). This explains the denominator in \(L_\alpha\). The changes in current and delayed state are distinct. The smaller \(.02r+.001/J\) is for the unshifted state. The last fee in \(L_s\) is for the delayed frame only. The factor \(.99\) comes from the perturbation of the current inverse, after the blocks are averaged. Averaging a bound on the individual transfers alone would not prove the assertion.

**Lines 136–149.** Direct multiplication rechecks every site from \(J\) through \(M-1\) and gives less than \(4.671\cdot10^{10}\). The uniform one-step surcharge before rounding up is less than .000398301. Each factor exceeds one. The .000375 quadrature here is on chart coefficients and can exceed \(r\). The insertion of the argument at site \(M\) is later. A scalar trajectory contour of that radius would not follow. Replaying [tailcheck120.py](../computations/tailcheck120.py) gives the stated error under exact projection, finite solution and the position-uniform assumptions. The sum of spatial coefficient errors must be in the weighted norm.

**Lines 154–172.** The homotopy acts on the terminal value and the defect right sides. Invert the finite triangular derivative while the path remains inside the tube. Integration bounds its entire length by the displayed charge, so a putative first exit or finite open endpoint is excluded by the strict slack and interior invertibility. The averaged inverse proves uniqueness there and glues the local holomorphic branches. For an approximate trajectory the second continuation has moving-frame displacement at most \(G(4+2(M-J))\delta\), smaller than the remaining margin. The continued solution lies within .01 of the first spatial terms by the second-order bound \(.6(.024/.27)^2\), plus the state allowances. For an approximate and a continued state with identical delayed data, the perturbation of the averaged current derivative is strictly below .4 as in the earlier review. Thus descent identifies the approximate states. The guard uses the exact time and rate or includes their enclosures.

**Lines 172–186.** Each recovered slot pays the same geometric alias charge in the weighted norm, while the nodal error pays a different factor \((r/\rho)^k\) per slot. One position evaluated pointwise does not provide a uniform law for the implicit fold. The remainder of this review obtains a direct solve on the scalar disk and gives a separate numerical test for its samples.

## 3. Common scalar dependence and a sharper terminal comparison

The simultaneous solve is in [Transfer121.tex](../paper/Transfer121.tex). Use \(r=2^{-12}\), \(R=2r\), \(M=21000\), \(J=2450\). At any scalar position \(u\) with \(|u|<3\), the proof of Theorem 196 applies with the constant polynomial \(u\). The site equations have invertible triangular derivative in the tube, so each local implicit solution is jointly holomorphic in the mesh and position. Uniqueness on overlaps gives a single branch. Cauchy estimates at a closed radius in this note can also be obtained by increasing inner circles to that radius.

A stronger terminal estimate is essential. The old full-radius sum bound .023972 on the terminal argument would allow a defect larger than the stationary ball. In the scalar problem \(z=hv\) at \(M\) satisfies \(|z|\le (M+32)r/(1-r)<5.14\). When \(|\Re z|\ge1\), the reverse triangle inequality gives \(|e^z-1|\ge1-e^{-1}\). Otherwise use
\[
 |E(z)|=|e^{z/2}|\left|\frac{\sinh(z/2)}{z/2}\right|
 \ge e^{-1/2}\frac{\sin(2.57)}{2.57}.
\]
Indeed \(\sinh^2 x+\sin^2 t\ge(x^2+t^2)(\sin(2.57)/2.57)^2\) in the relevant strip. Thus \(|E(z)^{-1}|<8.14\) and \(|s_M|<.0198\). The homotopy price in physical coordinates is now bounded by
\[
 3G\left\{.6(.0198/.026)^{642}
 +2(M-J)\cdot2\cdot10^5(.024/.038)^{642}\right\}<10^{-65}.
\]
The smaller cap is only needed at the start, and the residual uses .024 throughout. This is a scalar bound. It does not replace a jet norm by the modulus of a scalar function.

## 4. Which derivative is being lifted

The reference map \(\mathcal L\) and full map \(\mathcal F\) in Section 639 share the same complex scalar variables, the same dyadic proposals, the same constant frame \(P\) and exactly the same polynomial row factors. The scalar variable vector \(z=((e_i),\delta,\nu)\) uses the **framed** ordinary and terminal displacements with the positions and fold centers left unscaled. The unscaled physical component rows are those in Part 2 of [FiniteOther118](FiniteOther118.md). The regular row factor \(Q_i\) is formed by jet inversion at the proposal and then represented by its degree-229 polynomial. It differs from the moving matrices in Section 625. Its norm on \(R\) is at most 3000 by the finite row tests. Its pointwise invertibility follows later from the square full Jacobian.

The reference terminal expression uses the mesh polynomial through degree 62 of the chart of spatial degree 269, composed with exact time at \(J\). At the trial center in the jet algebra the computed time is the exact time at a displaced position of norm error \(a<2\cdot10^{-80}\). On a half-unit position disk the retained composition costs below one, by the .029 time and .034 chart guards. Its changes in value and first derivative cost at most \(2a/(1-2a)\) and \(8a/(1-2a)^2\). The retained parameter in the time slope adds at most \(500\cdot10^{-89}\). This gives each framed correction below \(10^{-76}\). The derivative entry is multiplication by the first jet derivative since the terminal input is analytic substitution, with the implicit time derivative also given by multiplication. The scalar position derivative has exactly that Taylor jet.

For clarity, the following stronger bounds will also be used in Section 643. On a **variable** disk of radius .01 the coordinates in the regular states have modulus below 1.1, as does the fold center. Keep an independent **rate** disk of radius .001. The change in the rate from critical is below .00162. The change in \(e^{2\alpha}\) is below .023 and the corresponding change of the tangent is below .001. Thus \(\Re\chi>.72,\ |\chi|<.8\). In the fold denominator the lower bound \(2+.72-1.1>1.6\) gives
\[
 |w|\le(2.8+2.8(1.1)+2.1(1.1))/1.6<5.2.
\]
The representation \(b=(\alpha/2)\int_{-1}^1 e^{\alpha(T+xw)}\,dx\) covers removable zero width. Each of \(g,b\) and their first partials costs at most \(e^{|T|+|w|}\), hence \(f\) and its first partials cost at most \(6e^{|T|+|w|}\) since \(|\chi\pm2-T|\le3.9\). The ordinary preconditioned rows cost at most \(3000\cdot2\cdot6e^{3.2}\), and the derivative numerator at the fold at most \((3.9+5.2)6e^{6.3}\). The polynomial first rows and the terminal row cost less. These are below \(10^6\). This bound holds for the reference on \(R\) and for the full equations on \(r\), even though the return from \(M\) need only exist on \(r\).

At \(r\), the two preconditioned maps differ by less than \(10^{-60}\). On regular and fold rows this follows from Cauchy on the .001 rate disk, since the omitted rate is below \(6\cdot10^{-83}\). At the terminal use Part 3, then the spatial omission \(.22(.024/.040)^{270}\), mesh omission \(10^{-92}\) and the constant inverse frame factor three. The terminal cost is close enough to the target that retaining the .024 argument bound matters.

## 5. The inverse on a scalar disk

Let \(\Pi\) be Taylor projection through degree 229. Only the product **modulo** \(\epsilon^{230}\) can be replaced by a jet product. In the algebra with weighted sum norm at \(R\), let \(A\) be the square linear operator in Section 640. For a unit input in the maximum of the weighted component norms, the states forced independently of the position have norm at most \(c=270000+1.66\cdot10^8\) by the signed block calculation. The fold right side then has norm at most \(1+10c\) and both fold variables have norm at most \(8(1+10c)\). The states change by at most \(.09\) times that. These estimates give the induced bound \(L=1.4\cdot10^{10}\) on \(A^{-1}\). By construction
\[
 \|\Pi D_z\mathcal L(0)-A\|<10^{-76}.
\]

At fixed \(\epsilon\), define a scalar matrix \(B(\epsilon)\) by taking a constant input \(u\), solving the jet system with that input, and evaluating the unique degree-229 representative. This is a linear map of \(u\) with \(\sup_{|\epsilon|\le R}\|B(\epsilon)\|\le L\). For each such \(u\),
\[
 \Pi\big(D_z\mathcal L(0)Bu-u\big)
   =(\Pi D_z\mathcal L(0)-A) A^{-1}u
\]
in the jet algebra. The low slots are bounded by \(10^{-76}L\|u\|\). On \(R\) the full product before subtraction is bounded by \(H_* L\|u\|/b\) with \(H_*=10^9,\ b=.001\). The tail on \(r\) therefore costs at most \(2^{-229}\) times this bound, since \(\sum_{k\ge230}2^{-k}=2^{-229}\). Taking the supremum over unit inputs gives the operator estimate without a dimension factor. Estimating columns separately and replacing their sum by a maximum would be invalid.

The difference between the two derivative maps at zero costs at most \(10^{-60}/b\) by a scalar line argument. For \(\|z\|\le\tau=10^{-36}\) use two complex directions of norm one and radii \(b/3\) in the full equations. Mixed Cauchy gives a Hessian bound \(9H_*/b^2<16H_*/b^2\). Integration gives the last term in Section 641. This verifies
\[
 \|D_z\mathcal F(z)B-I\|<D=10^{-9}.
\]
It is a **right** defect. The matrices are finite and square. Thus \(D_z\mathcal F(z)\) and \(B\) are invertible, as are the fixed row factors by the factorization through the raw system. The bound applies also to the averaged derivative \(\overline J\) between any two points of the ball. In particular
\[
 \overline J^{-1}=B(I+D_1)^{-1},\qquad D_1=\overline J B-I,\qquad
 \|\overline J^{-1}-B\|\le LD/(1-D).
\]
For the contraction, use \(D_z\mathcal F(0)^{-1}\) itself as the frozen preconditioner. Its norm times \(16H_*\tau/b^2\) is below \(10^{-9}\). This avoids any assumption about the norm of a left defect. Existence, uniqueness and holomorphy follow. At mesh zero, the earlier finite substitute fixed point satisfies the same scalar equations in the same ball by Sections 597 and 606. Uniqueness and the invertible constant Jacobian identify the Taylor coefficients recursively. The finite replacement error in Section 606 remains essential.

## 6. Direct error in the stationary readout

Fix a candidate in the ball, and use the residual groups \(d_O,d_J,d_F\) of Section 641, with maximum \(d\). The error of the candidate is \(\overline J^{-1}\) times the residual. In \(B\) take the position output multiplied by \(h_e/2\). Through degree 229 its response on the ordinary and terminal inputs is precisely the transposed row of Section 597, including its sign. The fold input contributes \((h_e/2)(1,0)I_0\) since it is on the right side of the fold equation. The budget is hence \(7.7\cdot10^7d_O+88000d_J+.501(8)d_F\). On \(R\) one has \(|h_e|/2<.501\). The full product may contribute higher coefficients, and the true averaged inverse differs from \(B\). The sum of these two prices is bounded by
\[
 .501L\{2^{-229}+D/(1-D)\}d<8d .
\]
All inputs to this comparison are scalar residuals, lifted as constant jets only while applying \(B\).

At each quadrature node the physical discrepancy of the computed state at \(J\) from the return at its own position is bounded by Theorem 196. Equivalently the position is treated as a constant polynomial there. Multiply by three for the finite frame and include the local regular and fold residuals. The additional factor 3000 applies below \(J\) only. The output coefficient of the common tolerance is below \(1.376\cdot10^{21}\). The direct Fourier estimate uses \((r/\rho)^k\) for the nodal error and the geometric tail for the analytic stationary solution itself. The correction \(h_e\delta/2\) is sampled, with \(h_e y/2\) added analytically afterwards. At \(k=228,229\) the multiplier and the cutoff allowance give the four values in [the transcript](../computations/transfercheck121.log). All are sufficient error bounds conditional on accepted samples, accurate reconstruction and the stated physical inputs. No interval isolating either sign is implied by the budget alone.

## 7. A finite Newton budget and the cost of a correction

[Newton121.tex](../paper/Newton121.tex) · [Inequality checks](../computations/newtoncheck121.py) · [Transcript](../computations/newtoncheck121.log)

The smaller starting error uses the trial residuals **at \(r\)** and the Cauchy tail **from \(R\)**. The state, fold-center and position proposals in [transwide118.py](../computations/transwide118.py) and [larger119.py](../computations/larger119.py) use the same inputs and 340-bit dyadic midpoints. Scaling by an exact power of two changes the representative, keeping the physical polynomial fixed. The regular and terminal row factors change by at most nine even if distinct admissible frames are allowed, from the factor \(P_R^{-1}P_r\). The time centers need not agree. Use the residual and slope correction of the smaller-radius proof at its own center. The three residual budgets \(2\cdot10^{-68},4\cdot10^{-67},4\cdot10^{-80}\) give less than \(4\cdot10^{-66}\) after allowing the frame and the time adjustment. The full tail on \(r\) is at most \(2^{-229}10^6\), using Part 4 at \(R\). Add \(10^{-60}\) from replacing the equations and apply the averaged inverse. The result is below \(2\cdot10^{-50}\) uniformly, so the same improvement can be made in the alias term.

For implementation the regular current block of \(D_z\mathcal F\) is itself invertible. At the proposal the reference current block equals the identity through degree 229 by jet preconditioning. On the stationary ball its full current block differs from identity by at most
\[
 2^{-229}10^6/.01+10^{-60}/.01+1.6\cdot10^{11}\tau<2\cdot10^{-25}.
\]
The raw pivots are therefore invertible as well. At each scalar input one can propagate an intercept and position slope from the terminal equation down to site one. The two remaining fold equations have an invertible reduced derivative by invertibility of the full system and of those pivots. The terminal slope must use the derivative of the **return** at the current position. This can be computed by differentiating the time equation, terminal polynomial and regular descent in order. A derivative of a fixed observation would omit the coupling.

For an inexact update \(s_j\), measure the unscaled residual of the linearization using the exact coefficients at \(z_j\), with any interval errors included. Equivalently, a residual bound \(e\) with approximate data, a vector error bound \(a\) and an induced derivative error bound \(b'\) require \(e+a+b'\|s_j\|\le10^{-p_j}\) for acceptance. Conversion to the weighted equations costs at most 3000. The output of the linear solve then differs from the exact Newton correction by at most \(4.5\cdot10^{13-p_j}\). Taylor's remainder about \(z_j\) applied to the exact solution costs half the Hessian bound times the squared current error. This proves the recurrence in Section 643 using only points already known to be in the ball. The next error and \(\|z_*\|\) sum to less than \(\tau\), verifying the induction. The successive correction sizes in the transcript use the sum of the two neighboring error bounds. Finally a single Cauchy disk gives raw derivative at most \(10^6/(.01-\tau)<2\cdot10^8\) and the claimed residual at the last iterate.

Run both scripts with assertions enabled in the [computations directory](../computations/README.md) after the earlier interval replays. The new checks use python-flint. The first relies on the exact critical frame argument and the previous analytic .2 estimates. The second assumes the site evidence of Section 597. Neither script executes the complete quadrature or an inexact Newton simulation.

## 8. Checking the tangent to the entire return in one pass

The inexact test in Section 643 uses the actual derivative of the terminal law. Here is a sufficient local test. Fix the mesh and a current position \(Y\) in the iteration ball. Use the same state approximation \(\tilde x_i\) for the return and its derivative, \(J\le i\le M\), keeping the rate fixed. Denote the approximated derivative with respect to \(Y\) by \(\tilde v_i\). Suppose the following tests hold.

* The state trajectory passes all branch, terminal and normalized residual tests of Theorem 196 with tolerance \(\eta\), including the smallness condition.
* The tangent at \(M\) is within \(\eta\) of the derivative of the actual degree-2001 initialization. This derivative is \(F_{2001}'(s_M)\,[-s_M(1+hu_M)/(2(u_M-\sigma))]\) at the exact time. The prime here differentiates in the spatial argument.
* All computed tangent vectors have component maximum below one. At every ordinary site from \(M-1\) through \(J\), the residual
\[
 \tilde C_i\tilde v_i+\tilde B_i\tilde v_{i+1}
\]
has norm at most \(\eta\). These are the normalized derivative blocks evaluated at the approximate states with the exact parameters. They include the delayed sign. All numerical evaluation errors must be enclosed.

Put \(C=3G(4+2(M-J))=5209401600000000\). The physical state errors cost at most \(C\eta\). On the segments between approximate and exact states the Hessian of each normalized block costs below \(10^4\), by the integral representation of Part 4 with both state components below .054. In detail the second row has four second partials, each bounded by \(6e^{1.2}/.95^2\), and the first row is quadratic. Moving the two derivative blocks to the true states therefore gives a tangent residual bounded by \((1+2\cdot10^4 C)\eta\). Subtract the true differentiated recurrence. At fixed position the linear error recurrence uses the very same derivative blocks as Theorem 195 at the true trajectory. Multiplying the error vectors by the moving inverse frames is just a change of variables at this fixed input. No derivatives of those frames occur. The inverse current bound two, terminal frame bound four, transport \(G\) and final frame bound three give
\[
 \|\tilde v_J-\partial_Y x_J^{\rm ret}\|
 \le C(1+2\cdot10^4 C)\eta .
\]
The cap one on computed derivatives is mild. For example the true derivative has norm at most .108 by the half-unit position disk and Theorem 196.

In an actual acceptance check also test \(|(s_j)_\delta|\le10^{-49}\) directly on the proposed correction. The terminal row of the unscaled Newton residual computed with the two approximations then differs from its exact value by at most
\[
 C\left(1+10^{-49}(1+2\cdot10^4 C)\right)\eta < 5.3\cdot10^{15}\eta
\]
for positive tolerance, with equality zero at zero tolerance. In particular, at step \(j\), choose \(\eta=10^{-p_j-17}\) and require the approximate raw terminal linear residual to fit half of \(10^{-p_j}\). This is sufficient for that row after accounting for all other arithmetic in the half-budget. The remaining rows of Section 643 are still tested separately. This test is conditional on the actual value and tangent enclosures, and it does not use the eventual error of an accepted step to certify that same step.
