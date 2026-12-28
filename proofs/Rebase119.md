# Changing the coefficient norm at the stationary fold

[Site computation](../computations/larger119.py) · [Ledger](../computations/ledger119.py) · [Interval output](../computations/larger119.log) · [Previous proof](FiniteWide118.md) · [Line audit](FiniteReview119.md)

## 1. What can be enlarged

Write \(J=2450,\ r=2^{-12},\ R=2r\). Use the sum of absolute coefficients with weight \(R^k\), equivalently the ordinary sum in \(\xi=\epsilon/R\), through degree 229. For states use the maximum component norm and for matrices its row sum bound. At \(r\) the infinite orbit in the critical moving frame is within \(W_J<1.11\cdot10^{-116}\) of the **exact chart of spatial degree 641**. In fact the error is at most \(W_J/1000\). Apply the proof of Section 593 with the same centers and smaller tubes. The residual charge is at most \(.0006 W_j/j\) and the available slack is \(.01 W_j/j\). Cutoffs start with zero error. Convergence and the identity of their limit persist. This sharpening is weaker than the one in [the orbit audit](OrbitReview119.md) but suffices here.

For every position jet of norm at most three at \(R\) its norm at \(r\) is at most three. The exact quotient-ring solution in the smaller norm therefore applies. Extend its **difference** in physical coordinates from the exact 641 chart to the larger norm, paying the factor \(2^{229}\) once. The error is at most
\[
 3\cdot1.11\cdot10^{-116}\,2^{229}/1000.
\]
The three converts the moving frame at the smaller radius. All finite-dimensional norms here give the same topology, so holomorphic dependence persists on the larger-norm ball. We do not reapply the infinite-orbit estimates with twice their permitted mesh radius. Nor do we pay this factor on the much larger error of cutting at spatial degree 269.

## 2. Time at the larger radius

Use the exponential coordinate of Theorem 170 with \(a_J=R\) for the time equation alone. For \(v\) in the .02 relative ball about \(J\), \(\|hv\|/2<.612\). The same sinh quotient factorization proves the self-map bound with \(t=.612\), spatial norm below .029 and contraction below .002. The exact time root agrees with the old one on restriction because the scalar branch and the triangular equations are unique.

The finite center \(\widehat u\) is proposed by Newton iteration. Large intermediate errors in a proposal are harmless if the original equation is verified. The scalar constant of \(\widehat u\) is the positive root neighborhood, as checked by the real log and inverse square root with finite intervals. Logarithms of jets are local at their nonzero positive constant terms. In particular a formal logarithm need not be expanded by a geometric series about 1. The proof of [the old shift test](FiniteOther118.md) applies to the extra numerator slot. The direct checks now give
\[
 \|\log((1+h\widehat u)/\widehat u)\|<10,\quad
 \|(\widehat u-\bar\sigma)^{-1}\|<.001,\quad
 \|\widehat s\|<.02660.
\]
The bars use the 63 available mesh slots. The omitted rate and sigma errors are each below \(6\cdot10^{-83}\) by the .01 estimates. Thus the exact time residual at the center is below \(2\cdot10^{-80}\). It corresponds to the true time at a shifted trial position \(y+\rho_t\). Indeed
\(\|\widehat v-J\|\le3+20+2\cdot10^{-80}<.02J\)
by the residual identity, so this is the contraction branch. Exponential inversion here uses the removable quotient with one more log slot and the scalar log. The branch of the second logarithm follows by the equality of the real scalar constants.

The center position has norm below two. By Cauchy on lines of radius \(1/2\) the derivative of \(s\) has norm at most \(2(.029)\) throughout the tiny displacement region. For \(\|\delta\|\le d=10^{-36}\), both the moved and initial arguments therefore cost less than .02661. This tighter local spatial bound is essential. The slope at the shifted position is \(-s(1+hu)/(2(u-\sigma))\). Replacing \(\sigma\) by the retained value changes the slope by less than \(10^{-89}\) by the inverse difference formula, using \(\|\widehat u\|\le2.1J\). The retained chart norm below one on .034 gives derivative at most 500 here. Its composition with time costs below one throughout the half-unit position disk. The time shift and slope error cost less than \(10^{-76}\) in the affine expansion. The rest is bounded by \(5d^2\) by summing the Cauchy tail of the composition.

## 3. State and fold estimates

After the preceding norm change discard spatial degrees 270 to 641 at the same argument. By Theorem 169 their cost is at most
\[
 \frac{.207}{1-R/.007}(.02661/.040)^{270}<3.58\cdot10^{-49}.
\]
Mesh orders 63 and higher of the remaining chart cost below \(4\cdot10^{-74}\) there. Multiplying the sum of the physical errors by three for the constant finite inverse frame gives the terminal allowance
\[
 E=1.3\cdot10^{-48}.
\]
The uniform comparison with the full chart is used at the actual displaced position. It is not differentiated at this step.

Take \(V=d=10^{-36}\). For the regular, regular Lipschitz and fold charges use
\[
 A=10^9V^2+10^{-69},\quad L=2\cdot10^9 V+10^{-60},
 \qquad A_0=10^{20}(3V+d)^2+10^{-69}.
\]
All previous state guards hold at the new radius. For the .001 auxiliary rate disk use the nonconstant rate check below .00062, allowing inessential scalar enclosure error within .000001. More precisely the zero coefficient has radius below \(10^{-90}\) by the stored critical bracket, and the nonconstant part is bounded by \(.012443 R/.01<.000608\) by the .01 coefficient sum. Thus the total rate increment is below .00162. The exponent change at twice the rate costs below .023 and \(e^{-4\alpha}\) costs below .03. Geometric inversion about the scalar center gives \(\|\chi\|<.8\). All the derivative bounds of Parts 2 and 3 of the finite audit therefore apply. Cauchy for the missing rate slots after the regular preconditioner costs below \(2\cdot10^{-71}\) for each block, including for the two state derivatives before the finite frame changes. The fold perturbation on the auxiliary rate disk of radius \(10^{-7}\) costs below \(10^{-71}\). The stated additive floors absorb these costs.

The enlarged arithmetic replay uses 340 bits, a direct evaluation through degree 229, and a new interval check on the defining equations after rescaling each center. The old 63 input slots are not treated as an exact solution. The two transposed and forward evaluations share derivative data. The identity comes from Theorems 171 and 172. The observed maximum terminal gain exceeds 269657, so a first attempt to reuse an allowance of 250000 failed. The final replay guards are
\[
 P_*<270000,\quad C_*<1.66\cdot10^8,\quad
 \|z_J\|<3.4\cdot10^{-48},\quad \max_{1\le i<J}\|z_i\|<1.2\cdot10^{-49}.
\]
All slopes cost below .09. Consequently the affine intercepts cost below \(2.1\cdot10^{-41}\). With \(\rho=4\cdot10^{-43}\) we have
\[
 P_*E+C_*A<\rho,\qquad C_*L<4\cdot10^{-19},\qquad
 2.1\cdot10^{-41}+.09d+\rho<V .
\]
For the eliminated fold the actual signed bound \(\|b_1\|<10^{-80}\) is a separate test, independent of the coarse bound at other sites. The fold residual costs below \(4\cdot10^{-80}\), \(\|H\|<10,\ \|I_0\|<8\). The nonlinear map costs below
\[
 8(14\cdot10^{-80}+10\rho+A_0)<3.21\cdot10^{-41}.
\]
It thus contracts on the half ball with gain below .000065. This solves for the stationary position in a neighborhood whose identification requires a separate comparison.

The constant matrix of the fold and regular system at the old physical solution is invertible by Part 6 of the finite audit. For clarity, the old half ball of radius \(10^{-46}/2\) alone would not suffice to identify the new scalar displacement from \(3.21\cdot10^{-41}\). Instead at the old radius put both fixed points in a **common larger** ball \(d=10^{-36}\). The same new state and fold maps restrict as algebraic substitutions. The dyadic midpoints of the proposals and frames agree after rescaling, since multiplication by an exact binary power commutes with these midpoints. The old smaller fixed point is in the new half ball at the old radius. Its state distance from the affine states is below \(2\cdot10^{-52}<\rho\). The enlarged solution also restricts into those larger state and fold balls. At the old radius all the new bounds hold by restriction, or by using the old constants with \(V=d=10^{-36}\) and the improved smaller-radius terminal error. Thus uniqueness on these common balls identifies the solutions through all degrees. In applying this argument one uses the same time center in the affine model, or re-centers as follows. The two computed time centers are exact times at positions within \(2\cdot10^{-80}\) of the same input. Their terminal affine expansions differ by less than \(10^{-75}\) including the slopes times \(d\), by the same time shift estimates above. Their propagated difference is below \(10^{-69}\), which fits the slack of the state ball.

## 4. Extraction

The summed projected gain is below \(7.7\cdot10^7\) and the terminal row norm below 88000. Hence the stripped error costs at most
\[
 7.7\cdot10^7 A+88000E+.501\cdot8 A_0<1.15\cdot10^{-43}.
\]
The absolute multipliers for 228 and 229 are below \(7.2\cdot10^{602}\) and \(1.28\cdot10^{605}\). The scaled affine values have magnitude below \(10^{440}\), and the comparison costs less than 40. The resulting absolute bounds are \(8.3\cdot10^{559}\) and \(1.5\cdot10^{562}\). The arithmetic implications in the last step also have Lean proofs in [Readout119](../lean/Readout119.lean).

The ledger assumes the interval guards, the analytic identification from the preceding work, and the explicit derivative estimates. The lower bound 51 and the upper bound of Theorem 139 are unchanged.
