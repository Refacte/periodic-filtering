# Computing the nonlinear correction and testing the information it needs

[Sections 598–601](../paper/Research118.tex) · [Numerical inputs](FiniteWide118.md) · [Exact checks](../computations/layers118.py) · [Stopping theorem](../lean/Layers118.lean) · [Triangular covering](../lean/Box118.lean)

## Theorems 174 and 175

Use the position and the fold center, both components of each of the regular states, and the terminal equation at site 2450. Work in the mesh parameter, modulo its 230th power. Any nonzero scalar rescaling of that parameter gives the same order filtration. At a zero of the original equations modulo degree 63, pad each variable separately. Evaluate the original equations on the padded tuple. Appending zeros to the residual evaluated in the smaller ring would destroy precisely the terms being sought.

For the actual analytic functions, the residual, gradient and higher differentials must act through substitution and multiplication of jets. In particular the derivative at the selected terminal orbit must be the derivative of that orbit with respect to position. A free complex analytic map on a finite-dimensional vector space need not preserve the order filtration. This is why Theorem 175 specifically requires Taylor substitution in the ring. For a regular inverse, an exponential, a removable quotient or a logarithm on the chosen branch, the rules follow by expanding around the constant term. For a limit of such laws, truncated identities must persist, for example by uniform convergence and Cauchy's formula on smaller position balls. One must use the actual higher derivatives in any numerical implementation.

Let \(A\) be the Jacobian of this whole residual at the padded tuple. Nonsingularity of \(A(0)\) is a hypothesis. A sufficient test is invertibility of every current block and then of the eliminated two by two matrix after propagating the exact terminal slope. This follows by solving the inhomogeneous linear equations in order and checking the homogeneous kernel. The estimate on the inverse in the approximate calculation refers to the matrix evaluated there. In particular it cannot simply be substituted for an exact terminal derivative. With the hypothesis, write \(A=A(0)(I+D)\), where \(D\) has order at least one. The inverse uses the finite alternating geometric polynomial in \(D\).

The linear defect \(a\) has order at least 63, the quadratic correction \(b\) at least 126. Write
\[
 c=A^{-1}\{2Q(a,b)+C(a,a,a)\}.
\]
Then \(c\) starts at 189. In \(Q(a+b+c,a+b+c)\) only \(Q(a,a)\) and the two mixed terms in \(a,b\) survive. In the cubic only the pure \(a\) term survives. This checks the formula by substitution, independently of the fixed point proof. Any difference of two putative solutions gains at least 63 orders after applying the map, whence their equality. In coefficient order, only the following tensor entries can occur.

| Input | Power already supplied | Last required mesh index |
|---|---:|---:|
| Residual evaluated on the padded tuple | 0 | 229 |
| First derivative, or its inverse acting on the defect | 63 | 166 |
| Second derivative | 126 | 103 |
| Third derivative | 189 | 40 |
| Fourth or higher | at least 252 | none |

These limits concern tensor coefficients in the equations after analytic division. To obtain a divided expression one may need extra entries from its numerator. For a dual row the bound concerns its restriction to the allowed right hand sides. The unrestricted dense inverse need not truncate there. For \(c\) alone, the row needs the inverse only through 40. For two real coefficient functionals collect the targets as a vector. Solve once for \(a\), once for \(b\), then use the projected linear solve of Section 595 on the last term. This is an algebraic count of solves with the same linear operator. Constructing its factors, the requested rows and the terminal inputs has a cost of its own.

The example with \(T(x)=\epsilon^{63}+(1+\epsilon^{39})x^2\) has difference \(2(1+\epsilon^{39})^2\epsilon^{189}\) between iterates three and two. Its coefficient at 228 is four. Among the exact tests are seven dense signed coefficient arrays, comparison with the original equation including a nonzero quartic tensor, and a separate reversed convolution for each requested row. For a general initial agreement through degree \(m-1\), cubic truncation works at \(4m\ge230\). With \(m=57\) the fourth power can affect exactly degree 228. A degree-62 numerical proposal with small errors in the lower slots lacks this algebraic property. It must be replaced by enclosures of the actual lower solution and Taylor data, or supplemented by an explicit error proof.

## Theorems 176 and 177

Use the position ball, frame and constants of [the terminal estimate](Orbit118.md). At \(r=2^{-12}\), put \(\xi=\epsilon/r\) and choose a vector \(v\) of signs attaining the sum of the absolute entries of the constant terminal row. The entries are real. For a zero entry either sign suffices. The sign vector need only exist. It is not fitted to the values of the two outputs.

For real \(x,y\in[-1,1]\) let
\[
 Z=v(10^{-61}x\xi^{228}+10^{-60}y\xi^{229}).
\]
Use the exact regular polynomial at the exact terminal time as the new terminal law, plus \(P Z\) for the constant finite frame \(P\). This law is holomorphic in position. Its discrepancy from the polynomial is at most \(12(10^{-61}+10^{-60})\) in the moving frame uniformly for all allowed positions. For the smaller radius the two monomials shrink by \(4^{-228}\) and \(4^{-229}\). The frame bounds still apply. This construction keeps the available terminal comparison and the finite equations while deliberately dropping the independent equation selecting the infinite orbit.

In the finite equation leave the entire \(Z\) inside the allowance \(E\) when proving existence. Hence the original state and fold balls and gains work without any change of the tests on the centers. In extracting the output split \(\eta_J=Z+e_J'\). The new law is the exact degree-269 chart plus this explicit forcing. The only charges in \(e_J'\) are the omitted mesh slots of the chart, the time value and slope estimates, and the position Taylor remainder. Thus
\[
 \|e_J'\|\le3(4\cdot10^{-93}+10^{-76}+5d^2)<4\cdot10^{-76}.
\]
With the same regular and fold bounds the stripped error after separating \(R_JZ\) is less than
\(7\cdot10^7 A+70000(4\cdot10^{-76})+.501\cdot8 A_0<10^{-69}\).
The nonlinear dependence of all those errors on both parameters is allowed. In particular the construction does not infer a sign from the affine prediction.

The fixed point iterations may start with the affine state at a prescribed fold displacement, and with zero displacement for the outer iteration. The residual, slope, transfer and preconditioner are evaluated by substitution, addition, multiplication and inversion of units. These operations commute with projection to a smaller jet ring. The time root does too, by its convergent iteration in the exponential coordinate. When two inputs agree through 228, a change only in the last coefficient of the explicit forcing is invisible through 228 at every inner iteration. Taking the inner limit preserves this identity. Induction in the outer iteration, and passage to the limit, prove independence of the first readout from \(y\). The same argument one slot lower proves independence of both parameters below degree 228 in the stripped series. Continuity in the real parameters follows by uniform convergence on the common contraction balls. The original terminal estimate for the physical branch is not used to infer filtration for an arbitrary unknown holomorphic law. This argument uses the explicit family just defined.

Set \(a=[\xi^0]R_Jv\) and \(b_1=[\xi]R_Jv\). The script checks \(a>58000\) and \(|b_1|<70000\) by the norm of the whole row. Normalize by the positive scale times \(10^{-61}\) in the first coordinate and the **negative** scale times \(10^{-60}\) in the second. In each coordinate the error beyond
\[
 ax,\qquad ay+0.1 b_1 x
\]
is less than one. Indeed for the first it is at most
\[
 \left(\frac{10^{440}+40}{3\cdot10^{671}}+10^{-69}\right)10^{61}<1
\]
and the second denominator is larger. With the cross term charged, both errors relative to the diagonal map cost less than 7001. Apply the two successive real intermediate value arguments of Theorem 176. The scalar products needed to unscale the resulting box are checked independently in [layers118.py](../computations/layers118.py), using the factorial normalization and a ball for the constant \(b\).

This is a lower bound on the ambiguity of the **finite equations with that terminal information**. It does not assert that the physical solution has a large coefficient. Among other data, the actual dynamics above the terminal site can constrain the allowed directions of the two highest Taylor coefficients. They are precisely the directions exploited here. A further proof needs to use such constraints or supply a much sharper terminal comparison. No number of additional iterations of the finite contraction alone can remove this ambiguity.
