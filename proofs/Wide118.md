# A larger domain by retaining cancellation in the first 45 raw coefficients

[Audit and notation](ChartReview118.md) · [Verifier](../computations/wide118.py) · [Output](../computations/wide118.log) · [Triangular system](../computations/rawlog103.py) · [Parameter estimates](Gauge117.md)

Use the hypotheses of Theorem 164, including the physical analytic parameter identifications and the removability in Section 420. Define
\[
 B_M(D,s)=\sum_{i=1}^M s^i\left(\sup_{|\epsilon|\le D}|A_i^{\rm reg}|+
                         \sup_{|\epsilon|\le D}|T_i^{\rm reg}|\right).
\]
The following are strict upper bounds. They remain valid under decreases in any of the three inputs.

| Mesh \(D\) | Spatial \(s\) | \(M\) | Upper bound on \(B_M\) |
|---:|---:|---:|---:|
|.009|.032|641|.139|
|.009|.035|641|.157|
|.009|.036|641|.191|
|.008|.039|641|.189|
|.007|.040|641|.207|
|.006|.040|641|.223|
|.006|.032|951|.149|

Repeated use of absolute values in the low-degree Cramer solves is costly. Instead, retain the signed Taylor coefficients of the two pole-scaled raw fields in the mesh variable. Use a separate, short majorization at a larger mesh radius to pay for their Taylor remainders. Only then revert to the positive recurrence for the higher spatial degrees.

## 1. Pole orders and an outer circle

Use the pencil \(P,Q,U,V\), determinant \(\Delta\), equilibrium functions and notation of [the chart audit](ChartReview118.md). Here \(A_n,T_n\) denote the **raw** fields in the spatial variable, \(T_1=1\). Put
\[
 R=.027,\quad d_n=\lfloor(n-1)/2\rfloor,\quad
 \widetilde A_n=\epsilon^{d_n}A_n,\qquad
 \widetilde T_n=\epsilon^{d_n}T_n.
\]
For \(1\le n\le45\) the scaled fields extend analytically to the closed disk of radius \(R\). First, the analytic rate from the .05 disk obeys
\[
 |a-.957504|\le10^{-7}+.065980 R/.05
\]
by the nonconstant Wiener bound on that disk. The first coefficient \(A_1=(1-z)/(2+c+(2-c)z)\) has unit denominator there, since \(2|c|>|2-c|R\). For \(2\le n\le45\), the identity
\[
 \Delta(a,z^n)=\Delta_0(1-z^{n-1})(1-rz^{n+1})
\]
and the circle tests of Part 2 of the chart audit exclude any zero in the punctured disk. Indeed the lower bounds on \(|\Delta_0|\) and \(1-|r|e^{(n+1)L/2}\) hold throughout, \(L=-\log(1-R)\), while \((n-1)L/2<\pi\). At the origin the factor \(1-z^{n-1}\) is 2 for even \(n\), and has a simple zero for odd \(n>1\).

In each nonlinear product of \(k\ge2\) positive spatial degrees \(i_j\) summing to \(n\), the sum of the preceding pole orders is at most \(\lfloor(n-k)/2\rfloor\). This is at most \(d_n\) in even degrees and \(d_n-1\) in odd degrees. Cramer's rule therefore proves the claim inductively. This argument does not use regular-chart removability.

Run the positive raw recurrence of Part 2 of the chart audit at \(D=R,\ X=.001\). The positive input \(X\) here is simply a weight for the raw spatial coefficients. No bounds for \(\ell_*\) or \(\beta\) on that circle are required. Initialize by
\[
 X\frac{2+R}{2|c|-|2-c|R},\qquad X
\]
with the maximum of the first bound over the 64 rate boxes. Apply the generic Cramer bounds starting already with \(n=2\), without special treatment of degrees two and three. The quadratic and cubic tensors and \(J=Y^4/(24(1-Y/4))\) are precisely those of Part 2. The computed second determinant factors exceed .54 in modulus and the full determinants exceed .005 on the circle. Use integer ceilings in units of \(1/S\), \(S=2^{512}\), in place of the earlier denominator. If \(Y_n\) is the integer sum of the two resulting slots, the maximum principle gives
\[
 \sup_{|\epsilon|\le R}|\widetilde A_n|,
 \quad\sup_{|\epsilon|\le R}|\widetilde T_n|
 \ \le W_n=\frac{R^{d_n}Y_n}{S X^n}.
\]
The verifier tests \(W_n<10^{34}\) individually. It retains the sharper separate \(W_n\) in the next step.

## 2. Signed Taylor computation

The routine seed takes the triangular system from the recorded version of [rawlog103.py](../computations/rawlog103.py), changing the initial enclosure and returning both full arrays before any quotient normalization. The digest checks identify the code. The following verifies the formulas.

Use 300 decimal digits for [the critical bracket](../computations/cycle104.py) and the signed computation. The bracket encloses the positive critical solution of \(\tanh(2a)=a\) by a sign change and a negative derivative throughout the final interval. The constant term of \(\Delta(a,z)\) vanishes by the critical equation and the exact rate identity. At each positive mesh order \(j\), subtract the current residual coefficient divided by \(\partial_a\Delta(a_c,-1)\) from the rate coefficient. The verifier proves this derivative avoids zero. Only the constant derivative enters since the correction starts in order \(j\). Residual interval inclusion of zero is a consistency check.

In the unscaled variables define
\[
 E_\pm=e^{a(T\pm(1+A))},\qquad
 F=\frac{E_+-E_-}{2(1+A)}.
\]
Their constant terms are \(e^{\pm a}\) and \(b=\sinh a\). In the triangular system all positive spatial slots of these series are scaled by \(\epsilon^{d_n}\) as well. For products splitting \(n=i+(n-i)\) into positive slots, the required compensating factor is
\[
 \rho_{n,i}=\epsilon^{d_n-d_i-d_{n-i}}=
 \begin{cases}1&n\ \text{even and }i\ \text{odd},\\
                \epsilon&\text{otherwise}.
 \end{cases}
\]
Differentiation in the spatial variable and multiplication by \(1+A\) respectively give
\[
 \widetilde E_{\pm,n}
 =a\left((\widetilde T_n\pm\widetilde A_n)e^{\pm a}
   +\frac1n\sum_{i=1}^{n-1}i(\widetilde T_i\pm\widetilde A_i)
        \widetilde E_{\pm,n-i}\rho_{n,i}\right),
\]
\[
 \widetilde F_n=(\widetilde E_{+,n}-\widetilde E_{-,n})/2
      -b\widetilde A_n-\sum_{i=1}^{n-1}\widetilde A_i\widetilde F_{n-i}\rho_{n,i}.
\]
Set the unknown current slots equal to zero in these two formulas for the residual computation. Write \(C(X,Y)=\sum_{i=1}^{n-1}\widetilde X_i\widetilde Y_{n-i}\rho_{n,i}\). The two nonlinear residuals are then
\[
 d_*=Q C(A,T),\qquad
 h_*=(1-rx)\big((\widetilde E_{+,n}+\widetilde E_{-,n})/2+
                 (2+c)\widetilde F_n-C(T,F)\big)-4\widetilde F_n,
 \qquad x=z^n .
\]
This follows from the first-row product and the second row \(R_- -rxR_+\) of the chart audit. For odd \(n>1\) both residuals have the exact factor \(\epsilon\) by the split formula. Cancel it against the simple determinant zero by shifting all three series one place. The cancellation is analytic and does not rely on an interval containing zero. The remaining determinant series has a certified invertible constant. Use
\[
 \widetilde A_n=(Q h_*-V d_*)/\Delta,\qquad
 \widetilde T_n=(U d_*-P h_*)/\Delta
\]
with that cancellation when needed. Recompute the current \(E_\pm,F\) slots using the solved inputs before proceeding. The mesh cap is \(128+45+4=177\). Every coefficient series used in the final norm has verified precision at least 128, including after each chain of odd-degree divisions.

## 3. Return to the target circle

For \(u=D/R\le1/3\), Cauchy's formula bounds the norm of either scaled field \(H_n\) on the target disk by
\[
 V(H_n)=\sum_{j=0}^{127}|[\epsilon^j] H_n|D^j
                       +W_n\,\frac{u^{128}}{1-u}.
\]
The use of a larger circle only for the first 45 raw degrees avoids assuming any such extension for the higher ones. On the target circle, put \(L_D=-\log(1-D)\) and
\[
 X=(1.5608+.03205\cdot100D)s
       \left(1-\frac{s^2}{2D-L_D}\right)^{-(.5+.00962\cdot100D)} .
\]
For degree one use the initialization from Section 1 at the new \(D,X\) with the rate enclosure \(10^{-7}+.012443\cdot100D\) about .957504. For degrees 2 to 45 initialize the two positive slots by upward rounding
\[
 X^n D^{-d_n}V(\widetilde A_n),\qquad
 X^n D^{-d_n}V(\widetilde T_n).
\]
These are raw bounds only on \(|\epsilon|=D\). Compute the quadratic, cubic and rational remainder arrays even while the slots are initialized this way. For \(46\le n\le M\) apply the generic positive Cramer recurrence of the chart audit. Every degree passes the same determinant tests on the target mesh circle. The fixed denominator remains \(2^{512}\), and parameter, norm and tail arithmetic use outward ball enclosures.

By the binomial majorant in Part 2 of the chart audit, \(X\) dominates the absolute sum of the inner series \(\ell_*\xi(1+\xi^2/h)^{-\beta}\) at \(s\), with a single common coefficient majorant over the circle. Thus the sum of the two positive slots through degree \(M\) bounds the sum of separate circle suprema for the composed coefficients. The exact removability of [Section 420](../paper/Regular105.tex) allows the maximum principle separately for each composed coefficient. This proves the displayed table. The conclusion concerns finite spatial degrees. It supplies no sign test without additional estimates on the transported coefficients.

Run python -B wide118.py from the [computations directory](../computations/README.md) with python-flint 0.9.0 and the companion files beside it. Also replay gauge117.py for the upstream analytic estimates. The transcript values are enclosures of the computed bounds.

A replay using 345 decimal digits for the signed computation, 320 bits for the target bounds, 132 retained Taylor coefficients and a fixed denominator of 2 to the power 576 passed all seven comparisons. It printed the same upper bounds at the displayed precision.
