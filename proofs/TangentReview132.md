# Critical tangent of the physical first-residual row

[Reproduction](../computations/tangent132.py) · [Physical state bounds](FiniteWide118.md) · [Moving frame](Infinity100.md) · [Critical transfer entries](NativeReview125.md)

Use the selected **infinite** critical solution at mesh zero. Write \(R\) for the first residual of Section 839, at fixed fold center when differentiating the state. Write \(H_0=-1/(2R_Y)>0\) for the constant multiplier of the first-residual calculation. In this normalization \(3.938<H_0<3.939\). The \(H_0\) in the code for the critical frame denotes a determinant instead. At the physical fold \(R_t=0\), so fixing the fold center gives the same first derivative as allowing it to follow the stationary equation.

## 1. An interval row for the infinite solution at 2450

Let \(\alpha\) be the positive critical root of \(\alpha=\tanh(2\alpha)\), \(\chi=\tanh\alpha\), \(r=\exp(-4\alpha)\). Use the exact constant frame
\[
 P_c=\begin{pmatrix}1&1\\\chi&\chi-2\alpha\end{pmatrix}.
\]
In [Infinity100](Infinity100.md) the first column of \(P_0\) is \((1/\chi,1)^t\). Its second column is \((1,\chi-2\alpha)^t\), since \(2(r-1)/(r+1)=-2\tanh(2\alpha)\). Thus
\[
 P_c^{-1}P_0=\operatorname{diag}(1/\chi,1),\qquad
 P_c^{-1}P_1=\operatorname{diag}(1/\chi,1)S
\]
with zero second row exactly. These identities concern the exact constant frame used here. The floating-point frame of the older affine calculation was rounded at the two lower entries.

Use [Sections 596–597](../paper/Research118.tex) and [FiniteWide118](FiniteWide118.md). At the physical solution each state displacement from the retained trial is bounded by \(10^{-46}\) in the old finite frame, whose norm is less than three. The fold-center and position displacements are below \(1.61\cdot10^{-50}\). Accordingly [tangent132.py](../computations/tangent132.py) takes the 340-bit constant proposal midpoints from the same archived jets and puts a radius \(3\cdot10^{-46}\) around **each physical coordinate** at sites \(1,\ldots,J\) and the fold. The proof of the state bounds uses the true terminal jet with its comparison error. No identification of a finite stationary inverse with the infinite derivative is needed.

At site \(i\) put \(C_i=\partial(g_i,f_{-,i})/\partial x_i\), \(D_i=\partial(G_i,F_i)/\partial x_i\), in unscaled rows as in [prefix114.py](../computations/prefix114.py). At fixed \(t\) the first row at site 1 equals
\[
 R_{x_1}=(-f_{-,w}/(2+\chi-t),-1)D_1 .
\]
From \(g_i+G_{i+1}=f_{-,i}-F_{i+1}=0\) the update to the row \(u_i=R_{x_i}P_c\) is
\[
 u_{i+1}=u_i P_c^{-1} C_i^{-1}\operatorname{diag}(-1,1)D_{i+1}P_c.
\]
All 2449 current determinants are checked negative on the rectangles, with the actual \(\alpha\) enclosed by the signed coefficient input. In these exact constant-frame coordinates the result at \(J=2450\) is
\[
 14770<u_{J,1}<14771,\qquad -144<u_{J,2}<-143 .
\]
The same test verifies \(1.3456<1/\chi<1.347\) and the absolute bounds \(.148,.502\) for the first row of \(P_c^{-1}P_1\), using the critical frame initialized by [infinity100.py](../computations/infinity100.py).

Set \(L_j=H_0R_{x_j}P(s_j)=(a_j,b_j)\). For \(|s_J|\le .0205\) this gives
\[
 a_J/H_0>14770(1.3456-.0205\cdot .148)>19829,\qquad
 |b_J|/H_0<144+14771\cdot .0205\cdot .502.
\]
Consequently \(a_J>78000\) and \(|b_J/a_J|<.016\). The common sign convention matters for the tangent limit, though it does not affect the ratio.

## 2. Passing from the degree-60 critical transfer to the true transfer

In the exact critical coordinate put
\[
 v_j=j+Y+\sigma\log v_j,\qquad s_j=(-1)^jv_j^{-1/2}.
\]
Here \(1.8<Y<1.9\), \(1.88<\sigma<2\) and the large root satisfies \(j<v_j<1.02j\) for all \(j\ge2450\), by monotonicity of \(v-\sigma\log v\) and testing the two endpoints. In particular \(s_j\) is real and \(|s_j|<.0205\). The upper bound \(v_j\le j+32\) on the earlier finite interval should **not** be extrapolated to infinity. The second spatial argument is exactly \(X(s_j)=s_{j+1}\).

The critical right-germ comparison in [Infinity100](Infinity100.md) gives
\[
 \|x_j-f(s_j)\|_\infty\le 3\cdot10^{-17}(36/j)^{20}=\delta_j
\]
for the pair \(f\) of degree 60, with the same bound at \(j+1\). This uses the identification of the selected critical branch with the right germ. For either input it also follows from the critical chart and shrinking tube, with still smaller error at these sites. Keep the frame inputs fixed and interpolate only the states. All state components lie in the .054 disks of [Orbit118](Orbit118.md), Part 3. For normalized rows \(Q,V\) in the moving frames, let \(Q_c,V_c\) denote the corresponding blocks at \(f(s_j), f(X(s_j))\). With \(T=Q^{-1}V\), \(T_c=Q_c^{-1}V_c\), the derivative charges give
\[
 \|Q_c^{-1}\Delta Q\|\le1.1(22.5)\delta_j<10^{-9},\qquad
 \|T-T_c\|\le\frac{1.1(4.6+22.5\cdot1.002)}{1-10^{-9}}\delta_j
 <31\delta_j<v_j^{-3}.
\]
The last comparison follows at \(J\) and then by \(j^{-17}\) decay after multiplying by \((1.02j)^3\). There is no rate or shift perturbation at zero mesh. The common row scaling of the regular residuals cancels in the transfer.

The critical matrix bounds of [NativeReview125](NativeReview125.md) at real input give
\[
 (T_c)_{11}\ge1+1.474/v_j,\quad |(T_c)_{12}|\le.722/v_j,\quad
 |(T_c)_{21}|\le.0035,\quad |(T_c)_{22}|\le.023.
\]
The delayed derivative in \(V\) already includes the negative sign of its second residual component. Thus the actual row evolves by \(L_{j+1}=-L_j T_j\). If \(|b_j/a_j|\le.016\), with \(e=J^{-3}\), then
\[
 -a_{j+1}/a_j\ge 1-e-.016(.0035+e)>.99994,\quad
 |b_{j+1}/a_{j+1}|
 \le\frac{.722/J+e+.016(.023+e)}{.99994}<.00067 .
\]
Induction protects the row for all \(j\), including the signs \((-1)^ja_j>0\). A uniform positive lower bound on this one-step factor does not by itself give the growth rate.

## 3. The tangent gives the leading constant

Differentiate with respect to \(Y\) on the true branch at mesh zero. Every dependence of the first residual on \(Y\), with \(t\) held fixed, passes through \(x_j\). This gives the exact relation
\[
 L_j P(s_j)^{-1} x'_j(Y)=H_0 R_Y=-\tfrac12.
\]
The critical estimate for \(x_j-f(s_j)\) is locally uniform on the complex \(Y\)-disk of radius one by the same right-half-plane bound. Cauchy therefore gives an \(O(j^{-20})\) derivative error. From the time equation,
\[
 s'_j=-\frac{(-1)^j}{2v_j^{3/2}(1-\sigma/v_j)},\qquad
 f'(0)=\ell P_0 e_1,\qquad \ell=(2W)^{-1/2}>0 .
\]
The last normalization is the leading center coefficient in [profiles99.py](../computations/profiles99.py) and its exact triangular identification. Since \(P(s_j)^{-1}=P_0^{-1}+O(v_j^{-1/2})\), the tangent in this frame equals
\[
 P(s_j)^{-1} x'_j(Y)
 =-\frac{(-1)^j}{2v_j^{3/2}}\left(\ell e_1+O(v_j^{-1/2})\right).
\]
The ratio estimate from Part 2 now makes the error in the row contraction \(O(|a_j|v_j^{-2})\), regardless of any prior bound on \(|a_j|\). Divide the identity by the nonzero first row entry, or equivalently factor it before taking the limit. This gives
\[
 \boxed{\displaystyle\lim_{j\to\infty}\frac{a_j}{(-1)^j v_j^{3/2}}=\frac1\ell .}
\]
The sign here uses \(H_0=-1/(2R_Y)\), the positive character at even sites and the normalization \(P_0e_1=(1/\chi,1)^t\).
