# Enclosing the second-order constant

This supplement proves the enclosure in Theorem 94. Read [Shift102.md](Shift102.md), [Cutoff-review103.md](Cutoff-review103.md) and [Chart102.md](Chart102.md) for the definitions and existence of the derivatives. The verifiers are [psecond103.py](../computations/psecond103.py) and [constant103.py](../computations/constant103.py). The second program uses the algebraic data from jet102 and the critical continuation disks of contour100. The signs and precision in the final enclosure follow from inequalities over balls.

## 1. The quantity to be measured

Let \(h=-\log(1-\epsilon)\). All derivatives at \(h=0\) follow the physical branch \(\alpha(h)\). Use the degree-60 gauge of Theorem 93 throughout. The constant is
\[
 K=K_0-\omega/4-\Omega'_0/2,\qquad
 K_0=(p'(0)+p''(0))/2+5/48+\rho/4.
\]
Here \(p=\log(l_h/l)\), \(\omega\) is the critical fold and \(\Omega_h\) is the fold before restoring the scale. The scale part is an analytic calculation. If \(H(h)=h[w^3]t(w)\) in the physical normalization \(t_1=1\), then
\[
 2p(h)=\log(1+h\rho_h)-\log(H(h)/H(0)).
\]
Consequently, with \(v=[h]H/H(0)\),
\[
 p'(0)=(\rho-v)/2,\qquad
 p''(0)=\rho'_0-\rho^2/2-[h^2]H/H(0)+v^2/2.
\]
The two independent cubic calculations in psecond103, using the eliminated equation and the two original rows, agree. The code uses the quintic evaluation of \(\rho'_0\) for the first formula for \(p''(0)\), then compares with the logarithmic series using the full finite inverse. The zero of the odd divisor at \(h=0\) follows from the physical determinant. Its first derivative is bounded away from zero. No sampled difference quotient is used.

The harder contribution is \(\Omega'_0\). We compute it by evaluating the stationary residual and both of its partial derivatives with respect to mesh and argument. The infinite orbit cannot simply be cut off at a chosen degree with an error inferred from apparent numerical stabilization.

## 2. An explicit bound at the end of a real orbit

Use either character on the real ray \(x\ge100\) and the other at \(x+1\). Write \(Z_h(x)\) for the true input pair in the chart and \(s_h(x)=f_h(\xi_h(x))\) for the degree-60 approximation. In this section only, use the two residuals \(\mathcal C,\mathcal B\) with the second divided by \(\alpha^2\), and the critical frame \(P(x)=P(\xi_0(x))\). Subtract constants in both rows. Let \(b(x)=(25/x)^{30}\).

We claim, in maximum norm, for both signs and for \(\partial=\partial_h|_0\) or \(\partial_x\),
\[
 \|Z_0-s_0\|\le3\cdot10^{-25} x\,b(x),\qquad
 \|\partial Z-\partial s\|\le3\cdot10^{-19} x^3 b(x).                 \tag{1}
\]
All estimates include the omitted terms of the analytic solution.

**Coordinates.** We have \(x\le u\le2x,\ |\xi|=u^{-1/2}\). Differentiation at fixed argument of equation (2) in Shift102 gives
\[
 u_x=(1-\rho/u)^{-1},\qquad
 \dot u=\frac{u^2/2-\rho u+\rho'_0\log u}{1-\rho/u},\qquad
 \partial\xi=-\xi\,\frac{\partial u}{2u}.
\]
Here and below the dot is the mesh derivative. Since \(|\rho'_0|<2\), both derivatives of \(\xi\) have modulus at most \(\sqrt x\). By jet102, \(\|\dot f_0\|_{.25}\le1.55(1+|a_0|)<5\) in weighted sum norm, and the input derivative in \(\xi\) costs at most 15. Thus \(\|\partial s\|\le20\sqrt x\) at either step, using \(\sqrt{x+1}\) at the next step.

**Linear bounds at the true solution.** The unperturbed frame bounds in Infinity100 are \(\|P\|<3,\ \|(C P)^{-1}\|<2.5,\ \|(C P)^{-1} B P_+\|\le1+5/x\), with \(C,B\) evaluated on the respective proposals. Here \(+\) indicates the next point. The coarser estimate in Infinity100 bounds each actual input perturbation by \(e=3\cdot10^{-17}(36/(x+20))^{20}\). At either point the change in each Jacobian is at most \(1000e\), also for mean Jacobians on the segment. This follows from the input derivative bounds of Chart102 §3. For real inputs of modulus below .7, the rate derivative of each Jacobian also costs at most 1000 there. These bounds hold along the short connecting segments. Thus a change in a framed block costs at most \(3000e\), and after inversion the two new bounds are 3 and \(1+6/x\). Indeed \(2.5(3000e)<.01\), and \(3(3000e)(2+5/x)<1/x\) for \(x\ge100\), since \(xe\) is decreasing. The frame inverse is bounded on the ray by the explicit formula in Infinity100.

**First improve the critical values.** Put \(r(x)=P(x)^{-1}(Z_0-s_0)\). Subtract the two equations, using the mean Jacobians and the defect bound in Infinity100. We get
\[
 \|r(x)\|\le(1+6/x)\|r(x+1)\|+1.2\cdot10^{-24}b(x).
\]
The product over \(j\) steps is at most \(((x+j)/x)^6\), by Bernoulli's inequality. The terminal term vanishes by the old \(O(x^{-20})\) estimate. Comparison with the integral of \((1+t/x)^{-24}\) gives
\[
 \|r(x)\|\le1.2\cdot10^{-24} b(x)(1+x/23)
 \le10^{-25}x\,b(x).
\]
This gives the first bound of (1).

**Differentiate the defect.** At fixed \(\xi\) the physical first variation of \(R_h\) has zero jets up to degree 60 by the physical analytic identities. From jet102 and Chart102 §2 its absolute sum at .2 is at most \(3(6\cdot10^{-23}+10^{-32})\). The critical defect has absolute sum there at most \(4\cdot10^{-25}\). Since \(5|\xi|\le1/2\) and \(k(1/2)^{k-61}\le61\) for \(k\ge61\),
\[
 \|\partial R\|\le
 \bigl(1.81\cdot10^{-22}+4\cdot10^{-25}\cdot305\sqrt x\bigr)b(x).
\]
The first term is zero when differentiating with respect to the spatial argument. The factor 305 is \(5\cdot61\). This derivative includes the evaluation at the moving coordinate.

**Transport the derivative error.** Use \(g(x)=P(x)^{-1}(\partial Z-\partial s)\). This frame is applied after taking the derivatives. Subtract the differentiated equations using the true Jacobians. The additional source terms, apart from the differentiated defect, are the two Jacobian differences times the proposal derivatives and the differences in the direct rate derivatives. In each block the latter costs at most \(1000|a_0|\) times the value error by the mixed derivative bound. For \(x\ge100\), \(x b(x)\) decreases, so the value error in either block costs at most \(3\cdot10^{-25}x b(x)\). Hence
\[
 \|g(x)\|\le(1+6/x)\|g(x+1)\|+10^{-19}x^2 b(x).
\]
Indeed each of the two blocks before inversion costs at most \(1000(3\cdot10^{-25} x b(x))(20\sqrt{x+1}+2)\), and the inverse costs at most 3. The terminal term vanishes for the mesh derivative by Shift102 (the frame variation times the original correction contributes \(O(x^{1/2-18})\)). For the argument derivative use Cauchy on radius one in the critical right half-plane applied to the original error. The sum is at most \(10^{-19}x^2 b(x)(1+x/21)\) after using the sixth power for propagation. This proves the second bound of (1).

## 3. Finite interval propagation

For the actual calculation use the **unscaled** second equation, multiplying the earlier one by \(\alpha^2\). This leaves the solution and its derivative unchanged, since the extra derivative of the multiplier is times the exact residual. Write \(C(Z)+B(Z_+)=0\) for the system of Contour100 §1. The second delayed row of \(B\) includes its minus sign. With \(w=1+A\), write
\[
 e=e^{\alpha T}\cosh(\alpha w),\quad b=e^{\alpha T}\sinh(\alpha w)/w,\quad
 f=e+(\chi+2s-T)b,\quad s=\pm1 .
\]
For \(s=-1\) use \(f\) as the current row. For \(s=1\) use \(-rf\) as the delayed row. The partial derivatives at fixed inputs use
\[
 e_\alpha=Te+w^2 b,\quad b_\alpha=Tb+e,\quad
 \chi_\alpha=1-\chi^2,\qquad (-rf)_\alpha=r(4f-f_\alpha).
\]
The first row is polynomial in the inputs. Function expdata implements these formulas. The helper coord uses a Newton proposal for \(u\) and an interval of radius twice the residual. Its lower endpoint exceeds 25, where the derivative of the fixed-point map is at most \(2/25\). A point returned by a midpoint operation is only a proposal until the corresponding residual and radius checks have passed.

Fix a real argument \(y\) or closed interval of arguments near the fold. At \(x=y+j,\ 1\le j\le N\), use character \((-1)^j\). The frame \(P_j\) is the critical frame for \(j\ge19\) and the identity below. Intervals for each computed frame contain the appropriate frame for every argument. The starting centers are the polynomials and their two analytic derivatives at \(y+N\). In frame units their radii include both (1) and the loss in replacing a computed ball by its midpoint.

**Identifying the branch.** At each lower step the code computes an arbitrary real Newton proposal \(z_j\), then bounds its distance to the selected solution. For \(j\ge19\) the true inputs belong to the boxes of Infinity100. At \(1\le j<19\) the code recomputes the analytic tile network of Contour100 (405 bits, 1739 nonseed tiles). It selects the tile on the real edge and checks the character, the whole horizontal interval and the normalized disk radius. The real parts of the evaluated polynomials with the original error enclose the true pair. No root is selected on the basis of proximity to a convenient Newton starting value.

Let \(D_j,E_j\) denote **mean** current and delayed derivatives over the segments from the two centers to the selected solution. These are contained in the interval evaluations over the input boxes including the centers. Let \(L_j=(D_jP_j)^{-1}\). Each determinant is checked away from zero. If \(e_j\) is the radius in frame coordinates, use the bound
\[
 e_j\le \|L_j(C(z_j)+B(z_{j+1}))\|
       +\|L_j E_jP_{j+1}\|e_{j+1}.
\]
Here and below the right-hand sides are rounded outwards and used as the next radii. This follows by integrating the two Jacobians along the segments. In particular the same argument works on a closed interval of \(y\)'s with fixed dyadic proposals. It does not use a separate scalar mean-value point for different components of a vector function.

**Derivatives.** Reevaluate \(D_j,E_j\) on the now tighter input enclosures, this time at the true values. For the \(y\)-derivative set \(c_j=0\), and for the mesh derivative set \(c_j=a_0(C_\alpha+B_\alpha)\). The equation is
\[
 D_j d_j + E_j d_{j+1}+c_j=0.
\]
For any chosen derivative centers \(\widetilde d_j,\widetilde d_{j+1}\), use the new radius
\[
 \|L_j(D_j\widetilde d_j+E_j\widetilde d_{j+1}+c_j)\|
   +\|L_j E_jP_{j+1}\|\,e'_{j+1}.
\]
Thus the error of the computed derivative center is included explicitly. In particular no differentiated interval midpoint operation is required.

A second multiplication order uses \(M_j=-L_j E_jP_{j+1}\), \(v_j=-L_j c_j\). Accumulate the two rows of an adjoint product from the fold end. From \(W=I,\ b_*=0\) update \(b_*\leftarrow b_*+Wv_j\) and then \(W\leftarrow WM_j\), in **increasing** index order. The result is \(b_*+WP_N^{-1}d_N\). For the spatial derivative omit the source. Both versions enclose the answer separately and must overlap. They share the same input and tail enclosures. This is a check of propagation and indexing, not an independent proof of the analytic tail.

## 4. Enclosing the stationary solution

Eliminate the current width using
\(A=(T-B_1)/(2+\chi-T)\), where \(B_1\) is the first delayed row. Write \(F(y,T)\) for the resulting second residual at zero mesh. These coordinates use the **unscaled center** \(T=.88+.05\zeta\). The real stationary center in the collar is inside \(|T-.88|<.002\) by Contour100 §3. The verifier checks \(F_{TT}>2\) on the slightly larger interval \(|T-.88|\le.0021\) for every argument under test. The series has three coefficients in powers of the center increment. Its quadratic coefficient is multiplied by two.

For the fixed proposal \(T_*\) in the program, the stationary center \(T_c\) has distance at most \(|F_T(y,T_*)|/2\). Along the connecting segment the derivative is monotone between zero and \(F_T(y,T_*)\), hence
\[
 |F(y,T_c)-F(y,T_*)|\le |F_T(y,T_*)|^2/2 .
\]
The program charges the full square instead. At the two proposed argument endpoints the stationary values have opposite strict signs, positive on the left. Thus the unique fold is inside the interval. The code repeats the value and derivative transport over that **whole** interval and encloses the stationary center there. Choosing two decimal proposals without the sign test would not justify an enclosure.

For \(d=\partial_x,\partial_h\), let \(q=E_0 d_1+c_0\) be the variation of the two residuals at *fixed* current inputs. The scalar derivative after elimination is
\[
 F_d=q_2-\frac{(D_0)_{21}}{(D_0)_{11}}q_1,\qquad
 \Omega'_0=-F_h/F_y .
\]
The last equality holds because the derivative in \(T\) is zero at the stationary solution. The code checks \(F_y<-.099\) for both propagations. No differentiation across the two merging roots is involved.

## 5. Enclosures and interpretation

The [transcript](../computations/constant103.log) includes lengths 640 and 850, both with the two orders of derivative transport. Both verify the following estimates. All three decimal centers here are rational numbers.
\[
\begin{aligned}
 |\omega-1.821343053479276515829064037730827029239002918|&<10^{-46},\\
 |\Omega'_0+0.276238429975419027368281295126049723557|&<10^{-38},\\
 |K-0.301495508838883900638210149703336386269|&<10^{-38}.
\end{aligned}
\]
In Theorem 93 the term \(K\) is added **after leaving the square intact**. With \(L=\log(1/\epsilon)\), the coefficient of \(\epsilon^2\) in \(R_\epsilon/(l\sqrt\epsilon)\), expanded in \(L\), is
\[
 \frac{\rho^2}8 L^2+
 \left(\frac{\rho(b+\omega)}4-\frac c2\right)L+
 \frac{(b+\omega)^2}8+K .
\]
The three coefficients, in descending order, are within \(10^{-38}\) of
\[
 0.442242507646839355702076024556739996535,\quad
 0.961080868284426707724891929121518918772,\quad
 0.591877341361063282457658002216771825443.
\]
In particular the last number differs from \(K\). The explicit enclosures apply to the expansion coefficients. The remainder estimate in Theorem 93 is still asymptotic.

Run the verifiers in the package directory with Python 3.12 and python-flint 0.9.0.

    python -B psecond103.py
    python -B constant103.py

The scripts use the inherited interval arithmetic and analytic certificates. For an independent reading, check the terminal estimate (1), the exact cancellation in the low orders in jet102, the selected branch in Contour100 and the collar uniqueness before examining the printed decimals.
