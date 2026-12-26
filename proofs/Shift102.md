# The single logarithm and the constant at second order

This supplement uses the finite deformation in [Chart102](Chart102.md), with the local critical data of [Drift99](../paper/Drift99.tex), [Infinity100](Infinity100.md) and [the compact continuation](Inversion102.md). It sharpens the displacement and radius asymptotics of Theorem 89 as the real mesh tends to zero. The sign theorem need not use these asymptotics.

Let
\[
 h=-\log(1-\epsilon),\quad \mu=e^{-h/2},\quad
 L=\log(1/\epsilon),\quad A_\epsilon=\rho L+b+\omega,\quad
 l=(2W)^{-1/2}.
\]
Here \(h\) is the unit-shift mesh, twice the half-mesh that gives degree spacing in the inversion. Let \(l_h\) be the coefficient of the linear center term in the deformed chart, \(\rho_h\) its logarithmic parameter, and \(\Omega_h\) the plus fold in the **chart variable**. At zero these quantities are \(l,\rho,\omega\). Let \(\omega_\epsilon\) denote the exponent of §375, with the §352 tilt. All derivatives in the subscript \(h\) below are along the physical branch, with \(\alpha'(0)=a_0\) as in §348.

**Result.** There is a real constant \(K\) specified below. With \(c=\rho'_0+\rho/2\),
\[
\begin{aligned}
 \Omega_h&=\omega+\Omega'_0 h+O(h^2),\\
 \omega_\epsilon&=\omega+c\epsilon L-2K\epsilon+O(\epsilon^2 L),\\
 \frac{R_\epsilon}{l\sqrt\epsilon}
 &=1-\frac{\epsilon A_\epsilon}{2}
 +\epsilon^2\left(\frac{A_\epsilon^2}{8}-\frac{cL}{2}+K\right)
 +O(\epsilon^3 L^3).
\end{aligned}                                                     \tag{1}
\]
The derivative \(\rho'_0\) belongs to \((-1.429208,-1.429207)\) and \(-.488738<c<-.488736\). Thus the \(\epsilon L\) order in Theorem 89 is sharp, with negative leading sign. The coefficient of \(\epsilon^2 L\) in the normalized radius, after expanding the square, is
\[
             \rho(b+\omega)/4-c/2\ \in\ (.960,.963).
\]
The constant \(K\) has an absolutely convergent representation. No numerical interval for \(K\) is asserted.

## 1. Analytic data and the first coefficient

The finite inverse in [jet102.py](../computations/jet102.py) proves local analytic dependence by the ordinary implicit function theorem. The omitted equation is the second coordinate in degree one. Along the physical branch it follows from the first coordinate and \(\det M(-\mu)=0\), since the first row is nonzero. The determinant identity continues to small complex \(h\) by analyticity. The two frozen center coefficients are those in degrees 3 and 59, with the former equal to zero. In particular the residual of the polynomial pair in its deformed substitution vanishes in degrees 1 through 60 on this complex germ. Subtract the constants separately in the two maps throughout.

For clarity the chart identity for \(q=\xi_h(y)^2\), \(u_h=1/q\), on the real right branch is
\[
 \frac{q}{(q+h)^{1+\rho_h h}}=e^{-hy},\qquad
 y=\frac{\log(1+hu_h)}h-\rho_h\log u_h+\rho_h\log(1+hu_h).          \tag{2}
\]
Indeed substitute \(U=e^{-hy}u_h\) into \(1+h u_h=e^{hy}U^{h\rho_h/(1+h\rho_h)}\) from Chart102. Use analytic continuation with the specified logarithms. For the next point \(q'=q(y+1)=q/d\), where \(d=1+(q+h)D\), substitution gives
\[
 (1+\rho_h h)\log(1+hD)=h(1+\rho_h\log d).
\]
Consequently \(d(0)=e^h\) and \(d_q(0)=(e^h-1)(1+\rho_h h)/h\). Including character exchange the substitution is
\[
 X_h(\xi)=-\mu\xi+
          \mu\epsilon(1+\rho_h h)\xi^3/(2h)+O(\xi^5).
\]
If \(v=\sqrt h\,h^{\rho_h h/2}e^{-hy/2}\), then (2) gives
\(\xi=v(1+\xi^2/h)^{(1+\rho_h h)/2}\) on the plus right germ. For each fixed positive \(h\) the linear coefficient is one and the cubic coefficient is \((1+\rho_h h)/(2h)\). The same cubic follows by conjugating \(X_h\) to \(v\mapsto-\mu v\).

The exact chart solution has the first three Taylor coefficients of the polynomial in \(\xi\). One can use its germ construction or substitute the polynomial after changing to \(v\). The residual vanishes through degree 60, and all matrices at \((-\mu)^n\), \(n\ge2\), are invertible since the roots are \(-\mu,-1/(r\mu)\). The physical right germ has the prescribed first coefficient, so triangularity identifies the coefficients. In the normalization \(t_1=1\) the argument is \(l_h v\), hence
\[
                [w^3]t(w)=\frac{1+\rho_h h}{2h\,l_h^2}.
\]
By §348 with \(m=1\), \(T^o_1=1\), and the left side times \(\epsilon\) equals
\(W(1+(\gamma+\gamma_0)\epsilon+O(\epsilon^2))\). Put \(p(h)=\log(l_h/l)\). The identities \(b=\gamma_0-\gamma/2,\ \rho=3\gamma/2\) give
\[
                   2p'(0)=\rho-\tfrac12-\gamma-\gamma_0=-b-\tfrac12.  \tag{3}
\]
This proves the leading cancellation exactly. Enclosing zero in an interval calculation of the difference would only test consistency.

## 2. Comparing corrections on bounded-height rays

A parameter-independent bound on the two individual chart errors cannot establish the derivative of the moving fold. We compare those corrections directly. Fix \(|\Im y|\le40,\ x=\Re y\ge X_0\) for a sufficiently large constant \(X_0\), and put \(N=\lfloor h^{-1/2}\rfloor\). All constants in the estimates below can depend on the fixed height and \(X_0\). We only need \(x\le N+2\) for the perturbed solution.

For a complex auxiliary parameter \(\tau\) with \(|\tau|\le c_0/x\), take \(c_0>0\) sufficiently small. Equation (2) has a holomorphic solution \(u_\tau\) near the large limiting solution, with \(|u_\tau|\asymp x\). To see this, take \(U=u_\tau/x,\ z=\tau x\). In \(|U-1|\le1/4\) the scaled equation has main term \(\log(1+zU)/z-1\) and remaining terms \(O((1+\log x)/x)\). For small \(|z|\) the main term differs from \(U-1\) by \(O(|z|)\). Rouché gives a unique simple solution there. Choose the square root by continuation and its opposite on the other character, so \(|\xi_\tau|\le C x^{-1/2}\). Slightly decreasing \(c_0\) gives the same bounds at \(y+1\). For real positive parameters these solutions agree with the chart on the real ray by the large-root choice and then on the bounded-height strip by analytic continuation. The shift substitution follows also for complex \(\tau\) from (2) or the identity theorem. Cauchy gives \(|\xi_h-\xi_0|=O(h\sqrt x)\) when \(x\le N+2\).

Use the **critical** polynomial frame \(P(\xi)\) of Infinity100 throughout this comparison. Re-express each exact solution in this frame at its own argument as
\[
          f_h(\xi_h)+P(\xi_h)e_h(y),
\]
where \(f_h\) is the deformed polynomial pair and the character is understood. The frame change is uniformly bounded since the frames are invertible near zero. By the weighted estimate of Chart102 and the limiting estimate of Infinity100,
\[
             |e_h(y)|+|e_0(y)|=O(x^{-18})                         \tag{4}
\]
on the range in question. Indeed \((1-e^{-hx})/h\asymp x\) there. The limiting estimate alone holds on the entire ray.

Let \(\Phi_\tau(y,w)\) take the next correction \(w\) at \(y+1\) on the opposite character to the current correction via the two implicit equations. On both characters it is analytic for \(|w|\le r_0\) (fixed sufficiently small) and \(|\tau|\le c_0/x\), with uniformly bounded derivatives in \(w\) on a smaller ball. This follows by the implicit function theorem at the origin for the current pair, whose critical derivative is invertible. All chart inputs tend uniformly to the origin and the matrices of the frame and its inverse remain bounded. In particular (4) lies inside this ball by taking \(X_0\) large enough. For complex \(\tau\) these are bounds on a **single implicit step**, without assuming existence of a perturbed physical solution on an entire complex parameter disk.

At next correction zero the residual is analytic in \((\tau,\xi)\) and starts in degree 61 in \(\xi\) by Part 1. Uniform local inversion gives
\[
 |\Phi_\tau(y,0)|\le Cx^{-61/2},\qquad
 |\partial_\tau^j\Phi_\tau(y,w)|
 \le C x^j(x^{-61/2}+|w|),\quad j=1,2 ,                        \tag{5}
\]
after shrinking the parameter disk, by Cauchy. Also \(\partial_\tau\partial_w\Phi_\tau=O(x)\). At \(\tau=0,w=0\) the incoming derivative is \(-Q^{-1}V+O(x^{-61/2})\) in the notation of Infinity100. The error comes from evaluating the current derivative at the actual one-step solution instead of at the polynomial. The critical matrix bound is \(1+5/|u_0|\le1+5/x\). Thus for \(0\le\tau\le h,\ X_0\le x\le N+1\) and \(|w|=O(x^{-18})\),
\[
               \|\partial_w\Phi_\tau(y,w)\|\le1+8/x.             \tag{6}
\]
A crude derivative estimate would give \(O(x^{-18}+hx)\) for the change. Since \(h(N+1)^2\) need not tend to zero, we refine the parameter term. On the entire auxiliary disk \(\partial_w\Phi_\tau(y,0)\) differs from its constant limit at the origin by \(O(x^{-1/2})\), since \(\xi_\tau=O(x^{-1/2})\) and \(\alpha(\tau)-\alpha_c=O(x^{-1})\). Subtract the constant before applying Cauchy. The parameter change is therefore \(O(h\sqrt x)\), with \(h(N+1)^{3/2}\to0\). This proves (6) without imposing a bound on the unspecified derivative constants.

Products of gains in (6) through \(j\) steps cost at most \(((x+j)/x)^8\) by telescoping. For \(\Delta=e_h-e_0\) the inhomogeneous term of the comparison is bounded by \(Ch x^{-17}\) from (4)–(5). Iterate to the first real part in \([N,N+1]\), using (4) there. For \(X_0\le x\le N\),
\[
 |\Delta(y)|\le Cx^{-8}
   \left(N^{-10}+h\sum_{j\ge0}(x+j)^{-9}\right)
     \le C' h x^{-16}.
\]
Here \(N^{-10}\le C h x^{-8}\) since \(x\le N\) and \(N^{-2}\asymp h\).

To extract the constant define, in alternating character order,
\[
 A_y=\partial_w\Phi_0(y,e_0(y+1)),\qquad
 B_y=\left.\partial_\tau\Phi_\tau(y,e_0(y+1))\right|_{\tau=0},
 \qquad
 g(y)=\sum_{j\ge0} A_y\cdots A_{y+j-1}B_{y+j}.
\]
The empty product is the identity. The same summation with the critical bound, now on the entire ray, proves absolute and locally uniform convergence, with \(g=O(x^{-16})\). It solves the linearized equation. In the equation for \(e_h-e_0-hg\) the source terms from Taylor's formula are bounded by
\[
 C\big(h^2 x^{-16}+hx|\Delta(y+1)|+|\Delta(y+1)|^2\big)
                 \le C' h^2 x^{-15}.
\]
This uses (5) at the limiting correction, the mixed derivative bound and the bounded second \(w\)-derivative. The comparison for \(\Delta\) extends over the terminal unit interval directly by (4). The terminal error in the new equation is \(O(N^{-18}+h N^{-16})=O(N^{-18})\). A final summation gives
\[
   |e_h-e_0-hg|\le C x^{-8}
       \left(N^{-10}+h^2\sum_{j\ge0}(x+j)^{-7}\right)
        \le C' h^2 x^{-14}.                                      \tag{7}
\]
The terminal estimate here uses \(N^{-10}\le C h^2 x^{-6}\). This argument even permits an uncomputed terminal value at the moving cutoff.

## 3. Transport to the stationary value

On a fixed strip at \(X_0\), (7) and the analytic chart data give a first variation with \(O(h^2)\) remainder. This transfers over finitely many unit shifts to any of the compact regular seed disks. Use the implicit function theorem at the limiting pair and Taylor expansion of each local solution map. Invertibility of the current derivative on \(x\ge20\) follows from the polynomial inverse and the limiting correction bound of Infinity100. On the remaining compact path to the **delayed** collar disk use the regular inverses of [Axis-review101](Axis-review101.md) and the branch identification of Inversion102. Finitely many smaller neighborhoods retain uniform estimates. In particular differentiation with respect to \(y\) on smaller disks preserves the \(O(h^2)\) remainder by Cauchy.

Let \({\cal R}_h(y,\zeta)\) be the scalar residual of the collar after inserting these delayed values, in the fixed coordinates of [Contour100](Contour100.md). Write \(\dot{\cal R}\) for the coefficient of \(h\) from the preceding transport, including the direct parameter derivative. At the critical stationary solution \((\omega,\zeta_c)\), \({\cal R}_\zeta=0\), \({\cal R}_y\ne0\) and \({\cal R}_{\zeta\zeta}\ne0\). Thus the system consisting of the residual and its \(\zeta\)-derivative has invertible Jacobian. The simple stationary zero persists with
\[
 \Omega_h=\omega+h\Omega'_0+O(h^2),\qquad
 \Omega'_0=-\dot{\cal R}(\omega,\zeta_c)/{\cal R}_{0,y}(\omega,\zeta_c).
\]
For example, apply the critical inverse Jacobian to the Taylor expansion of this system. At the first-order candidate the residual is \(O(h^2)\), and the preconditioned map contracts on a fixed smaller neighborhood since the Jacobians converge uniformly. The moving zero is the physical one by the collar uniqueness. The proof requires no derivative of a square root evaluated at its branch point.

## 4. Conversion to the original scale

The chart and §379 refer to the same positive singularity of the series normalized to \(t_1=1\). The two formulas for its argument are
\[
   R_\epsilon=l_h\sqrt h\,\exp[(\rho_h h\log h-h\Omega_h)/2]
          =l\sqrt\epsilon\,\exp[-\epsilon(\rho L+b+\omega_\epsilon)/2].
\]
In particular
\[
 \epsilon\omega_\epsilon=h\Omega_h-
 \big(2p(h)+\log(h/\epsilon)+\rho_h h\log h-\rho\epsilon\log\epsilon+b\epsilon\big).
\]
The minus sign on this entire bracket matters. Use
\[
 h=\epsilon+\epsilon^2/2+O(\epsilon^3),\qquad
 \log(h/\epsilon)=\epsilon/2+5\epsilon^2/24+O(\epsilon^3).
\]
In \(\log(R_\epsilon/(l\sqrt\epsilon))\), the linear term from \(p(h)+\tfrac12\log(h/\epsilon)\) is \(-b\epsilon/2\) by (3). The remaining logarithmic term at order two is \(-c\epsilon^2 L/2\). The nonlogarithmic coefficient there is
\[
 K=\frac{p'(0)+p''(0)}2+\frac5{48}+\frac\rho4-\frac\omega4-\frac{\Omega'_0}2.
\]
Here \(p''(0)\) is a finite implicit derivative obtained by differentiating the same analytic jet system twice. The absolutely convergent series in Part 2 and finite regular transport specify \(\Omega'_0\). The logarithmic remainder is \(O(\epsilon^3 L)\). Exponentiating proves (1).

## 5. Numerical bounds for the logarithmic coefficient

Run the following after the finite jet and critical drift checks.

    python -B singlelog102.py

The [script](../computations/singlelog102.py) and [output](../computations/singlelog102.log) use the two columns of \(-M_0^{-1}\mathrm{rates}\) in jet102. In zero-based indexing row 118 is the logarithmic parameter and row 1 is the linear center coefficient divided by four. Take the first column times \(a_0\) plus the second column because \(\epsilon'(0)=1\) as a function of \(h\). The final interval uses the certified \(233/128<\omega<233/128+.002\) from Theorem 86. The finite calculation checks the derivative and the sign of the new coefficient. The convergence and branch arguments are analytic.

### Quintic cross-check without the deformed inverse

Let \(k=(1+h\rho_h)/2\). Inverting \(\xi=v(1+\xi^2/h)^k\) through the fifth power gives
\[
 \xi=v+\frac{k}{h}v^3+\frac{k(5k-1)}{2h^2}v^5+O_h(v^7).
\]
As above the physical germ agrees with the substituted polynomial through degree five. Even powers of the odd coordinate have no odd coefficients and the cubic center term is fixed at zero. Thus the unscaled coefficients with \(t_1=1\) satisfy
\[
 \frac{t_5}{t_3^2}
   =\frac52-\frac{1}{1+h\rho_h}
       +\frac{4 h^2[\xi^5]t_h}{l_h(1+h\rho_h)^2},
 \qquad
 \rho'_0=[h^2]\frac{t_5}{t_3^2}+\rho^2-\frac{4[\xi^5]t_0}{l}.
\]
Here \(t_h\) on the right denotes the polynomial center of the chart and \(t_0\) its critical polynomial.

The second calculation in singlelog102 uses the last identity. It needs only the critical polynomial, the critical scalar data and the raw recurrence of §322. Solve the physical scalar equation \(G(\alpha,-e^{-h/2})=0\) through \(h^3\), one coefficient at a time by its nonzero partial \(G_\alpha\). In the coefficient of degree \(n\) multiply each raw width or center by \(h^{\lfloor(n-1)/2\rfloor}\). Each binary product then takes one extra \(h\) except for odd times odd. At odd outputs 3 and 5 remove this exact top factor before summation and divide \(G(\alpha,(-\mu)^n)\) by \(h\) using its exact zero constant and the coefficients through order three. All operand series needed in the resulting products are known through order two. For the §322 coefficients use \(C_j=\alpha^j\cosh^{(j)}(\alpha)/j!\) and \(S_j=\alpha^j S^{(j)}(\alpha)/j!=C_{j-1}/j-S_{j-1}\) for \(j\ge1\). In the final quotient the powers of \(h\) cancel. This gives \([h^2](t_5/t_3^2)\) between \(-1.574275\) and \(-1.574274\), and independently recovers the displayed interval for \(\rho'_0\).
