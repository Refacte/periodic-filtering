# The critical size of an analytic terminal error

This supplements [Theorem 116](../paper/Sensitivity107.tex). Assume the same selected physical branch, fixed regular path, simple stationary solve and exact operations. Use the max norm on the original terminal pair (width excess, center). Only the terminal pair varies. The bounds below concern the finite stationary solve on a specified spatial disk.

## Statements

Keep \(A=L/\pi\), \(L=(3\pi/2)/(1-e^{-3\pi/2})\), \(N_m=\lfloor Am\rfloor\) and \(r_m=3.1/m\) from [Section 442](../paper/Upgrade103.tex). In this note \(z=\epsilon/r_m\) and
\[
 R=3.1A,\quad Q(v)=\frac{e^v-1}{v},\quad Q(0)=1,\quad
 g(z)=e^{-Rz}Q(Rz)^{3/2}.
\]
Use the branch equal to one at zero. Let \(P_*\) be the equilibrium limit at \(h=\xi=0\) of the tangent frame of [Section 429](../paper/Rates106.tex), with first column \(F_{10}'(0)/\ell\) evaluated at \(h=0\). Put
\[
 l=e_1^tP_*^{-1},\quad K=\frac{2A^{3/2}}{\ell}\|l\|_1,\qquad
 M=e^R\left(\frac{1-e^{-R}}{R}\right)^{3/2},\qquad
 I=\frac1{2\pi}\int_0^{2\pi}|g(e^{it})|\,dt .
\]
Here \(l\) is real and kills the fast column. Its value is independent of that column's normalization.

Fix a sufficiently small \(D>0\). Admit holomorphic errors \(E(\epsilon,y)\) on \(|\epsilon|\le r_m,\ |y-\omega|\le D\), of supremum at most \(\delta\). Define \(\Delta_m(D)\) as the supremum of radii for which **every** such error gives one simple stationary position inside \(|y-\omega|<D\) on the local branch for every \(|\epsilon|\le r_m\), holomorphic in \(\epsilon\). Then
\[
 \boxed{\displaystyle m^{3/2}\Delta_m(D)=\frac D{KM}+O_D(m^{-1/2}).} \tag{1}
\]
The same holds for real-coefficient errors. This is a statement about the given disk. A root outside it could still be accessible with additional input data.

For every fixed \(0<\eta<1\), all \(0<d=m^{3/2}\delta\le (1-\eta)D/(KM)\), sufficiently large \(m\), all \(n\ge2\) and any fixed \(1<\tau<2\pi/R\),
\[
 \boxed{\displaystyle
 \frac{\sup_E |B_n^{(m,E)}-B_n^{(m,0)}|}{d\,r_m^{1-n}}
   =\frac K2 I + O_{D,\eta,\tau}(m^{-1/2}+\tau^{-2n}).} \tag{2}
\]
Real-coefficient errors give the same estimate. The leading constant is joint in \(m,n\to\infty\) and uniform down to arbitrarily small positive \(\delta\). More precisely, with \(q(z)=\sqrt{g(z)}=\sum_{j\ge0}q_jz^j\), \(q(0)=1\), for **every** \(n\ge2\) one can replace \(I\) in (2) by \(\sum_{j<n}q_j^2\) and drop \(\tau^{-2n}\) from the error. Part 4 proves this refinement for \(n\ge40\) analytically. Part 5 supplies the small orders by rational arithmetic. The order bounds in Theorem 116 hold on this wider range for all \(n\ge2\).

## 1. Uniform estimates up to the new scale

Write \(Z=Z_m(\epsilon,y)\) for the unperturbed terminal proposal. Use the unperturbed chain on an enlarged fixed spatial disk, chosen within the neighborhoods from Sections 429–431 and 442. The terminal abscissa is \(Am+O(1)\) uniformly, including the fixed extra steps. On \(|z|\le1\) the strict gap \(R<3\pi/2\) admits the full-disk estimates of Section 442. At position \(i\) from a sufficiently distant fixed seed let \(x_i\) be the abscissa, \(P_i\) the local tangent frame and \(\dot\xi_i\) the spatial derivative of the signed coordinate. Thus \(|\dot\xi_i|\asymp x_i^{-3/2}\), \(P_i^{\pm1}=O(1)\) and \(P_{N_m}=P_*+O(m^{-1/2})\). In this note \(P_i\) always denotes a frame, distinct from the step matrices of Section 436.

The unperturbed orbit lies within \(O(x_i^{-4})\) in frame coordinates of the fixed tenth-degree chart. Measure a deviation from that orbit in units \(|\dot\xi_i|\) in these coordinates. If its delayed normalized size is at most one, the absolute delayed chart correction throughout the join is \(O(x_i^{-3/2})\). All one-step implicit maps are defined there for the seed sufficiently far out by the common analytic neighborhood. For the derivative \(D_i\) in frame coordinates set \(J_i=(\dot\xi_{i+1}/\dot\xi_i)D_i\). Equation (3) and the shear calculation in [Regular-review106, Part II](Regular-review106.md) give
\[
 \|J_i\|_\infty\le1+C x_i^{-3/2},\qquad
 |(J_i)_{12}|\le C x_i^{-3/2},\qquad |(J_i)_{22}|\le q<1 . \tag{3}
\]
These local bounds use the analytic derivative estimate at any small correction \(w\), with error \(O(|\xi_i|^3+\|w\|)\). Thus they apply beyond the original \(x_i^{-4}\) tube. The last inequality follows from continuity at the fast eigenvalue of modulus \(r(0)<1\).

Integrating along the join multiplies the normalized deviation by at most \(1+C x_i^{-3/2}\). The total product is bounded. A terminal change \(O(\delta)\) has normalized size \(O(d)\). Backward induction therefore keeps every deviation within one whenever \(d\) is sufficiently small. The bound also holds with any prescribed fixed constant in \(O(\delta)\) after reducing the admissible \(d\). The fixed remaining path and the local elimination of width and center are analytic with bounded derivatives for these perturbations. Shrink the admissible \(d\) again if needed. These reductions precede the choice of \(D\).

We need the direction of this gain. In a chain of length \(N=N_m\) the normalized product \(T_i=J_0\cdots J_{i-1}\) is bounded. Right multiplication gives
\[
 \|T_{i+1}e_2\|\le C x_i^{-3/2}+q\|T_i e_2\| .
\]
The geometric sum split at \(N/2\) shows \(\|T_Ne_2\|=O(m^{-3/2})\). The same estimate holds when evaluating derivatives at perturbed chains throughout the above range. If \(l W=0\), then \(P_N^{-1}W\) has first component \(O(m^{-1/2}\|W\|)\). Undoing the derivative normalization costs \(O(m^{3/2})\). Consequently the derivative of the returned pair or of the eliminated scalar stationary residual in this terminal direction is \(O(m\|W\|)\). This estimate applies along joins at a fixed \(y\) between any of the allowed terminal values. In particular a change of size \(O(\delta)\) in \(\ker l\) costs only \(O(d m^{-1/2})\).

## 2. Resolving the large component by a translation

Let \(\sigma_m\in\{1,-1\}\) be the actual terminal character, including the fixed steps. The coordinate formula with \(v=Rz\) gives
\[
 u=Am Q(v)+O(\log m),\qquad 1+hu=e^v+O(m^{-1}\log m),\qquad
 m^{3/2}\dot\xi_N=-\frac{\sigma_m}{2A^{3/2} g(z)}+O(m^{-1}\log m).
\]
Indeed \(h=3.1z/m+O(m^{-2})\), \(Q\) has no zero on the closed disk, and \(\dot\xi=-\xi(1+hu)/(2(u-\sigma(h)))\). Continuation from zero fixes the sign. The terminal chart derivative in \(\xi\) equals its linear coefficient plus \(O(m^{-1/2})\) by the fixed-prefix estimate with prefix one on a slightly larger chart circle and Cauchy. The linear coefficient is \(\ell P_* e_1+O(m^{-1})\). Therefore uniformly on the enlarged spatial disk
\[
 m^{3/2}l\partial_y Z=c_m(z)+O(m^{-1/2}),\qquad
 c_m(z)=-\frac{\sigma_m\ell}{2 A^{3/2}g(z)},\qquad
 \|\partial_y Z\|=O(m^{-3/2}). \tag{4}
\]
The leading derivative is independent of \(y\) and its modulus is bounded away from zero.

For each allowed \((z,y)\) choose \(s\) by
\[
 l Z(\epsilon,y+s)=l(Z(\epsilon,y)+E(\epsilon,y)).
\]
There is a unique small holomorphic choice with \(|s|\le C d\). In fact, after multiplication by \(m^{3/2}\) the left increment is \(c_m s\) plus a function vanishing at zero with \(s\)-derivative \(O(m^{-1/2})\). Moving this function to the right gives a contraction on \(|s|\le C d\) for large fixed \(C\) and then small enough \(d\). Only the unperturbed data require an enlarged spatial disk. Consequently
\[
 s=-\sigma_m K d\,g(z)\,\frac{l E(\epsilon,y)}{\delta\|l\|_1}
      +O(d m^{-1/2}). \tag{5}
\]
By (4), \(Z(\epsilon,y+s)-Z(\epsilon,y)=O(\delta)\). The remaining difference \(Z(\epsilon,y)+E(\epsilon,y)-Z(\epsilon,y+s)\) lies in \(\ker l\) and is \(O(\delta)\). All constants so far can be chosen on nested fixed disks before reducing \(D\) and \(d\).

Let \(\Psi_m^0(z,y)\) and \(\Psi_m^E(z,y)\) be the unperturbed and perturbed scalar residuals after eliminating width and then center by stationarity. The steps are autonomous. At fixed \(\epsilon\) all \(y\)-dependence enters through the terminal data. The last bound of Part 1 therefore gives
\[
 \Psi_m^E(z,y)=\Psi_m^0(z,y+s)+O(d m^{-1/2}).
\]
By Sections 431 and 442 the unperturbed residual tends uniformly to the critical residual, with spatial derivatives on smaller disks. Its zero \(\Omega_m(z)\) is simple. In fact \(\Omega_m(z)=\omega+O(m^{-1})\) uniformly. To see the rate, telescope the finite positions from a fixed late chain. Each increment is \(O(e^{-.49j})\) on a disk of radius \(c/(j+1)\) with fixed \(3.1<c<\rho/A\). On \(|\epsilon|\le3.1/m,\ j+1\le m\), its derivative costs at most \(C(j+1)e^{-.49j}\). The initial analytic function contributes a bounded derivative and the omitted increments at zero have exponentially small sum. This proves the claim.

Factor \(\Psi_m^0(z,y')=U_m(z,y')(y'-\Omega_m(z))\) on a sufficiently small enlarged disk. The unit has modulus bounded below by uniform derivative convergence and the simple critical zero. Divide by the unit at \(y+s\). The perturbed equation becomes
\[
 y-\Omega_m(z)+s(z,y)+O(d m^{-1/2})=0, \tag{6}
\]
with holomorphic remainder throughout the prescribed disks. No estimate of \(\partial_y E\) at their boundary is needed.

## 3. The spatial threshold

The maximum of \(|g|\) is \(M=g(-1)\). Indeed \(Q(v)=\int_0^1e^{tv}\,dt\) gives \(|Q(v)|\le Q(\Re v)\), and the real function \(-x+(3/2)\log Q(x)\) is convex by Hölder. Compare its values at \(\pm R\) using \(Q(R)=e^R Q(-R)\).

Now take \(D\) small enough that \(2D/(KM)\) is in the range of Part 2. For \(d\le D/(KM)-C_D m^{-1/2}\) with sufficiently large \(C_D\), (5)–(6) and \(|\Omega_m-\omega|=O(m^{-1})\) give strict Rouché domination by \(y-\omega\) on the spatial circle. There is one simple zero for each \(z\). Local holomorphic solutions glue by uniqueness. For \(d=D/(KM)+C_D m^{-1/2}\), take \(E=\delta b\) with a real constant vector \(\|b\|_\infty=1,\ l b=\|l\|_1\). At \(z=-1\) the leading translation has magnitude \(KMd\), independent of \(y\). It dominates every other term of (6) throughout the closed spatial disk after increasing \(C_D\). There is no local root there. Monotonicity of the universal condition proves (1).

## 4. The sharp coefficient constant

At the unique perturbed zero \(y_E(z)\) put \(p(z)=l E(r_mz,y_E(z))/(\delta\|l\|_1)\). This is analytic and bounded by one. Every such \(p\) holomorphic near the closed disk is realized by \(E=\delta b\,p(\epsilon/r_m)\) independent of \(y\). By (5)–(6),
\[
 y_E(z)-\Omega_m(z)=\sigma_m Kd\,g(z)p(z)+O(d m^{-1/2}).
\]
The regular part changes by \(-h(y_E-\Omega_m)/2\). Divide by \(d r_m z\), recalling \(h/(r_m z)=1+O(m^{-1})\). The desired normalized difference is the degree \(n-1\) coefficient in this variable. Cauchy's circle formula bounds its modulus by \(KI/2+O(m^{-1/2})\), uniformly in \(n\).

For a matching bound at finite degree take \(N=n-1\), \(q_{\le N}=\sum_{j=0}^N q_j z^j\). Since \(q\) is analytic and zero-free on \(|z|<2\pi/R\), these real truncations have no zeros on the closed unit disk eventually. An explicit sufficient cutoff is \(n\ge40\). Indeed on \(|z|=5/4\) the convex bound from Part 3 with \(5R/4<6\) gives \(|q|\le e^3<21\). On \(|z|\le1\), Section 441 gives \(|Q(Rz)|\ge1/L>1/5\), hence \(|q|\ge e^{-5/2}/5>1/65\). The omitted tail is at most \(105(4/5)^n<1/65\) from \(n=40\) on.

For \(n\ge40\) the exact extremal calculation is
\[
 |[z^N]g p|=|[z^N]q_{\le N}^2 p|
 \ \le\ \frac1{2\pi}\int_0^{2\pi}|q_{\le N}(e^{it})|^2\,dt
 \ =\ \sum_{j=0}^N q_j^2 .
\]
Equality is attained by the real rational function \(p=z^N q_{\le N}(1/z)/q_{\le N}(z)\), holomorphic near the closed disk and of modulus one on the circle. Parseval gives \(I=\sum_{j\ge0}q_j^2\). Cauchy on radius \(\tau\) bounds the omitted sum by \(O_\tau(\tau^{-2n})\). This proves (2), enlarging the constant for the finitely many smaller \(n\). Taking \(p=z^{n-1}\) gives coefficient one before the factor \(K/2\), supplying the uniform order lower bound even at small \(n\).

## 5. Exact check at the small orders

In fact all the Taylor truncations used above are zero-free on the closed unit disk. For this check set \(r=19/4>R\), \(U(z)=Q(rz)\), \(b(z)=e^{-rz/2}U(z)^{3/4}\). Thus \(q_j=(R/r)^j b_j\). The recurrence below is the coefficient form of \(4U b'=(3U'-2rU)b\). It uses exact rationals throughout.

For \(n\ge8\) bound the tail from \(j=n\) to 47 by the sum of \(|b_j|\) from \(j=8\) to 47, with the first sum empty for \(n\ge48\). The omitted terms \(j\ge48\) for the original \(q\) cost at most \(105(4/5)^{48}\) by Part 4. The total is below \(1/65\). For \(2\le n\le7\) apply the following reduction to the larger polynomial \(P(z)=\sum_{j<n}b_j z^j\). If \(|c_d|<|c_0|\) for a real polynomial \(P=\sum_{j=0}^d c_jz^j\), replace \(P\) by \(c_0P-c_d z^dP(1/z)\). This has degree at most \(d-1\). If the replacement has no zero on the closed disk, the original has no boundary zero by conjugacy there. Rouché then shows the original has no interior zero either. Ending at a nonzero constant proves the claim. Rescaling the argument by \(R/r<1\) transfers it to \(q_{\le n-1}\).

~~~python
from fractions import Fraction as F
from math import factorial
r = F(19, 4)
U = [r**j / factorial(j+1) for j in range(48)]
b = [F(1)]
for n in range(1, 48):
    b.append(sum(((7*j-4*n)*U[j] - 2*r*U[j-1])*b[n-j]
                 for j in range(1, n+1)) / (4*n))
assert sum(map(abs, b[8:])) + 105*F(4, 5)**48 < F(1, 65)
for n in range(2, 8):
    c = b[:n]
    while len(c) > 1:
        assert abs(c[-1]) < abs(c[0])
        c = [c[0]*x - c[-1]*y for x, y in zip(c[:-1], c[:0:-1])]
    assert c[0]
~~~

This closes the finite-degree extremal calculation for every \(n\ge2\). The exponent \(3/2\) concerns the stationary position. The degree shift and the factor \(1/2\) in (2) come from the exact gauge. These results concern analytic input uncertainty with exact subsequent operations. They imply no lower bound on unperturbed physical coefficients.
