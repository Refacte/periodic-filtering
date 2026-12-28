# Finite Laplace reconstruction through the logarithmic singularity

Use the physical branch, parameters, estimates and orientation of [Jump109.md](Jump109.md) and [Passage109.md](Passage109.md). Write \(\tau=2\pi^2\) for the **action** throughout this note. For \(b=h,\epsilon\), put
\[
 E_h(h)=h,\qquad E_\epsilon(h)=1-e^{-h},\qquad
 F(h)=\mathcal H(E_\epsilon(h)),\qquad F_b(v)=F(E_b^{-1}(v)).
\]
Let \(B_b(t)\) be the corresponding derivative Borel transform, initially a germ and then continued along \([0,\tau)\). Thus \(F_\epsilon(v)=\mathcal H(v)\). Use \(C\) for the jump amplitude in identities and \(K\) for generic positive bounds. The upper-ray jump convention is actual minus short,
\[
 F(z/y)-P_m(z/y)=\frac{z}{y}e^{-\tau y/z}\big(C+r_c(y)\big),
 \qquad C=-\tfrac12 c_1e^{-i\pi\omega},\qquad
 r_c(y)=O(y^{-1/2}),                                             \tag{1}
\]
for \(z=p+i\sqrt{1-p^2}\) and \(m/c\le y\le(m+1)/c\). Set
\[
 a_h=1,\qquad a_\epsilon=e^{\tau/2},\qquad
 \lambda_b=\frac{a_b\Im C}{\pi},\qquad
 \ell_b=\lim_{t\uparrow\tau}\big(B_b(t)-\lambda_b\log(\tau-t)\big).
\]
Here \(\ell_b\) is finite by (1) and the jump integral. All limits of \(v\) below are positive and real.

## Result

For every fixed \(0<T<\tau\),
\[
 F_b(v)=\int_0^T e^{-t/v} B_b(t)\,dt+O_T(v e^{-T/v}).             \tag{2}
\]
At \(T=\tau\) the integral exists as an absolutely convergent improper integral. More precisely,
\[
 \boxed{
 F_b(v)-\int_0^\tau e^{-t/v} B_b(t)\,dt
  =v e^{-\tau/v}\left[
     \lambda_b\log v+\ell_b-\gamma_E\lambda_b
                +a_b\Re C+O(v^{1/2})\right].}                     \tag{3}
\]
The constant \(\gamma_E\) is Euler's constant. In particular, division of the signed error at this endpoint by \(v\log(1/v)e^{-\tau/v}\) gives the limit \(-a_b\Im C/\pi>0\) by [Horn109.md](Horn109.md), equation (5). The real part of the jump affects the next term. The radial logarithmic coefficient alone cannot recover that term.

## 1. Uniform contours and summation

Fix the sufficiently small positive \(p\) of the passage proof. Choose a closed interval of admissible \(c\)'s strictly below \(D=23\pi/20\) and with nonempty interior, sufficiently close to \(D\). Use a common late starting index \(m_0\). The estimates used here hold uniformly on this interval. In the passage argument \(m/y\) stays between \(cm/(m+1)\) and \(c\), so the terminal distance divided by \(y\) stays strictly inside the slab bounds. The spatial estimates, chart margin and Fourier projection then have common constants for this fixed \(p\). In the short-arc estimate the strict exponential gap in Part 2 of Jump109 persists on a compact interval after a small loss. The sectorial bound \(F(h)=O(h)\) and the short bound \(P_m(h)=O(1/m)\) on \(|h|=c/m\) are uniform by the analytic gauge and the bounded stationary positions. These are the same estimates as in the proof of [Theorem 118](../paper/Arcs108.tex).

On a circle \(\Gamma_m\) of radius \(c/m\) use the actual \(F\) on the right arc \(\Re(h/|h|)\ge p\) and \(P_m\) on its complement. Write \(U_m\) for these piecewise values. Define the following linear sum of contour integrals for a kernel \(G(h)\), whenever it converges. All terms include the factor \(1/(2\pi i)\).

1. Integrate \(U_{m_0}G\) on the starting circle, counterclockwise.
2. For \(m\ge m_0\), integrate \((P_{m+1}-P_m)G\) on the short arc of \(\Gamma_{m+1}\), counterclockwise.
3. In the same annulus integrate \((F-P_m)G\) on the right sector's two radial sides, with upper side inward and lower side outward.

Denote the sum by \(\mathscr S_c[G]\). For
\[
             K_b(t,h)=\frac{E_b'(h)}{E_b(h)^2}e^{t/E_b(h)}
\]
the jump proof gives \(B_b(t)=\mathscr S_c[K_b(t,\cdot)]\) throughout \(0\le t<\tau\). The starting integral is bounded. The short-arc terms are bounded by \(K(m+1)e^{-\kappa m}\) uniformly for \(0\le t\le\tau\), by the strict left margin. Their \(t\)-derivatives cost at most one further factor \(K(m+1)\). On the upper side \(h=z/y\) the absolute integrand is bounded by
\[
                      C_0 e^{-(\tau-t)p y}\,dy/y .                \tag{4}
\]
This uses the bounded analytic multiplier \(A_b(t,h)=h^2 e^{-t/h}K_b(t,h)\) of Jump109. The lower side has the same bound. Since
\[
              \int_0^\tau e^{-(\tau-t)p y}\,dt\le\frac1{p y},
\]
the sum and the integral against \(e^{-t/v}\) can be exchanged even through the endpoint. The unintegrated side bound at \(t=\tau\) alone would not justify that step.

## 2. The simple pole and a useful multiplier

For small \(v>0\) write \(u=E_b^{-1}(v)>0\). Choose \(c_0\) in the interior of the allowed interval, set \(M=\lfloor c_0/u\rfloor\), and use \(c=(M+1/2)u\) for this entire sum. Thus \(u\) lies strictly inside annulus \(M\), in the right sector. Take \(m_0\) sufficiently large for \(E_b\) to be injective throughout the starting disk with derivative uniformly close to 1. In particular \(|E_b(h)-v|\asymp |h-u|\) and \(|E_b(h)|\asymp |h|\) there. Define
\[
  G_v(h)=\frac{vE_b'(h)}{E_b(h)(E_b(h)-v)},\qquad
  M_v(h)=\frac{v E_b(h)}{E_b(h)-v}.
\]
Direct integration gives
\[
 \int_0^T e^{-t/v}K_b(t,h)\,dt
       =G_v(h)-e^{-T/v}M_v(h)K_b(T,h).                           \tag{5}
\]
The factor \(E_b(h)\) in \(M_v\) is essential at the endpoint.

On \(|h|=c/j\) one has
\[
 \frac{|h|}{|h-u|}
       \le\frac{M+1/2}{|M+1/2-j|}\le1+2j .
\]
Consequently \(|M_v|\le K v(1+j)\) and \(|M_v/v-1|\le K v j(1+j)\). On either radial side \(|h-u|\gtrsim |h|+u\), giving
\[
      |M_v|\le K\min(v,1/y),\qquad
      |M_v/v-1|\le K\min(vy,1).                                  \tag{6}
\]
In particular \(\mathscr S_c[M_v K_b(T,\cdot)]\) converges absolutely for every \(0<T\le\tau\). At \(T=\tau\) combine (4) with \(1/y\) in the first bound of (6). This justifies splitting (5) after integration. At \(T<\tau\) it also gives \(\mathscr S_c[M_v K_b(T,\cdot)]=O_T(v)\).

To compute \(\mathscr S_c[G_v]\), in each annular sector write \(O,I\) for the old proposal on the outer and inner arcs, both integrated counterclockwise, and \(J\) for the two sides with positive sector orientation. With the factor \(1/(2\pi i)\) included, \(O-I+J\) equals the residue, which is zero except in the right sector at \(m=M\), where it is \(F(u)\). Indeed the residue of \(G_v\) at \(u\) is one. It follows that the new inner arc minus the old inner arc plus \(J\) equals the new inner arc minus the old outer arc **plus** this residue. Sum over sectors and annuli. The starting circle cancels, and the last raw circle tends to zero for fixed \(v\), since \(G_v=O_v(1/|h|)\) and \(U_m=O(1/m)\) there. Thus \(\mathscr S_c[G_v]=F_b(v)\), and
\[
 F_b(v)-\int_0^T e^{-t/v}B_b(t)\,dt
            = e^{-T/v}\mathscr S_c[M_v K_b(T,\cdot)].           \tag{7}
\]
This proves (2), including the factor \(v\). In fact for each fixed \(T<\tau\) positive and every fixed integer \(N\ge1\) the error in (2) is
\[
       v e^{-T/v}\left(\sum_{j=0}^{N-1}v^j B_b^{(j)}(T)+O_{T,N}(v^N)\right).
\]
Apply (2) at an intermediate \(T'\in(T,\tau)\) and integrate by parts \(N\) times on \([T,T']\). The contributions at \(T'\) are exponentially smaller. This argument is confined to a compact interval below the singularity.

## 3. The endpoint constant and the sign

Write \(L_{b,c}(t)\) for the sum of the starting and short-arc terms in \(\mathscr S_c[K_b(t,\cdot)]\). In \(\mathscr S_c[(M_v/v)K_b(\tau,\cdot)]\), those same terms contribute \(L_{b,c}(\tau)+O(v)\), by the circle bounds and exponential gap. Put \(Y=m_0/c\) and
\[
   D_b=-\frac{a_b C}{2\pi i},\qquad
   R_{b,c}(y)=-\frac{(C+r_c(y))A_b(\tau,z/y)-a_b C}{2\pi i}
                      =O(y^{-1/2}).
\]
The minus sign is from \(dh/h^2=-dy/z\) on the inward upper side. The lower integral is the conjugate, since its orientation is reversed and conjugation also reverses \(1/(2\pi i)\). By (6) the upper remainder with multiplier \(M_v/v\) differs from \(\int_Y^\infty R_{b,c}(y)\,dy/y\) by \(O(\sqrt v)\). Indeed integrate \(y^{-3/2}\min(vy,1)\) on the two sides of \(1/v\).

For the leading upper term one may replace \(M_v(z/y)/v\) by \(1/(1-vy/z)\). The absolute difference is at most \(K v/(1+vy)^2\), by \(E_b(h)-h=O(h^2)\) and the two separated denominators. Its integral against \(dy/y\) is \(O(v\log(1/v))\). Using the principal logarithm, with \(0<\arg z<\pi/2\), gives
\[
 \begin{aligned}
  \int_Y^\infty \frac{dy}{y(1-vy/z)}
    &= -\log(-v/z)-\log Y+\log(1-vY/z)\\
    &= -\log v-\log Y+\log z-i\pi+O(v).
 \end{aligned}                                                     \tag{8}
\]
Indeed \(1-vy/z\) is in the upper half-plane for \(y>0\) and \(\arg(-1/z)=\pi-\arg z\).

For comparison, the upper side of the original \(B_b(\tau-d)\) as \(d\downarrow0\) has remainder tending to \(\int_Y^\infty R_{b,c}(y)\,dy/y\) by dominated convergence. Replacing \(A_b(\tau-d,z/y)\) by \(A_b(\tau,z/y)\) costs \(O(d\log(1/d))\) by (4). Its leading integral is \(D_b\) times
\[
 \int_Y^\infty e^{-d y/z}\frac{dy}{y}
        =-\log d-\gamma_E-\log Y+\log z+O(d).                     \tag{9}
\]
At \(z=1\) this follows by subtracting 1 on \((0,1)\) in the exponential integral, using \(\gamma_E=\int_0^1(1-e^{-s})\,ds/s-\int_1^\infty e^{-s}\,ds/s\). The change from \(1\) to \(1/z\) in the exponent contributes \(\log z+O(d)\). Differentiate the integral of \((e^{-w s}-e^{-s})/s\) over \(s>0\) in the right half-plane to obtain \(-1/w\), then account for the omitted segment below \(dY\).

Since \(-2\Re D_b=\lambda_b\), (9) and reflection give exactly
\[
 \ell_b=L_{b,c}(\tau)
     +2\Re\left\{\int_Y^\infty R_{b,c}(y)\frac{dy}{y}
             +D_b(-\gamma_E-\log Y+\log z)\right\}.                \tag{10}
\]
Although this expression uses a contour, its value is the same for every admissible \(c\), since it is the finite part of the same continued germ. Subtracting (10) from the result of (8), including the reflected side and the common regular terms, gives
\[
 \mathscr S_c[(M_v/v)K_b(\tau,\cdot)]
     =\lambda_b\log v+\ell_b
                    +2\Re\{D_b(\gamma_E-i\pi)\}+O(\sqrt v).
\]
Here \(2\Re\{D_b(\gamma_E-i\pi)\}=-\gamma_E\lambda_b+a_b\Re C\). Substitution into (7) proves (3).

A sign check is furnished by the model \(F(h)=C h e^{-\tau/h}\), \(P_m=0\), \(C\) real. The formal Borel germ vanishes. The right side of (3) gives \(C v e^{-\tau/v}\) to leading order in the \(h\) variable, and \(e^{\tau/2} C v e^{-\tau/v}\) in the \(\epsilon\) variable, as direct substitution requires. A nonzero imaginary part is what produces the larger logarithmic error in the physical case.

