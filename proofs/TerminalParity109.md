# The first character-dependent correction to Theorem 123

Keep the hypotheses, original coordinates, max norm, and notation of [SharpTerminal108.md](SharpTerminal108.md). In particular the uncertainty is solely in the terminal input. The constants below concern a finite chain and do not imply any sign or lower growth bound on the unperturbed physical coefficients.

Use the tangent frame \(P(\xi,h)\) of [Regular-review106.md](Regular-review106.md), Part II. Put
\[
 l=e_1^tP(0,0)^{-1},\qquad l_1=\left.\partial_\xi(e_1^tP(\xi,0)^{-1})\right|_0,\qquad
 B=\frac{l_1(1,1)^t}{\|l\|_1},\qquad
 t_m=\frac{\sigma_m}{\sqrt{Am}},\qquad U(z)=Q(Rz)^{-1/2}.
\]
Here \(\sigma_m\) is the actual signed terminal character, so it includes all fixed extra steps. It need not alternate at each increase of \(m\). With \(q(z)=\sqrt{g(z)}\), \(q_j=[z^j]q\), put
\[
 I_n=\sum_{j<n} q_j^2,\qquad J_n=\sum_{j<n} q_j[z^j](Uq).
\]
Then \(B<0\), \(J_n\ge 4/5\), and
\[
 \boxed{\displaystyle
 m^{3/2}\Delta_m(D)=\frac{D}{K M}
             \big(1-t_m B U(-1)\big)+O_D((\log m)/m).}                \tag{1}
\]
Moreover for \(d=m^{3/2}\delta\) in the strict range of Theorem 123,
\[
 \boxed{\displaystyle
 \frac{\sup_{\|E\|\le\delta}|B_n^{(m,E)}-B_n^{(m,0)}|}{d r_m^{1-n}}
     =\frac K2\big(I_n+t_m B J_n\big)
                             +O_{D,\eta}((\log m)/m)}                 \tag{2}
\]
uniformly for every \(n\ge2\), also for real-coefficient errors. Thus the first correction to the normalized worst coefficient error has sign opposite to the terminal character, whereas the first correction to the guaranteed disk tolerance has the same sign as that character.

## Keeping the moving row

Write \(\lambda(z)=l+t_m U(z)l_1\). It is independent of the spatial argument \(y\) and holomorphic on a fixed enlargement of the unit disk. The coordinate and chart bounds of the earlier proof imply uniformly for the terminal site \(N\),
\[
 \xi_N=t_m U(z)+O(m^{-3/2}\log m),\qquad
 \lambda(z)= e_1^t P_N^{-1}+O(m^{-1}),\qquad
 \lambda(z) F_m'(\xi_N)=\ell+O(m^{-1}).
\]
Indeed \(h=O(1/m)\) and \(P_N=P(\xi_N,h)\), so Taylor expansion gives the middle assertion. The first column of \(P_N\) is exactly \(F_{10}'(\xi_N)/\ell_*(h)\). The chart tail past degree ten can be differentiated on the enlarged terminal circle with a fixed margin, giving \(O(m^{-5})\). The derivative of \(\ell_*\) stays bounded. This proves the last assertion, and consequently
\[
 m^{3/2}\lambda(z)\partial_y Z
   =-\frac{\sigma_m\ell}{2A^{3/2} g(z)}+O((\log m)/m).
\]
Using the original constant row at this step would lose the correction of interest.

Apply the same projected translation argument, this time solving \(\lambda Z(y+s)=\lambda(Z(y)+E(y))\). For any admissible terminal difference \(W\) with \(\lambda W=0\) the first component of \(P_N^{-1}W\) is now \(O(m^{-1}\|W\|)\). The second column of the normalized product throughout joins is still \(O(m^{-3/2})\), since the earlier proof allows \(O(x_i^{-3/2})\) corrections. Undoing the normalization gives a returned scalar change of order \(O(d/m)\) when \(W=O(\delta)\). Thus the scalar stationary equation after unit division takes the form
\[
 y-\Omega_m(z)-\sigma_m\frac{K d}{\|l\|_1}
             g(z)\lambda(z)\frac{E(r_mz,y)}{\delta}
          +O(d(\log m)/m)=0.                                        \tag{3}
\]
The error is uniform and analytic, including for errors with rapid spatial variation. Only the derivative of the unperturbed proposal is used to solve for \(s\).

## The spatial threshold

Both components of \(l\) are positive, as verified below. Therefore
\[
 \|\lambda(z)\|_1=\|l\|_1(1+t_m B\Re U(z)+O(m^{-1})).
\]
The convex chord argument on the real diameter gives the quantitative bound
\[
 |g(z)|\le M\exp(-R(1+\Re z)/4),\qquad |z|\le1 .
\]
In fact \(g(1)=g(-1)e^{-R/2}\). Also \(|z+1|\le\sqrt{2(1+\Re z)}\), and \(U\) has bounded derivative on the closed disk. Maximizing the log of the product and completing the square in \(\sqrt{1+\Re z}\) yields
\[
 \max_{|z|\le1}|g(z)|\|\lambda(z)\|_1
   = M\|l\|_1(1+t_m B U(-1)+O(m^{-1})).
\]
The lower bound is attained to this precision by evaluation at \(-1\), with the real maximizing input \((1,1)^t\). Since \(\Omega_m-\omega=O(m^{-1})\), equation (3) and the same two strict disk comparisons as in the proof of Theorem 123, now with additive margins of order \((\log m)/m\), give (1). The sign change in its first correction comes from reciprocation.

## The coefficient supremum

At the perturbed zero the two components \(p_i(z)=E_i(r_mz,y_E(z))/\delta\) are bounded analytic functions with modulus at most one. Every such pair holomorphic past the closed disk is realizable by errors independent of \(y\). By (3) and the gauge, the leading normalized coefficient functional up to sign is
\[
 \frac K{2\|l\|_1}\,
 [z^{n-1}]\sum_{i=1}^2 l^{(i)} g(z)
                 (1+t_m b_i U(z))p_i(z),
 \qquad b_i=\frac{l_1^{(i)}}{l^{(i)}} ,
\]
with uniform error \(O((\log m)/m)\). Superscripts indicate scalar components of rows. Put \(q_i(z)=q(z)\sqrt{1+t_m b_i U(z)}\) with the branch near one. On any fixed disk \(1<\tau<2\pi/R\) and sufficiently large \(m\), these functions differ from \(q\) by \(O_\tau(m^{-1/2})\). The sum of the absolute Taylor coefficient differences is \(O(m^{-1/2})\) by Cauchy. All Taylor truncations of \(q\) have a common positive lower bound in modulus on the closed unit disk. This follows by uniform convergence to the zero-free \(q\) and the finite zero-exclusion tests of Theorem 123. Therefore all truncations of the perturbed \(q_i\) are zero-free there, uniformly in \(n\), once \(m\) is sufficiently large.

For each component take the real degree-\((n-1)\) reversal divided by the truncation itself as in Theorem 123. Both contributions attain their exact leading suprema with the same sign. Since
\[
 q_i=q+\tfrac12 t_m b_i q U+O_\tau(m^{-1}),
 \quad
 \sum_{j<n}([z^j]q_i)^2=I_n+t_m b_i J_n+O(m^{-1})
\]
by the same absolute coefficient bound, summing the two contributions gives (2). The uniform error for the scalar equation need not itself be optimized.

## Checking the two nonzero signs

First \(J_n>4/5\). At \(r=19/4\) the functions \(e^{-rz/2}Q(rz)^{h/4}\), \(h=3,1\), give \(q\) and \(qU\) by rescaling their argument by \(R/r\). Their coefficients through degree seven have matching signs, and the original \(q\) has absolute tail from degree eight below \(1/65\), as in Part 5 of the earlier proof. On \(|z|\le1\), \(|qU|=|e^{-Rz/2}Q(Rz)^{1/4}|\le e^{R/2}<13\) by the same real convexity bound. Therefore the constant product one and the absolute tail estimate suffice for every partial sum.

Next write \(\alpha=\tanh(2\alpha)>0\), \(\chi=\tanh\alpha\), \(r_0=e^{-4\alpha}\), \(u=(1,\chi)^t\), \(v=(1,\chi-2\alpha)^t\) and \(a_1=\ell/\chi>0\). By Section 470 the critical chart begins \(a_1 u\,\xi+a_1^2(0,H)^t\xi^2\), with \(H=(\chi-\alpha)^2(1-\chi^2)/\chi^3\). The equilibrium frame has columns \(u/\chi,v\), hence \(l=\chi(2\alpha-\chi,1)/(2\alpha)\) is positive componentwise. Differentiating the slow-frame normalization and the vanishing slow-fast entry gives
\[
 l_1 u/a_1=-\chi H/\alpha,\qquad
 l_1 v/a_1=lP_1v/(1+r_0).
\]
Here \(P_1\) is the perturbation of the backward step in direction \(u\) as in [AllWeights108.md](AllWeights108.md), Part 2, distinct from the frame. To check the second identity, the delayed fast column is \(v+\xi(l_1v)u/\chi+O(\xi^2)\), since the shifted coordinate starts with \(-\xi\) and differentiating orthogonality gives the opposite sign before shifting. The step matrix is \(P+\xi a_1P_1+O(\xi^2)\), \(P u=-u,\ P v=-r_0v\). Multiplication by the current row \(l+\xi l_1\) gives linear coefficient \(-(1+r_0)l_1v+a_1lP_1v\), which the shear makes zero.

For a check using only scalar bounds, scale the second row of the current Jacobian \(C\) and its products by \(\alpha^2/J\), where \(J\) is the equilibrium value in Part 2 of that proof. Then
\[
 Cu=(2,-r_0/(1+r_0))^t,\quad
 Cv=(2(1+\alpha),(2\alpha^2-1)/2)^t,\quad
 CP_1v=(2(1-r_0)(\chi-\alpha),r_0\alpha^2(\chi^{-2}-\chi^2)/2)^t.
\]
The first equality follows from \((C-E)u=0\) and \(J'u/J=1\). The other two were derived in that proof. Thus \(lP_1v=\chi\det(CP_1v,Cv)/\det(Cu,Cv)\). Crude rational bounds give
\[
 .957<\alpha<.958,\quad .743<\chi<.744,\quad 0<r_0<.022,\quad
 \chi H/\alpha>.038,\quad |l_1v/a_1|<.206 .
\]
Since \((1,1)^t=(1+\nu)u-\nu v\) with \(\nu=(1-\chi)/(2\alpha)<.135\), these bounds give \(l_1(1,1)^t/a_1<-.038+.135\cdot .206<0\), as required. An exact rational check follows.

~~~python
from fractions import Fraction as F
from math import factorial as fac
r=F(19,4)
U=[r**j/fac(j+1) for j in range(8)]
for h in (1,3):
    b=[F(1)]
    for n in range(1,8):
        b.append(sum((((h+4)*j-4*n)*U[j]-2*r*U[j-1])*b[n-j]
                     for j in range(1,n+1))/(4*n))
        assert (-1)**n*b[n]>0
def lo(x):
    return sum(x**i/fac(i) for i in range(27))
def hi(x):
    return lo(x)+x**27/fac(27)/(1-x/28)
a,b,c,d=map(F,['.9575','.9576','.743','.744'])
assert lo(4*a)>(1+a)/(1-a) and hi(4*b)<(1+b)/(1-b)
assert 2*c/(1+c*c)<a<b<2*d/(1+d*d)
assert hi(F('2.5'))<13
a,b,r=map(F,['.957','.958','.022'])
assert (1-a)/(1+a)<r and (1-c)/(2*a)<F('.135')
assert c*(a-d)**2*(1-d*d)/d**3/b>F('.038')
h=2*(b-c)*(2*b*b-1)/2+(1+b)*r*b*b*(1/c**2-c**2)
assert d*h/(2*a*a-1)<F('.206')
~~~
