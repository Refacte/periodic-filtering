# The endpoint mass can affect only the final index of a plateau

[Uniform support and endpoint inverse](../paper/Checks127.tex) · [Jacobi estimates](JacobiReview127.md) · [Physical collar](CollarReview128.md) · [Arithmetic](../computations/tiltcheck128.py) · [Transcript](../computations/tiltcheck128.log)

## 1. Precise statement

Use the integer range \(m\ge K_*\) and the common integral and long-cut hypotheses of Sections 718–719 and 748, with the original \(K_*=2^{245}S^{12}\). Take the physical density hypotheses of [CollarReview128, Parts 1–5](CollarReview128.md), including the sixteenth spatial chart slot and the [low-order enclosures](../computations/jetcheck126.log). Keep \(10^{-180000}\le h\le10^{-100}\) fixed. The wider *angular* continuation is unnecessary here. The strength needed is the derivative bound for the analytic density germ, agreeing with the real one throughout the much shorter interval used below.

On the parity of \(m\), set
\[
 c=\frac{a_2}{2a_1},\qquad
 g=\frac{a_3+3a_2}{4a_1}-c(c+1),\qquad
 \kappa=-\tfrac32g ,
 \qquad
 B_m=J_m-ch+\kappa h^2,\qquad \rho=3\cdot10^{97}h^3 .
\]
Here \(J_m=mh/2+C(h)(mh)^{1/3}-2-13h/2\) is the center of Theorem 263. We use \(B_m\) only for the shifted center in this note. The coefficients entering it are the **exact** physical values. The enclosures give
\[
 68.78109<c<68.78110,\qquad -76<g<-75,\qquad 113.72<\kappa<113.74 .
\]
For every finite mass \(A\ge0\),
\[
 \boxed{\quad\lfloor B_m-\rho\rfloor\le N_m(A)
             \le\lceil B_m+\rho\rceil-1.\quad}
\]
The lower bound gives interior membership. In particular \(\rho\le.003 h^2\). Parts 2–4 prove the estimate. A shortcut at the end of Part 2 already suffices for uniqueness of a possible mass effect.

Consequently, even if the nonnegative masses vary arbitrarily with \(m\), the increments of \(N_m(A_m)\) at consecutive integers are zero or one on this range. For a fixed first failed degree, a gain from **any** finite endpoint mass is possible at at most one index over both parities. If present, it is the final index of an even-valued plateau for zero mass. Restricting to either parity gives the same assertion there. The exact occurrence and the required mass still use [Theorem 264](../paper/Checks127.tex). No occurrence is asserted. This is a prescribed-support statement in the remote range.

## 2. Removing the first derivative and controlling the second

Write \(t=1-(1+u)^{-2}\), \(u=(1-t)^{-1/2}-1\), \(L=1-(1+h)^{-2}\), \(\alpha=(m-13)/2\) and \(\omega(t)=W(u(t))/2\). Normalize \(f=\omega/\omega(0)\). Then \(f(0)=1,\ f'(0)=c,\ f''(0)=(a_3+3a_2)/(4a_1)\) by \(u'(0)=1/2,\ u''(0)=3/4\). Indeed \(W(0)=a_1,\ W'(0)=a_2,\ W''(0)=a_3\). The cancellation requires replacing the Jacobi exponent by \(\alpha-c\), multiplying the remaining density by \((1-t)^c\). This leaves the product unchanged. The extra factor \(1/2\) in \(c\) matters.

Take \(113\le z\le114\), or \(z=0\), and put
\[
 \ell=c-zh,\qquad a_z=\alpha-\ell,\qquad
 D_z(t)=f(t)(1-t)^\ell\quad(0\le t\le t_*=24h).
\]
For comparison only, extend **the product** \(D_z\) constantly on \([t_*,1]\). With this convention \((1-t)^{a_z}D_z(t)\) is proportional to the physical density times \((1-t)^\alpha\) through \(t_*\). Beyond the cutoff the discrepancy will be paid separately. The pure exponent shift should never be applied to the additive atom, the moment sequence, or the remote coefficient errors.

On the short interval we have
\[
 D_z(0)=1,\quad D_z'(0)=zh,\quad
 |D_z''(t)-g|\le10^{97}h,\qquad
 |D_z(t)-1|\le10^6 h^2 .
 \tag{1}
\]
To prove them let \(E(u)=W'(u)-a_2-a_3u\). It vanishes at least quadratically. The disk bound \(\|E\|_{2^{-167}}<.094\) in [CollarReview128](CollarReview128.md) gives \(|E(v)|\le .094\cdot2^{334}|v|^2\) by Schwarz. For \(u>0\) differentiate by Cauchy on radius \(u\) centered at \(u\), obtaining
\[
 |W''(u)-a_3|\le .376\cdot 2^{334}u<1.32\cdot10^{100}u .
\]
This includes \(u=0\) by continuity. Here \(u\le13h,\ u'<.501,\ u''<1,\ u'''<2\), so \(2u<2^{-167}\). The contribution from this change of \(W''\) to \(f''\) is below \(8.2\cdot10^{96}h\) after multiplying by \(u'^2/a_1\). For the other terms of \(f''\) use \(|W'|<10^6,\ |W''|<1.01\cdot10^8\) on this interval, giving a further change below \(10^{10}h\). Thus \(|f'|\le100,\ |f''|\le5100\). Derivatives through three of \((1-t)^\ell\) are bounded by \(72^j\) in order \(j\). The other product changes in \(D_z''\) cost below \(10^{12}h\) by the product rule on length \(24h\), including the change \(zh+(zh)^2\) from \(g\) at zero. This proves the second derivative estimate. Integrating twice, \(120\cdot24+77\cdot24^2/2<10^6\) gives the last bound in (1), preserved by constant extension.

**A simpler proof of the one-index assertion.** The first derivative cancellation alone suffices. With \(z=0\), (1) gives \({\rm Lip}(D_0)\le77\cdot24h\). Thus \(h\,{\rm Lip}(\omega(0)D_0)<6\cdot10^6h^2\). The weight stays between 2500 and 3000. Repeat the variance and adjacent-gap comparison of [JacobiReview127, Part 3](JacobiReview127.md) at \(\alpha-c\) with the tail estimate in Part 3 below. The Airy term and form errors in that part are both below \(h^3\). This gives a band of half-width \(10^7h^2\) around \(J_m-ch\), more than sufficient for Part 5. This proof must retain the actual Airy and transfer errors. The published allowance \(10^{-10000}\) from Theorem 263 would exceed \(h\) at some permitted widths. A weaker regularity input also suffices for this shortcut. For example, the bound \(|W'|<10^6\) on the **complex** disk \(2^{-235}\) gives \(|W''|\le 2^{236}10^6\) on the half disk by Cauchy and hence a band below \(10^{83}h^2\) by the same calculation. A bound solely along the real interval would not imply this. Theorem 265 as originally stated has no such full-disk derivative conclusion.

## 3. Changing the comparison measure and its tail

Use \(N=2d+1+\beta,\ \beta=0,1,2\) as in [Sections 748–749](../paper/Checks127.tex), with \(|N-B_m|\le1.5\). All the original integer-moment estimates apply since \(|N-J_m|<2\). Write \(T=mh,\ \sigma=T^{1/3}\). With \(m_z=m-2\ell,\ T_z=m_z h,\ \sigma_z=T_z^{1/3}\), the pure Jacobi measure and its perturbation are
\[
 d\nu_z=t^\beta(1-t)^{a_z}\,dt,\qquad d\nu_z^D=D_z\,d\nu_z.
\]
The real number \(m_z\) only parameterizes the Jacobi exponent \(a_z=(m_z-13)/2\). There is no analytic interpolation of \(Z_m\). In particular the remote integral hypothesis is applied at the original integer index.

The crude size \(m>10^{2000001}\) follows immediately from \(S=(2^{2^{10^8}})^{30000}\) and \(m\ge K_*\). Thus \(T_z>10^{1820000},\ \sigma_z>10^{600000}\), and \(10^{82}/\sigma_z<h^3\) uniformly. Also \(a_z>.499m,\ 2(d+2)\le .51T\). With \(p\) of degree at most \(d+2\) normalized in coefficient 1-norm in \(t/h\), the denominator for \(d\nu_z\) exceeds \(e^{-8T}\) by [Section 724](../paper/Edge126.tex) or [JacobiReview127, Part 3](JacobiReview127.md), using \((1-h)^{a_z}\ge e^{-T}\). The normalization cancels in ratios. For \(t/h=v\ge24\),
\[
 p(t)^2(1-t)^{a_z}\le \exp\{T(.51\log v-.499v)\}<e^{-10T},
\]
since the exponent is decreasing there. The same bound holds with \(\alpha\) in place of \(a_z\) and any additional nonnegative power of \(t\).

By Section 724, with its uniform version in the cited Part 3, the functional \(\mathcal Y\) agrees to \(e^{-200T}\) on the required forms with the old integral using \(\omega\) extended constantly after \(u=1000h\). On \(0\le t\le24h\) the new integral \(\omega(0)d\nu_z^D\) agrees with that integral exactly, including the factor \(t^\beta\). Beyond \(24h\) both tails cost in total below \(10^4 e^{-10T}\). The denominator bounds and division therefore give
\[
 |\mu_{d,\beta}-\lambda_z^D|<e^{-T},
 \qquad
 \lambda_z^D=\max_{\deg p\le d}\frac{\int t p^2\,d\nu_z^D}{\int p^2\,d\nu_z^D}.
 \tag{2}
\]
The unweighted quotient maximum for \(d\nu_z\) is denoted by \(\lambda_z\). The tail test also gives \(\int_{t_*}^1 U^2\,d\nu_z/\int U^2\,d\nu_z<e^{-2T}\) for any nonzero \(U\) of degree at most \(d+1\).

Part 4 of [JacobiReview127](JacobiReview127.md) applies to the unweighted Jacobi equation with real exponent \(a_z\). It uses only the integer polynomial degree, positive exponent and numerical inequalities just verified. In particular \( |N-J_{m_z}|<2\) by
\[
 J_{m_z}=J_m-ch+zh^2+C(h)(\sigma_z-\sigma),
 \qquad |C(h)(\sigma_z-\sigma)|\le 5\cdot140h/(3\sigma_z^2)<h^3 .
\]
The root estimate yields
\[
 \left|m_z(\lambda_z-L)-4(N-J_{m_z})/(1+h)^3\right|
 \le 10^{82}/\sigma_z<h^3 .
 \tag{3}
\]
We also have \(m_z e^{-T}<h^3\). The terms \(10^{-10000}\) and \(.96\eta\) are not part of this pure Jacobi estimate. In particular \(|\lambda_z-2h|\le 5 h^2\), since \(|L-2h|\le4h^2\). By (1), \(|\lambda_z^D-\lambda_z|\le 2\cdot10^6 h^2/(1-10^6 h^2)\). Thus for either maximum \(q\), \(|q-2h|<4\cdot10^6 h^2\).

## 4. The quadratic correction by orthogonality at a maximum

Taking a uniform bound on \(D_z'\) misses the leading quadratic correction. Instead evaluate a secant at the actual quotient maximizer. Put \(j=d+1\). For a maximizing polynomial \(p\), let
\[
 q=\lambda_z\ \text{or}\ \lambda_z^D,\qquad U=(t-q)p.
\]
The first variation of the quotient gives orthogonality of \(U\) to every polynomial of degree through \(d\) for the measure in which it maximizes. In either case \(U\) has degree exactly \(j\), since a lower degree would force \(\int U^2=0\) for a positive measure. We claim that, **in the ordinary measure** in both cases,
\[
 \bar t=\frac{\int t U^2\,d\nu_z}{\int U^2\,d\nu_z},\qquad
 |\bar t-h|<5\cdot10^6 h^2 .
 \tag{4}
\]

For ordinary orthogonality this is the diagonal Jacobi coefficient
\[
 F(j+1)-F(j),\qquad F(x)=x(x+\beta)/(2x+a_z+\beta).
\]
For \(j\le x\le j+1\), \(x+\beta\le .28T\) and
\[
 \left|F'(x)-(2x+\beta)/a_z\right|
 \le ((2x+\beta)^2+2x(x+\beta))/a_z^2<5h^2 .
\]
Integration gives leading term \((2j+1+\beta)/a_z=(N+2)/a_z\), differing from \(h\) by at most \(7\sigma_z/a_z<h^2\) from the Airy center. For weighted orthogonality normalize \(U\) in \(L^2(\nu_z)\) and project to degrees through \(d\) in that ordinary norm. Orthogonality in \(D_z d\nu_z\) implies that the projection has norm at most \(10^6 h^2\) by (1) and Cauchy–Schwarz. Choosing the sign of the ordinary orthonormal polynomial of degree \(j\) to match, the difference of the two unit vectors has norm at most \(2\cdot10^6h^2\). Multiplication by \(t\) has norm at most one, so the diagonals differ by at most \(4\cdot10^6h^2\), proving (4).

Now define
\[
 S_z(t,q)=\frac{D_z(t)-D_z(q)}{t-q},
 \qquad \langle S_z\rangle=\frac{\int S_z(t,q)U^2\,d\nu_z}{\int U^2\,d\nu_z}.
\]
The diagonal value is the derivative, and \(q<t_*\). Through \(t_*\), (1) gives
\[
 |S_z(t,q)-zh-g(t+q)/2|\le 10^{97}h(t+q)/2.
\]
For \(t>t_*\), the secant is at most \(2\cdot10^6h^2/(21h)\) in modulus, the linear model at most 40. The tail bound of Part 3 then makes the omitted contribution smaller than \(h^2\). By (4) and \(|q-2h|<4\cdot10^6h^2\),
\[
 \left|\langle S_z\rangle-(z-\kappa)h\right|
 \le (76\cdot10^7/2+1)h^2
              +10^{97}h(\bar t+q)/2
 <2\cdot10^{97}h^2 .
 \tag{5}
\]
The factor \(3/2\) in \(\kappa\) comes from the sum \(q+\bar t\) near \(3h\), even though the support endpoint itself is near \(2h\).

Take \(z_\pm=\kappa\pm2\cdot10^{97}h\). Both belong to \([113,114]\). At \(z_+\) use the ordinary maximizer. Since \(\int(t-q)p^2\,d\nu_z=0\),
\[
 \int(t-q)p^2D_z\,d\nu_z
     =\int S_z(t,q)U^2\,d\nu_z>0 .
\]
Thus \(\lambda_{z_+}^D>\lambda_{z_+}\). At \(z_-\) use the weighted maximizer. Now
\[
 0=D_z(q)\int(t-q)p^2\,d\nu_z+\int S_z(t,q)U^2\,d\nu_z .
\]
The second term is negative. The ordinary quotient at that polynomial exceeds \(q\), giving \(\lambda_{z_-}>\lambda_{z_-}^D\). Using the ordinary maximizer in the second comparison as well would only give a bound on one trial quotient and would fail to establish the upper bound for the maximum. Equations (2)–(3) therefore imply
\[
 \lambda_{z_+}-e^{-T}<\mu_{d,\beta}<\lambda_{z_-}+e^{-T}.
\]
Since \(|J_{m_{z_\pm}}-B_m|\le(2\cdot10^{97}+1)h^3\), the right side is below \(L\) for \(N\le B_m-\rho\), and the left side exceeds \(L\) for \(N\ge B_m+\rho\), within \(|N-B_m|\le1.5\). The two degrees \(\lfloor B_m-\rho\rfloor,\lceil B_m+\rho\rceil\) lie in this range. Use the original positive forms with \(\beta=0,1\) for inclusion, add the atom, and use \(\beta=2,1\) for exclusion to annihilate it. The exact physical coefficient errors are already accounted for in (2). This proves the boxed estimate for all masses.

## 5. Consequences of the narrow band

For every allowable index and every finite \(A\ge0\),
\[
 N_m(A)-\rho<B_m<N_m(A)+1+\rho.
\]
On a fixed parity, \(h\le B_{m+2}-B_m\le h(1+4/\sigma^2)\). Across parities the exact \(c\) values differ by less than \(10^{-5}\) and the \(\kappa\) values by less than one, hence
\[
 .49h<B_{m+1}-B_m<.51h .
\]
Both steps exceed \(2\rho\) and are less than \(1-2\rho\). For any choice of endpoint masses the corresponding integer degree increments therefore belong to \(\{0,1\}\) in either ordering. A change of degree at the same index from \(p\) at zero mass to \(p+1\) at another mass requires \(|B_m-(p+1)|<\rho\). No other index can satisfy this for the same integer. Moreover \(N_{m+1}(0)=N_{m+2}(0)=p+1\) by monotonicity with arbitrary masses and the zero-mass increment bounds. This proves the final-index assertion. The gain requires even \(p\) by Theorem 264. The same arguments allow arbitrary masses at the other indices without changing this necessary location.

On a fixed parity, a complete plateau of length \(s\) starting at \(m\) with \(m-2\ge K_*\) satisfies
\[
 |hs-1|\le h+2\rho+12/\sigma^2,\qquad
 |s-1/h|<1+7\cdot10^{97}h^2 .
\]
Indeed at the first index of value \(p\) the center lies between \(p-\rho\) and \(p+\rho+h(1+4/\sigma_{m-2}^2)\). Subtract at the next first occurrence, then use the same concavity bound as [JacobiReview127, Part 5](JacobiReview127.md). In particular if the distance from \(1/h\) to the nearest integer is at least \(7\cdot10^{97}h^2\), every such length is either \(\lfloor1/h\rfloor\) or \(\lceil1/h\rceil\). At exact or near integer reciprocals that last inference is unavailable from this bound alone. For \(r\) consecutive complete plateaus of total length \(s_{\rm tot}\), subtraction just at the two ends instead gives \(|hs_{\rm tot}-r|\le h+2\rho+(4+8r)/\sigma^2\), using \(hs_{\rm tot}\le2r\).

This is a uniform localization theorem. The displayed decimal enclosures of \(c\) and \(\kappa\) suffice for the spacing tests, but their widths generally exceed the resolution needed to decide a particular integer crossing. No evaluation of the large exact Hankel matrices or of the Airy zero at that precision has been made. The scalar checks in [tiltcheck128.py](../computations/tiltcheck128.py) verify only the indicated margins.

    python -B tiltcheck128.py
