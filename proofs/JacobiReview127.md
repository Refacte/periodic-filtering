# The support threshold, effective rounding and the plateau law

[Theorem 250](../paper/Edge126.tex) · [Theorem 252](../paper/Local126.tex) · [Prior supplement](TailReview126.md) · [Independent arithmetic](../computations/jacobicheck127.py) · [Transcript](../computations/jacobicheck127.log)

Both theorems survive the audit under the physical assumptions of Sections 718–719 and their stated analytic and numerical inputs. The passage from pointwise Airy convergence to a rounding statement needs a rate. The Wronskian argument supplies one. Parts 2–5 below make that step effective on the entire stated remote range. They also allow a nonnegative mass at the right endpoint, including the original sequence without subtracting \(a_0\).

The conclusions concern representability on a prescribed short support. In particular, an upper obstruction on this interval need not apply on a larger interval. All comparisons keep the parity of the original sequence fixed unless stated otherwise.

## 1. Audit by source lines

### Edge126.tex

**4–25.** Fix \(h\), \(x=(1+u)^{-2}\), \(t=1-x\), \(L=1-(1+h)^{-2}\). The affine change of moment coordinates between \(x\) and \(t\) is triangular and invertible. The shifted sequence uses the same \(a_0,W\) on the entire parity. The exponent in Section 718 decreases by \(2j\), giving exactly \(x^j\). This is essential when the degree of the test polynomial grows with the initial index. The error terms at different sites need no sign correlation.

**26–40.** The quotient uses all moments through \(2d+1\). Positivity of both forms and strict upper bound \(L\) imply the compression has spectrum in \((0,L)\). For powers through \(d\) there is no projection error when the initial vector is the constant one. Split any power through \(2d\) between two such vectors. For \(2d+1\) place one multiplication between two degree-\(d\) vectors. The spectral measure uses the unnormalized constant vector, so its mass equals \(\mathcal Y(1)\). Strict positive definiteness of \(\mathcal Y(tp^2)\) and \(\mathcal Y((L-t)p^2)\) persists in an open neighborhood and implies positive definiteness of the denominator by addition. This proves interior membership. A strict violation requires no matrix extension. Equality at \(L\) permits a measure with an endpoint node.

**45–56.** The exponent is \((m-10)/2-3/2=(m-13)/2\), since \(du/dt=(1+u)^3/2\). Extending the weight beyond \(1000h\) requires physical control up to that cutoff. The statement of Theorem 247 bounds the density only to \(h\), but the actual Taylor majorant in its proof extends to \(1000h\), as used in Section 724. In the derivative estimate one must multiply the bound by \(h\) before comparing it with .01. The bare derivative bound on the shorter interval does not by itself suffice. The coefficient normalization and a stronger estimate appear in Part 2.

**58–78.** In the variable \(z=t/h\), choose one low-square point out of every other subinterval of a partition of \([1/2,1]\) into \(2(d+1)\) equal cells. Point values have modulus at most the square root of \(4(d+1)\) times the square integral under the same root. The sum of Lagrange coefficient norms is at most \(96^d\) by the denominator bound in Section 721. This gives line 67. The integral conversion contributes \(h(h/2)^i\). In the independent errors use the coefficient norm after changing to \(x\), since only powers of \(x\) have individual error bounds. For \(u\ge1000h\), \(\log(2u/h)\le .01u/h\), so the square cost fits \(e^{.01mu}\). The true and extended tails are charged separately. None of these steps applies the Taylor lower bound across the entire support of the beta integral.

**83–107.** In the monic Rodrigues expression the factorial is falling. The power \(j+\alpha\) guarantees the boundary terms vanish at the upper endpoint through derivative \(j-1\), while \(t^j\) does the same at the lower endpoint. The first two coefficients follow by expansion, or by applying the symmetric differential operator to the top two monomials. The norm follows by \(j\) integrations by parts. The subdiagonal is the positive square root of the ratio of consecutive norms. Its square, rather than the subdiagonal itself, occurs in the monic determinant recurrence.

**109–115.** The padding must be at the low-degree end to compare consecutive matrices with entries differing by \(O(1/\alpha)\). For \(j\ge1\), \(A_j-A_{j-1}\le2/\alpha\) by the integral and \(0\le v'\le1/\alpha\). The subdiagonal difference is bounded by \(1/\alpha+2/\alpha^2\), also for \(B_1-B_0\). The first row has \(A_0=1/(\alpha+2)\). Thus 10 is conservative. The lower sign of the eigenvalue gap comes from nested spaces, independently of the padding argument.

**120–138.** Use compression in degree \(d+1\) on the degree-\(d\) polynomial to obtain the norm of \(tp\). Compression only in degree \(d\) would drop its leading component and would not give this upper estimate. Then \(\|tp\|^2\le\lambda^2\) gives line 124. The replacement error in the weighted numerator is at most \(2\lambda\,{\rm Lip}(\omega)(\lambda-q)\), less than \(.08(\lambda-q)\) when \(q<\lambda\). Division by the positive weight integral proves both inequalities. Maximizing, then restoring the contour errors on the same normalization, costs less than \(30/\alpha\). Part 3 uses a sharper version.

**140–157.** The appended entry \(w_{d+1}=0\) is needed. Its edge contributes to the subtracted discrete energy. Since \(F'=4\alpha^2/(2s+\alpha)^3\), the stated derivative range holds up to \(T\). For the final \(\ell\) rows \(j+1>T/6\), \(2(j+1)+\alpha<1.1\alpha\), which implies the subdiagonal lower bound. Telescoping to the zero endpoint and applying Cauchy–Schwarz gives a squared-norm bound by \(\ell^2\) times the corresponding edge energy without the weights. The loss dominates \(\ell/\alpha\) times the mass in the early rows and \(T/(20\alpha\ell^2)\) times the mass in the last rows. Taking the smaller gives \(\sigma/(80\alpha)\).

**162–181.** The squared norm of the triangular vector is at least \(\ell^3/32\), and its squared edge differences sum to at most \(\ell+1\). The lower replacement by constant entries requires nonnegative adjacent products. The resulting quotient is \(F(d-\ell)\) times at least \(1-8(\ell+1)/\ell^3\). In the next comparison \(4\ell/\alpha+16F(d)/\ell^2\le(8+64/3)\sigma/\alpha\). At the interior test, \(d=\lfloor N/2\rfloor\) gives moments through at least \(N\), possibly one more. At the obstruction test, \(d=\lfloor(N-1)/2\rfloor\) uses at most \(N\). The nonintegral offsets 2 and 1 in the bounds on \(d-\alpha h/2\) cover both roundings. The projection onto any shorter prefix is an open surjection, while failure at one prefix excludes all extensions.

**183–198.** For the scalar differential expression write \(-[t(1-t)(1-t)^\alpha P']'/(1-t)^\alpha\). The coefficient on the leading monomial is \(n(n+\alpha+1)\), giving the eigenvalue by symmetry and degree preservation. The logarithmic derivative of the first-derivative integrating factor is \(1/t-(\alpha+1)/(1-t)\). Halving this logarithmic derivative before eliminating the first derivative gives the numerator at line 197, with the minus sign on \(1-t+t^2\). The determinant polynomial has index \(d+1\), a shift needed later in the rounding formula.

**203–227.** Positivity and decay near \(t=1\) follow from the nonvanishing positive value \(P_n(1)\) and the explicit endpoint power. Convexity while positive propagates both signs back to \(z=1\), since a solution decreasing there in the forward direction only increases when followed backward. The Taylor bound on \([1,2]\) controls the slope with \(Y(1)=1\). Compact convergence and the constant Wronskian of two limiting solutions select the decaying branch uniquely. A left zero follows from comparison with the sine function on \([-1-\pi,-1]\), as detailed in Part 4. Simplicity follows from uniqueness. Compact convergence controls the first zero because there are no larger zeros beyond 1.

**229–236.** Solving the limiting signed difference after cubing gives \(C(h)^3=a^3(2+h)(1+h)/4\). The factor of \(1+h\) comes from retaining the exact \(L\) in the turning point. The argument with \(s\) on either side proves an asymptotic at each fixed \(h\). A uniform version needs estimates of \(\epsilon/b\) because \(b\) is small. The bounds below give this explicitly.

### Local126.tex, Section 731 and TailReview126.md, Part 4

**90–101.** The integer upper bound is a ceiling minus one. In particular, an equality at the upper comparison level is excluded by the strict error allowance. The two formulae leave at most one undecided increment. The shift \(-2-13h/2\) requires retaining the constant term in \(k=N+\alpha+2\) and \(\alpha=(m-13)/2\) together.

**103–111.** For even \(N=2d+2\) compress the shifted functional \(p\mapsto\mathcal Y(tp)\) on degree \(d\). It needs two powers of \(t\) in the estimates of Section 724. Restoring its nodes with weights divided by the nodes matches orders 1 through \(2d+2\). If the distinct nodes are \(t_i>0\), the residual mass at zero equals \(\mathcal Y(\prod_i(1-t/t_i)^2)\) by that matching. This test has degree at most \(2d+2\), and strict positivity on squares through degree \(d+1\) makes the mass positive. The quoted gap \(100/\alpha\) is valid. Part 3 below extends it to a third value of the Jacobi parameter.

**112–115.** Replacing the weight at the mean \(q\) cancels the first centered moment. The variance price is at most \(2\lambda(\lambda-q)\). The two bounds on the weighted quotient have strictly positive slopes in the unweighted quotient, so both may be maximized at its maximum. The \(4\cdot10^{-16}\) relative constant in the proof follows from \(8\cdot10^{-13}/2500\). The contour error is small enough to change \(4\cdot10^{-14}/\alpha\) to \(10^{-13}/\alpha\).

**117–125.** The \(\beta^2(1-t)\) correction to the numerator for the even truncation does not affect the Airy coefficient at leading order. In the Wronskian comparison, the exponential decay is that of the limiting solution. Boundedness and convexity suffice for the finite solution at the right end of the comparison interval. Controlling the slope at 1 gives the solution and derivative on a fixed interval by the first-order integral equation. The root displacement in \(t\) is \(O_h(\epsilon^2)\), because the displacement in \(z\) is \(O_h(\epsilon)\) and the coordinate change contributes a second factor. The support comparison follows on multiplying by \(m\). This audit does not independently establish the physical chart estimates in Sections 729–730.

## 2. Effective extension, including the unsubtracted sequence

**Theorem.** Keep the common representation and long-cut bound of Sections 718–719 with \(m\ge K_*\). Take
\[
 10^{-180000}\le h\le 10^{-100},\qquad
 T=mh,\quad \sigma=T^{1/3},\quad \alpha=(m-13)/2.
\]
Suppose \(5000<W<6000\) through \(1000h\) and \(h\,{\rm Lip}(\omega)\le\eta\le .01\), with \(\omega=W(u(t))/2\) extended constantly from that cutoff. On the fixed parity, put
\[
 C(h)=a((2+h)(1+h)/4)^{1/3},\qquad
 J_m=T/2+C(h)\sigma-2-13h/2,\qquad
 \tau=\eta+10^{-10000}.
\]
For **every** \(A\ge0\) use the vector
\[
 (Z_{m+2j}-a_0+A)_{j=0}^{N}.
\]
It is interior on \(I=[(1+h)^{-2},1]\) for \(N\le J_m-\tau\), and has no positive representation there for \(N\ge J_m+\tau\). Thus its greatest representable degree satisfies
\[
 \lfloor J_m-\tau\rfloor\le N_m(A)\le
                 \lceil J_m+\tau\rceil-1.
\]
The bounds hold throughout the stated remote range, without an additional ineffective lower limit. The case \(A=a_0\) gives the original sequence. The upper end \(10^{-100}\) of the general theorem is conditional on its density bounds.

**Available density estimates.** At the original \(10^{-180000}\), the terms from \(s\ge4\) in \(W\) and \(hW'\) on the larger interval cost at most \(10^{526020}(1000h)^3\) and \(10^{526020}h(1000h)^2\). Thus \(\eta=10^{-13000}\) works. On the assumptions of Theorem 251 one can take \(\eta=10^{-55}\) all the way through \(h=10^{-820}\). Indeed call the constant \(bF\) of Section 708 \(B_0\) to distinguish it from the turning point. Then
\[
 B_0>4\cdot10^9\cdot 2\cdot230^{10}>10^{33},\qquad
 14!/B_0<10^{-22}.
\]
The contribution of \(s=4\) to \(W\) has coefficient \(14!q_4/(6B_0)\) on \(u^3\), and that to \(W'\) has coefficient \(14!q_4/(2B_0)\) on \(u^2\). The absolute majorant ratio from this point on is at most \(5\cdot10^{138}(1000h)<1/2\). Use \(|q_4|\le10^{2420}\). The tails in \(W\) and \(hW'\) are below \(10^{-53}\) and \(10^{-56}\), respectively, using the geometric sum and the indicated factorial and derivative factors. The retained terms obey \(5340<a_1<5341,\ 0<a_2<740000,\ 0<a_3<10^8\), and \(du/dt<1\). This proves the estimates. In particular the rounding inequalities also hold with \(10^{-50}\) in place of \(\tau\) throughout either of the earlier width ranges. They use only the stated remote and local hypotheses, independently of any proposed continuation to 1.10.

## 3. Uniform transfer and the endpoint mass

Let \(\mathcal Y(t^j)\) denote evaluation in the transformed coordinate, before adding \(A\). In particular \(\mathcal Y(x^j)=Z_{m+2j}-a_0\). Add the endpoint mass by \(\mathcal Y_A(p)=\mathcal Y(p)+A p(0)\). For now consider only \(\mathcal Y\). Write
\[
 N=2d+1+\beta,\qquad \beta=0,1,2,\qquad |N-J_m|\le2,
 \qquad d\nu_\beta=t^\beta(1-t)^\alpha dt.
\]
For an odd degree use both \(\beta=0\) and \(\beta=2\), changing \(d\) by one between them. Put \(\mu_{d,\beta}=\max \mathcal Y(t^{\beta+1}p^2)/\mathcal Y(t^\beta p^2)\) over nonzero polynomials of degree at most \(d\), and let \(\lambda_{d,\beta}\) denote the unweighted maximum \(\max\int tp^2\,d\nu_\beta/\int p^2\,d\nu_\beta\).

**Uniform form comparison.** We have \(T>10^{1020000}\) and \(\sigma>10^{340000}\) using \(m>10^{1200000}\). As shown in Part 4, \(0<a<5\). Consequently \(T/5<d-2<d+2<T/3\) for all the tests. The estimates of Section 724 apply to every polynomial through degree \(d+2\) and any extra factor \(t^i,\ 0\le i\le3\). On the normalization there the lower bound is at least
\[
 \frac{h^4 e^{-T}}{32(d+3)96^{2(d+2)}}>e^{-8T}.
\]
Indeed \(\log(32(d+3)/h^4)<T\), since \(T\) exceeds \(10^{1020000}\) and \(\log(1/h)\le540000\). The independent errors are bounded by \(8(2/h)^{2(d+2)}e^{-m\delta/5}<e^{-300T}\) since \(\delta=2^{-235}\) and \(h\log(2/h)\) increases on this range. The long-cut estimate begins below \(1000h\) by the original \(r\) of Section 719. The extra power \(t^i\) costs at most one in both integral tails. Their combined error with the independent errors is less than \(e^{-200T}\). This proves strict positivity on every required square and changes each weighted quotient by less than \(e^{-190T}\), by dividing by the lower denominator bound and using that the integral quotient is between zero and one.

**Jacobi coefficients.** With \(u_j=2j+\alpha\) set
\[
 D_\beta(j)=\frac{j(j+\beta)}{u_j+\beta},\qquad
 B_{j,\beta}^2=
 \frac{j(j+\beta)(j+\alpha)(j+\alpha+\beta)}
 {(u_j+\beta)^2((u_j+\beta)^2-1)} .
\]
The Rodrigues formula differentiates \(t^{j+\beta}(1-t)^{j+\alpha}\), divides by the weight and multiplies by \((-1)^j/(2j+\alpha+\beta)_j\). The norm calculation of Section 725 with numerator integral \(\int t^j(1-t)^j\,d\nu_\beta\) and this falling factorial gives the subdiagonal displayed here. The diagonal is \(D_\beta(j+1)-D_\beta(j)\) by the second coefficient. With \(v(j)=j(j+\alpha)/u_j^2\) the correction to \(D_0\) is \(\beta v(j)u_j/(u_j+\beta)\), whose derivative in \(j\) costs at most \(2/\alpha+2/\alpha^2<3/\alpha\) since \(v\le1/4\). The numerator of the square root for \(B_{j,\beta}\) lies between \(j(j+\alpha)\) and \((j+2)(j+\alpha+2)\), the denominator between \(u_j^2-1\) and \((u_j+2)^2\). Thus
\[
 -1/\alpha\le B_{j,\beta}-v(j)\le (2u_j+4+1/4)/(u_j^2-1)<3/\alpha.
\]
For the lower bound use \(1-(u_j/(u_j+2))^2\le4/u_j\). Comparing with the beta-zero matrix changes each absolute row sum by less than \(12/\alpha\). Section 725 and the row sum bound therefore give
\[
 0\le \lambda_{d+1,\beta}-\lambda_{d,\beta}\le 100/\alpha,
 \qquad \lambda_{d+1,\beta}<4h.
\]
For the last inequality use \(4(d+2)/\alpha+2/\alpha^2+12/\alpha<4h\).

**Physical perturbation.** Normalize \(p\) in \(L^2(\nu_\beta)\), set \(q=\int tp^2d\nu_\beta\) and \(\lambda=\lambda_{d+1,\beta}\). By compression on the next degree the variance is at most \(\lambda^2-q^2\). Subtracting \(\omega(q)\) in the integral of \((t-q)p^2\omega\) gives
\[
 \left|\frac{\int tp^2\omega\,d\nu_\beta}{\int p^2\omega\,d\nu_\beta}-q\right|
 \le \frac{8\eta}{2500}(\lambda-q).
\]
The upper and lower bounds for the weighted quotient are increasing in \(q\). Maximizing and restoring the form error proves
\[
 m|\mu_{d,\beta}-\lambda_{d,\beta}|
 \le \frac{m}{\alpha}\frac{800\eta}{2500}+m e^{-190T}
 \le .96\eta+m e^{-190T}.
\]
Here \(m/\alpha<3\). This uses no perturbation estimate on a matrix containing a large added atom.

**Interior and obstruction.** When the quotient is below \(L\), the cases \(\beta=0,1\) give interior membership by the compression arguments in Part 1. Adding any \(A\ge0\) preserves interior by translating an open ball within a convex cone. To show failure independent of \(A\), when \(N\) is even take \(\beta=1\), and when \(N\) is odd take \(\beta=2\). If \(\mu_{d,\beta}>L\), the polynomial \(t^\beta(L-t)p^2\) at a maximizer has degree at most \(N\), is nonnegative on the prescribed interval and gives a strictly negative pairing. It vanishes at \(t=0\), which removes the atom exactly. The three forms use the same turning point since \(2(d+1)+\alpha+\beta+1=N+\alpha+2\).

## 4. Explicit Airy comparison

Let \(U\) be the decaying solution of \(U''=zU\) normalized by \(U(1)=1\). Existence and positive decrease on \([1,\infty)\) follow from Section 728 with any fixed admissible width, using the unweighted Jacobi equation alone. These signs extend to zero by convexity. Its first zero going left exists before \(-1-\pi\) is reached. Indeed if \(U>0\) on \([-1-\pi,-1]\), integrating \((U''+U)\sin(z+1+\pi)\) gives a negative integral but the boundary evaluation is \(U(-1)+U(-1-\pi)>0\). Thus \(0<a<5\). For \(z\ge1\), differentiating \(e^{-z}(U'+U)\) gives a nonnegative derivative and its limit is zero. Therefore \(U(z)\le e^{1-z}\), and integrating the equation gives \(|U'(z)|\le(z+1)e^{1-z}\).

Put \(n=d+1,\ k=2n+\alpha+\beta+1=N+\alpha+2,\ b=1-\alpha^2/k^2\) and \(\epsilon=(4b(1-b)^2/k^2)^{1/3}\), with \(b\) local to this calculation. The exact displacement is
\[
 k=k_0+D,\qquad k_0=(1+h)\alpha,\qquad
 D=C(h)\sigma+N-J_m .
\]
Thus \(|D|\le7\sigma\), and \(.49m\le k,k_0\le.51m\). The derivative of \(1-\alpha^2/k^2\) costs at most \(5/m\), so
\[
 |b-L|\le35\sigma/m,\qquad h\le b\le3h,\qquad
 \epsilon\le4\sigma/m,\qquad \epsilon/b\le4/\sigma^2 .
\]

For the weighted Jacobi polynomial let \(y=t^{(1+\beta)/2}(1-t)^{(1+\alpha)/2}P_n(t)\). Its equation in \(z=(t-b)/\epsilon\), after scalar normalization, is \(Y''=QY\) with
\[
 Q(z)=z\frac{b(1-b)^2}{t(1-t)^2}
 +\epsilon^2\,\frac{-(1-t+t^2)+\beta^2(1-t)}{4t^2(1-t)^2}.
\]
This follows by removing the logarithmic derivative \((1+\beta)/t-(1+\alpha)/(1-t)\) from the equation for \(P_n\), whose eigenvalue is \(n(n+\alpha+\beta+1)\). On \([-6,\sigma]\), \(t\ge b/2\), \(t\le2b\), \(1-t>.99\). The derivative of \(s(1-s)^2\) has modulus at most one there, so the absolute error of the leading ratio from one is at most \(3\epsilon|z|/b\). The remaining term is bounded by \(6(\epsilon/b)^2\). In particular
\[
 |Q(z)-z|\le1000(1+z^2)/\sigma^2,\qquad -6\le z\le\sigma .
\]
For \(t\ge b+\epsilon\) up to 1 the unscaled numerator is positive since \(k^2b\epsilon=4(1-b)^2(b/\epsilon)^2>5\). The endpoint signs therefore give \(0<Y\le1,\ Y'<0,\ Y''>0\) on \([1,\sigma]\) with \(Y(1)=1\). Taylor integration on \([1,2]\) gives \(|Y'(1)|\le1+3/2<3\). This bounds \(|Y'|\) throughout the positive comparison interval.

Integrate \((Y'U-YU')'=(Q-z)YU\) from 1 to \(\sigma\). The right endpoint costs at most \((\sigma+4)e^{1-\sigma}<1/\sigma^2\), by \(e^{\sigma-1}\ge(\sigma-1)^4/24\). The integral is at most \(6000/\sigma^2\) since \(\int_1^\infty (1+z^2)e^{1-z}\,dz=6\). The slope difference at 1 is below \(10^4/\sigma^2\).

On \([-6,1]\) the two first-order systems on the value and derivative have maximum row sums at most 7. In either direction their fundamental matrices have norm at most \(e^{49}<10^{22}\). Both solutions and their derivatives are below \(10^{23}\) in absolute value. Variation of constants bounds the difference in value and derivative by
\[
 e^{49}(10^4+7\cdot37000\cdot10^{23})/\sigma^2 <10^{51}/\sigma^2 .
\]
Applying the same fundamental matrix bound between the zero and 1 gives \(U'(-a)>10^{-22}\), and \(a>10^{-23}\) by \(U(0)\ge1\). Take \(D_z=10^{80}/\sigma^2\). At \(-a\pm D_z\) the signs of \(U\) are opposite with magnitudes above \(10^{-22}D_z/2\) by Taylor and \(|U''|\le7\cdot10^{23}\). This dominates the difference bound. On \([-a+D_z,0]\) the same positive lower bound holds by concavity and the endpoint values. On \([0,1]\), \(U\ge1\). Thus \(Y\) has a zero in the indicated interval and none farther right. The largest Jacobi zero is \(\lambda_{d,\beta}\) by the monic determinant recurrence. We have proved
\[
 |\lambda_{d,\beta}-b+a\epsilon|\le 4\cdot10^{80}/(m\sigma).
\]

**Converting the zero into a degree.** Taylor about \(k_0\) gives
\[
 \left|b-L-\frac{4D}{m(1+h)^3}\right|<\frac{2000}{m\sigma}.
\]
Indeed the second derivative costs at most \(27/m^2\), the linear coefficient differs by at most \(100/m^2\) from the displayed one, and \(\sigma^3/m=h\le1\). For \(\epsilon_0=(16L)^{1/3}m^{-2/3}/(1+h)^2\), compare the logarithms using \(k_{\rm ref}=(1+h)m/2\). The absolute logarithmic changes for \(b,1-b,k\) from \(L,1-L,k_{\rm ref}\) are at most \(35/\sigma^2,\ 40\sigma/m,\ 17\sigma/m\), respectively. Hence \(|\log(\epsilon/\epsilon_0)|<50/\sigma^2\), and \(a|\epsilon-\epsilon_0|\le 2000/(m\sigma)\). Since
\[
 a\epsilon_0=\frac{4 C(h)\sigma}{m(1+h)^3},
\]
the combined result is
\[
 \left|m(\mu_{d,\beta}-L)-\frac{4(N-J_m)}{(1+h)^3}\right|
 \le .96\eta+m e^{-190T}+10^{82}/\sigma
 <\eta+10^{-10000}.
\]
All constants here are uniform in the stated widths. At \(N=\lfloor J_m-\tau\rfloor\) the difference has negative sign, and at \(N=\lceil J_m+\tau\rceil\) it has positive sign, since \(4/(1+h)^3>3\). Both degrees are within two of \(J_m\). Interior projection and restriction from Part 1 complete the proof of the effective extension.

## 5. The exact increment and plateau law

**Corollary.** Keep \(h,A,\eta\) fixed and the assumptions of Part 2 on a given parity. Then
\[
 N_{m+2}(A)-N_m(A)\in\{0,1\}\qquad(m\ge K_*).
\]
If a full plateau of length \(s\) in this parity begins at \(m\), with \(m-2\ge K_*\), then
\[
 |hs-1|\le2\tau+h+12/\sigma^2,\qquad \sigma=(mh)^{1/3}.
\]

**Proof.** Take \(N=N_m(A)\) and use \(\beta=0\) if it is odd, 1 if it is even. It is within two of \(J_m\). The upper quotient for \(\mathcal Y_A\) is at most \(L\) by representability. On shifting by two, the new functional on any polynomial \(f\) is \(\mathcal Y_A((1-t)f)\). This identity includes the fixed added mass at \(t=0\).

For any nonzero \(p\) of degree at most \(d\) write \(M_i=\mathcal Y_A(t^{\beta+i}p^2)\) for \(i=0,1,2\). The form estimates of Part 3 give strict positivity of \(\mathcal Y_A(t^\beta q^2)\) even through degree \(d+1\), using one more true moment than required for representability. Thus \(M_0M_2>M_1^2\) by applying this to \(q=(t-M_1/M_0)p\). In particular
\[
 \frac{M_1-M_2}{M_0-M_1}<\frac{M_1}{M_0}\le L.
\]
The denominator is positive and the strict comparison persists at the shifted maximizer. The shifted forms required for the lower endpoint and mass tests are strictly positive by Part 3 at \(m+2\). Indeed \(N\) is still within two of \(J_{m+2}\) by the two rounding bounds and \(J_{m+2}-J_m<2h\). The shifted vector of degree \(N\) is therefore interior.

The change of center obeys
\[
 h\le J_{m+2}-J_m\le h(1+4/\sigma^2)
\]
by concavity of the cube root and \(C(h)<5\). From Part 2,
\[
 N_m(A)-\tau<J_m<N_m(A)+1+\tau .
\]
These two inequalities exclude an increase of two. For a complete plateau of value \(p\), write \(m'=m+2s\). At its first index \(p-\tau<J_m<p+\tau+h(1+4/\sigma_{m-2}^2)\), where \(\sigma_i=(ih)^{1/3}\). Apply the same bound at \(m'\) with \(p+1\). Thus
\[
 |J_{m'}-J_m-1|\le2\tau+h(1+4/\sigma_{m-2}^2).
\]
In particular \(hs<2\), and the excess of \(J_{m'}-J_m\) over \(hs\) is at most \(4hs/\sigma^2\). Since \(4h/\sigma_{m-2}^2<4/\sigma^2\), the stated bound follows. This monotonicity uses the exact shift of the functional. A rounding interval alone would not exclude downward steps near an integer.

**Frequency of the undecided case.** When the same density bounds hold on both parities, on the integer interval \([M,2M)\), \(M\ge K_*\), the fraction for which the rounding inequalities leave any ambiguity is at most
\[
 \left(\frac12+\frac{2}{\sigma_M^2}+\frac2{T_M}\right)(h+4\tau),
 \qquad T_M=Mh,\quad \sigma_M=T_M^{1/3}.
\]
Indeed \(J_{m+1}-J_m\) is between \(h/2\) and \(h/2+2h/\sigma_M^2\). There are at most \(2+M(h/2+2h/\sigma_M^2)\) integers within \(\tau\) of the image, each accounting for at most \(1+4\tau/h\) indices. No equidistribution hypothesis is used. The increment and plateau law compares indices of a single parity.

## 6. Inverting the support test and varying the endpoint mass

There is an exact finite-dimensional inverse near the transition. Keep the hypotheses of Part 2 at an available width \(h\) and take \(|N-J_m(h)|\le2\). Use \(N=2d+1+\beta\) with \(\beta=0,1\). Define
\[
 R_N(A)=\max_{0\ne p,\ \deg p\le d}
 \frac{\mathcal Y_A(t^{\beta+1}p^2)}{\mathcal Y_A(t^\beta p^2)} .
\]
The denominator is positive definite. This quotient is strictly positive and below \(4h\) by Part 3, since the atom either vanishes in both forms or only increases the denominator. Then the smallest support width in the original \(u\)-coordinate is exactly
\[
 h_*(m,N,A)=(1-R_N(A))^{-1/2}-1.
\]
The compression gives a measure on \([0,R_N(A)]\) even with the largest node at the right endpoint. For \(\beta=1\) use the additional mass at zero as before. The test \(t^\beta(R_N(A)-t)p^2\) at a maximizing polynomial forces failure on every shorter interval, by using \(L'<R_N(A)\) in place of \(R_N(A)\). On the minimal interval the measure is unique. In fact any representing measure there is supported on the zeros of this nonnegative polynomial, a set of at most \(d+1+\beta\) distinct points, and the Vandermonde equations fix the masses on this set.

The edge \(R_N(A)\) strictly increases at consecutive degrees considered here. For \(2d+1\) to \(2d+2\), use an odd-degree maximizer in the next quotient. The inequality is strict by the variance applied to \(p\) with \(\mathcal Y_A\). For \(2d+2\) to \(2d+3\), use \(tp\) in the next quotient for a maximizing \(p\) at the even test. Now use the variance with \(t\mathcal Y_A\). These strict variances follow from the positive forms of Part 3 through the indicated degrees.

* At even \(N\), \(R_N(A)\) is independent of \(A\) because both test forms vanish at zero.
* At odd \(N=2d+1\), it decreases strictly with \(A\), with limit \(\mu_{d-1,2}\) as \(A\to\infty\). A maximizer cannot vanish at zero. Otherwise writing it \(tq\), its quotient is \(M_3/M_2\) for \(M_i=\mathcal Y_A(t^i q^2)\). Stationarity of the quotient in direction \(q\) gives \(M_2/M_1=M_3/M_2\), contradicting \(M_1M_3>M_2^2\). Thus a maximizer for a larger mass has strictly larger quotient if evaluated with the smaller mass. To take the limit normalize the maximizers by \(\mathcal Y(p^2)=1\). They lie in a compact family and \(A p(0)^2\) is bounded, since the numerator is bounded and the ratio is at least \(\mu_{d-1,2}>0\) by testing only multiples of \(t\). Every limiting polynomial vanishes at zero. Its unpenalized quotient bounds the upper limit along the subsequence and is at most \(\mu_{d-1,2}\).

Consequently
\[
 N_m(A)\in\{N_m(0),N_m(0)+1\},
\]
and an increase is possible only if the first unrepresented degree at zero added mass is odd. If the first failure is even, its quotient is unchanged. If it is odd, the next even degree is likewise unavailable for every \(A\). Both tests are within the preceding degree range at the boundary, or failure follows directly from the upper bound of Part 2. In the odd case write \(N_m(0)+1=2d+1\). An increase occurs for some finite mass precisely when \(L>\mu_{d-1,2}\). Indeed \(R_{2d+1}(A)\) is continuous by maximization on the same compact unit sphere, is strictly decreasing and never reaches its limit at a finite mass.

In fact, in the odd case with \(L>\mu_{d-1,2}\), form the symmetric matrix
\[
 \big(\mathcal Y((L-t)t^{i+j})\big)_{0\le i,j\le d}
       =\begin{pmatrix}c&b^{\mathsf T}\\ b&D\end{pmatrix}.
\]
The lower block \(D\) is positive definite by the strict \(\beta=2\) test. The added endpoint mass changes only \(c\), to \(c+LA\). Completing squares now gives the exact finite threshold
\[
 N_m(A)=N_m(0)+1\quad\Longleftrightarrow\quad
 A\ge A_*=\frac{b^{\mathsf T}D^{-1}b-c}{L}>0.
\]
The strict final sign follows from failure at zero mass. Equality is allowed because the positive forms below the upper support constraint still give the compression measure. This formula decides the instance from exact moments even when the rounding band is ambiguous. No claim of a well-conditioned numerical inversion of this raw moment matrix is implied.

Finally, when the Part 2 hypotheses hold on a whole interval of widths with common \(\eta\), suppose \(J_m(h_0)=N\), with both \(h_0\pm3\tau/m\) in that interval. Since \(C\) is positive increasing and \(J_m'(h)>m/3\), applying Part 2 on both sides gives
\[
 |h_*(m,N,A)-h_0|\le 3\tau/m.
\]
The finite matrix formula does not require solving for this approximate center or evaluating any Airy function.

## 7. Reproduction and scope

Run the companion `jacobicheck127.py` with Python and assertions enabled. The checker recomputes finite Jacobi entries by orthogonalization of moments, tests the normal form and the two parity shifts, and checks scalar margins in the explicit estimates with rational arithmetic. The symbolic recurrences, identification with the physical density, existence of the decaying limit and propagation of inequalities for every index remain mathematical steps. No new physical return or contour value is inferred by this script. In particular the threshold and plateau statements concern the prescribed short support on the remote range and do not establish the earlier sign at order 251.
