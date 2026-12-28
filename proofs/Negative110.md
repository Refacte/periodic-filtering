# A proposed logarithm at the negative endpoint

**Preliminary argument.** See the later [review of the left ray](LeftAudit111.md). This note is independent of the argument giving the exact Borel disk in [Trees110](Trees110.md). Its extra inputs are a left-half-plane normalization by a two-cycle and the interference between two opposite Fourier coefficients. The new comparison, especially Parts 3–6, should be audited before using the negative coefficient in an asymptotic formula.

Write \(A=2\pi^2\), \(\rho_c=\sigma(0)\), and use \(c_1,\omega\) from [Horn109](Horn109.md). I obtain the following candidate. With \(B_\epsilon\) the physical derivative Borel transform,
\[
 B_\epsilon(-A+d)=\lambda_-\log d+\ell_-+O(\sqrt d),\qquad
 \lambda_-=-\frac{e^{A(\rho_c-1/2)}}{2\pi}
       \Im\left\{\overline{c_1}e^{i\pi\omega}+i\pi |c_1|^2\right\}>0             \tag{N1}
\]
as \(d\downarrow0\), also in sufficiently small closed angular subsectors around the positive \(d\) ray. The sign follows from the enclosures in Horn109, since the first term inside braces has imaginary part between \(-.07856\) and \(-.07854\), and \(\pi|c_1|^2<.04\). The conjectural coefficient is very large due to the period correction. The sign of the stationary projection, the choice of period and the second term in braces are all essential.

## 1. The normalized corrections

Use \(H_h,\varphi,e,X=-\Phi_1,V\) as in [Chart110](Chart110.md), with a fixed \(K\ge60\). Use the indicated scale for \(b\), so a state with signed coordinate \(s\) and corrections \(d,b\) is
\[
             \mathcal Z(s,d,b)=\varphi(\Phi_d s)+e(\Phi_d s)V(\Phi_d s)b.
\]
Here \(s\) denotes the full signed scalar, and \(\chi=\pm1\) below is the character. A step on corrections from the delayed site to the current one is
\[
      (d,b)\mapsto \left(d+V(s)G(s,h,d,b),\ r_0 b+J(s,h,d,b)\right).           \tag{N2}
\]
All functions are analytic on fixed small polydisks. On shrinking the disks the derivative in the delayed corrections has first row sum \(\le1+C|V(s)|\), second row sum below \(1/3\), and the source at zero costs \(C|V(s)|\,|s|^{K-1}\). Moreover \(J(s,h,d,0)=O(|V(s)||s|^{K-1})\) for all small \(d\). Thus if \(\sum |V|\) is small the return products are bounded by \(\exp(C\sum |V|)\). A prescribed small terminal time \(d_\infty\) and zero fast data at the right can be used where the sum of \(|V|\) to the right is finite. Indeed one starts at a finite end with these terminal data, compares to the constant sequence \((d_\infty,0)\), and applies the same tail estimate for convergence and uniqueness. The total time variation and the deviation from the constant, as well as their dependence on the terminal value, are controlled on smaller polydisks. When the sum to the left is also finite, the time has a left limit and the fast variable tends to zero there by the strict fast bound.

At \(h=0\) these coordinates give exactly the same critical translations as Horn109 at any sufficiently large fixed imaginary clearance. Both reference charts agree through degree 60 and the critical inverse time costs \(O(|s|^{-3})\). Thus the reference-chart time discrepancy tends to zero at both ends. The fast coefficient in these scaled coordinates tends to zero there by the recurrence, so a change in the bounded transverse direction has vanishing effect on the limiting time. For the reverse identification with the orbit of Horn109, use its weighted fast estimate tending to zero at both ends (at the left end split its geometric convolution of summable defects). Uniqueness using the prescribed correction at the right then selects the same state. On the upper critical half-plane the corresponding left translation is \(D_\chi^\uparrow(Y)=\overline{D_\chi(\overline Y)}\).

## 2. A left sector and a choice of time at the cycle

Fix \(p>0\) small. On a slightly enlarged closed sector \(\Re h\le-p|h|\), \(0<|h|\) sufficiently small, put
\[
        a=\frac{h}{1+h\sigma(h)},\qquad Q'=\frac{2\pi i}{a},
                \qquad q=(-h)^{1/2},\quad\Re q>0 .
\]
In particular \(\Re a\le-p|h|/2\). The flow in \(u=s^{-2}\) admits the expression
\[
     u=\frac{e^{a(Y+\sigma\log u)}-1}{h}.                            \tag{N3}
\]
The period in this expression is \(Q'\) when the **same** local \(\log u\) is used. At a second chart, putting \(u=e^{hY}U\) gives
\[
 U=\frac{1-e^{-hY}}h+\frac{e^{a\sigma\log U}-1}h .                    \tag{N4}
\]
This latter expression applies when \(\log u=hY+\log U\). Changing one period without changing the log convention would give an incorrect exponential factor.

Take the line \(Y=Q'/2+x\) with \(x\) real and an open strip of bounded width around it. For \(x\ge0\) solve (N3) near \(u_0=-(1+e^{ax})/h\) with log \(\log(1/(-h))+\log(1+e^{ax})\). The factor \(1+e^{ax}\) is bounded above and away from zero uniformly in this sector. For \(x\le0\) solve (N4) near \(U_0=(1+e^{-hx-i\pi h\sigma})/h\) with log \(\log(1/(-h))-i\pi+\log(1+e^{-hx-i\pi h\sigma})\). Indeed \(e^{-hQ'/2}=-e^{-i\pi h\sigma}\), so the exponent on the left is \(-hx-i\pi h\sigma\), which has decaying real exponential as \(x\to-\infty\). The factors \(1+e^{ax}\) and \(1+e^{-hx-i\pi h\sigma}\) are perturbations of right-half-plane values: use compactness for bounded \(|hx|\) and strict exponential decay for large \(|hx|\). On each half the indicated solution is obtained by contraction in radius \(C_p\log(1/|h|)\) with derivative \(O_p(|h|)\). At \(x=0\) the two logs agree under \(\log u=hY+\log U\) by smallness of the change from the stated approximate values and the relation of their exponentials. The solutions glue on overlap. The signs use \(s=\chi e^{-(\log u)/2}\), or \(\chi e^{-hY/2}e^{-(\log U)/2}\), with the same \(\chi\). Implicit differentiation gives the flow and the shift exchanges the sign.

Uniformly,
\[
 |s|\le C_p\sqrt{|h|},\qquad
 |V(s)|\le C_p |h|^{3/2}e^{-c_p|h||x|},\qquad
                    \sum_{j\in\mathbb Z}|V(s(Y+j))|\le C_p\sqrt{|h|}.             \tag{N5}
\]
At the left use the prefactor \(e^{-hY/2}\), and at the right use \(1+hu=e^{a(Y+\sigma\log u)}\) in \(V(s)\). The ends are \(s\to0\) on the left and \(s\to\chi q\) on the right.

Prescribe \((\delta,0)\) at \(+\infty\) for either character and take the left limit of time via (N2). It is analytic in the mesh and in \(\delta\) by locally uniform limit. With input sign \(\chi\) at \(Y\), use sign \(\chi(-1)^j\) at \(Y+j\). Consequently the left limit \(D_\chi^A(Y)\) satisfies \(D_{-\chi}^A(Y+1)=D_\chi^A(Y)\). For now it depends on \(\delta\). Its mean over length two is \(\delta+O_p(\sqrt{|h|})\), uniformly on a fixed small disk of \(\delta\)'s. Fix \(\delta(h)\) by requiring that mean to be zero. Existence, uniqueness near zero and holomorphy follow by Cauchy and contraction. The mean is the same for either sign. Conjugating the centered line gives the opposite half-period, and (N3) near \(x=0\) uses the same \(e^{aY}=-e^{ax}\) and the reflected log there. The flow determines the rest of the line. Thus \(\delta(\bar h)=\overline{\delta(h)}\).

For exterior sites (take the initial real part sufficiently large compared with \((1+\sup|\Im Y_0|)/p\)) \(Y=Y_0+j,\ j\ge0\), with \(Y_0\) on a fixed disk sufficiently far to the right, solve (N3) near \(u_0=(e^{aY}-1)/h\). Here \(|u_0|\asymp_p \min(\Re Y,|h|^{-1})\). Use \(\log(1/(-h))+\log(1-e^{aY})\), agreeing with the critical branch on bounded disks. The same contraction works after increasing the starting real part. One has \(|V|\le C_p(\Re Y)^{-3/2}\) by splitting at \(|h|\Re Y=1\) and using the exponential at the right. Prescribe \((\delta(h),0)\) at the right, and use (N2) at each step. The limit at zero mesh is the critical orbit, by (N5), \(\delta(h)\to0\), and the summable majorant along the exterior sites. Continue by the fixed regular steps to the delayed collar and solve the stationary equations as in §420. Denote the scalar by \(F_-(h)\). It is holomorphic on this punctured sector and conjugation-symmetric.

## 3. Agreement to every algebraic order

One cannot infer the required agreement merely from existence of a small cycle. We give the normalization argument. Take the exact formal \(\mathcal F(s,h)\) of Chart110, Part 2, as a double formal series in \(s,h\). Then
\[
                     \mathcal F-\varphi\ \in\ s^{K+1}(s^2+h)\mathbb C[[s,h]]^2 .
\]
The cycle substitution and the matching jets in that proof give the two factors. The difference in states divided by \(V(s)\) therefore has formal order at least \(K\) in \(s\). Invert the normalized current chart as in Chart110, Part 4, at zero corrections. This gives formal corrections \(D^{\rm for}=(d^{\rm for},b^{\rm for})\) vanishing at \(s=0\), satisfying (N2) formally by uniqueness. At \(s=\pm q\), the slow correction takes equal values and the fast correction vanishes, the latter by iterating the linear fast factor twice at the two roots (its product has constant \(r_0^2\)).

Truncate the corrections at weighted degree \(L\) with \(s\) of weight one and \(h\) of weight two. The resulting polynomials \(D_L\) still have these exact cycle properties, by evaluation at \(s=\pm q,\ h=-q^2\) order by order in \(q\). They vanish at the origin for all small \(h\). Their step residual is zero at \(s=0\) and \(s=\pm q\), so is an analytic multiple of \(V\). The quotient has weighted order at least \(L-2\), since the full residual has weighted order at least \(L+1\). Hence its cost along the interior line is
\[
                         O_{p,L}\left(|V|\, |h|^{(L-2)/2}\right).
\]
Start the shooting construction with \(\delta_L=d_L(q,h)\), a polynomial in \(h\) with zero constant, and compare to \(D_L\). At the right end they agree. On the left \(D_L\to0\). Equation (N5), the step derivative bound and the inverse derivative of the mean condition show
\[
                       \delta(h)=\delta_L+O_{p,L}(|h|^{(L-1)/2}).
\]
This also holds at exterior sites at distance \(N\asymp1/|h|\) or larger, in the sense that the actual corrections differ from \(D_L\) by this error. On that tail (N5) holds with constants depending on the lower bound on \(N|h|\). The states obtained from \(D_L\) agree with the exact chart series to arbitrarily high fixed weighted degree as \(L\) grows. At the terminal site with \(m/c\le1/|h|\le(m+1)/c\), the short proposal of §480 agrees there through every fixed order, using the fixed-prefix comparison of §479. The branch agrees by continuation from bounded \(Y\) along the zero-free scaled disk \(|hY|<2\pi\) with slack. The common backward chain costs at most a fixed polynomial by the same enlarged-tube argument as in [Passage109](Passage109.md), Part 6. Choose \(L\) arbitrarily large before letting \(h\to0\). Consequently
\[
                       F_-(h)-P_m(h)=O_{p,j}(m^{-j})
                       \quad\text{for every fixed }j,                            \tag{N6}
\]
uniformly on the closed left arc. In particular \(F_-=O(h)\), and the selection has the same physical formal expansion. The result for the fold position is \(\Omega_-(h)=\omega+O_p(h)\) by the gauge identity.


## 4. Two spatial half-strips on the upper left ray

Now fix \(h=(-p+i\beta)/y,\ \beta=\sqrt{1-p^2},\ 0<p<10^{-4}\). Put \(W=-\Im Q'=2\pi p y-2\pi\Re\sigma(h)\), eventually positive and growing. Fix a large constant \(H\) and use \(4.6y\le\Re Y\le4.8y\) as the common probe slab. We work on two different regions, each containing the line segment in that slab at height \(-W/2\):
\[
 \begin{array}{lll}
 \mathcal R: &\Re Y\ge4.6y, & -W+H\le\Im Y\le y,\\
 \mathcal L: &\Re Y\le4.8y, & -y\le\Im Y\le-H.
 \end{array}
\]
Each statement allows a small open enlargement. The right half-strip sees a critical return near \(Q'\) from above. The left half-strip sees a critical return near zero from below.

**Coordinate on the right.** In (N3) use \(Z=Y-Q'=x+it\), \(t\ge H\), \(x\ge-1.7y\), and write \(a=(-p'+i\beta')/y'\) with \(p'=p+O(1/y)\), \(y'=y+O(1)\). For \(P_0=(e^{aZ}-1)/a\) the derivative of its imaginary part in \(x\) is \(e^{\Re(aZ)}\sin((\beta'x-p't)/y')\). Its phase starts above \(-\pi\) and is negative at the extreme left. The minima are at phases \(2\pi j\) for \(j\ge0\), with values at least \(\beta'y'(1-e^{-t/(\beta'y')})\). Thus \(\Im P_0\ge H-1\) for large \(y\). Use the upper-half-plane log of \(P_0\) plus the small log of \(a/h\) to seed (N3). On radius \(C\log(2|P_0|)\) the log is continued from this seed. The correction is \(O(\log(2|P_0|))\) and the derivative \(O(1/|P_0|)\) since \(|e^{aZ}|\le2\). This gives an analytic coordinate for sufficiently large \(H\), without demanding that the full disk avoid the negative ray. For bounded \(Z\) it converges to the upper critical coordinate with its principal log. At right infinity it agrees with the coordinate tending to \(q\) in Part 2, for the plus sign, by the limiting log there. At bounded imaginary heights in the slab the coordinate agrees with the exterior solution. In particular near \(Y=N+\omega\) the branch has \(\arg u\) close to \(3\pi/4\), consistent with the positive starting branch and the continuation on the scaled disk in Part 3.

**Coordinate on the left.** Use (N4) and \(P=(1-e^{-hY})/h,\ Y=x-it,\ t\ge H\). The phase in the derivative of \(\Im P\) is \((\beta x+p t)/y\) and ends below \(2\pi\). At phase \(2\pi j\) for \(j\le0\) the maxima are at most \(-\beta y(1-e^{-t/(\beta y)})\). At the right endpoint of this interval the phase lies between 4.79 and 4.81, so the imaginary part is below \(-.8y\) by the explicit formula for \(P\). Thus \(\Im P\le-H+1\). Continue from the principal lower-half-plane log of \(P\) by the same contraction. The shift follows by implicit differentiation, the log determining the character. In the common slab with \(-W+H\le\Im Y\le-H\), \(hY+\log U\) agrees with the log of \(u\) from the right. Indeed \(\Im(hY)\) is near \(3\pi/2\), \(\arg P\) is near \(-3\pi/4\), and their sum agrees with the upper log modulo \(2\pi\) before the \(O(\log y/y)\) local relative corrections. Equivalently compare the approximate arguments using \((e^{hY}-1)/h=e^{hY}P\), and \(aY-hY=O(1/y)\) there. The fixed points coincide by uniqueness. On the line \(Y=Q'/2+x\) these choices agree with the interior connection, by continuation from \(x=0\) on the left and from \(+\infty\) on the right. The left formula at \(x=0\) uses precisely \(\log(1/(-h))-i\pi\) plus the log of the near-two factor. There is no character reversal at \(Q'\) in the right coordinate. In particular using the shorter period \(2\pi i/h\) for the upper right return as in Theorem 127 would be incorrect here.

**Decay along the strips.** In the right region \(|u|\asymp |Z|\) for \(|Z|\le2y\), and \(|u|\asymp_p y\) otherwise. Indeed when \(|Z|>2y\), \(x>1.7y\) by the strip width and \(\Re a<0\) provides a strict gap in the exponential. The left estimate is \(|U|\asymp|Y|\) for \(|Y|\le2y\) and \(|U|\asymp_p y\) otherwise. In the latter case either \(x<-1.7y\) or \(1.7y<x\le4.8y\), with the first case controlled by decay and the second by separation of the phase from \(2\pi\mathbb Z\). The squared signed coordinate on either side is therefore at most \(C/(1+|Z|)\) or \(C/(1+|Y|)\) up to distance \(2y\), then \(O_p(1/y)\), with exponential decay at the left end. The generator on either side is bounded by \(C(1+|Z|)^{-3/2}\) or \(C(1+|Y|)^{-3/2}\) up to the same distance, then \(O_p(y^{-3/2})\) with exponential decay at the corresponding infinite end. Consequently \(\sum |V|\le C H^{-1/2}+O_p(y^{-1/2})\) over either lattice half-line. The source sum after removing the central window of real widths \(L\) about the relevant return, with \(1\ll L<y\), is at most
\[
             C L^{-K/2}+O_p(y^{-K/2})                                   \tag{N7}
\]
because the additional power is \(|s|^{K-1}\). These bounds also hold for lattice tracks with moving fractional offset.

## 5. Two almost periodic functions

In \(\mathcal R\) construct the actual solution with terminal \((\delta(h),0)\) at the cycle. In the slab express it in the degree-\(m\) chart
\[
 f_{m,h}(\xi_\chi(Y+D_\chi(Y)))+e_f B_\chi(Y).
\]
Here \(e_f\) is the fixed critical fast column and \(\xi_\chi=s\) has the sign at \(Y\). We write \(D,B\) only in this part for the high-chart displacements. In \(\mathcal L\) define a separate scalar \(S_\chi(Y)\) for \(Y\) in its slab. Start with \(f_{m,h}(\xi_\chi(Y))\) at this site, then transport to \(Y-j\) through all earlier sites and take the left limit of the time in the corrected fixed chart. On both strips we only evaluate these functions where \(|\Re Y-N|\le10\), apart from modest enlargements. For any fixed admissible interval of \(c\)'s the following hold, with some \(\kappa>Ap\):
\[
 \begin{aligned}
 |B_\chi(Y)|+|D_\chi(Y)-D_{-\chi}(Y+1)|&\le C_p e^{-\kappa y},\\
 |S_\chi(Y)-S_{-\chi}(Y+1)|&\le C_p e^{-\kappa y},\qquad
 |S_\chi(Y)|_{\Im Y=-y}\le C_p e^{-\kappa y}.                         \tag{N8}
 \end{aligned}
\]
Both \(D,S\) stay bounded and small. On the two edges nearest their critical passages,
\[
 \begin{aligned}
 D_\chi(Y)&=D^\uparrow_\chi(Y-Q')+O_p(y^{-1/2}),\quad \Im Y=-W+H,\\
 S_\chi(Y)&=D^\downarrow_\chi(Y)+O_p(y^{-1/2}),\quad \Im Y=-H,             \tag{N9}
 \end{aligned}
\]
where \(D^\downarrow_\chi\) is the critical \(D_\chi\) of Horn109.

Here are details of the comparison. The slab has \(4.598<\Im(hY)<4.802\) and \(|\Re(hY)|<1.01\). For the positive imaginary part of the slab the bound \(|e^{hY}-1|>1.2\) used in Theorem 127 need not hold. Use instead \(|e^{hY}-1|\ge|\sin(\Im(hY))|>.99\). The high-chart squared ratio of §479 is at most \(e^{.348}/.99+o(1)<1.5\). On the bottom of the left half-strip \(\Re(hY)\ge\beta-4.8p\), so the same estimate holds to the left end, with the extra exponential decay in \(|s|\). On the slab \(|V|\asymp y^{-3/2}\). Conversion between the scaled fast coordinate in (N2) and \(B\) is regular after dividing the state difference by \(V\). The high chart differs from \(\varphi\) by \(O(|s|^{K+1})\) on this region for fixed \(K\), by §479. On the incoming right track relevant to (N9) the fixed-chart fast coordinate tends to zero with a bound from (N7) and the geometric gain, using \(\gg y\) steps separated from the return. Thus changing the fast column there incurs \(O_p(y^{-K/2})\) in time. The direct change of chart, including the initial short data on the left track, costs \(O_p(y^{-(K-2)/2})\) in the scaled coordinates. These are smaller than the errors in (N9).

For the first line of (N8) use the slab comparison of [Passage109](Passage109.md), Part 4, with \(c_*^2=2\) and squared ratio at most \(1.5\) before division by \(c_*^2\). Iterate the fast estimate over \(\lfloor.03 y\rfloor\) subsequent sites and use the time inequality once. For the second line, a one-step difference between the two short terminal states is the high-chart defect. Convert to fixed corrections at cost \(O_p(y^{3/2})\) and use the bounded product of (N2) on the entire left track. At its bottom one can compare at each site to the high chart at that site. Each defect is at most \(C e^{-\kappa_0 y}(\sqrt m|s|)^4\). There \(|V|\asymp|s|/y\) uniformly to the left, since \(\Re(hY)\ge\beta-4.8p\) and \(|h+s^2|\asymp1/y\). Thus the sum after conversion and transport is at most a polynomial in \(y\) times \(e^{-\kappa_0 y}\). The high chart has zero time at the left end by its shared linear coefficient. The rates here permit \(\kappa=.01\), since \(.03\log 2>.02\) and \(3.5\log(4/3)/2>.5\).

To prove (N9), use the central cut of Part 7 of Passage109 with \(L=y^{1/4}\) and the relevant return translated to zero using (N3) on the right or (N4) on the left. The discarded sources are bounded by (N7), the cut fast input by a geometric convolution, and the cycle time by \(O_p(1/y)\) from Part 3. For the short probe at the right end of the left track the initial corrections are \(O_p(y^{-(K-2)/2})\). All are preserved by the bounded derivative products. The truncated central map with zero terminal data is bounded and holomorphic for complex mesh \(|h'|\le c_0/L^2\), with its translated sites fixed. This follows from the local contraction of (N3) or (N4) since the scaled exponential quotient differs from the critical site by \(O(c_0)\) there. On both sides the local log near the compact critical return is the principal one. As in Passage109 the change is \(O(L^2/y)\) by Cauchy, giving (N9).


## 6. The constant mode generated by opposite harmonics

Write \(E=e^{-i\pi Q'}\), \(\varepsilon=|E|^{1/2}=e^{-\pi W/2}\). For \(Y\) in the middle \(\Im Y=-W/2+O(1)\), (N8)–(N9) give
\[
 \begin{aligned}
 D_\chi(Y)&=\mu_\chi+\chi\overline{c_1}\,e^{i\pi(Y-Q')}
                +O_p(\varepsilon y^{-1/2}+\varepsilon^2),\\
 S_\chi(Y)&=\chi c_1 e^{-i\pi Y}
                +O_p(\varepsilon y^{-1/2}+\varepsilon^2).                    \tag{N10}
 \end{aligned}
\]
Here \(\mu_\chi\) denotes the mean of \(D_\chi\) on a chosen horizontal interval of length two at the middle height. For bounded \(\Im Y\) instead,
\[
          D_\chi(Y)=\mu_\chi+\chi\overline{c_1}\,e^{i\pi(Y-Q')}
                                      +O_p(\varepsilon^2 y^{-1/2}).           \tag{N11}
\]
Use the rectangle of width two near the probe and the kernel \((\pi/2)\cot(\pi(w-Y)/2)\). The two sides cancel to \(O_p(y e^{-\kappa y})\) by (N8). Each mean changes by at most this amount between horizontal levels by applying Cauchy without a kernel. Real translations of the mean over bounded distances have the same accuracy by period two up to the error in (N8). The kernel contributes half the mean on each horizontal side, as seen from its constant terms \(\mp i\pi/2\). For \(S\) the mean is exponentially small by the bottom estimate. For \(D\) the upper nonconstant modes are exponentially suppressed by the height \(y\) and need only bounded boundary data there. The lower nonconstant modes use (N9) and the series \(+\pi i\sum_{l\ge1}e^{-i\pi l(w-Y)}\) at the lower side. Its positive orientation picks the indicated sign and phase. Reflect for the upper modes of \(S\). The second and higher harmonics are bounded by geometric sums since \(H\) is fixed and the middle-to-edge distances grow. All errors hold on bounded open enlargements of the middle line, including after a fixed number of spatial derivatives by Cauchy.

The crucial distinction between the mean at the cycle and the mean at the probe is the following relation on the middle line:
\[
                D_\chi^A(Y)=D_\chi(Y)+S_\chi(Y+D_\chi(Y))
                                      +O_p(y^{3/2}e^{-\kappa y}).              \tag{N12}
\]
Indeed at the probe the actual state is the translated high chart plus its transverse mismatch \(e_f B_\chi(Y)\). Converting the latter to regular fixed corrections costs \(O_p(y^{3/2})\). The two solutions can be compared in the frame based at the **translated** positions along the left track, using the bounded derivative products of (N2). Translating the base \(Y\) by \(d\) subtracts exactly \(d\) from times and leaves the scaled fast coefficient unchanged by the flow group property. The identities hold for small shifts throughout the track by the same holomorphic coordinate formulas. The left limit of the translated short chain in its own frame is \(S_\chi(Y+D_\chi(Y))\). Adding back the translation proves (N12).

Denote the horizontal mean by brackets. By Part 2 the left side has mean zero. Since \(D\) is bounded and small, first use \(S=O_p(\varepsilon)\) in (N12) to see \(\mu_\chi=O_p(\varepsilon)\). Therefore \(D=O_p(\varepsilon)\) on the middle line. Taylor expansion to first order in that displacement now gives, by the derivative versions of (N10),
\[
 \begin{aligned}
 0&=\mu_\chi+\langle S_\chi\rangle+
                       \langle S_\chi' D_\chi\rangle+O_p(\varepsilon^3+y^{3/2}e^{-\kappa y}),\\
 \mu_\chi&=i\pi |c_1|^2 E+O_p(\varepsilon^2 y^{-1/2}).                       \tag{N13}
 \end{aligned}
\]
Indeed \(\langle S_\chi\rangle=O_p(y e^{-\kappa y})\), and the constant part of \(D_\chi\) against the derivative contributes only the endpoint difference. The two displayed opposite harmonics in (N10) multiply to \(-i\pi|c_1|^2 E\), since \(\chi^2=1\). In particular setting the mean at the probe to zero would give a different candidate residue. This calculation uses the zero mean at **left infinity**.

## 7. Back to the physical contour

Use (N11)–(N13) with \(Y=N+\Omega_-(h)\), \(\chi=(-1)^N\). As in Passage109, Part 6, transport the translated short chain exactly and charge a polynomial loss only on the transverse error. The simple scalar residual of the short stationary solve then gives
\[
 F_-(h)-P_m(h)=\tfrac12 h D_\chi(N+\Omega_-(h))+O_p(h y^C e^{-\kappa y}).
\]
Since \(E=e^{A/h+A\sigma(h)}\), this predicts
\[
 F_-(h)-P_m(h)
     =h e^{A/h}\left(C_-+O_p(y^{-1/2})\right),\qquad
 C_-=\tfrac12 e^{A\rho_c}
                  \left(\overline{c_1}e^{i\pi\omega}+ i\pi |c_1|^2\right).       \tag{N14}
\]
Conjugation gives the opposite junction. An exponential cost \(e^{-\kappa y}\) times any fixed power of \(y\) is negligible against the stated error since \(\kappa>Ap\).

Apply [Jump109](Jump109.md) with the selected branch on the **left** arc \(\Re(h/|h|)\le-p\), and the short proposal on the rest of the circle. The normal convergence of the short arc terms has margin at least \(R_*-Ap>0\) over the real interval \([-A,0]\), before arbitrarily small fixed losses. Equation (N6) identifies every Taylor coefficient of the germ. The upper boundary of the left arc runs outward, so its radial contribution for \(t=-A+d,\ z=-p+i\beta\), is
\[
       +\frac1{2\pi i}\int_{Y_0}^\infty
          e^{d y/z}\big(C_-+O_p(y^{-1/2})\big)A_\epsilon(t,z/y)\,\frac{dy}y ,
\]
where \(A_\epsilon(t,0)=e^{t/2}\) in the multiplier notation of Jump109. Add its reflected partner. The leading integral is \(-\log d+O(1)\), and its derivative is \(-1/d+O(1)\). The error after differentiation is \(O_p(|d|^{-1/2})\) on fixed smaller wedges \(|\arg d|<\arcsin p\). The coefficient of the logarithm is \(-e^{-A/2}\Im C_-/\pi\), giving (N1). In the logarithmic mesh omit the factor \(e^{-A/2}\).

## Independent checks still recommended

The path of the log on the connection \(Q'/2+\mathbb R\), its identification with both spatial frames, the exact cycle divisibility after finite weighted truncation, and the conversion of the zero mean at the left into (N13) all merit a separate adversarial audit. These are additional steps beyond the positive-junction proof. In particular numerical differences between the two negative proposals at accessible precision would not test the exponentially small remainder. No numerical verification of (N14) is claimed here. A singularity with this sign and size, if confirmed, would prevent inferring eventual coefficient positivity from the positive-axis calculation even with the exact disk radius.

