# The centered orbit and the omitted displacement

Scope. The references below use the edition 107 source files, with line numbers counted from one. The statements in Theorems 110 and 111 survive this review under the regular-branch hypotheses used to construct the exact-gauge orbit. Two different chain lengths and a constant term in the product rule deserve explicit qualifiers. The last section gives an independent improvement of the physical Borel lower bound. It leaves ordinary convergence undecided.

## Theorem 110

* `Centered107.tex` 3–22 and `Upgrade106.tex` 33–41. The first delayed vector is evaluated after translating every position by the same formal unknown. At order \(n\) the only monomial containing \(\Omega_n\) has spatial differential \(t_k\) at zero mesh. Omitting the displacement of the current degree produces \(S_{n,0}=v_n+t_0\Omega_n\), including \(n=1\). The nonvanishing row in `Ray106.md` 48–52 follows from stationarity and the nonzero derivative in the spatial variable after regular elimination. The row itself is \(\Lambda\) after division by \(2f_y\). The theorem needs \(t_0\ne0\), which follows from \(\Lambda t_0=1/2\).
* Lines 25–30. In the supremum take \(s=\max(0,n/b-x)\). At fixed \(x\) and large \(n\), division by \(n!\) and taking \(n\)th roots costs at most \(e^\delta/(b\rho)\) in the limit. Each limit in \(\delta,b,\rho\) uses its own constants. The order of choosing constants need only permit arbitrarily small \(\delta\) for each fixed pair \(b,\rho\).
* Lines 34–42 and `StripOrbit107.md` 67–75. Writing \(r_0=\rho'\), the displacement bound follows from \((Ci r_0/x)^i\le(Ci r_0/x)(Ccr_0)^{i-1}\). For \(|x\epsilon|\le r_0\), \(hx=x\epsilon+O(1/x)\). Substituting \(u=Ue^{hy}\) into `Regular105.tex` 168–173 yields the displayed equation for \(u\) in the strip proof. After division by \(x\), the logarithm is taken near \(g(v)=(e^v-1)/v\) with \(v=x\epsilon\). The derivative in \(u/x\) is \(O(1/x)\) and the displacement at \(g(v)\) is \(O((1+\log x)/x)\) on a slightly enlarged compact set. The nonvanishing of \(g\) and the chosen branch give \(|\xi|\le C/\sqrt{x}\). The high-degree chart stays in `Regular105.tex` 151–165 by first making \(\gamma\) small. Cauchy gives the \(x^{-1/2}\) factor, which is needed in the nonlinear estimate.
* Lines 44–54. The path for the direct proposal is compared only on the smaller circular disks. Along it \(m_0|\xi|^2=O(\gamma)\), so every direct defect has an exponentially small bound. The first omitted fixed degree gives \(O(x^{-11/2})\) in the degree-ten frame at a distant point, smaller than the tube radius of order \(x^{-4}\) in `Rates106.tex` 103–109. The return costs a polynomial. At subsequent increments `Ray106.md` 68–75 uses a sufficiently large even multiple of \(m\) for the terminal distance. For the particular \(4m\) in line 44, cite `Rates106.tex` 119–124 as well. With \(d\) small, the disk condition \(x_i|h|\le1\) holds at every point and the terminal ratio is at most \(\sqrt{2/4}/1.4+o(1)<.51\). This suffices. One may instead use the same large even multiple throughout these comparisons. The shift by one in the Cauchy radius of successive increments is present. With \(m_0=\lfloor\gamma x\rfloor\) the exponent after summation is at most \([c\log C_1-(\lambda-c)\gamma]x+O(1)\). This is negative for small enough \(c\). For \(n>cx\), `Upgrade106.tex` 45–52 gives a bound \((C_2n)^n\), covered by \(W_{b_0}\) if \(1/(\mathrm e b_0\rho)>C_2\).
* Lines 56–71. The derivative of \(\log W_b\) agrees at the corner \(x=n/b\). On a unit step with \(n>cx\) its lower bound is \(\min(c/2,b_0)-\delta>0\). The degree function is strictly increasing by the added term \(\delta u/(1+u)\), also in the region where the supremum alone would be constant. For \(u\ge c/2\), compactness and uniform convergence at infinity of the difference give the fixed gap. The Lipschitz estimate in \(\log b\) follows from \(0\le-\partial_{\log b}F_b\le1\) on the two pieces. Use \(c/2\) from the beginning to include the delayed slot.
* Lines 74–93 and `StripOrbit107.md` 34–39. In the determinant recurrence the coefficient is \(r\) after multiplying by the current determinant. Indeed \(\det C_k\det P_k=r\det C_{k+1}\). The backward summation includes the terminal term, whose relative bound is at most \(C(re^{b_1})^{K-k}\). The critical tangent derivative is asymptotic in norm to a positive multiple of \(x^{-3/2}\) by the leading chart, with the higher derivatives contributing \(O(x^{-2})\) and the tube error derivative \(O(x^{-4})\) by Cauchy on a fixed smaller spatial disk. At finitely many initial positions use invertibility. Perpendicular projection divides the determinant by precisely one power of \(\|t_k\|\). Forward summation costs at most \(C x^{3/2}W_k\) for the scalar multiplying \(t_k\). This cancels the tangent scale. At \(K=0\) only the direct region is needed.
* Lines 97–109. For each \(N\) the defining supremum is finite by the direct region and the finitely many other entries. At \(y=x+1\) use the degree gap at \(n/y>c/2\), and move the entire product back once. For each fixed \(i\), split at a large \(y_0\). Above it, take \(y_0\ge i/c\) and use \(Cy^{-1/2}\) in normalized units. Below it \(D\to\infty\) uniformly. The mesh slot uses \(D^{-1}\). Domination by \(C e^{-\eta i}\) therefore gives a uniform little-oh. The chosen largest slot has degree determined by the other slots, so no factor \(n\) arises. The \(p\) choices of a largest slot overcount ties harmlessly. Uniform analytic neighborhoods in `Ray106.md` 36–52 justify the exponential coefficient bound. Absorb for \(n\) above one fixed cutoff, then take a maximum with the finitely many smaller orders. There are finitely many increments of \(\log b\).
* Lines 111–125. For multiplication by a germ the factorial estimate uses \((n-j)!/n!\le1/j!\) and an exponential coefficient bound for the germ. Division by the simple mesh factor permits an arbitrarily small loss of radius. The analytic terms in `Regular105.tex` 120–134 become entire in the Borel plane. Thus \(\mathfrak b(\mathcal H)=\mathfrak b(\Omega)\), including infinite radius. The vector triangle inequality in both directions and \(t_0\ne0\) give the clipped radii. The projected phase estimate and the relative bound hold on the stated subsequence. They do not assert existence of such indices.

## Theorem 111

* `Continuation107.tex` 3–25 and `StripOrbit107.md` 41–91. The directional disk is centered at \(\nu/(2\theta_0)\), tangent at zero. The extra small disk removes the contour contact with zero. Enlarging both disks slightly preserves avoidance of the nonzero \(2\pi i\mathbb Z\), with a simply connected union. On the actual boundary \(\Re(\nu/v)\le\theta_0\), including the small circular arcs. The margin is stable under a sufficiently small rotation. A single common displacement polynomial suffices at all orders up to \(N\). For the derivative Borel transform the coefficient of \(v^{-1}\) in \(x A(v/x)e^{xt/v}/v^2\) is exactly the required sum starting at \(j=1\). The factor after contour integration is \(C\sqrt x\), and \(\sqrt x e^{-\eta x|t|}\le C_\eta |t|^{-1/2}\). Errors through \(N\) cost \(Cx e^{-(\tau-|t|)x}\), and beyond \(N\) one uses \(x<j/c_*\) to sum both tails on a common short disk. Only the direct proposal used the directional domain.
* Line 28 and `StripOrbit107.md` 93–112. In the class weighted by \(e^{-\beta x}\), the homogeneous determinant terminal term vanishes because \(r e^\beta<1\). Taking the complex-linear extension of the real perpendicular formula avoids antiholomorphic dependence. The remaining inhomogeneity is parallel to \(t_k\). The boundary row fixes the scalar at zero and the forward sums are finite for each \(k\). The positive lower margin in \(\beta\) is used only for the uniform norm. The determinant series converges normally on compact sets with an upper margin.
* Lines 30–36 and `StripOrbit107.md` 114–135. The analytic Taylor equations act on mesh and state increments, all with zero constant term. Direct integration of monomials gives \(t^{p-1}\) with ordinary coordinate volume on the simplex. The beta integral gives \(\Gamma(1/2)^p/\Gamma(p/2)\). All factors at a shifted site pay a single \(e^{\ell(t)}\) since the arguments sum to \(t\). The scalar boundary has the corresponding single factor. The series converges locally normally for every finite bound \(M\).
* Lines 39–44 and `StripOrbit107.md` 137–149. The cutoff \(q\) is constant throughout a step. The region with all fractions at most \(q\) is old, as \(q(R+d)=R-d-2d^2/R\). Two fractions exceeding \(q>1/2\) are impossible. On the remaining regions integrating the \(p-1\) slots produces \((t-s)^{p-2}\), giving the worst weighted power \(-1/2\) for \(p=2\). The bound uses the original wedge only and is independent of the long-wedge amplitude.
* Line 46 and `StripOrbit107.md` 151–171. On the first segment from \(qt\) to \(t_*\) both endpoints are in the known wedge and have radius less than \(R\). The endpoints of \(t-s\) belong to the short wedge, and its projection is at least \((1-u)(1-q)|t|/2\). On the second segment \(s=t_*+u w\), \(t-s=(1-u)w\). The Lipschitz bound after integration is \(2C\sqrt{|w|}\). Since \(R\ge s_0/2\) and \(d<s_0/32\), the patches stay in one compact range of positive weights. The space used in the contraction is complete by uniform convergence on compact subsets for each site. The central radial overlap gives uniqueness by the same bound. Its extension to the connected overlap follows from holomorphic uniqueness, so contour deformation on a parameter-dependent cutoff is unnecessary. A narrower wedge contains the entire extra interval through \(R+d/2\). Only finitely many decreases of opening occur for any fixed target. Two such wedges with nonempty overlap meet on small radii there, which identifies their functions via the initial germ.
* Lines 48–49. For a convergent germ \(A\) the exact formula is \(\mathcal B(AF)=A_0\mathcal BF+F_0\mathcal BA+(\mathcal BA)*(\mathcal BF)\). The middle summand is entire. Convolution with the entire kernel continues by integration along the given path with tiny terminal extensions, using local analytic elements on a finite subdivision. For a unit the reverse argument applies to its reciprocal. Moreover \(\mathcal B(\epsilon F)=F_0+\int_0^t\mathcal BF\). Differentiate for the reverse implication. The factor of the simple mesh therefore produces no obstruction even for a path returning to zero. The vector and its projection both recover \(\mathcal B\Omega\) using \(\Lambda t_0=1/2\).
* Lines 52–67. Use the terminal distance \(N_m=\lfloor Am\rfloor\) of §442 as in `Linear107.tex` 3–20. The \(4m\) distance from the low-degree proof is a separate construction. Degree-zero increments summed on a fixed smaller spatial disk, followed by Cauchy and uniform bounds on second spatial derivatives, give the claimed \(O(e^{-.49m})\) tangent discrepancy including the change of base point. The exact difference is \(S^{(m)}_{n,0}-S_{n,0}-t_0^{(m)}(\Omega_n^{(m)}-\Omega_n)-(t_0^{(m)}-t_0)\Omega_n\). The last term has rate at most \(e^{-5.88}<1/30\) after division by \(n!\). The other errors have limiting upper rate at most \((12\mathrm e/3.1)e^{-5.88}<.030\). A finite prefix affects neither continuation nor singularities.

**Further consequence.** For the same §442 chain with any \(m=m(n)\) satisfying \(m/n\to\infty\), the derivative Borel discrepancy for the omitted vector is entire. The increment tail is at most \(C e^{-.49m}((m+1)/3.1)^n\) for large \(n\), by the same ratio estimate. After division by \(n!\), its \(n\)th root tends to zero since \((m/n)e^{-.49m/n}\to0\). The tangent term has this limit as well. Thus the single-chain criterion works throughout the strip, at the cost of a superlinear chain. This is an equivalence of continuation along paths. It does not give an ordinary convergence criterion from entireness alone.

## A larger disk for the physical scalar via angular chart weights

This supplementary argument improves the unconditional lower bound in §439. It can be used independently of the strip argument.

**Proposed result.** Under the assumptions of §§439–442 the physical Borel radius is at least
\[
  .445\,(23\pi/20)>1.60 .
\]
The same substitution in the optimal truncation bound of §439 works with any strict lower rate. The original §442 construction remains useful for extraction at \(m=12n\). The longer parameter disk below has a weaker terminal exponent in \(m\).

**Analytic weight.** Let
\[
 D=23\pi/20,\quad \eta=29/250,\quad
 P(v)=\frac{1-(v/D)^2/2}{1+(v/D)^2/2},\quad
 I(v)=\int_0^1P(sv)\,ds,\qquad
 G(v)=\sqrt D\,e^{-\eta I(v)/2}.
\]
All are analytic on a neighborhood of \(|v|\le D\). On this disk \(1/3\le\Re P,\Re I\le3\). With \(g=\log G\) given by the displayed formula,
\[
 Q(v)=e^{2(g(v)+vg'(v))}=D e^{-\eta P(v)}.
\]
For any fixed \(h\) and \(1\le i\le k\) with \(k|h|\le D\), integration of the derivative of \(u\,g(uh)\) gives
\[
 \frac{|G(kh)|^k}{|G(ih)|^i}\le D^{(k-i)/2},\qquad
 \frac{|G(kh)|^2}{|G(ih)|^2}\le (k/i)^{3\eta}.
\]
The second inequality follows from \(2\Re(vg')=\eta\Re(I-P)\le3\eta\).

**Frozen symbol.** For \(|v|=D\) we claim \(|Q(v)|<\operatorname{dist}(v,2\pi i\mathbb Z)\). The distance to zero is \(D\). For the nonzero points it suffices to treat the nearer of \(\pm2\pi i\). Put \(z=(\Re v/D)^2\), \(d=3/20\). The squared distance to that point divided by \(\pi^2\) is at least \((1-d)^2+2(1+d)z\), by \(\sqrt{1-z}\le1-z/2\). Put \(Z=2d/(1+d)=6/23\). For \(z\ge Z\) this lower bound suffices. For \(z\le Z\), the log of \(D\) divided by the distance is at most
\[
 \log\frac{1+d}{1-d}\,(1-z/Z)
\]
by the chord bound on the convex negative logarithm. On the other hand \(\Re P(v)=3/(1+8z)\), and
\[
 \log(23/17)\,\frac{(1+8Z)^2}{32Z}<3\eta .
\]
Here \(\log(23/17)<.303\) follows from the power series for \(2\operatorname{atanh}(3/20)\) or the positive exponential series. The factor multiplying the logarithm is the maximum of \((1-z/Z)(1+8z)\). This proves strict clearance. The fast root is also separated, since \(D<a\) and \(D+|Q(v)|<2a\).

**Weighted rows.** Use the notation of `Upgrade103.tex` 21–61. Use \(d_j=\min(\delta_0,D/j)\) and multiply each normalized row and unknown of degree \(j\) by \(G(jh)^j\). The chart is defined on these disks by the same degree induction as §421. The extra poles are excluded by \(D<2\pi\), \(e^{D/2}<10\), and removability at zero is unchanged. The initial positive summability radius follows by the §421 induction on the new circles, where the inverse is uniformly bounded for large degrees by the strict gap. The new multipliers are bounded by \((\sqrt D)^j\).

The weighted linear matrix is \(L_{k,i}G(kh)^k/G(ih)^i\). In a fixed gap \(k=j-2p\), \(i=j-2l\) on \(|h|=D/j\), the multiplier is \(Q(jh)^{l-p}+o(1)\) by integrating \(g+vg'\) over the fixed gap. Thus in §440 use the frozen symbol
\[
 M_j(w)=I_2+D_{\rm eig}z_0^j \exp(-Q(jh)w/2),
 \qquad D_{\rm eig}=\operatorname{diag}(1/\mu,r\mu),\quad z_0=-\mu .
\]
The inverse is uniformly bounded on \(|w|\le R\) for some \(R>1\) and all large \(j\). For the slow entry the possible zeros require \((j-1)h+Q(jh)w\in 2\pi i\mathbb Z\), excluded by compact strict clearance. For the fast entry use \(|r(0)|=e^{-a}\) and \(D+\max |Q|<2a\), decreasing \(R>1\) if needed. For arbitrary gaps Cauchy at \(b/\sqrt k\) bounds the weighted matrix by \(C(\sqrt{\mathrm e D}/b)^{k-i}\) as in §440. Choose \(b>\sqrt{\mathrm e DR}\). The transformed off-diagonal coefficients then have bound \(C'R^{-l}\) with convergence to zero for each fixed positive gap \(l\). The argument uses a single \(h\) for every row in the inversion.

Let \(\widehat a_j,\widehat b_j\) be the norms after multiplication on the full disks. For a nonlinear product with largest positive degree \(k\) and other degrees \(i\) totaling \(j-k\), the multiplier ratio is at most \(K^{j-k}\), \(K=e^{3\eta/2}<\sqrt2\), by the first ratio estimate and \(|G|\ge\sqrt D e^{-3\eta/2}\). At weight \(t\le1\), suppose summability holds at \(Kt/\sqrt2\). Adjoining any other degree \(i\) after a largest index \(k\ge L\) costs at most
\[
 (\widehat a_i+\widehat b_i)(Kt)^i
          \max(2,1+L/i)^{-i/2}.
\]
This follows by multiplying the inverse square roots of the successive binomial coefficients with \(i\le k\). The sum over \(i\) tends to zero by domination as \(L\to\infty\). Analytic forms of degree \(p\) cost \(C_0 C_1^p\) and at most \(p\) choices of the designated slot. Terms with every degree below \(L\) have at most exponential numerator and remaining denominator \(\sqrt{j!}\), hence are summable. The column and absorption argument of §441 therefore proves summability at \(t\). The shifted rows have the same gap majorant for the shift alone. Starting at the positive radius and increasing by the factor \(\sqrt2/K>1\) gives
\[
 \sum_j(\widehat a_j+\widehat b_j)<\infty .
\]

**Terminal chart.** At degree \(m\) and \(|h|\le D/m\), use the circle \(|\xi|=c_* |G(mh)|/\sqrt m\) with any fixed \(c_*<\sqrt{\mathrm e}\). The normalized chart estimates, Stirling and the second ratio inequality give for the \(i\)th term, \(i\le m\), the bound
\[
 C i^{1/4} (c_*/\sqrt{\mathrm e})^i
              (i/m)^{(1-3\eta)i/2}.
\]
For \(i\ge2\) the final factor supplies \(m^{-1/2}\) with a polynomial cost in \(i\), because \(1-3\eta>.5\). For \(i=1\) use the bounded first coefficient directly. A slightly larger choice of \(c_*<\sqrt{\mathrm e}\) handles the shifted argument since \(|X_h/\xi|\le1+O(1/m)\). Thus the norm is \(O(m^{-1/2})\) on this circle and the defect gets the extra factor \((\sqrt m|\xi|/(c_*|G(mh)|))^{m+1}\) by vanishing to order \(m+1\). The fixed-degree tube comparison is preserved. For instance, inside this circle at \(|\xi|=O(m^{-1/2})\) the terms of indices 11 through 16 cost \(O(m^{-11/2})\) by their individual bounded coefficients, and \(i\ge17\) yields the same from \((1-3\eta)17/2>11/2\). On the infinite tail one can factor out \(|\xi|^{11}\) by the same circle bound on the remainder. For the one extra term comparing degrees \(m+1\) and \(m\), use its estimate at its own circle and the actual terminal ratio to the power \(m+1\).

Take \(\rho=3\pi/2,\ A=\rho/D,\ N_m=\lfloor Am\rfloor\) and \(|h|\le c_h/m\) with \(c_h<D\). By the coordinate equation in §442, at the terminal block, including the bounded extra steps,
\[
 \frac{m|\xi|^2}{|G(mh)|^2}
   =\frac{|v|}{|e^{Av}-1|\,|G(v)|^2}+o(1),\qquad v=mh.
\]
The removable value at zero is understood. The displayed leading ratio is at most \(e^{.11}\) by the estimate below. On the sectorial infinite tail the estimate \(2T\le2/x\) gives the upper bound \((2/\rho)e^{3\eta}+o(1)<1\). Hence every \(\lambda<.445\) sufficiently close to \(.445\) works by choosing \(c_*<\sqrt{\mathrm e}\) close enough to it. Indeed the limiting defect ratio can be made as close as desired to \(\exp((.11-1)/2)\) or smaller. The tube, polynomial transfer and stationary solve estimates of §§430–431 and 442 then give increments \(O(e^{-\lambda m})\) on the corresponding mesh disks for every \(c<c_h\). Summing as in §431 gives Borel radius at least \(\lambda c\) and the strict optimal truncation rates. Taking limits proves the proposed bound.

**An elementary angular check.** The maximum modulus principle applied to \(v/((e^{Av}-1)G(v)^2)\) reduces the bound to \(|v|=D\). Let \(x=|\Re(v/D)|\). Since
\[
 \Re P(sv)=\frac{1-s^4/4}{(1-s^2/2)^2+2s^2x^2},
\]
the real part of \(I(v)\), denoted by \(J(x)\), decreases with \(x\). The smaller denominator modulus occurs on the negative-real side. Write \(y=\rho\sqrt{1-x^2}\), \(w=e^{-\rho x}\), giving
\[
 |e^{Av}-1|^2\ge 1+w^2-2w\cos y .
\]
For \(x\le .9\), the sine chord on \([0,\pi]\) gives
\[
 -\cos y\ge \min(3-3\sqrt{1-x^2},\,3\sqrt{1-x^2}-1)
            \ge\min(3x^2/2,.3).
\]
On the interval \([l,b]\) use a lower bound \(u\) for \(w\) at \(b\) from the degree-25 Taylor polynomial of \(\exp(-4.713 b)\). Then \(d_*=u^2+2u\min(3l^2/2,.3)\) gives \(\log |e^{Av}-1|\ge d_*/(2+2d_*)\). For \(x\ge .9\), \(e^{.9\rho}>e^{4.239}>68\), whence \(\log|e^{Av}-1|>-1/67\). On the circle
\[
 J(x)=1+2\sum_{j\ge1}(-1/2)^j T_j(2x^2-1)/(2j+1)
\]
by integrating the geometric series for \(P\), where \(T_j\) denotes the Chebyshev polynomial. The following exact rational check uses its first 14 terms with the geometric tail. The result is \(\eta J(x)-\log |e^{Av}-1|<.11\) in all intervals, as required.

```python
from fractions import Fraction as F
from math import factorial
def upper(x):
    c=2*x*x-1
    a,b=F(1),c
    s=F(1)
    for j in range(1,15):
        s+=2*F(-1,2)**j*b/(2*j+1)
        a,b=b,2*c*b-a
    return s+F(2,31*2**14)
for i in range(18):
    x,y=F(i,20),F(i+1,20)
    s=F(-4713,1000)*y
    u=sum(s**j/factorial(j) for j in range(26))
    assert u>0
    d=u*u+2*u*min(3*x*x/2,F(3,10))
    assert F(116,1000)*upper(x)-d/(2+2*d) < F(109,1000)
assert upper(F(9,10))<F(4,5)
assert sum(F(4239,1000)**j/factorial(j) for j in range(21))>68
print("PASS")
```

The check passed with Python integer and rational arithmetic. The angular inequalities alone have been evaluated by this code. The analytic proofs and the physical series have no claim of formal verification here.


## An unconditional continuation domain for the physical coefficients

With \(D,\rho\) as above, put \(L=D\rho/2\), \(R_*=.445D\). The derivative Borel transforms of \(\mathcal H,\Omega,v,\Lambda v\) are single-valued holomorphic on
\[
 {\cal U}=\{t\in\mathbb C:\operatorname{dist}(t,[0,L])<R_*\}.
\]
In particular the physical transform continues along the positive ray through every \(t<L+R_*\), where \(L+R_*>10.12\). This does not bound the transform on an unbounded ray.

**Proof.** Use consecutive finite chains of the angular construction. Only finite-chain increments are needed here. At \(v=Dz,\ |z|=1\) the preceding angular bound improves to
\[
 \log\frac{|v|}{|e^{Av}-1|\,|G(v)|^2}
       \le .11-\rho(\Re z)_+ .
\]
Indeed for \(\Re z>0\) reflect in the imaginary axis, leaving \(|G|\) unchanged and increasing \(|e^{Av}-1|\) by exactly the factor \(\exp(\rho\Re z)\) from its reflected value. The rational estimate above was made on the negative-real side. It also holds on the imaginary axis.

Write \(P_m\) for the finite regular part and \(\Delta_m=P_{m+1}-P_m\). For every \(\delta>0\) small enough, take \(c<D\) sufficiently close to \(D\), and take \(c_*<\sqrt{\mathrm e}\) sufficiently close to its limit. On the circle \(\epsilon=cz/(m+1)\) we then have
\[
 |\Delta_m(\epsilon)|\le C_\delta
    \exp\{-m(.445+\rho(\Re z)_+/2-\delta)\}
\]
uniformly for large \(m\). To check this, both \(mh\) and \((m+1)h\) tend uniformly to \(cz\) there, and the terminal estimate is continuous in \(v\) near \(|v|=D\). The ratio to the defect circle gains the square root of the reflected factor. At the common terminal block compare the proposals by the extra monomial and the bounded number of direct step defects. Each uses its own degree and the same bound to within an arbitrarily small exponent loss. Transport back over the common finite chain costs a polynomial, and the regular seed and stationary maps are uniformly Lipschitz on smaller fixed spatial disks. These losses fit in the remaining \(\delta\). The sectorial comparison with an infinite tail was needed to identify each coefficient limit. Using its weaker uniform estimate for these increments would discard the angular gain.

For \(t\) in a compact subset of \({\cal U}\) choose a common \(\tau>0\) so that
\[
 \Re(t/z)\le L(\Re z)_++R_*-\tau,\qquad |z|=1.
\]
This follows by writing \(t=u+w\) with \(0\le u\le L\) and \(|w|\le R_*-\tau\). The contour formula
\[
 {\cal B}\Delta_m(t)
   =\frac1{2\pi i}\int_{|\epsilon|=c/(m+1)}
             \Delta_m(\epsilon)e^{t/\epsilon}\frac{d\epsilon}{\epsilon^2}
\]
now gives a summable bound \(C(m+1)e^{-\kappa m}\) for some \(\kappa>0\). Choose \(\delta\) sufficiently small relative to \(\tau/D\), then \(c\) sufficiently close to \(D\) to absorb the change of \(1/c\) from \(1/D\) uniformly. The entire transforms of the increments therefore sum normally on \({\cal U}\). With the fixed first approximant this gives the physical transform by coefficientwise telescoping near zero. The identical argument applies to the position, or use the analytic gauge. Since \({\cal U}\subset\{|\Im t|<2\pi a\}\), the exact identities of Theorem 111 give the remaining two transforms directly. This proof does not require single-valued continuation of a general solution of a nonlinear convolution equation beyond the centered strip.


## Exponential reconstruction on the physical ray

A consequence for the actual positive-mesh branch goes further than the Borel-domain statement. With the selected branch of §420, for every fixed \(0<T<L+R_*\),
\[
 \mathcal H(\epsilon)=\mathcal H(0)
    +\int_0^T e^{-t/\epsilon}\,\mathcal B\mathcal H(t)\,dt
    +O_T(e^{-T/\epsilon})\qquad(\epsilon\downarrow0).
\]
Here \(\mathcal H(0)\) denotes its limiting constant, zero in the physical normalization. This is a finite Laplace integral along a real segment. It makes no assumption about a transform at infinity. There is no assertion that quadrature or analytic continuation from a finite prefix is stable at this accuracy.

**Finite-chain selection by residues.** Apply the preceding compact estimate to \(0\le t\le T\). We can choose a closed interval of values of \(c\) strictly below and arbitrarily close to \(D\), with common strict margins. Fix an interior \(c_0\), let \(M=\lfloor c_0/\epsilon\rfloor\), and use the common numerator \(c_\epsilon=(M+1/2)\epsilon\) in the circles of radii \(c_\epsilon/(m+1)\). For small \(\epsilon>0\) it lies in the chosen interval. Normal convergence justifies integrating the transforms term by term. For each increment the integral becomes
\[
 \frac1{2\pi i}\oint
        \frac{\epsilon\Delta_m(u)}{u(u-\epsilon)}
                 (1-e^{-T/\epsilon+T/u})\,du .
\]
The part from \(1\) is \(-\Delta_m(0)\) with the additional residue \(\Delta_m(\epsilon)\) exactly when \(m<M\). For the endpoint term \(\epsilon/|u-\epsilon|\le2(m+1)\) by the half-integer choice. The angular estimate bounds \(|\Delta_m(u)e^{T/u}|\) by \(Ce^{-\kappa m}\), so the sum of endpoint terms is \(O_T(e^{-T/\epsilon})\). Include the first fixed approximant on a fixed small circle, with the same conclusion for its endpoint term. The constants sum to \(-\mathcal H(0)\) and the remaining residues give precisely \(P_M(\epsilon)\). For the last included increment and for \(P_M\), the parameter lies within their analytic disks. No evaluation of a chain beyond its disk occurs in this argument.

**Comparison to the selected physical branch.** It remains essential to estimate \(\mathcal H(\epsilon)-P_M(\epsilon)\) itself on the real mesh. Put \(h=-\log(1-\epsilon)>0\), so that \(Mh\to c_0\). At the terminal coordinate \(x_0=AM+O(1)\) and beyond, uniformly for \(y=x+i\,\Im y\) with bounded imaginary part and \(x\ge x_0\), §421 gives
\[
 |\xi|^2=(1+o(1))\,T_h(x),\qquad
 T_h(x)=\frac{h}{e^{hx}-1}.
\]
Indeed, \(1-e^{-hx}\) is bounded below away from zero there. The leading \(p_0=(1-e^{-hy})/h\) is comparable to \(1/h\) in modulus and its relative difference from \((1-e^{-hx})/h\) is \(O(h)\). The correction to \(p_0\) is \(O(\log(1/h))\) by the coordinate contraction. These bounds are uniform to infinity. Consequently the terminal ratio \(\sqrt M|\xi|/(c_* |G(Mh)|)\) is bounded by
\[
  \left(\frac{c_0}{(e^{A c_0}-1)c_*^2 |G(c_0)|^2}\right)^{1/2}
               +o(1)
\]
at \(x_0\). The upper bound tends to at most \(e^{-(.445+\rho/2)}\) as \(c_0\uparrow D,\ c_*\uparrow\sqrt{\mathrm e}\). Choose these constants with strict margin so that the ratio is at most \(e^{-\lambda}\) for all sufficiently small meshes with \(\lambda c_0>T\). This is compatible with the earlier compact estimate by choosing the constants close enough to the same limits. At \(x_0+j\) one retains the extra factor \(\sqrt{T_h(x_0+j)/T_h(x_0)}\) with the same strict margin. The defect thus has the decay \(e^{-\lambda(M+1)}\) times the ratio of the \(T_h\)'s to the power \((M+1)/2\). The summation in `Regular105.tex` 190–201 works with this factor since \(x_0/M\) stays bounded. In particular one power of the ratio pays for the exponential derivative growth, and the remaining powers sum against the polynomial transfer bound. Both the fixed chart and all direct comparisons are inside the same tubes by the fixed-degree remainder bound above. The finite return to the seed costs at most a polynomial in \(M\), since \(hx_0\) is bounded. The bounded stationary solve then gives \(O_T(e^{-T/\epsilon})\) by the strict margin and \(M=c_0/\epsilon+O(1)\). Combining the two comparisons proves the formula.

This rate concerns a finite Laplace reconstruction of an analytically continued transform. The separate bound for truncating the original power series uses the smaller radius \(R_*\). Neither statement supplies a lower bound for the growth of \(B_n\).

