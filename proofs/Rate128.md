# Sharp rates for the angular moment brackets

Use [the tests and upper rates](RelativeAngle128.md), in particular the convention \(v_i=1+a_i\), \(\mu=\sum a_i^2\delta_{v_i}\), \(\lambda=\inf_i v_i\). We assume
\[
 |a_i|=O(i^{-p}),\qquad a_{n_j}=A j^{-p}+O(j^{-p-1})
 \quad\text{along a subsequence},\qquad A>0,\quad p>1/2 .
\]
There is no monotonicity, gap or sign hypothesis on the remaining entries. The subsequence may have repeated values. The constants in the following asymptotic statement can depend on the sequence.

**Result.** If \(\lambda=1\),
\[
 1-L_d\asymp d^{-p-2}\log^2(d+1),\qquad U_d=1.
\]
If \(\lambda<1\), let \(r\ge1\) be its finite multiplicity and let \(s=2\) for \(r=1\), \(s=1\) for \(r\ge2\). Then
\[
 \log(\lambda-L_d)=-sp\,d\log d+O(d),\qquad
 \log(U_d-\lambda)=-2p\,d\log d+O(d).
\]
The multiplicity concerns the lower bound. A single atom already supplies the entire amount subtracted at equality. A second copy leaves extra mass at that point. This accounts for the different rate.

## 1. The isolated case

Write \(f(x)=(1-x)P(x)\) for a real polynomial \(P\) of degree at most \(d\). The lower test at \(z\le1\) is precisely
\[
 |f(z)|^2\le r|f(\lambda)|^2+E,\qquad
 E=\sum_{v_i\ne\lambda}|f(v_i)|^2
\]
for all such \(P\). Let \(\gamma>0\) be the separation of the minimum from the rest, decreasing it if necessary so that \(\gamma\le1-\lambda\).

**Interpolation below the support.** For all large \(d\),
\[
 \sup_{x\in[\lambda-1,\lambda]}\big(|f(x)|+|f'(x)|\big)
       \le M_d\sqrt E,\qquad M_d=C^d(d!)^p
\]
for some fixed \(C\ge1\). Indeed choose a sufficiently large fixed integer \(l\) and sample at subsequence parameters \(j_i=l(d+2+i)\), \(0\le i\le d+1\). The associated nodes \(x_i\) exceed 1 eventually. For distinct \(i,k\), their leading terms differ in modulus by at least \(Ap\,l |i-k|(3l(d+2))^{-p-1}\) by differentiation. Two remainder bounds cost at most \(2K(l(d+2))^{-p-1}\) for a fixed \(K\), absorbed for sufficiently large \(l\). Thus \(|x_i-x_k|\ge c|i-k|d^{-p-1}\). In the Lagrange formula on these \(d+2\) nodes the denominator at \(i\) has modulus at least
\[
 (cd^{-p-1})^{d+1}i!(d+1-i)! .
\]
Each numerator and its first derivative are bounded by \(C_1^d\) on the chosen compact interval, after increasing \(C_1\). Since \(|f(x_i)|\le\sqrt E\), the sum of reciprocal factorials \(2^{d+1}/(d+1)!\) and \(d!\ge(d/e)^d\) give the assertion, absorbing polynomial factors into \(C^d\).

**Lower bounds on the two errors.** In the upper quotient the excess over \(\lambda\) is at least \(\gamma E/(r|f(\lambda)|^2+E)\ge\gamma/(rM_d^2+1)\). This bound also survives the cap at one. For the lower endpoint put \(x=|f(\lambda)|/\sqrt E\le M_d\) for \(E>0\). A sufficient condition for feasibility at \(\lambda-\eta\) with \(0\le\eta\le1\) is
\[
 (x+\eta M_d)^2\le r x^2+1 .
\]
If \(E=0\) the polynomial vanishes by interpolation. For \(r=1\), take \(\eta=1/(4M_d^2)\). For \(r\ge2\), take \(\eta=1/(2M_d)\), using \((x+1/2)^2\le2x^2+1\). Thus \(L_d\) is at most \(\lambda-\eta\).

**Matching upper estimates.** The product trial of Section 782 gives both estimates up to exponential factors, except when \(r=1\) for the lower endpoint. For that case reuse \(Q\) of [Part 6](RelativeAngle128.md) without the factor \(x-\lambda\). Its roots lie strictly to the right of \(\lambda\), so \(|Q(L_d)|\ge |Q(\lambda)|>0\). The full energy is bounded by
\[
 \left((1-\lambda)^2+M_0 T_d^2\right)|Q(\lambda)|^2,
 \qquad T_d\le C_2^d/(d!)^p ,
\]
where \(M_0=\sum a_i^2\). Lower feasibility implies
\(2(1-\lambda)(\lambda-L_d)\le M_0T_d^2\).
All the logarithmic equivalents now follow from \(\log d!=d\log d+O(d)\).

## 2. The accumulation point

Suppose \(\lambda=1\). The upper estimate on \(1-L_d\) was proved in Section 782. To prove the reverse we need a norming estimate on an interval whose size decreases with the degree. Choose a fixed sufficiently large \(B\) and put
\[
 R=A(Bd)^{-p},\quad Q(x)=P(1+x)(1-x/(2R))^{10d},\quad
 S=\sup_{0\le x\le2R}|Q(x)|.
\]
We can suppose \(S>0\). Write \(m=11d\).

**Two elementary polynomial facts.** If \(T\) has degree at most \(m\) and maximum modulus \(V\) on \([0,2R]\), then \(W(z)=z^m T(R(1-(z+z^{-1})/2))\) extends to a polynomial of degree at most \(2m\) with modulus at most \(V\) on the unit disk. Outside, the reversed polynomial gives \(|W(z)|\le |z|^{2m}V\). Cauchy at radius \(1/(2m)\) bounds the derivative on the circle by \(2emV\). Thus the derivative of \(T(R(1-\cos\theta))\) in real \(\theta\) costs below \(7mV\). Also at \(x=-\eta<0\), take \(z=e^{-\operatorname{arcosh}(1+\eta/R)}\) to obtain
\[
 |T(-\eta)|\le V\exp(m\sqrt{2\eta/R}).
\]
This uses \(\cosh u\ge1+u^2/2\). The same disk argument on either side of \([-1,1]\) gives exterior growth at most \((b+\sqrt{b^2-1})^m\) at a real point at distance \(b\ge1\) from its center in normalized units.

**The maximum lies on the first half.** On \([0,R/2]\), \(|P(1+x)|\le(4/3)^{10d}S\). Extrapolation from this interval through \(2R\) costs at most \(14^d\) by the preceding argument since \(b\le7\). For \(x\in[R,2R]\) the extra factor costs at most \(2^{-10d}\). Hence \(|Q(x)|\le(14(2/3)^{10})^dS<S\). Use the maximizing angle \(\theta_*\in[0,\pi/2]\) in \(x=R(1-\cos\theta)\). With \(h=.002\), throughout
\(I=[\theta_*+h/d,\theta_*+2h/d]\)
the derivative bound gives \(|Q|\ge S/2\). This one-sided interval also works when \(\theta_*=0\).

**Enough samples near that maximum.** Put \(t=\theta_*+h/d\). For angles in \(I\) we have \(t\le\theta\le2t,\ \theta<2\), so \(1-\cos\theta\asymp t^2,\ \sin\theta\asymp t\), uniformly. The real parameter of an ideal sample is
\[
 j(\theta)=Bd(1-\cos\theta)^{-1/p}.
\]
Its derivative in absolute value is comparable to \(Bd\,t^{-1-2/p}\). The middle half of \(I\) thus contains in its image at least \(cB t^{-1-2/p}\) integers, for a fixed \(c>0\) and all sufficiently large fixed \(B\). The possible loss of one from rounding is absorbed uniformly because \(t<2\). For each such integer the location error in \(x\) costs at most
\[
 K j^{-p-1}\le C R t^{2+2/p}/(Bd).
\]
The margin to both endpoints in physical \(x\) is at least \(c'Rt h/d\) by the lower sine bound. Choose \(B\) once so that every indicated actual sample is in \(I\). All relevant indices are large since \(j\gg Bd\). Repeated values contribute separately to the sum.

At these samples \(|P(1+x)|\ge|Q(x)|\ge S/2\) and \(x\gg R t^2\). It follows that
\[
 \mathcal E(P)\gg S^2R^2 t^{3-2/p}
 \gg S^2R^2 d^{-\max(3-2/p,0)} .
\]
The constants may depend on the fixed choice of \(B\). Taking \(\eta=10^{-4}R\log^2(d+1)/d^2\) gives
\[
 \eta^2|P(1-\eta)|^2\le
 \eta^2 |Q(-\eta)|^2\le \eta^2 S^2(d+1)^{.32}=o(\mathcal E(P))
\]
uniformly for nonzero \(P\) of degree at most \(d\), since \(22\sqrt{.0002}<.32\) and the exponent in the lower bound is at most three. Hence \(1-\eta\) is feasible and \(1-L_d\ge\eta\), as required.

## 3. Applicability and numerical check

For the physical input take the initial collar, the primitive identity of [Section 754](../paper/Chord127.tex) and the jump in [Section 751](../paper/Collar127.tex). At a fixed outer radius inside the collar the trace has finite mean. The outer term times \(m+1\) is exponentially small. Integration by parts of the cut term with \(G'=u^{10}q(u)\) gives the same conclusion for the endpoint contribution. Using \(q(u)=q(0)+O(u)\) uniformly on a fixed short interval, the two beta integrals on \(u\ge0\) give
\[
 d_m=\frac{10!\,q(0)}{b(m)_{11}}+O(m^{-12})
\]
on a fixed parity. Extending the leading integral to infinity costs exponentially little by splitting off half the denominator power. Thus the original interleaved residual in Section 776 has the required subsequence with \(p=11\) and leading constant \(10!q(0)/(2^{11}bc)>0\). The same holds after deleting any finite prefix. No effective size of the big-O constants follows from local positivity alone. None of these arguments decides whether an early unverified entry is negative.

**Model check.** [The interval program](../computations/ratecheck128.py) uses the infinite sample \(a_i=i^{-11}\) with zero, one or two extra entries equal to \(-1/2\). In coordinates \(x=v-1\) the moments are \(\zeta(11(j+2))+r(-1/2)^{j+2}\). The Gram matrix is positive definite by infinite support. At \(z=1-t\le\lambda\) feasibility is equivalent to
\[
 t^2 u_d(-t)^{\mathsf T}H^{-1}u_d(-t)\le1,
\]
with \(H\) now the shifted Gram. This follows by Cauchy–Schwarz and equality at the inverse applied to the vector. The expression increases strictly in \(t\) on that ray. To see it, diagonalize the kernel by orthonormal polynomials. The evaluation norm squared is their sum of squares. Every positive-degree orthogonal polynomial has all its roots in the support interval by orthogonality. For a root \(\rho\), divide by \(x-\rho\) and test orthogonality against the conjugate quotient. This represents \(\rho\) as a weighted average of support points. Thus every absolute value increases weakly to the left of the support, with a nonzero constant contribution. This justifies bisection even near the isolated atom.

The exact infinite models at degrees \(1,2,3,4,6,8,10,12\) passed 24 interval tests. At degree 12 the lower errors for zero, one and two added atoms are approximately \(2.433\cdot10^{-13},1.171\cdot10^{-211},8.380\cdot10^{-94}\), respectively. The scale of the difference shows why assuming a simple minimum is substantive. These examples concern conditioning of the mathematically exact tests. In particular the extremely small errors require very high precision in the input moments.
