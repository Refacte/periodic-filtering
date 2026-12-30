# Half-line clipping within 1/40000

Assume a continuous, convex, nonincreasing density that is strictly positive on the open interval. On the finite integer record \([0,N]\), every depressed sample \(z_i=-d\) of an optimal witness with \(i+7\le N\) satisfies
\[
 d<.0007 .
\]
Consequently for any such integrable density on the half-line,
\[
 V_D=V_{\min(D,.0007)}\qquad(D\ge0).
\]
In particular the least universal width on the half-line for positive exponential mixtures lies in
\[
 \left(\frac{27}{40000},\frac{28}{40000}\right]
\]
by the complementary lower example proved below. There is a least such width. For positive \(c<d\), scaling a width-\(d\) witness gives \((c/d)V_d\le V_c\le V_d\), hence continuity at every positive width. The set of universal cutoffs is therefore closed away from zero. The same bracketing holds with any prescribed pair of strictly positive pole masses, and also for the larger class of convex decreasing densities. This proof does not give the same upper bound in a terminal taper, whose curvature need not be nonnegative.

**Proof overview.** A large depression forces the kernel to the right of the depression to have an unusually large positive height. Convexity of the density limits the size of a subsequent drop in density. The next two heights then demand inconsistent lengths for the positive arcs. We first give bounds for the far side of this comparison.

## Upper bounds on terminal lengths

Use the sign integral and arc notation of SixCells.md, including \(h(x)=2x-x^2\). Here the sample bound \(-.0017<z_i\le0\) is available at **all** widths by Monotone.md. Recall that every terminal positive length is less than .312. The following additional rules apply on cell \(j\), with \(j+3\le N\). Each row gives an upper bound \(G\) on the terminal length provided \(p(j+3)/p(j+1)\ge R\) and the terminal length two cells later is at most \(C\).

| \(G\) | \(F\) | \(U\) | \(R\) | \(C\) |
|---:|---:|---:|---:|---:|
| .280 | .151 | .307 | .60 | .312 |
| .270 | .187 | .317 | .82 | .312 |
| .265 | .204 | .322 | .95 | .312 |
| .260 | .220 | .328 | .95 | .265 |

To verify this, suppose the first terminal length is \(e\ge G\), and write \(u,f\) for the next initial and terminal lengths. The negative-next-height exclusion in SixCells.md applies as soon as \(h(G)+h(.7)>1\). Thus \(x_{j+2}\ge0\). The two-cell inequality
\[
 h(e)+f^2\le(1-f-e)/(1-f+e)
\]
and \((1-u)^2\ge h(e)\) imply \(f<F,\ u<U\). As before, the following initial length \(r\) satisfies
\[
 r\ge 1-\sqrt{u^2+h(F)+.0017+C^2},\qquad
 R\,r(1-C)\le F(1-u).
\]
These are inconsistent, since
\[
 R(1-C)(1-\sqrt{u^2+h(F)+.0017+C^2})-F(1-u)
\]
is concave and positive at 0 and \(U\). All scalar tests here and below use rational bounds in convextail.py.

## Comparing three successive interpolants

Suppose \(d\ge .0007\). Put \(s=i+1\), \(q=p(s)>0\), and use central arc lengths \(a,b\) as in Monotone.md. Thus \(a<1-\sqrt d\) and \(b>\sqrt{2\sqrt d+d}>.23\). In particular \(s+6\le N\) and
\[
 u=b(2-a)>.237675,\qquad h(b)+d>.410183,\qquad 2-a+b>1.258.
\]
We have \(x_{s+1}\ge0\). In the corresponding exclusion in Monotone.md the step \(w<1/2\) only requires \((1-b)^2<3/4\), which holds here. Also \(x_s>0\). Write \(t,e\) for the initial and terminal positive lengths on cell \(s\), and \(r,g\) for those on cell \(s+1\). Stationarity and \(z_s=z_{s+1}=0\) give
\[
 (1-t)^2=h(b)+d+e^2,\qquad
 (1-r)^2=t^2+h(e)+g^2-z_{s+2}.
\]
For any valid bound \(g\le C\) from .260 through .312, \(g^2-z_{s+2}\le C^2\). Indeed \(g>0\) implies \(z_{s+2}=0\), and otherwise the bound follows from \(.0017<C^2\).

Set \(\ell=1-p(s+1)/q\). By convexity the secant \(q(1-\ell v)\) majorizes \(p(s+v)\) on \(0\le v\le1\) and minorizes it on either side. The cubic of that prescribed second derivative with zeros at \(v_1,v_2\) is
\[
 \frac q2(v-v_1)(v-v_2)\left(1-\ell\frac{v+v_1+v_2}{3}\right).
\]
Whenever the kernel minus the cubic is convex and vanishes at those two points, it is nonnegative outside them. For a concave difference the reverse comparison holds.

On the central interval use \(v_1=a-2,v_2=-b\). The kernel derivative jumps upwards or stays continuous at \(i\), so the difference is convex. On cell \(s\) use \(v_1=t,v_2=1-e\), including the endpoint when \(e=0\). Here the difference is concave. Evaluation at \(s\) and at \(s+1\) yields
\[
 u\left(1+\ell\frac{2-a+b}{3}\right)
 \le\frac{2x_s}{q}
 \le t(1-e)\left(1-\ell\frac{1+t-e}{3}\right), \tag{1}
\]
\[
 \frac{2x_{s+1}}{q}\le e(1-t)\left(1-\ell\frac{2+t-e}{3}\right). \tag{2}
\]
On cell \(s+1\), when \(r>0\), take \(v_1=1+r,v_2=2-g\). The difference is convex, so evaluation at \(s+1\) gives
\[
 \frac{2x_{s+1}}{q}\ge r(1-g)\left(1-\ell\frac{4+r-g}{3}\right)
 \ge r(1-g)(1-5\ell/3). \tag{3}
\]
This remains valid if \(x_{s+2}<0\), when \(g=0\). In that case the difference vanishes at the first point and is negative at the second, so it is nonnegative to their left. For \(r=0\) the last bound holds by \(x_{s+1}\ge0\).

## The last scalar comparison

We give the whole subdivision so that the numerical part is reproducible with just square-root inequalities. On a candidate interval \(l\le e\le v\), use
\[
 m=\frac{.237675}{1-l},\quad T=1-\sqrt{.410183+l^2},\quad A=m/T,\quad
 L=\frac{3(1-A)}{1+m-v+1.258 A}.
\]
By (1) and stationarity, \(m<t<T\). In particular \(e\ge .2445\) is impossible, since the lower bound exceeds the upper one at \(l=.2445\). For the remaining intervals, dividing (1) by \(t(1-e)\) gives \(\ell\le L\), because \(u/[t(1-e)]>A\). The following rows specify the upper bound \(J\) verified for \(L\) on each pair of consecutive subdivision points, and the resulting bound \(C\) for \(g\).

| \(J\) | \(C\) | Subdivision points |
|---:|---:|---|
| .52 | .312 | 0, .05, .10, .13, .15, .17, .18, .19, .195, .20, .2025, .205 |
| .13 | .280 | .205, .215, .22, .225 |
| .07 | .270 | .225, .23, .234, .236, .237, .238 |
| .02 | .260 | .238, .24, .242, .243, .244, .2445 |

To justify the last three bounds \(C\), for \(k=4,6\) the secant and monotonicity of the slopes of \(p\) give, whenever \(1-kJ>0\),
\[
 \frac{p(s+k)}{p(s+k-2)}
 \ge \frac{1-kJ}{1-(k-2)J}.
\]
Indeed \(p(s+k-2)\ge q(1-(k-2)J)\) and the next two steps lose at most \(2qJ\). For \(J=.13,.07\) use \(k=4\) and the first two terminal rules on cell \(s+1\). For \(J=.02\) both ratios exceed .95. Apply the third terminal rule on cell \(s+3\), then the last rule on cell \(s+1\).

Finally, (2) and (3) would require
\[
 \frac{1-5L/3}{1-(2+m-v)L/3}
 \left(1-\sqrt{T^2+h(v)+C^2}\right)(1-C)
 \le v(1-m). \tag{4}
\]
In fact \(r\) is at least the parenthesized factor by stationarity, and that factor is positive in all the cases. The quotient decreases with \(L\) on this range. The denominator stays positive and we used \(2+t-e\ge 2+m-v\). For every one of the 24 subintervals the left side exceeds the right by more than .0002. The script rounds square roots outward by integer squaring at denominator \(10^{10}\). For \(T\) it takes the lower square root enclosure to increase \(T\), which decreases \(A\) and increases \(L\). For the last radical it takes the upper enclosure. These choices weaken the strict contradiction.

This proves the finite assertion. For the half-line, restrict a width-\(D\) maximizer on \([0,N+7]\) to the first \(N\) cells. It is feasible there at \(d'=\min(D,.0007)\), and its tail contributes at most one eighth of the omitted mass by the interpolation bound. Hence
\[
 C_D(p;N+7)\le C_{d'}(p;N)+\tfrac18\int_N^\infty p.
\]
Exhaustion and nesting prove equality. This argument does not require convergence of individual optimizing signals.

## A complementary lower bound at 27/40000

We use the same finite proof and normalization as in SixCells.md. Let \(N\ge10\) and require the density to coincide up to 10 with \(p(x)=e^{-\varepsilon x}+A e^{-\lambda x}\). The remainder need only be continuous, nonincreasing and positive in the open interval. For the explicit bank
\[
 \varepsilon=10^{-9},\qquad \lambda=30,\qquad A=3\cdot10^{10}
\]
the masses are equal, and \(Z=2\cdot10^9\). Take \(D=.000675\), \(c=.001\). We show that every minimizing filter at every width \(0\le W\le D\) has \(\beta_2<-c\) before normalization. Thus the normalized half-line gap \(V_D-V_0\) exceeds \(3.375\cdot10^{-16}\). The point is the strict lower bound for clipping. For a larger price gap at shorter widths see the first rows of SixCells.md.

Use the constants \(R,P,m,\delta,\alpha,b\) of the spike argument in SixCells.md, where \(b\) is now the bound \(\sqrt{h(\alpha)+2D}\) on the last positive length in cell 2. The explicit bank satisfies
\[
 R,P<1.0001,\quad m>.99999,\quad
 1-10\varepsilon>.999P,\quad
 (1+.9\lambda)e^{-.9\lambda}<.005,\quad
 \delta<10^{-7}.
\]
In particular \(\alpha<.025985\), \(b<.22945\). The terminal bounds above give \(e<.260\) in cell 3 and \(g<.260\) in cell 5. For each use the .265 rule two cells later, then the .260 rule, since \(p(v)/p(u)>.999\) for \(2\le u\le v\le10\).

Suppose \(\beta_2\ge-c\). The proof in SixCells.md through the estimate for \(B_2\) gives
\[
 B_2\le-1/2+h(b),\qquad x_1\le R+c+2x_2-x_3 .
\]
Write \(t,e\) for the initial and terminal lengths in cell 3. Stationarity implies
\[
 (1-t)^2\le h(b)+D+.260^2 .
\]
For \(e>0\) this follows since \(z_4=0\) and we have the sharper \(h(b)+D+e^2\). For \(e=0\) the bound \(h(b)+2D\) suffices. Thus \(t>.311\) and \(x_3>0\).

We first show \(2x_3<U=.2355\). If \(2x_3\ge U\), keep the term \(-x_3\) when estimating the negative part of \(x_2\) in SixCells.md. This gives
\[
 (-x_2)_+\le y=\frac{\alpha}{1+\alpha}
 (R+c-U/2-(1-\alpha)m/2),\qquad
 2x_3\le b\left(P+\frac{2y}{1-b}\right)<U ,
\]
a contradiction. As \(2x_3\ge m t(1-e)\), this also implies \(t<.319\). Furthermore \(e>.251\), since otherwise
\[
 2x_3\ge m(1-.251)\left(1-\sqrt{h(b)+D+.251^2}\right)>U .
\]
For \(e=0\) we used \(D<.251^2\) in the last estimate.

Let \(u,f\) be the lengths on cell 4. The negative-next-height exclusion applies with \(e>.251\), since \(h(.251)+h(.7)>1\). We have \(x_5\ge0\),
\[
 u(1-f)\ge e(1-t),\qquad (1-u)^2\ge t^2+h(e)+f^2 .
\]
In particular \(.17<u<.27\). If \(f\ge .244\), let \(L=.251/(1-.244)\). Then \(u\ge L(1-t)\), so
\[
 h(.251)+.244^2\le(1-L+Lt)^2-t^2
 \le(1-L+.311L)^2-.311^2<h(.251)+.244^2 .
\]
The quadratic decreases to the right of its vertex \(L/(1+L)<.311\). Thus \(f<.244\). If \(r,g\) are the lengths on cell 5, the comparison at knot 5 gives
\[
 r\ge 1-\sqrt{u^2+h(.244)+.0017+.260^2},
 \qquad .999(1-.260)r\le .244(1-u).
\]
These are inconsistent by the same concavity test at \(u=.17,.27\). This proves the strict tap estimate.

The exact checks for the lower example appear at the end of convextail.py. All required scalar bounds on the parameters are strict. For arbitrary fixed fast mass \(\theta\in(0,1)\), let \(A=\lambda^3,\ \varepsilon=(1-\theta)/(\theta\lambda^2)\) and take \(\lambda\) sufficiently large. The same bounds hold since \(R,P,m\to1\) and \(\delta\to0\). As in SixCells.md, openness permits slightly increasing both \(c\) and \(D\) independently of the record length. Repricing and exhaustion give the claimed strict lower bound even on the half-line. The argument applies equally to the nonuniform widths of Section 2, so the same fixed-pair conclusion holds with \(d_0=.000675\) and \(c/Z\) in place of \(P/4\) for the explicit example. The finite lower examples also apply to the tapered prefixes for every \(k\ge3\), since \(4k\ge10\).
