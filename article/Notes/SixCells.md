# A quantitative six-cell test for a negative tap

Let \(p\) be continuous, nonincreasing and strictly positive inside a finite interval \([0,N]\), with integer knots and \(N\ge6\). As in Monotone.md let \(K\) be a minimizing kernel, \(x_j=K(j)\), \(\beta_j\) its taps and \(z_j\) the samples of a paired maximizing signal. The theorem below works for **every** minimizing kernel. In fact any such kernel can be paired with a maximizing signal. Equality in the finite duality bound forces every tap to attain its sample-box maximum and the signal curvature to equal the kernel sign almost everywhere. All arguments use the unnormalized density unless explicitly divided by \(Z\).

In this section and Section 4, \(A\) denotes the fast amplitude, independently of the noise notation elsewhere. For each row of the table, take
\[
 p(x)=e^{-\varepsilon x}+A e^{-\lambda x},\qquad Z=1/\varepsilon+A/\lambda.
\]
Uniformly in every width \(0\le W\le D\), one has \(\beta_2<-c\). Thus the normalized density \(p/Z\) satisfies
\[
 C_W-C_V>\frac cZ(W-V)\quad(0\le V<W\le D).
\]
The same strict slope estimate holds for the half-line values \(V_W-V_V\) using exhaustion. For the finite assertion one may change the density after 6 in any manner retaining the stated hypotheses. In particular the assertion applies to the article's tapered prefixes of length \(5k\) for every \(k\ge2\).

| \(\varepsilon\) | \(\lambda\) | \(A\) | \(D\) | \(c\) | Gap \(V_D-V_0\) exceeds |
|---:|---:|---:|---:|---:|---:|
| .001 | 12 | 4000000 | .0003 | 1.4 | \(1.25\cdot10^{-9}\) |
| .001 | 13 | 6000000 | .0004 | .95 | \(8\cdot10^{-10}\) |
| .001 | 14 | 12000000 | .0005 | .5 | \(2.9\cdot10^{-10}\) |
| \(10^{-8}\) | 25 | 2500000000 | .0006 | .05 | \(1.5\cdot10^{-13}\) |
| .001 | 40 | \(10^{12}\) | .0006 | .02 | \(4.7\cdot10^{-16}\) |

Row four has equal pole masses. More generally, with any prescribed fast-pole mass \(0<\theta<1\), take \(A=\lambda^3\) and \(\varepsilon=(1-\theta)/(\theta\lambda^2)\). The same slope estimate holds with \(D=.0006\), \(c=.05\) for all sufficiently large \(\lambda\). The normalized slope bound can tend to zero in this family.

To see the consequence of \(\beta_2<-c\), reprice the minimizer at \(W\) using width \(V\). The cost decreases by the width difference times total negative tap mass, strictly more than \(c(W-V)\). The optimum at \(V\) is no greater than this repriced cost. Scaling the density scales values and taps alike. Every scalar test used for \(c\) below is strict, so it also holds at a slightly larger \(c'\) independently of \(N\). Exhaustion first gives the weak inequality with \(c'\), implying the strict one stated for \(c\). The same openness in \(D\) shows that the universal clipping threshold is **strictly greater** than .0006 in the half-line and tapered classes. No claim of optimality is made.

The estimate on the tap holds also for arbitrary nonuniform widths between zero and \(D\). To check isolation, use the scaled stationarity equations of Section 1. In a block of two or more consecutive depressed samples every knot has an adjacent cell with two negative heights. Its sign contribution is \(-1/2\), so the samples are discretely concave throughout the block, impossible between two zero samples. At a singleton the sign sum is strictly positive. Thus both neighboring heights must be strictly positive and in particular the first two and last two samples are zero. The tail argument needs only the bound on the second differences, here \(2D<1/8\). In the proof below replace the uniform sample box by \([-D,0]\) as an outer bound. Only the repricing step uses the actual individual widths.

It follows that Theorem 1 holds for these rows with \(P/4\) replaced by \(c/Z\) and \(d_0\) by the tabulated \(D\). Here the noise width in Theorem 1 can be any smaller width. Indeed increase only the width at 2, then apply the same reflection and limit to the fixed observations. Strict slack permits even a slightly larger coefficient. In particular row one forces a negative coefficient for every linear optimizer at any noise radius below .00015, and at zero noise gives a loss greater than \(1.25\cdot10^{-9}\) for every rule increasing weakly in coordinate two. These larger constants and the argument in Section 4 are written proofs with rational checks.

## Terminal positive lengths

Use \(A_j,B_j\) for the left and right sign integrals, respectively. The identity at an interior knot is \(B_{j-1}+A_j=z_{j-1}+z_{j+1}-2z_j\). We use the established facts \(x_j\ge0\Rightarrow z_j=0\), \(z_0=z_1=0\), and the tail maximum estimate of Monotone.md. In particular \(B_{j-1}>0,\ x_j>p(j)/4\) is impossible at an interior knot.

Each cell contains a negative point. Otherwise \(A_j=B_j=1/2\). If \(x_{j+1}>0\), stationarity there would give \(A_{j+1}\le-1/2\) despite strict positivity near its left endpoint. If \(x_{j+1}\le0\) and the cell is nonnegative, it ends at zero and starts at a strictly positive \(x_j\). Then stationarity at \(j\) forces \(B_{j-1}\le-1/2\) despite strict positivity near the right endpoint of that cell. If both endpoint heights are zero, strict convexity rules out nonnegativity.

Let \(h(t)=2t-t^2\). On a cell whose initial and terminal positive lengths are \(t,e\), taking zero for an absent arc, the sign integral formulas are
\[
 A_j=-1/2+h(t)+e^2,\qquad B_j=-1/2+t^2+h(e).
\]
For \(x_{j+1}>0\) one has \(2x_{j+1}\ge p(j+1)e(1-t)\). If \(t>0\), subtract the quadratic of curvature \(p(j+1)\) through the roots \(t,1-e\). The remainder is convex, zero at the roots, and nonnegative to their right. With \(t=0\), the same bound follows at the crossing \(1-e\) from the Green lower bound and \(x_j\le0\). Likewise \(2x_j\ge p(j+1)t(1-e)\) when \(x_j>0\). The reverse inequalities with \(p(j)\) hold when **both** endpoint heights are nonnegative, since in that case even a missing positive arc corresponds to a root at the endpoint.

We claim \(e<.312\) on every cell and \(e<.265\) on cell 3 when \(p(6)\ge .99p(4)\) and \(W\le.0017\).

Suppose \(e\ge .265\). Thus \(x_{j+1}>0\). Write \(u,f\) for the positive lengths on the next cell. If \(x_{j+2}<0\), then \(f=0\) and \(h(e)+h(u)\le1\) by stationarity at \(j+1\). Hence \(u<.7\). Both neighbors of the negative height have zero samples, since either neighbor being depressed would force this height to be strictly positive by the isolated-depression result. Stationarity at \(j+2\) forces a terminal arc on cell \(j+2\) of length \(g\) with \(g^2\ge1-u^2>1/2\). That gives \(B_{j+2}>0\) and \(x_{j+3}>p(j+3)/4\), impossible since the height is positive and hence interior.

Thus \(x_{j+2}\ge0\). Curvature comparison at \(j+1\) and stationarity give
\[
 e(1-t)\le u(1-f),\qquad t^2+h(e)+h(u)+f^2\le1.
\]
Put \(L=e/(1-f)>0\). Since \(1-u>t\) by the second inequality, \(L<1\). The first inequality gives
\[
 h(e)+f^2\le (1-u)^2-t^2
 \le (1-L+Lt)^2-t^2
 =\frac{1-L}{1+L}-(1-L^2)\left(t-\frac L{1+L}\right)^2 .
\]
Thus \(h(e)\le(1-e)/(1+e)\), which implies \(e<.312\). With \(e\ge.265\), the same comparison gives \(f<.204\), because \(h(e)+f^2\) increases and \((1-f-e)/(1-f+e)\) decreases in both arguments. Also \(u<.322\) by \((1-u)^2\ge h(e)\).

Now take \(j=3\). Write \(r,g\) for the positive lengths on cell 5. We have \(g<.312\) by the universal estimate, including \(g=0\) at \(N=6\). Since \(z_4=z_5=0\), stationarity at 5 gives
\[
 (1-r)^2\le u^2+h(f)+.0017+g^2 .
\]
This gives \(r>0\), so the earlier curvature comparisons imply
\[
 .99\,r(1-g)\le 2x_5/p(4)\le f(1-u).
\]
However
\[
 .99(1-.312)\left(1-\sqrt{u^2+h(.204)+.0017+.312^2}\right)-.204(1-u)>0
\]
for \(0\le u\le .322\). The left side is concave and positive at both endpoints. Equivalently, the curvature comparison would imply \(r\le .3(1-u)\), giving \((1-r)^2\ge(.7+.3u)^2\ge .49+u^2\), impossible since \(h(.204)+.0017+.312^2<.49\). This proves the second claim. The scalar comparisons for the terminal lengths are also formalized in SixArcs.lean under the stated inequalities on the arc lengths.

## Contradiction under a lower bound on the tap

Assume \(0\le W\le D<.0017\). Set
\[
 R=1+A e^{-\lambda}/\lambda^2,\qquad P=1+A e^{-2\lambda},\qquad m=1-4\varepsilon .
\]
The density on cells 2 through 5 is at most \(P\), and the density on cells 1 through 3 is at least \(m>0\). We check \(1-6\varepsilon>.99P\), ensuring \(p(6)>.99p(4)\). The hat mass at knot 2 is at most \(R\), by integrating the fast exponential against the two half hats, which gives \(A e^{-\lambda}(1-e^{-\lambda})^2/\lambda^2\). In particular \(M_1=\int_0^1 v p(1+v)\,dv\le R\).

Suppose \(\beta_2\ge-c\). Then
\[
 x_1\le R+c+2x_2-x_3,\qquad x_1\le R+P/4+c.
\]
For the second inequality, if \(x_2\ge0\), a negative point in cell 1 implies \(x_1\le M_1\) by the Green bound \(G(t,v)\le(1-t)v\). Otherwise the tail maximum from 2 gives \(-x_3\le\max(-x_2,P/4)\).

Define
\[
 \delta=\frac{(R+P/4+c)\lambda^2}{.995 A},\qquad
 \alpha=\sqrt{D+2\delta},\qquad b=\sqrt{h(\alpha)+2D}.
\]
We check \(\delta<.1,\ \alpha<1,\ b<1/4\), and \((1+.9\lambda)e^{-.9\lambda}<.005\). At \(T=1-\delta\), the Green contribution from the fast term alone on \([0,.9]\) is
\[
 \delta\int_0^{.9}v A e^{-\lambda v}\,dv > \delta \frac{.995 A}{\lambda^2}
 =R+P/4+c .
\]
Hence \(K(T)<0\). Since \(x_0=0\), strict convexity gives \(B_0\le-1/2+2\delta\).

At 1 we have \(A_1=z_2-B_0\ge1/2-\alpha^2\). If the negative interval on cell 1 has length \(l\), its deficit in \(A_1\) is at least \(l^2\) and its deficit in \(B_1\) at most \(h(l)\), by moving it to the right endpoint. Hence \(l\le\alpha\) and
\[
 B_1\ge1/2-h(\alpha),\qquad A_2\le-1/2+b^2 .
\]
Let \(v,w\) be the positive lengths on cell 2. Then \(h(v)+w^2\le b^2\) implies \(w\le b\) and
\[
 B_2=-1/2+v^2+h(w)\le-1/2+h(b),
\]
since \(v^2\le b^2-w^2\le h(b)-h(w)\) for \(w\le b<1/4\).

On cell 3, \(A_3\ge1/2-h(b)-2D>0\). Its terminal length \(e\) is less than \(.265\), and its initial length \(t\) satisfies
\[
 t\ge1-\sqrt{h(b)+2D+.265^2}>0 .
\]
Consequently \(x_3>0\) and
\[
 2x_3\ge m t(1-e)>
 m(1-.265)\left(1-\sqrt{h(b)+2D+.265^2}\right)=:L_3.
\]

If \(x_2<0\), cell 1 starts positive and the negative interval has length \(0<l\le\alpha\). The crossing at \(1-l\) gives \(l x_1+(1-l)x_2\ge m l(1-l)/2\). Combining this with the first inequality on \(x_1\) and \(x_3>0\) gives in either sign case
\[
 (-x_2)_+\le y:=\frac{\alpha}{1+\alpha}
 \left(R+c-\frac{(1-\alpha)m}{2}\right).
\]
The right side is positive and increasing in \(\alpha\). The crossing at \(1-w\) on cell 2 gives \(w x_2+(1-w)x_3\le Pw(1-w)/2\), whence
\[
 2x_3\le b\left(P+\frac{2y}{1-b}\right)=:H_3 .
\]
The strict test \(H_3<L_3\) excludes the assumed tap bound. This proves the result.

## Exact constants

The script sixcell.py checks all scalar inequalities with rational upper bounds for positive square roots and for \(e^{-x}\), using integer square roots and the reciprocal of the positive Taylor sum for \(e^x\) through degree 100. Increasing the bounds for \(R,P,\delta,\alpha,b,y\) can only raise \(H_3\) and lower \(L_3\) in the ranges used. The checked margins \(L_3-H_3\) exceed .0016 in every row. Floating-point conversions are used only for printed diagnostics.

For the prescribed-mass family \(R,P,m\to1\), \(\delta\to0\) and \(1-6\varepsilon\to1\). Every nontrivial upper test is strict at this limit for \(D=.0006,c=.05\). The script checks the limiting gap \(L_3-H_3>.002\). Continuity gives the asserted eventual bounds. The signal price at the true width and the normalization by the full half-line mass still apply.
