# Why a single lag must reverse order

We use the half-line model of the article. The observations are \(y_j=f(j)+e_j\), \(j\ge0\), with \(|e_j|\le A\) and \(\operatorname{Lip}(f')\le1\). For a normalized density \(p\) write \(I(f)=\int_0^\infty fp\). Let \(V(D)\) denote the supremum of \(I(g)\) with the same derivative constraint and all samples in \([-D,0]\). Set \(D=2A\). The best worst-case error is \(A+V(D)\), allowing every map from the full history to a real number.

**Theorem 1.** Put
\[
 Z=25000001000,\qquad p(t)=\frac{e^{-t/1000}+10^{12}e^{-40t}}{Z},
 \qquad P=\frac{1.0001}{Z},\qquad d_0=3\cdot10^{-7}.
\]
For \(0\le D<d\le d_0\) let \(y=-(d-D)\mathbf e_2\), with indices starting at zero. Every rule \(R\) of worst-case error at most \(A+V(D)+\epsilon\) satisfies
\[
 R(y)-R(-y)\ \ge\ 2\left((d-D)P/4-\epsilon\right).
\]
Thus every exact minimax rule strictly decreases between these two ordered histories. In particular every linear rule with that error guarantee satisfies
\[
 \beta_2\le -P/4+\frac{\epsilon}{d-D}.
\]
The two histories are the same for all rules. Also \(V(d)-V(D)\ge(d-D)P/4\), and \(V(d_0)-V(0)>2.99\cdot10^{-18}\). The small constants in this example allow an especially short proof. Section 2 gives larger separations. Section 3 shows that minimax tap rules actually exist on the natural data space.

## Finite records with a wider strip at one knot

Take any integer \(N\ge4\). Use the actual density restricted to \([0,N]\), without renormalizing. Put \(w_2=d\) and \(w_j=D\) at all other knots. Let \(x_j=K(j)\), with \(x_0=x_N=0\) and cell curvature \(K''=p\). The taps \(\beta_j\) are the hat masses plus \(2x_j-x_{j-1}-x_{j+1}\) in the interior, with the usual one-sided formulas at the endpoints. Minimize
\[
 J_w(x)=\int_0^N|K|+\sum_{j=0}^N w_j(-\beta_j)_+.
\]
The same finite proof works at any widths \(0\le w_j\le d_0\). The objective is coercive by the cell chord bound. For the stationarity test write \(w_j(-\beta_j)_+=(-w_j\beta_j)_+\) and scale each row of the tap variation matrix by \(w_j\). Compact convex separation, as in the clipping supplement, produces samples \(z_j\in[-w_j,0]\) satisfying
\[
 \beta_j z_j=w_j(-\beta_j)_+,\qquad
 B_{j-1}+A_j=z_{j-1}+z_{j+1}-2z_j
\]
with the second equation at interior knots. Here \(A_j,B_j\) are the integrals of the kernel sign on cell \(j\) against \(1-t,t\) in local coordinates. Equivalently use multipliers in \([-1,0]\) for the scaled rows, then multiply each multiplier by \(w_j\). This also covers zero widths. Integrating the kernel sign twice gives matching cell derivatives by the balance equation, and the objective equals the integral of this signal against \(p\).

We spell out which contact arguments survive the change of widths. If \(z_j<0\) then \(\beta_j\le0\). At \(x_j\ge0\) this would force a nonpositive contribution from one of the adjacent half hats. In that direction the kernel increases to a positive neighboring height with positive sign throughout the open cell, by convexity. Balance forces the next sample to be negative. The half-hat contribution from the cell just crossed is now strictly positive, so the same argument continues until it contradicts the zero endpoint height. Thus \(x_j\ge0\) implies \(z_j=0\). The last two samples vanish. Indeed if \(z_{N-1}<0\), then \(x_{N-1}<0\), the last cell is negative and balance forces \(z_{N-2}<0\). The last two cells would then give a sum of \(-1\), impossible since \(2d_0<1\).

We use the one-sided height bound of the clipping supplement. If \(p\le P\) on the tail from \(j\), then
\[
 |x_l|\le\max(|x_j|,P/4)\quad(l\ge j),\qquad
 B_{j-1}>0\ \Longrightarrow\ x_j\le P/4
\]
at an interior starting knot. For the maximum argument a strict negative excess in magnitude forces a sign sum at most \(-1/2<-2d_0\), and a positive excess forces a strictly positive sum at a zero sample. The one-sided conclusion uses just the right cell at the starting knot and \(B_{j-1}>0\).

## Four cells give a uniform contradiction

Only three density estimates enter. We need \(p\le P\) from 1 onward, \(p\ge0.96P\) on \([3,4]\), and \(K(1-10^{-7})<0\) whenever \(x_1\le2P\). The first two follow from \(e^{-40}\le10^{-16}\) and \(e^{-0.004}\ge1-0.004\). On \([0,1/80]\), \(p\ge4\cdot10^{11}P\). Thus \(\int_0^{1/80}tp(t)\,dt>2\cdot10^7P\). At \(T=1-10^{-7}\) the subtracted Green integral includes \((1-T)\int_0^{1/80}tp(t)\,dt\), proving the last estimate.

Suppose \(\beta_2\ge -P/4\). We must have \(x_1\le2P\). Otherwise \(x_2>P/4\) is impossible since the chord lower bound gives \(B_1>0\), contradicting the one-sided conclusion. So \(x_2\le P/4\) and the tail bound gives \(2x_2-x_3\le3P/4\). Adding the hat mass at 2, at most \(P\), gives the contradiction.

The following estimate controls how rapidly a sign imbalance can change across a cell. For \(0\le a\le1\),
\[
 |(1-a)B_j-a A_j|\le\int_0^1|t-a|\,dt=(a^2+(1-a)^2)/2 .
\]
The balances have absolute right sides at most \(2d_0\).

* On cell 0 the sign is negative up to \(T\) by strict convexity. Thus \(B_0\le1/2-T^2\le-0.4999998\), so \(A_1\ge0.4999992\).
* On cell 1 the sign estimate at \(a=.999\) gives \(B_1\ge.498\). Also \(x_2\ge-.003P\), since otherwise the chord is negative on the last .001 of the cell and \(A_1\le.5-.001^2\).
* On cell 2 we get \(A_2\le-.4979\). The sign estimate at \(a=.95\) gives \(B_2\le-.40\). If \(x_3>.026P\), the lower chord estimate divided by \(P\) is at least \(-.003(1-t)+.026t-t(1-t)/2\), positive on the last .05. That gives \(A_2\ge-.5+.05^2\), impossible. Thus \(x_3\le.026P\).
* On cell 3, \(A_3\ge.399\). We have \(x_4\le P/4\), since any violation would force \(x_3<0\) and \(x_4\le-x_3\) by the tail bound, giving \(A_3\le-1/4\). The upper chord estimate divided by \(P\) is now \(.026(1-t)+t/4-.96t(1-t)/2\). It is negative on \([.15,.26]\), so \(A_3\le.3251\), a contradiction even when \(N=4\).

Thus \(\beta_2<-P/4\). In particular \(z_2=-d\).

## The fixed pair of observations

Repricing the weighted minimizer at uniform \(D\) lowers its cost by at least \((d-D)P/4\). Hence the weighted optimal signal has finite integral at least \(C_D(p;N)+(d-D)P/4\). Uniform width \(d\) permits that signal too, proving the finite slope inequality. Extend by odd reflections of the last zero-to-zero cell. The extended signal \(g_N\) has
\[
 I(g_N)\ge C_D(p;N)+(d-D)P/4-\frac18\int_N^\infty p.
\]
Its samples are in \([-D,0]\) away from 2, and exactly \(-d\) at 2. Thus the opposite signals \(\pm(A+g_N)\) admit the noisy observations \(y,-y\), respectively. Their targets are \(\pm(A+I(g_N))\). Subtract the two error bounds and let \(N\to\infty\), using the finite exhaustion theorem. The observations and estimated outputs are independent of \(N\), so no continuity of the rule or limiting optimizing signal is required. The linear conclusion follows by evaluating at these two impulses. This proves Theorem 1.

The Lean package proves this example in HalfLine and Impulse, including the nonuniform finite minimization in Weighted, Spatial, SpatialForce and LagTwo. The argument through uniform widths alone would bound total negative mass without locating the tap.
