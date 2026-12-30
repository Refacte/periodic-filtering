# The sharp half-line clipping width

Use the reference parameter \(d_c=U^2\) and arcs \(T_n,E_n\) of the constant-curvature problem. Let \(p\) be continuous, positive, nonincreasing, convex and integrable on the half-line. Then
\[
 V(D)=V(\min(D,d_c)),\qquad D\ge0 .
\]
The least universal constant is exactly \(d_c\), even for two exponentials with any fixed positive split of their masses. In fact each maximizing witness obtained by finite exhaustion has every depression strictly shallower than \(d_c\). The upper proof uses convexity only on the raw density. It does not assert this upper bound for a finite terminal taper.

## Contact equations and notation

As in the supplement on negative weights, take paired optimal samples and kernel heights on successively longer integer records. Extract a coordinate limit and a locally \(C^1\) convergent subsequence of signals. The zero-height trial is bounded by one eighth of the mass, by integrating the Green kernel, so the heights are bounded by the chord estimate. Interpolation gives uniform integrable domination of the objectives, and exhaustion identifies the maximizing limit. The argument of Section 5 of that supplement for both signs on every limiting cell uses only positivity, finite contact and balance. Sign moments converge by dominated convergence on each cell. The initial and terminal lengths converge too, since the limiting kernel is strictly convex and takes both signs. A zero endpoint can only have a missing positive arc there. Thus we may use the finite inequalities of Sections 2 and 4 of that supplement in the limit, weakening strict inequalities if needed.

Suppose the sample at \(i\) is \(-d\) with \(d\ge d_c\). Put \(s=i+1\), \(q=p(s)\) and \(h(v)=2v-v^2\). Write \(a,b\) for the lengths of the two inward positive arcs incident to this depression, from the left and right respectively. Then
\[
 a^2+b^2=1+2d,\qquad a<1-\sqrt d,\qquad
 b>\sqrt{2\sqrt d+d}\ge b_* .
\]
For strictness in the second inequality, the balance at \(i-1\) gives
\((1-a)^2\ge d+B_{i-2}+1/2\), where \(B\) is the right sign moment. The last two terms have positive sum since the height at \(i-1\) is positive. Both neighboring heights are positive by isolation and balance. The depressed height is strictly negative, since otherwise the two positive neighbors and the upward derivative jump at the depression preclude negative points on both cells if the middle height is zero. Here the limiting tap is nonpositive by complementary slackness. In particular the two roots are interior.

For \(n\ge0\), let \(t_n,e_n\) denote the initial and terminal positive lengths on cell \(s+n\), with a missing arc of length zero. Write \(z_j\) for the signal samples, \(x_j\) for the heights. The height at \(s+1\) is nonnegative by the negative-next-height exclusion in the nonincreasing proof. That step only needs \((1-b)^2<3/4\), true since \(b>.23\). If the height is zero its sample is zero as well. Indeed a negative sample would have nonpositive height and positive neighbors, with the zero case just excluded. Thus
\[
 (1-t_0)^2=h(b)+d+e_0^2,\qquad
 (1-t_1)^2=t_0^2+h(e_0)+e_1^2-z_{s+2}.
\]
Recall \(z_j\ge-.0017\). For \(e_1\le C\), \(C\ge .27\), we have \(e_1^2-z_{s+2}\le C^2\), since a positive terminal arc implies zero sample.

## Entering the comparison region

Let \(\ell=1-p(s+1)/q\), \(u=(2-a)b\), \(u_*=T_0(1-E_0)=(1+U)b_*\). Then \(u>u_*\), \(h(b)+d>h(b_*)+d_c\). The secant comparison of the preceding supplement gives
\[
 u(1+\ell(2-a+b)/3)
 \le t_0(1-e_0)(1-\ell(1+t_0-e_0)/3). \tag{S}
\]
For clarity, use the cubic with second derivative \(q(1-\ell v)\) in coordinates from \(s\), through the two kernel roots on each region. The difference is convex between the central roots and up to \(s\), including the upward jump. It is concave on the next cell. Evaluating at \(s\) gives (S). The same comparison at \(s+1\), using convexity on the following cell, gives
\[
 t_1(1-e_1)(1-5\ell/3)
 \le e_0(1-t_0)(1-\ell(2+t_0-e_0)/3).
\]
If the far endpoint is negative, use its value below the cubic's zero there and the first crossing, as in Section 4 of the preceding supplement. If \(t_1=0\) the lower bound is automatic.

We claim \(e_0>.234\). The details of a rational subdivision follow. We have \(u>.23621,\ h(b)+d>.40808,\ 2-a+b>1.256\) already at \(d=.000684\) using the central bounds. For each of the 2340 closed intervals \([l,v]\) of step \(10^{-4}\) from zero to .234, set
\[
 T=1-\sqrt{.40808+l^2},\quad m=\frac{.23621}{1-l},\quad
 a_0=m/T,\quad L=\frac{3(1-a_0)}{1+m-v+1.256a_0}.
\]
If \(e_0\) lies in this interval, then \(m<t_0<T\) and \(\ell\le L<.55\) by (S). Use \(C=.312\) initially. Improve it to .280 or .270 if \(1-4L>R(1-2L)\) for \(R=.60\) or .82 respectively. These tests imply \(1-2L>0\). Indeed convexity limits the drop in each later step to \(q\ell\), so the density ratio \(p(s+4)/p(s+2)\) exceeds \(R\). The terminal rules in Section 4 of the preceding supplement then give \(e_1\le C\). Using the second balance and the decreasing quotient
\((1-5\ell/3)/(1-(2+m-v)\ell/3)\), we would need
\[
 (1-5L/3)(1-C)(1-\sqrt{T^2+h(v)+C^2})
 \le v(1-m)(1-(2+m-v)L/3).
\]
The left side exceeds the right by more than .00018 on every interval. The script cone.py uses integer square roots with denominator \(10^{12}\), rounding \(T\) up, thus increasing \(L\), and rounding the final radical up. All square-root factors used as lower bounds on \(t_1\) are positive. This proves the claim.

The reference equation gives \((1-T_0)^2=h(b_*)+d_c+E_0^2\). If \(e_0\ge E_0\) we would have \(t_0<T_0\), contradicting (S). Thus
\[
 .234< e_0<E_0<.249,\qquad .30<t_0<.325,\qquad 0\le\ell<.05 .
\]
The bounds on \(t_0\) use the preceding \(m,T\) at \(l=.234\). For \(\ell\), use \(a_0=m/T\) there with denominator \(1+.30-.249+1.256a_0\) in the bound for \(L\).

Put \(\Delta e_n=e_n-E_n,\ \Delta t_n=t_n-T_n\). The first deficit \(w=-\Delta e_0\) satisfies
\[
 |\Delta t_0|\le .43w,\qquad w>.30\ell .
\]
Indeed the product lower bound gives \(t_0-T_0\ge-T_0w/(1-e_0)\). The first balance gives \(t_0-T_0\le w(E_0+e_0)/(2-t_0-T_0)<.37w\). Finally (S) shows
\[
 (.315+.766\cdot .37)w\ \ge\ t_0(1-e_0)-u_*
 > .23621(1.256+1+.30-.249)\ell/3 .
\]

## Local bounds without any lower bound at infinity

Consider a step \(n\ge0\) with \(n\ell\le .20\). We need only a few cells beyond that step. Write \(q_j=p(s+j)\) and \(\ell_j=1-q_{j+1}/q_j\). For \(0\le j\le n+2\),
\[
 q_j\ge q(1-j\ell),\quad \ell_j\le \ell/(1-j\ell)<.072,\quad
 q_{j+3}/q_{j+1}\ge1-2\ell/(1-(j+1)\ell)>.82 .
\]
The terminal rule gives \(e_j\le .27\) throughout this range.

All heights through \(s+n+3\) are positive. Indeed \(x_s,x_{s+1}>0\). If the first nonpositive height occurs at \(s+j\), \(2\le j\le n+3\), the neighbors have zero samples. Thus \(t_{j-1}^2+e_j^2\ge1\) by balance, giving \(t_{j-1}>.96\) for \(j\le n+2\). At the first root on the entering cell, curvature comparison gives
\[
 2x_{s+j-1}\ge q_j t_{j-1},\qquad
 2x_{s+j-1}\le q_{j-2}e_{j-2}(1-t_{j-2}),
\]
impossible since \(q_j/q_{j-2}>.82\). For \(j=2\) the ratio follows directly from \(q_2/q_0\ge1-2\ell>.90\). For \(j=n+3\) the universal bound \(e_j\le.312\) gives \(t_{j-1}>.94\), still impossible.

For \(0\le j\le n+1\) there is consequently a factor \(k_j\) such that
\[
 (1-t_{j+1})^2=t_j^2+h(e_j)+e_{j+1}^2,\qquad
 t_{j+1}(1-e_{j+1})=k_j e_j(1-t_j).
\]
Comparing the common height with quadratics of curvature \(q_{j+1}\) gives \(k_j\ge1\). The secant cubic comparison gives
\[
 k_j-1\le\ell_j\frac{2+t_{j+1}-e_{j+1}-t_j+e_j}
                           {3-\ell_j(4+t_{j+1}-e_{j+1})}.
\]
Indeed the upper comparison at the right of the first cell multiplies \(e_j(1-t_j)\) by \(1-\ell_j(2+t_j-e_j)/3\). The lower comparison to the left of the next cell multiplies \(t_{j+1}(1-e_{j+1})\) by \(1-\ell_j(4+t_{j+1}-e_{j+1})/3\). All factors are positive. In particular \(k_j<1.10\) using \(t_{j+1}\le1\).

Forward induction gives \(.11<t_j<.365\) and \(e_j>.18\) through \(j=n+1\). The initial \(t_0\) meets the test. If \(e_j\le .18\), the balance gives
\[
 t_{j+1}\ge1-\sqrt{.365^2+h(.18)+.27^2}
 >1.10\cdot .18(1-.11)/.73 ,
\]
contradicting the product equation. Thus
\(.18(1-.365)<t_{j+1}<1.10\cdot .27(1-.11)/.73\), proving the induction. For the step \(n\) this improves the bound to \(k_n-1\le .90\ell_n\), and at the first step to \(k_0-1\le .77\ell\).

## Alternating growth

Within one step use the undecorated letters for the current arcs and primes for the next arcs, with capitals for the reference. Put
\[
 J=2-t'-T',\qquad u_1=(t+T)/J,\quad v_1=(2-e-E)/J,\quad w_1=(e'+E')/J.
\]
Subtract the two balances and product identities exactly. This gives
\[
 \Delta t'=-u_1\Delta t-v_1\Delta e-w_1\Delta e',
 \qquad C\Delta e+G\Delta e'=H\Delta t-f,
\]
where
\[
 \begin{aligned}
 C&=1-t+(1-e')v_1,&G&=T'+(1-e')w_1,\\
 H&=E-(1-e')u_1,& f&=e(1-t)(k_n-1).
 \end{aligned}
\]
The arc ranges imply
\[
 u_1<.470,\ v_1<1.154,\ w_1<.385,\quad C>1.27,\quad
 0<G<.551,\quad |H|<.141 .
\]
For \(G\) use that \((1-e')(e'+.255)\) increases through .27. At the first step \(C>1.32,\ f\le .135\ell\). At every considered step \(0\le f\le .271\ell\), since \(\ell_n\le\ell/.80\).

We show the error in \(e\) changes sign and grows by a factor greater than 1.26 at each such step, with \(|\Delta t|\le1.50|\Delta e|\) propagated along the way.
* Initially \(\Delta e<0\), so \(1.32-.141\cdot .43-.135/.30>1.40\cdot .551\) gives positive error at the next cell and growth greater than 1.40.
* Whenever \(\Delta e>0\), the forcing has favorable sign. Since \(1.27-.141\cdot1.50>1.90\cdot .551\), the next error is negative with growth greater than 1.90.
* From the third step onward \(|\Delta e|>.79\ell\), by the first two multipliers and subsequent growth. For negative error use \(1.27-.141\cdot1.50-.271/.79>1.26\cdot .551\).
* In each case the two terms with \(v_1,w_1\) in the first equation have opposite signs. Hence the new ratio of absolute errors is at most \(.470\cdot1.50/1.26+\max(1.154/1.26,.385)=\) \((.470\cdot1.50+1.154)/1.26<1.50\). This closes the induction.

If \(\ell=0\), the nonzero initial error would grow without bound. Otherwise take the largest odd \(m\) with \((m-1)\ell\le .20\). Then \(m\ge3\) and \((m+1)\ell>.20\). The positive error there satisfies
\[
 .025>e_m-E_m>.30\cdot .20\,\frac{1.26^m}{m+1}>.025.
\]
The final fraction increases from \(m=3\), since \(1.26\cdot4/5>1\). This contradiction rules out the assumed depression. Equivalently, successive positive errors grow by a factor exceeding \(1.90\cdot1.26>2\). At odd index \(2j+1\) they therefore exceed \((j+1)1.40w\). Being below .025 forces \((2j+2)\ell<.05/.42<.20\), allowing another pair of steps. This is the paired version used in the formal scalar argument.

The limiting maximizer therefore fits width \(\min(D,d_c)\) and nesting proves the upper theorem. The family of two exponentials in the constant-curvature proof yields the matching lower bound. For normalized finite exponential banks, Section 5 of the preceding supplement identifies the least width of a fixed bank with a maximum of witness depths over a finite prefix. Consequently each such width is strictly below \(d_c\), although their supremum for any fixed positive two-pole mass split is \(d_c\). The universal noise radius for nonnegative optimal taps is \(d_c/2\), inclusive. At every smaller radius some such bank requires a strictly positive budget of downward response even for nonlinear recovery. This uses the price derivative and plateau criterion from that supplement. The general integrable-density assertion concerns the bounded strip problem. For example, with \(p(t)=(1+t)^{-2}\), even an affine signal can have divergent target outside the strip.

## The price of a single comparison

In fact lag two alone realizes the sharp obstruction. Let \(p\) be a normalized finite exponential bank, let \(m_j=\int_0^1 v p(j+v)\,dv\), and suppose \(R_2=m_1/m_2\le600\). No restriction on \(R_1\) is needed here. Set \(V_\infty=V(1/16)\), let \(D_p\) be the individual cutoff, and put \(h=(D_p-D)_+\), \(D=2A\). Then requiring just
\[
 R(-h\mathbf e_2)\le R(h\mathbf e_2)
\]
raises the minimax error to \(A+V_\infty\), the price of being order preserving everywhere. The statement includes equality of the two prices when \(h=0\). For \(D<D_p\) every minimax rule reverses this particular pair. In particular
\[
 \beta_2(D)\le-\frac{V_\infty-V(D)}{D_p-D}<0 .
\]
Here and below \(\mathbf e_j\) denotes the unit impulse at lag \(j\). This conclusion allows other taps to be negative as well.

**Only one possible depression at the plateau.** Work at width \(1/16\). The taps are nonnegative. We first show \(x_1\le(5/2)m_1\). If \(x_2\ge0\) use the root estimate in cell one to get \(x_1\le m_1\). Otherwise the hat at two has mass at most \(m_1+p(2)/2\le2m_1\). Since \(-x_3\le\max(-x_2,p(2)/4)\) by the tail maximum, the nonnegative tap at two gives
\[
 x_1\le 2m_1+2x_2-x_3\le 2m_1+p(2)/4\le (5/2)m_1.
\]

Suppose knot \(i\ge3\) is depressed. At \(r=i-1\) we have \(x_r\ge .91m_r\), \(B_{r-1}+1/2\le H=(1-a)^2\le.0025\), by the moment comparison in the finite exhaustion supplement. Define \(Y_j=x_j/m_j\) for \(j\ge1\) when \(x_j>0\) and \(B_{j-1}+1/2\le H\), and zero otherwise. For \(j\ge2\), \(R_j\le R_2\) by log convexity of the moments. At each eligible knot the terminal length \(\delta\) of the preceding cell satisfies \(2\delta-\delta^2\le H\), so \(\delta/(1-\delta)\le .51H\). The root estimate yields
\[
 x_j\le .51H(m_{j-1}+(-x_{j-1})_+).
\]
If \(x_{j-1}<0\), balance there forces \(x_{j-2}>0\), hence \(j\ge3\). The initial arc \(t\) in cell \(j-2\) satisfies \(t^2\ge1-\delta^2\), by the zero samples at the neighboring positive heights. Thus \(B_{j-3}+1/2\le(1-t)^2\le H\) and the root at \(t\) gives \(-x_{j-1}\le2H^2x_{j-2}\). Consequently either
\[
 Y_j\le .51H R_j\le .765
 \quad\text{or}\quad
 j\ge3,\qquad Y_j\le .765+1.02 H^3 R_jR_{j-1}Y_{j-2}
 \le .765+.0057375Y_{j-2}.
\]
Starting from \(Y_1\le5/2\), induction gives \(Y_j<.91\) for all \(j\ge2\). This contradicts \(Y_r\ge .91\). The initial samples at zero and one vanish, so the plateau witness \(g\) has samples exactly \(-D_p\mathbf e_2\).

**One pair suffices.** The signals \(\pm(A+g)\) can produce \(\mp h\mathbf e_2\) with noise bounded by \(A\), since at two the absolute residual is \(|A-D_p+h|\le A\). Their targets are \(\pm(A+V_\infty)\). Any rule of error at most \(W'\) therefore satisfies
\[
 R(-h\mathbf e_2)-R(h\mathbf e_2)\ge2(A+V_\infty-W').
\]
The order-preserving rule from Section 3 of the preceding supplement attains the matching upper bound. Substitution of the optimal tap filter gives the displayed coefficient estimate. For the family in Section 2 of this supplement, \(R_2\to1\) and \(D_p\to d_c\). Thus for every \(0\le D<d_c\) and every positive two-pole mass split some bank forces this strict lag-two reversal. At \(D\ge d_c\) an order-preserving minimax rule exists for every bank.
