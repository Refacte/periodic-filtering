# Logarithmic contraction across a gap

We now remove the additional local ratio test for prefix truncation. In particular the lower bound on earlier moment ratios and the restriction on their growth can both be discarded. A necessary drop already available from screening supplies the only upper cutoff used before a candidate. The contraction includes binding tap constraints in the retained strip.

**Theorem 3.** Let \(u\ge0\) be even, \(h=u+2r,\ r\ge1,\ b=h+1\), and \(q_{h+1}\le1/2400\). At terminal height \(y_b=v\) minimize
\[
 \int_{u+1}^{b}|K_y|+(2q_u-1/2)y_{u+1},
 \qquad \beta_i=M_i+2y_i-y_{i-1}-y_{i+1}\ge0
 \quad(i=u+2,u+4,\ldots,h),
\]
where \(M_i\) is the full hat integral of \(p\) at \(i\). Let \(D_i\) be the multipliers, with Lagrangian term \(-D_i\beta_i\), and \(G(v)=\gamma_h(y)+D_h\). The function \(G\) is well defined and nondecreasing. At the true height
\[
 \boxed{\quad |\log X_h-\log G(x_b)|\le(3/5)^r,\qquad
    |X_h-G(x_b)|\le3q_h(3/5)^r .\quad}
\]
Both estimates also hold for the actual outgoing moment when comparing the true record and this artificial record attached to a common convex suffix, with the two heights at the join allowed to differ. Here the true restriction must solve the joined problem with input \(X_u\), the compared solutions must exist, and the only shared variable is the odd terminal height. We use finite suffixes with the true far endpoint fixed. No estimate on the artificial terminal height is assumed.

## One pair with the true terminal fixed

Fix even \(i\), write \(S=\sqrt{q_{i-2}}\), \(L=\log(1/q_{i-2})\), and suppose \(q_i\le1/2400\). In the ordinary case assume \(q_{i+1}\le1/2400\) too. A last pair where this additional inequality is unavailable will be called the final case. The terminal height \(y=x_{i+1}\) satisfies
\[
 .85m_{i+1}\le y\le1.04m_{i+1}
 \quad\text{or, in the final case,}\quad
 .67^2m_{i+1}\le y\le2m_{i+1}.
\]
Indeed \(X_i\le16q_i\) by Theorem 1, so balance gives \(t_{i+1}>.67\) using
\(.312^2+16/2400+.000685<.33^2\). Up to this crossing the first moment is a lower bound for \(y\), by integration and the nonpositive slope at the root. Scaling gives the second lower bound. In the ordinary case the omitted part of the moment is at most \(2q_{i+1}^{.335}m_{i+1}\), by shifting .335, bounding \(v\le2(v-.335)\) there and applying Jensen. For the upper bound use
\[
 p(j+1)\le3\sqrt{q_j}m_j.
\]
For a single natural rate \(\lambda\) this follows from \(\lambda^2 e^{\lambda/2}\le3(e^\lambda-1-\lambda)\) by comparing coefficients, and for mixtures by Cauchy--Schwarz. Use the lookahead height bound of Theorem 1 with this improvement.

In the pair on cells \(i-1,i\) let the free heights be \(l,z\), respectively. Add \((\theta-1/2)l\) to its absolute integral, with \(0<\theta\le3S^2\), and keep the even constraint \(\beta_i\ge0\). Put \(a=1-t_{i-1},\ c=e_{i-1},\ t=t_i,\ e=e_i\). With multiplier \(d\), stationarity reads
\[
 \alpha_{i-1}=1-\theta-d,\qquad
 \gamma_{i-1}+\alpha_i=1+2d,\qquad W(\theta,y)=\gamma_i+d.
\]
Existence follows by coercivity. The absolute integral of the linear interpolant is at least \((|l|-|y|)/2\), and the curvature correction has bounded integral independent of the heights. A fraction \(1-\theta\) of the former absorbs the linear term, leaving a positive fraction of a coercive norm up to a fixed constant. The same argument works on a longer record. The constraints are strictly feasible by taking large even interior heights and zero odd interior heights.

Both cells take both signs. Indeed \(\alpha_{i-1}=0\) would give \(\gamma_{i-1}=0\) and then \(d=0\), impossible. Also \(\alpha_{i-1}<1\). Therefore \(\alpha_i>0\). If the constraint binds, \(z\ge0\) would imply \(l=M_i+2z-y>m_{i-1}\), since the right half of the hat has mass at least \(m_i>y\). The first cell would be positive by the Green upper bound. Thus at a binding constraint \(z<0\) and \(\alpha_i<1\). In the free case \(\alpha_i<1\) follows directly. Midpoint sign agreement now gives uniqueness by working backwards from \(y\). The same holds for the unconstrained pair. On compact positive input intervals the coercivity is uniform, giving continuity of the minimizers and of the multipliers by stationarity.

## Uniform growth estimates

For \(z>0\) the constraint is slack. The two balances imply
\[
 a^2-c^2=\theta,\quad
 \alpha_i=(a-c)(2-a-c),\qquad t\le a-c\le\sqrt3 S .
\]
We claim \(t\le.72S\). Otherwise \(a+c<3S/.72\),
\(a\le(3/.72+.72)S/2\), and
\(ac<((3/.72)^2-.72^2)S^2/4\). The middle inequality follows by decreasing \(d+3S^2/d\) on \(0<d\le\sqrt3 S\) with \(d=a-c\). In particular \(a<1\), so both first-cell roots are interior. As in Theorem 1, \(LS<.159,\ L^2S<1.24,\ L^3S^2<.197\) and \(p(i)<1.01L^2m_i\). The previous quadratic comparison gives
\[
 \frac z{m_i}\le \frac{1.01L^2}{2}e^{La}ac<3.90 S.
\]
But the Green and Jensen argument gives \(z/m_i\ge5.5t\), by concavity of
\(1-(6.5+2/2400)t+5.5t^2-2400^{-t}\) on \([0,.041]\) and its endpoint values. This contradicts \(5.5(.72)=3.96\).

Thus \(t<.015\), and the first-root upper bound gives \(z/m_i\le1-(1-t)e^{-Lt}<.13\) when positive. Both bounds also hold for \(z\le0\). At .688 the chord is below the Green integral, since \(.312(.688)^2>.312(.13)+2/2400\). Thus \(e<.312\). From \(e((1-e)^2-.13)\le y/m_i\) first get \(e<.002\) in the ordinary case, then \(e\le1.21q_i\). In the final case first get \(e<.0025\), then \(e\le2.32q_i\). In both cases \(e<.001\).

When \(z\le0\), \(c=t=0\) and
\[
        d=a^2-\theta,\qquad e^2=2a-a^2+2d=2a+a^2-2\theta .
\]
Hence \(a\le e^2,\ d\le e^4\). In every case
\[
 0<W\le3q_i\quad\text{ordinarily},\qquad
 0<W\le6q_i\quad\text{in the final case}.
\]
Indeed \(.72^2+2(1.21)+1.21^4/2400^3<3\) and the analogous expression with 2.32 is below six. At the origin, when \(q_1\le1/2400\), \(x_1\le1.04m_1\) gives \(e_0(1-e_0)\le1.04q_0\). Using .312 then .001 gives \(0<X_0<3q_0\). The true pair solves its constrained problem with input \(X_{i-2}\) by the contact equations, since odd depths vanish. Induction therefore gives \(0<X_i\le3q_i\) whenever \(q_{i+1}\le1/2400\).

## Logarithmic sensitivity

At fixed \(y\) the free pair has its first height strictly decreasing with \(\theta\). Compare its two minimum inequalities to obtain weak decrease. If equality held, minimization in the second height would give the same pair by uniqueness, contradicting stationarity. The second height increases strictly. Indeed its gradient component is nondecreasing in both heights and increases strictly upon increasing \(l\) from a solution at fixed \(z\), by the first cell crossing. Thus the free slack increases strictly. A constrained solution coincides with the free one where feasible and otherwise binds. There is at most one switch and at most one subsequent passage through \(z=0\).

**Positive free branch.** First \(La<.8\). Otherwise \(c\ge.93a\) since \(a^2-c^2\le3S^2\). Hence \(t\le3S^2L/(1.93\cdot.8)\). The previous cell gives \(z\ge p(i)ac/2\ge.297p(i)/L^2\). This remains true at \(a=1,\ l\le0\) by the Green identity at the right root with nonpositive left endpoint. But the first root on the second cell gives \(z\le t p(i)/(2(1-t))\), contradicting \(L^3S^2<.197\). In particular all four roots are simple and interior.

Write \(z=H(a,c)\) from the two zeros on the preceding cell. Differentiating at these zeros as in the seventh supplement gives
\[
 H_a=\frac{c|K'(1-a)|}{a-c},\qquad
 H_c=\frac{aK'(1-c)}{a-c},\qquad
 0<H_a/H_c\le(c/a)e^{L(a-c)/(1-a)}\le1 .
\]
The ratio estimate compares the root slopes by the maximum and minimum curvature between the two roots. For the shorter interval to the left of \(i\), use the secant from \(i-1\) to \(i-a\). Its log drop is at most \(L\) by monotonicity, so every later secant has slope at least \(-L/(1-a)\). This denominator matters. Finally \(La<.8<1-a\) and \(\log(a/c)\ge(a-c)/a\). With \(A'=d\alpha_i/dz>0\) at fixed \(y\),
\[
 v=\frac{dc}{da}=\frac{2(1-a)-A'H_a}{2(1-c)+A'H_c}
 \in[-1,(1-a)/(1-c)).
\]
Thus \(d\theta/da=2(a-cv)>0\), giving a valid local parameter. The quantity \(\alpha_i\) increases and \(\alpha_i/\theta=2/(a+c)-1\) is nonincreasing. Therefore \(0\le d\log\alpha_i/d\log\theta\le1\).

On the second cell differentiation of the roots gives
\[
 0<\frac{d\gamma_i}{d\alpha_i}\le
  \frac{t}{1-t}+\frac{e|K'(t)|}{(1-t)^2K'(1-e)}
 \le \frac{t}{1-t}+\frac{Le}{(1-t)^2}.
\]
For the slope ratio, the curvature on the root interval, divided by an exponential of rate \(L\), is nondecreasing by the secant bound. Its normalized centroid is therefore at least the exponential centroid, by integrating the product of the two ordered differences. The two root slopes are the integrals of the curvature against opposite linear weights. With \(v=L(1-e-t)>7\), their ratio is bounded by
\((v-1+e^{-v})/(1-(1+v)e^{-v})\le v\le L\).

Now \(e\ge.84q_i\) ordinarily and \(e\ge.44q_i\) in the final case, by \(y\le em_i/(1-e)\) and the lower bounds for \(y\). If \(e^2\le.1 S\), then \(\alpha_i L\le1.54(.159)\). Hence
\[
 \alpha_i\frac{d\gamma_i}{d\alpha_i}
 \le 2.04 t^2+.26e,\qquad \gamma_i\ge t^2+1.99e .
\]
Their ratio is below .6 ordinarily and below .85 in the final case, since \(t^2\le.72^2 q_i\). If \(e^2>.1 S\), then \(t^2\le100(.72)^2e^4<.001e\), and \(\alpha_i L\le4(.159)\) gives an upper ratio below .34.

**Nonpositive free branch.** Here \(a=\sqrt\theta,\ e^2=2a-a^2\), and \(W=2e-e^2\). The logarithmic derivative is between zero and \(1/4\) by the chain rule.

**Binding branch.** Increasing \(\theta\) decreases \(l\) weakly by the minimum inequalities, so \(z=(l+y-M_i)/2\) decreases. Thus \(e\) decreases and \(a\) increases, both weakly. For two inputs \(0<\theta_1<\theta_2\), write \(\Delta=\theta_2-\theta_1\). The identity \(e^2=2a+a^2-2\theta\) gives \(0\le e_1^2-e_2^2\le2\Delta\) and \(a_2^2-a_1^2\le\Delta\), since \(a_1+a_2\le2\). Thus \(0\le d_1-d_2\le\Delta\). The response has the opposite direction here, but
\[
 0\le\log(W_1/W_2)
 \le(1+2/e_2)\Delta/W_2
 \le 3\cdot10^{-6}\min\{1,\log(\theta_2/\theta_1)\}
\]
by \(W_2\ge e_2,\ \theta_2\le e_2^4,\ e_2<.001\) and \(\Delta/\theta_2\le\log(\theta_2/\theta_1)\). Continuity and the ordered branches prove the claimed log Lipschitz estimates across all switches.

**A bound independent of the initial discrepancy.** On a feasible free branch with negative \(z\), the earlier root is within \(a=\sqrt\theta\le\min(\sqrt3 S,e^2)\) of the join. The nonnegative tap estimate of the sixth supplement gives \(-z\le a p(i-a)\). Here \(L^2a<.0011\) by using \(e^2<10^{-6}\) up to \(L=32\) and \(\sqrt3 L^2e^{-L/2}\) thereafter. Hence \(-z<.002m_i\). The terminal root now gives \(e\ge .85(.999)q_i/1.002>.84q_i\) in the ordinary case. Thus every feasible free output lies between \(1.67q_i\) and \(3q_i\). Adding the entire binding variation gives log diameter at most \(\log(3/1.67)+.000003<.6\) for one ordinary pair, even when the initial input is arbitrarily small.

## Joining the pairs

On any of these finite strips the even multipliers are uniquely recovered as \(D_i=F_i/2\), where \(F_i=B_{i-1}+A_i\) and the sign moments are centered by subtracting \(1/2\). Only the constraint at \(i\) involves that even height. Midpoint sign agreement gives identical moments at every minimum even for an arbitrary terminal. The outgoing value minus \(1/2\) is a subgradient of the minimized objective in the terminal, by the supporting inequality including the final constraint. It follows that \(G\) is single valued and nondecreasing.

At each pair let \(w,w'\) be the true and artificial outgoing values at the actual terminals \(y,y'\). Evaluate the artificial input also at \(y\), giving \(w_*\). The pair and the common remainder respectively give
\[
 (w_*-w')(y-y')\ge0,\qquad (w-w')(y-y')\le0.
\]
Indeed the first follows from terminal monotonicity, the second by adding the two optimality inequalities for the same suffix with incoming coefficients \(w-1/2,w'-1/2\). These optimality statements follow by splitting stationarity at the odd join, retaining each even constraint on its own side. At equal terminals \(w_*=w'\). Hence \(w'\) lies between \(w\) and \(w_*\), independently of which is larger. The first pair gives log error at most .6. The interval \(0<w'\le3q_i\) persists, so every further pair reduces the bound by a factor .6. Finally \(|w-w'|\le\max(w,w')|\log(w/w')|\). This proves Theorem 3.

One optional extra pair ending at \(h+2\) with \(q_{h+2}\le1/2400\) retains the same log error upper bound, since .85 is below one. Its outgoing values are bounded by \(6q_{h+2}\). This one extra step is used below.
