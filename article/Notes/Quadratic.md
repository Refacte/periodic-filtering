# Quadratic stability and the exact domain of forced differentiation

Fix a normalized finite positive exponential bank \(p\) on the half-line. Let \(A\ge0,\ D=2A\). Signals have \(\operatorname{Lip}(f')\le1\). Histories are \(y_j=f(j)+e_j\) for integers \(j\ge0\), with \(|e_j|\le A\), and the target is \(I(f)=\int_0^\infty fp\). Write \(V(D)\) for the maximum with samples constrained to \([-D,0]\) and \(W=A+V(D)\) for unrestricted minimax error. Let \(g\) be the maximizing signal at width \(D\), \(z_j=g(j)\), \(w=A+g\), and \(\beta_*\) the optimal tap sequence. The existence and uniqueness assertions used here follow from the contact and sign arguments in the supplement on negative weights. Below we also obtain an independent quantitative uniqueness bound for the minimizing heights.

**Theorem.** The histories with compatible target diameter \(2W\) are exactly
\[
 y^0_j=a(j)+s_j,\qquad a\ \text{affine},\qquad
 |s_j|\le A-|A+z_j|.
\]
At every such history all minimax rules \(R\) agree with the tap rule. Uniformly in the rules, these histories and the noise level,
\[
 \left|R(y^0+h)-\langle\beta_*,y^0+h\rangle\right|
 \le C\|h\|_\infty^2 \qquad(\|h\|_\infty\le r).
\]
Explicit \(C,r>0\) depending only on the largest rate are given below. Every history in this ball is possible. Thus all minimax rules have the same Fréchet derivative there at the center, taken in bounded directions. One minimax rule is discontinuous at every other possible history and has no second-order expansion even at the indicated centers. The uniform quadratic order is best possible, even with just a perturbation at coordinate zero. These claims concern arbitrary minimax rules, without regularity assumptions.

**Scope.** In the preceding supplement the assertion that finite risk forces affine reproduction is for linear estimators. A bounded additive bias preserves finite risk for a general rule. Uniqueness of linear action concerns possible observations. Below \(\mu_N\) denotes total mass up to knot \(N\), distinct from the cell moment \(m_N\).

## The contact identities

We recall the precise input from integer-grid duality. For \(x\in\ell^1\) with \(x_0=0\) let \(K_x\) have curvature \(p\) on each cell and endpoint values \(x_j,x_{j+1}\). Put \(x_{-1}=0\) and
\[
 M_j=\int_0^\infty (1-|t-j|)_+p(t)\,dt,\qquad
 \beta_j(x)=M_j+2x_j-x_{j-1}-x_{j+1}.
\]
Then
\[
 J_D(x)=\int_0^\infty |K_x|+D\sum_j(-\beta_j(x))_+,\qquad
 V(D)=\min_x J_D(x)=J_D(x_*),\qquad \beta_*=\beta(x_*).
\]
The inequality \(\int_0^1|(1-v)b+vc|\,dv\ge(|b|+|c|)/4\) gives
\(\|x\|_1\le4(\int |K_x|+Z)\) where \(Z=\int|K_0|\le1/8\). The last bound follows by integrating the cell Green function \(G(t,v)=\min(t,v)(1-\max(t,v))\) first in \(t\), giving \(v(1-v)/2\). The zero-height trial thus gives \(\|x_*\|_1\le8Z\le1\).

For this subsection and the next two, write \(x_j\) for the optimal heights and \(K=K_{x_*}\). Each cell has both signs, \(g''=\operatorname{sgn}K\) almost everywhere, and \(\beta_{*,j}z_j=D(-\beta_{*,j})_+\). The samples lie in \([-1/16,0]\). A positive height implies zero sample. A nonpositive height has zero samples at both neighboring knots when present, by isolation and the strict positive-neighbor property at every depression. On cell \(j\), let \(t_j,e_j\) denote the initial and terminal positive lengths, zero for an absent arc. Put \(H(b)=2b-b^2\). The sign integrals against \(1-v,v\) in local coordinates satisfy
\[
 A_j=-1/2+H(t_j)+e_j^2,\qquad B_j=-1/2+t_j^2+H(e_j),
\]
\[
 B_{j-1}+A_j=z_{j-1}+z_{j+1}-2z_j\ge-1/8\qquad(j\ge1).
\]
The sum is nonpositive at a positive height and nonnegative at a nonpositive height.

## A uniform supply of crossings

Let \(\Lambda\) be the largest positive-amplitude rate and \(q=e^{-\Lambda}\). Then \(p(u+1)\ge q p(u)\) for \(u\ge0\). For \(m_j=\int_0^1 v p(j+v)\,dv\) we have \(m_{j-1}/m_j\le1/q\). At an interior cell root \(v\), the Green identity gives
\[
 0\le (1-v)x_j+v x_{j+1}\le(1-v)m_j.
\]
For \(t=t_j,e=e_j\) the endpoint comparisons are
\[
 2x_j\ge p(j+1)t(1-e)\quad(t>0),\qquad
 2x_{j+1}\ge p(j+1)e(1-t)\quad(e>0).
\]
The reverse estimates with \(p(j)\) hold when both endpoint heights are nonnegative. Indeed, subtract the quadratic through the two roots with curvature \(p(j+1)\) or \(p(j)\) and use convexity or concavity beyond the roots. A zero endpoint is a root. With a strictly negative opposite endpoint the lower comparison follows directly at the single crossing using \(\int_0^1 G(v,u)\,du=v(1-v)/2\).

We first verify \(e_j<1/3\) everywhere. We use the elementary exclusion
\[
 B_{j-1}>0,\quad x_j>p(j)/4 \quad\Longrightarrow\quad\text{contradiction}.
\]
Indeed \(\sup_{l\ge j}|x_l|\le\max(|x_j|,p(j)/4)\). Otherwise the excess maximum \(M\) is attained at \(l>j\) since \(x_l\to0\). At height \(-M\), the chord bound makes the kernel negative for the first half of both adjacent cells in outward coordinates, contrary to the lower bound on the sign sum. At height \(M\) the outward lower bound \(M(1-2v)-p(j)v(1-v)/2\) is positive up to and slightly beyond \(1-1/\sqrt2\), forcing a positive sign sum. This proves the maximum estimate. The same lower bound on the right cell alone at \(j\), with \(M=x_j>p(j)/4\), gives \(A_j>0\), proving the exclusion.

Suppose \(e=e_j\ge1/3\), put \(t=t_j,u=t_{j+1},f=e_{j+1}\). The balance at the positive shared height gives
\(t^2+H(e)+H(u)+f^2\le1\).
If \(x_{j+2}<0\), then \(f=0\) and \(u<1/3\). Balance there forces \(e_{j+2}^2\ge1-u^2>8/9\). Thus \(B_{j+2}>0\) and the lower endpoint comparison gives \(x_{j+3}>p(j+3)/4\), impossible. Otherwise comparison at the shared height gives \(e(1-t)\le u(1-f)\le u\). Hence
\[
 H(e)\le (1-u)^2-t^2\le(1-e+et)^2-t^2\le(1-e)/(1+e).
\]
The last inequality follows by maximizing the quadratic in \(t\). At \(e\ge1/3\) the left side is at least \(5/9\) and the right side at most \(1/2\).

Set \(\eta=q^2/1000\). We claim \(B_{j-1}+1/2>2\eta\) at every \(j\ge1\). Here is the required leftward estimate, including its constants. Put \(b=2\eta\). By induction on \(j\), whenever \(x_j>0\) and \(B_{j-1}+1/2\le b\), one has \(x_j\le .52 b m_{j-1}\). Indeed the preceding terminal length \(v\) has \(H(v)\le b\), hence \(v\le b\) and \(v/(1-v)\le .51 b\). The root inequality gives
\[
 x_j\le .51 b\big(m_{j-1}+(-x_{j-1})_+\big).
\]
This suffices at \(j=1\) or with a nonnegative preceding height. Otherwise \(A_{j-1}=-1/2+v^2\), forcing \(B_{j-2}\ge1/2-v^2\). Hence \(x_{j-2}>0,\ j-2\ge1\), and \(T=t_{j-2}\) satisfies \(T^2\ge1-v^2\). Balance gives \(B_{j-3}+1/2\le(1-T)^2\le b\). The root at \(T\) and induction give
\[
 |x_{j-1}|\le (1-T)x_{j-2}/T
 \le 2b^2(.52 b)m_{j-3}\le1.04 b^3 q^{-2}m_{j-1}<.008 m_{j-1}.
\]
Since \(.51(1.008)<.52\), this proves the estimate.

If \(B_{j-1}+1/2\le b\), balance gives \(A_j\ge3/8-b\). Thus \(t_j>1/2\), since \(e_j<1/3\). The lower endpoint comparison gives \(x_j>q p(j)/6\), whereas the estimate just proved gives \(x_j\le.52\eta p(j)/q\), impossible. This proves the claim.

Consequently \(t_j+e_j>\eta\), since \(B_j+1/2\le2(t_j+e_j)\). Also the negative length \(\ell_j=1-t_j-e_j\) is at least \(\eta\). If \(t_j>0\), then \(j\ge1\) and \(2\ell_j\ge1/2-A_j\ge1/2+B_{j-1}>2\eta\). If \(t_j=0\), then \(\ell_j>2/3\).

## Two crossings at bounded intervals

Set \(\delta=\eta/2,\ c=q^2\delta^2/10\). Call a cell good if \(t_j,e_j\ge c\). Each other cell has either \(t_j\ge\delta,\ e_j<c\) (type L) or \(e_j\ge\delta,\ t_j<c\) (type R). Every cell has at least one crossing with sign intervals of length at least \(c\) on its two sides. A good cell has two such crossings, separated by at least \(\eta\).

Two consecutive cells of type L are impossible. At their common height the first cell has two positive endpoint heights and gives \(2x_{j+1}\le p(j)c\). The second gives \(2x_{j+1}\ge p(j+2)\delta(1-c)>p(j)c\). For two consecutive cells of type R, the first gives \(2x_{j+1}\ge p(j+1)\delta(1-c)\), and the second, with both heights positive, gives \(2x_{j+1}\le p(j+1)c\).

Consider three successive types R, L, R, using indices \(1,2,3\) for the three lengths in this paragraph. The first shared height is positive, hence \((1-t_2)^2\ge H(e_1)\ge e_1\). The second shared height has positive neighboring heights, so its neighboring samples are zero. Thus
\[
 e_3^2\ge 1-t_2^2-H(e_2)-H(t_3)\ge\sqrt{e_1}-4c\ge e_1.
\]
Indeed \(\sqrt b-b>b/2\) for \(0<b<1/3\) and \(4c<\delta/2\). Choose any integer \(m\ge1\) with \(\delta^{2^{-m}}>1/3\) and put \(B=2m+2\). Every block of \(B\) consecutive cells contains a good one. Otherwise the types alternate and \(m\) successive square-root increases contradict \(e<1/3\).

## Quadratic growth of the kernel objective

Return to variable heights \(x\) and write \(K_*=K_{x_*},\ u=x-x_*,\ U=\|u\|_1\). Define the curvature defect
\[
 \mathcal D(x)=\int_0^\infty\left(|K_x|-\operatorname{sgn}(K_*)K_x\right).
\]
Let \(a_j\) denote the largest absolute value of \(K_x-K_*\) at the selected crossing or crossings of cell \(j\). Set
\[
 S=\Lambda+3,\qquad
 L_j=p(j)+|x_{*,j}|+|x_{*,j+1}|+|u_j|+|u_{j+1}|.
\]
Then \(\sum L_j\le S+2U\), since \(\sum p(j)\le p(0)+1\), \(p(0)\le\Lambda\) and \(\|x_*\|_1\le1\). The derivative of \(K_x\) on cell \(j\) has magnitude at most \(L_j\), by the chord slope and the total variation of the derivative there. At the selected crossing attaining \(a_j\), one has \(|K_x|=a_j\le L_j\). If \(a_j>0\), take the side where \(K_*\) has the sign opposite to \(K_x\) at the crossing. On a length \(ca_j/(2L_j)\), \(K_x\) retains its sign and magnitude at least \(a_j/2\). The defect on that cell is at least \(ca_j^2/(2L_j)\). By Cauchy-Schwarz,
\[
 \left(\sum_j a_j\right)^2\le 2(S+2U)\mathcal D(x)/c .
\]

On a good cell the affine function \(K_x-K_*\) is known at two points separated by at least \(c\). Its endpoint magnitudes are at most \(2a_j/c\) by linear interpolation and extrapolation. On any cell, using a crossing at distance at least \(c\) from both endpoints gives
\(|u_{j+1}|\le (a_j+|u_j|)/c\).
For \(n\ge1\) start from the last good cell among the preceding \(B\) cells or from \(u_0=0\) if there is none. The latter case requires \(n<B\). Iteration yields
\[
 |u_n|\le 2c^{-B}\sum_{j=\max(0,n-B)}^{n-1}a_j .
\]
Each \(a_j\) occurs at most \(B\) times on summation. Therefore
\[
 \boxed{\mathcal D(x)\ge \frac{\kappa U^2}{S+2U}},
 \qquad \kappa=\frac{c^{2B+1}}{8B^2}.
\]

The integral identity with \(g\) gives
\[
 J_D(x)-V(D)=\mathcal D(x)+D\sum_j(-\beta_j(x))_+-\langle\beta(x),z\rangle
 \ge\mathcal D(x).
\]
For arbitrary summable heights the identity is legitimate since \(g,g'\) are bounded by the sample and interpolation bounds, and \(K_x(n),K_x'(n-)\to0\). More generally, if \(|s_j|\le A-|A+z_j|\), both \(z+s\) and \(z-s\) lie in the width-\(D\) strip. Thus
\[
 J_D(x)-V(D)\pm\langle\beta(x),s\rangle\ge\mathcal D(x).
\]
In particular \(\langle\beta_*,s\rangle=0\).

This bound implies uniqueness and a global sensitivity estimate. For optimal heights \(x(d),x(D)\) let \(U\) be their distance in \(\ell^1\). Since both norms are at most one, \(U\le2\). Testing at the opposite width and using the norm bound four on second differences gives
\[
 \frac{\kappa U^2}{S+4}
 \le J_D(x(d))-V(D)\le4|d-D|U .
\]
Hence the taps are Lipschitz in \(\ell^1\) with constant \(16(S+4)/\kappa\). The two width secants bound the derivative of \(V\) by the corresponding total negative masses, giving \(V'(D)=\sum_j(-\beta_{*,j})_+\), including the right derivative at zero. This derivative is globally Lipschitz with the same constant. These constants are deliberately conservative.

## Which histories force differentiability

For a possible history \(y\), let \(Q(y)\) and \(-Q(-y)\) be the largest and smallest compatible targets. They are attained. Bounded samples at zero and one give local compactness of compatible signals in \(C^1\) by the derivative constraint. A common quadratic growth bound and the finite second moment pass the target to the limit. Each possible history has target diameter at most \(2W\) by the minimax bound.

For an extremal pair \(f_+,f_-\) at diameter \(2W\), the signal \((f_+-f_-)/2-A\) has samples in \([-D,0]\) and integral \(V(D)\). Hence the half-difference is \(w=A+g\). Uniqueness here holds at every width. The optimal kernel has both signs on each cell, so its first two taps are strictly positive by the slopes at zero and one. Integrated equality determines \(g''\) almost everywhere and fixes the first two samples at zero. Since \(|w''|=1\) almost everywhere, the two extremizers have opposite second derivatives there, and their midpoint \(a\) is affine. The requirement that both \(a+w\) and \(a-w\) yield observation \(y\) is exactly
\[
 y_j=a(j)+s_j,\qquad |s_j|\le A-|A+z_j|.
\]
This proves necessity and sufficiency. In particular \(s_j\) can be nonzero only at a zero tap with \(-D<z_j<0\). On the finite banks here this is a finite set by the finite prefix bound in the supplement on negative weights. When \(A=0\) the centers are exactly the affine histories.

At such a history \(y^0\) the output \(I(a)=\langle\beta_*,y^0\rangle\) is forced by the error bound. At any other possible history the allowed output interval
\([Q(y)-W,W-Q(-y)]\)
has positive length. Change the tap estimator just there to a different value in that interval. This remains minimax and is discontinuous there, as seen by adding nonzero constant histories tending to zero. Affine reproduction and the validity of the tap formula on unbounded possible histories follow from exponential tail decay in Section 3 of the preceding supplement. The continuity and derivative tests here use bounded changes of the observations, even if the center is unbounded.

## The uniform quadratic squeeze

Put \(v=\|h\|_\infty\le1/32\). We give the dual identity needed for \(b=s+h\), where \(\|s\|_\infty\le A\). Restrict the density to the first \(N\) cells without renormalization. With \(\mu_N=\int_0^N p\), finite support maximization gives
\[
 Q_N(b)=A\mu_N+\min_x\left(J_D^N(x)+\langle\beta^N(x),b\rangle\right).
\]
The finite endpoints are zero and the final tap includes its incoming half hat only. The finite proof works here despite the possibly large center. Indeed \(A\mu_N+D\sum(-\beta^N_j)_+=A\|\beta^N\|_1\), so the full objective is bounded below by
\((1/4-4v)\|x\|_1-Z-v\).
Thus a minimizer exists. At the minimizer choose maximizing strip samples \(z'\) in \([-D,0]\) for the tap terms by finite convex separation. The balance is then \(B_{j-1}+A_j=\Delta^2(b+z')_j\), where \(\Delta^2 u_j=u_{j-1}-2u_j+u_{j+1}\), with sign integrals now for that finite kernel. Indeed the set of gradient residuals over maximizing choices is compact convex, and strict separation from zero would give a decreasing direction. Integrating the kernel sign on each cell with prescribed samples \(A+b+z'\) gives matching derivatives, hence a realizing signal. The upper inequality is integration by parts.

Local compactness and the common interpolation bound \(\|b\|_\infty+A+1/8\) show that \(b\) is possible and \(Q_N(b)\to Q(b)\). For the upper limit take a convergent subsequence on compact intervals. For the lower limit restrict a compatible maximizer. Padding the finite minimizing heights with zeros adds at most \(Z_N=\int_N^\infty |K_0|\) to \(J_D^N\), since the extra hat masses are nonnegative. Their total mass is \(1-\mu_N\), including the missing part at \(N\). Thus
\[
 Q(b)= A+\inf_{x\in\ell^1,\ x_0=0}
 \left(J_D(x)+\langle\beta(x),b\rangle\right).
\]
Indeed padding bounds the right side by \(Q_N(b)+Z_N+(A+\|b\|_\infty)(1-\mu_N)\), and integration by parts gives the reverse bound for bounded compatible signals.

If \(s\) meets the sharper diameter condition, the defect inequality now yields
\[
 0\ge Q(s+h)-W-\langle\beta_*,h\rangle
 \ge\inf_{U\ge0}\left(\frac{\kappa U^2}{S+2U}-4vU\right).
\]
For \(U\ge S\) the expression is nonnegative if \(v\le\kappa/12\). For \(U\le S\) it is at least \(-12Sv^2/\kappa\) by completing the square. The same estimates hold with \(s,h\) both negated. Adding an affine history translates every compatible target by \(I(a)\). The two-sided bound on all minimax rules now follows from their allowed output interval, with
\[
 \boxed{r=\min(1/32,\kappa/12),\qquad C=12S/\kappa.}
\]
For a rule of risk at most \(W+\epsilon\), the same proof adds just \(\epsilon\) to the right side of the quadratic bound.

## Sharpness of the order

For a fixed bank and noise level we exhibit a finite perturbation of the optimal heights. If \(\beta_{*,2}\ne0\), take the height direction \(d_1=1\) with all other entries zero. Its tap change is \((-1,2,-1,0,\ldots)\). If \(\beta_{*,2}=0\), the kernel is strictly convex across \([1,3]\), with negative points on both sides of 2. Thus \(x_{*,2}<0\), whence \(x_{*,3}>0\) by the sign changes, and the slopes on either side of 3 give \(\beta_{*,3}>0\). Now take \(d_1=2,\ d_2=1\), zero elsewhere, giving tap change \((-2,3,0,-1,0,\ldots)\).

In both cases only nonzero taps vary, and their signs are unchanged for sufficiently small \(|t|\) at heights \(x_*+td\). The penalty is affine there. Each zero of each affected cell kernel is simple, even at an endpoint with its one-sided derivative, because a vanishing derivative at a zero of a convex cell would exclude a negative point. The difference of the absolute-kernel integral from its linearization is supported where \(|K_*|\le 2|t|\) on these finitely many cells. That set has length \(O(|t|)\) by simplicity and the integrand difference is \(O(|t|)\). The linear term of the whole objective vanishes by minimality along this two-sided direction. Thus for some \(C_0>0\) and small \(|t|\),
\[
 0\le J_D(x_*+td)-V(D)\le C_0t^2.
\]
The perturbation leaves \(\langle\beta,s\rangle=0\) for every diameter center, since \(s\) is supported at zero taps. For \(h=\tau\mathbf e_0,\ \tau>0\), testing the upper target at \(t=\tau/(2C_0)\) therefore gives
\[
 Q(y^0+h)-W-\langle\beta_*,y^0+h\rangle\le-\tau^2/(4C_0)
\]
for sufficiently small \(\tau\). The rule assigning \(Q(y)-W\) to every possible observation is minimax, with arbitrary outputs elsewhere. It exhibits this quadratic departure. Thus a uniform little-oh of the squared perturbation is impossible. Even a common second-order Taylor expansion fails, since the optimal tap estimator has identically zero remainder.

A single rule realizes both failures of regularity simultaneously. On possible data take
\[
 R(y)=\begin{cases}
 Q(y)-W & y_0\in\mathbb Q,\\
 W-Q(-y) & y_0\notin\mathbb Q .
 \end{cases}
\]
Give it arbitrary values on impossible histories. It is minimax since each displayed value is an endpoint of the allowed interval. At a history of smaller diameter these endpoints are distinct. Adding a constant to the observations translates both endpoints by that constant. Arbitrarily small constant shifts can make the first observation rational or irrational, proving discontinuity there. At every diameter center, take positive \(\tau\) tending to zero in the preceding test. The remainder divided by \(\tau^2\) is at most \(-1/(4C_0)\) along rational first observations and nonnegative along irrational ones, since the upper endpoint dominates the tap rule. Thus even on this one ray there is no second-order Taylor expansion. The rationality test is an extremal example in the unrestricted decision class. It requires no claim of implementability.

## Relation to convex duality and strong uniqueness

It is useful to separate the first-order implication from the quantitative assertion. On the closed subspace \(X=\{x\in\ell^1:x_0=0\}\) let \(T x=\beta(x)-M\). With the conjugate taken on \(X^*\), the local shifted formula gives
\[
 Q(y)=A+\langle M,y\rangle-J_D^*(-T^*y).
\]
The chord bound makes the conjugate finite and locally bounded above near zero. Indeed \(J_D(x)\ge\|x\|_1/4-Z\). The strong minimum proved in the preceding supplement now implies differentiability of this conjugate at zero. To see this directly, take an approximate maximizer with error at most \(\|\phi\|^2\) for a small nonzero dual vector \(\phi\). Coercivity bounds these approximate maximizers uniformly. Removing the perturbation therefore gives a minimizing family for \(J_D\), which converges in norm to \(x_*\). Testing at \(x_*\) and then at the approximate maximizer gives
\[
 J_D^*(\phi)=J_D^*(0)+\langle\phi,x_*\rangle+o(\|\phi\|).
\]
The derivative of \(Q\) at zero is thus pairing with \(M+Tx_*\). This is a standard application of conjugate differentiability. See J. Borwein and J. Vanderwerff, \emph{Differentiability of conjugate functions and perturbed minimization principles}, Journal of Convex Analysis 16 (2009), 707--711, Theorem 1.2, on approximate subgradients in the primal space.

Quadratic growth also has finite-dimensional antecedents. For instance A. Kro\'o and A. Pinkus, \emph{Strong uniqueness}, arXiv:1001.3070, Theorem 9.2, treat best \(L^1\) approximation from finite-dimensional unicity spaces on a compact interval. For Lipschitz data their inverse-modulus estimate gives quadratic growth. The present proof needs control of an infinite sequence of nodal heights under a sign penalty. A separate finite-dimensional constant on each truncation would not justify this passage. The bounded gaps between cells with two separated crossings supply the needed control, uniformly over the noise level.
