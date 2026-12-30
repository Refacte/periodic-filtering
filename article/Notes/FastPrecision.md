# Arbitrary accuracy at the remote transition

Here is an independent estimate for the same two rates as in the remote example. It controls the number of retained fast cells needed for high accuracy. We give the constants for that example. The pair sensitivity estimate uses the displayed local ratio bounds and the rate cap. The full depth estimate also uses the verified single-site support, the tail mass and decay bounds, and the curvature lower bound on the two cells around the target.

Keep \(h=999444758\), \(b=h+1\), \(L=43\), and scale the slow component at \(b\) to one. Put \(Q=1.7\cdot10^{-17}\), \(P=2.2\cdot10^{-19}\). Then
\[
 2\cdot10^{-19}<q_j\le Q\ (0\le j\le h),\qquad
 q_j\le P\ (j\le h-2),\qquad q_h>1.6\cdot10^{-17}.
\]
These follow from the rate cap and the moment comparisons at the two indicated rightmost sites.

Fix an integer \(1\le r\le h/2\), \(u=h-2r\), and an integer \(n\ge b+4\). Use only the cells from \(u+1\) through \(n-1\), with terminal height zero. Minimize
\[
              \int_{u+1}^n |K_y|+(2q_u-1/2)y_{u+1}
\]
subject only to the tap constraint \(\beta_{b+1}(y)\ge0\). For any exact minimizer put \(\widehat d=(B_b+A_{b+1})_+/2\). Then
\[
 \boxed{\quad |d_{b+1}-\widehat d|\le
 4(1100\cdot64^{-r}/.99)^{1/3}
       +4(1.01e^{-.001(n-b)}/.99)^{1/3} .\quad}
\]
At \(r=24,\ n-b=100000\) the right side is less than \(2\cdot10^{-13}\). This gives a bound on retained dimension. It makes no assertion about the number of iterations of a particular optimization method. If a desired tolerance would require more fast pairs than exist, start at zero with the true fixed height zero and omit the first error term.

## Sensitivity of one pair

Consider cells \(i-1,i\) at an even \(2\le i\le h\). Supply an incoming scalar
\[
              q_{i-2}/32\le\theta\le17q_{i-2}
\]
and a fixed terminal \(0<y\le2m_{i+1}\). Minimize the two-cell absolute integral plus \((\theta-1/2)x_{i-1}\) in the two earlier heights. A minimizer exists. Indeed the absolute integral of the linear interpolant on a cell is at least half the absolute left height minus half the absolute right height. The change from curvature is at most \(p(j)/12\) on cell \(j\). After summation, a fraction \(1-\theta\) of the absolute integral absorbs the linear term. The remaining positive fraction is coercive in finite dimension, since the absolute integral of the interpolant with terminal zero is a norm. This argument also works on longer records. The stationarity equations are
\[
                 \alpha_{i-1}=1-\theta,\qquad
                 \gamma_{i-1}+\alpha_i=1 .
\]
Both cells therefore take both signs. Sign agreement at a midpoint minimum, traced backwards from \(y\), proves uniqueness.

Write \(a=1-t_{i-1}\), \(c=e_{i-1}\), \(t=t_i,\ e=e_i\). The balances give \(a^2-c^2=\theta\) and \(t\le a-c\le\sqrt\theta\). The first-root bound gives \(x_i\le5Lt m_i/(1-t)<.003m_i\) when positive. The kernel in cell \(i\) is negative at .688, since the Green integral there is at least \(.312\cdot.688^2m_i\), exceeding the chord by the bounds on \(x_i,y\). Hence \(e\le.312\) and \(e\le5Q\) by the entering-root estimate. If \(x_i\le0\) then \(c=t=0\), giving \(a\le e^2\) and \(\theta=a^2\le(5Q)^4\), impossible. If \(x_{i-1}\le0\), then \(a=1\), so \(c^2=1-\theta\). Yet the same test at .688 on cell \(i-1\) gives a negative value since \(x_i\le.003m_i\). Thus all three heights are strictly positive.

Comparing at the preceding roots gives \(x_i\ge p(i)ac/2\). Also \(x_i\le t p(i)/(1-t)\), and \(t\le\theta/c\). Therefore
\[
                   c^3\le4\theta,\qquad
 a\le (4\theta)^{1/3}+\sqrt\theta<2.5\cdot10^{-6}.
\]
As in the fast-gap proof, \(x_i\le p(i)ac\) and \(x_i\ge t p(i)/(16L)\), so \(t\le16Lac\).

Let \(W(\theta,y)=\gamma_i\) at this minimum. We claim
\[
                      0\le W_\theta(\theta,y)<1/64 .
\]
All roots are simple. In local coordinates the right height of the first cell is a function \(H(a,c)\) determined by its two zeros and curvature. The two differentiated equations read \(a\,dx_{i-1}+(1-a)dH=K'(1-a)\,da\) and \(c\,dx_{i-1}+(1-c)dH=K'(1-c)\,dc\). Solving gives
\[
 H_a=\frac{c|K'(1-a)|}{a-c},\qquad
 H_c=\frac{a K'(1-c)}{a-c}.
\]
Curvature between the roots lies between \(p(i)\) and \(2p(i)\), so \(0<H_a/H_c\le2c/a\). At fixed \(y\), write \(A'=d\alpha_i/dx_i>0\). Implicit differentiation of \(\alpha_i=(a-c)(2-a-c)\) gives
\[
 \frac{dc}{da}=\frac{2(1-a)-A'H_a}{2(1-c)+A'H_c}
                 \in[-2c/a,(1-a)/(1-c)] .
\]
This gives a nonsingular local parametrization since \(d\theta/da=2(a-c\,dc/da)>0\). Further \(0<d\alpha_i/d\theta\le3/a\). Indeed for \(v=dc/da\) the derivative is \(((1-a)-(1-c)v)/(a-cv)\). For the upper bound use \(dc/da\ge-2\) when the derivative is negative, and \(a(1-c)>c(1-a)\) when it is nonnegative. Positivity follows by substituting the displayed expression for \(dc/da\).

The second cell has roots \(t,1-e\). Differentiation in its left height gives
\[
 0<\frac{d\gamma_i}{d\alpha_i}\le
 \frac{t}{1-t}+\frac{e|K'(t)|}{(1-t)^2 K'(1-e)}
 \le 2t+40LQ .
\]
Indeed \(|K'(t)|\le5Lm_i\), and \(K'(1-e)\ge((1-e)^2-5Lt)m_i>.9m_i\) by integrating the curvature with the linear weight vanishing at \(t\). Combining the estimates gives
\[
 W_\theta\le96La+120LQ/\sqrt\theta<1/64 .
\]
Local differentiability throughout the interval suffices since the minimizer is unique. All derivative estimates hold at fixed strictly positive \(y\) in the stated range.

## Connecting the pairs without a derivative of the suffix

Temporarily put the true height \(x_n\) at the terminal knot in the reduced problem. Compare a true and an artificial solution with incoming data \(\theta,\theta'\) at a pair. Initially these are \(\gamma_u\) and \(2q_u\). The true restriction is minimizing by the contact equations, since the only nonzero depth is at \(b+1\). At each later pair the incoming data are the previous outgoing moments. Each pair minimizes its own objective with its terminal fixed, since all constraints involving the retained tail begin at the tap \(b+1\) and depend at earliest on height \(b\).

Let the two terminal heights of the pair be \(y,y'\), and its outgoing values \(w,w'\). At the true \(y=x_{i+1}\), which is strictly positive by the fast-gap bound, also consider \(w_* = W(\theta',y)\). Convexity of the pair problem gives
\[
                        (w_*-w')(y-y')\ge0.
\]
This follows by gradient monotonicity, since the other two derivatives vanish for the same incoming parameter. It requires no bounds on \(y'\). The common right-hand problem gives
\[
                        (w-w')(y-y')\le0.
\]
Indeed the remaining variables minimize the same convex suffix objective on the same feasible set with just the two different linear terms \((w-1/2)y\) and \((w'-1/2)y'\), by first-order optimality at the join. Adding the inequalities for the two minima proves the sign. Thus \(|w-w'|\le|w-w_*|\), also when \(y=y'\) by uniqueness at the true terminal. This yields the factor \(1/64\).

To justify iteration, the true outgoing values at every even \(i\) through \(h\) satisfy
\[
                        q_i/4\le\gamma_i\le16q_i .
\]
For the lower bound use induction from \(x_0=0\). The next height is positive with \(t_{i+1}>.68\) by balance and \(e_{i+1}\le.312\), so \(x_{i+1}\ge t_{i+1}^2m_{i+1}\) by integrating up to the crossing. Since \(x_i\ge0\), the entering root gives \(x_{i+1}\le e_i m_i/(1-e_i)\). Thus \(\gamma_i\ge e_i>q_i/4\). The next even height is positive by the pair analysis with the resulting incoming parameter and the next positive odd height. The upper bound uses the fast-gap estimate. The initial difference is at most \(14q_u\). After a step the difference is at most \(14q_{i-2}/64\le14q_i/64\), keeping the artificial parameter in \([q_i/32,17q_i]\). Hence the final difference at \(h\) is at most \(14P\cdot64^{-r}\).

## From flux to depth

Write \(z\) for the artificial minimizer with true terminal. On the suffix from \(b\) the coefficient of the linear term is \(w'-1/2\), with \(q_h/32\le w'\le17 q_h\). Comparing with zero interior heights and using the telescoping bound above gives
\[
 w'|z_b|\le |x_n|+\frac16\sum_{j=b}^{n-1}p(j).
\]
The test is feasible because \(n\ge b+4\). Here \(p(b)<13\), \(\sum_{j\ge b}p(j)<1014\), and \(|x_n|\le p(n)\le1.01 e^{-.001(n-b)}\). The bound on \(|x_n|\) follows from the general height bracket and the ratio of the last two density values. Thus \(|x_b-z_b|<3.5\cdot10^{20}\).

Let the discrepancy energy be the integral of the kernel difference times the sign difference. The first-order inequalities of the two suffix problems imply that this energy is at most
\[
             |w-w'||x_b-z_b|\le1100\cdot64^{-r}.
\]
Next compare \(z\) with the artificial minimizer at terminal zero on the entire retained record. The starting linear term is now the same, and the feasible set in the variable heights is independent of the terminal. Thus the energy is bounded by the boundary term \(|x_n|\,|\Delta B_{n-1}|\le p(n)\). On either cell incident to \(b+1\) the curvature is at least .99. The cubic sign-disagreement estimate of the locator supplement therefore gives a depth discrepancy at most \(4(E/.99)^{1/3}\) for each energy bound \(E\). Adding proves the assertion.

A certified objective gap \(\epsilon\) for a feasible numerical trial at terminal zero adds at most \(8(\epsilon/.99)^{1/3}\) to the depth error. Indeed the midpoint Jensen gap on sign disagreement is the integral of the smaller kernel magnitude, and is at most \(\epsilon/2\). Split the disagreement set of length \(\mu\) on each incident cell according to which magnitude is smaller. The curvature bound for a measurable subset from the locator supplement gives a lower bound \(.99\mu^3/128\) on the integral. Apply the two incident moment comparisons as before.
