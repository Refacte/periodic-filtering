# Locating all the necessary lags

The problem is to find the indices at which the plateau sample depth exceeds the requested width \(D\). The search can be separated from the decision. We first find at most \(4(N-1)\) possible locations using scalar sums, without solving the recovery problem or scanning the intervening grid. Then a finite contact calculation can certify the subset. We also give a residual alternative with a uniform truncation bound.

We use the half-line model and the contact and moment inequalities in the preceding supplement on selected lags. The density before normalization is
\[
 p(t)=\sum_{\nu=1}^N A_\nu e^{-\lambda_\nu t},\qquad
 A_\nu>0,\quad 0<\lambda_1<\cdots<\lambda_N.
\]
At width \(1/16\) let \(x\) denote the minimizing kernel heights, \(g_*\) the maximizing signal, and \(d_i=-g_*(i)\). At noise radius \(A=D/2\) the required set \(S_D=\{i:d_i>D\}\) is the smallest possible set of differing coordinates in a comparison charging the full price of order preservation. In the normalized model one such comparison is \(R(-h)\le R(h)\) for \(h_i=(d_i-D)_+\). This set need not coincide with the negative coefficients of a linear filter.

## Four locations per split

Write \(q_\nu=e^{-\lambda_\nu}\),
\(c_\nu=A_\nu(1-(1+\lambda_\nu)q_\nu)/\lambda_\nu^2\) and
\[
 m_j=\sum_\nu c_\nu q_\nu^j,\qquad
 R_j=m_{j-1}/m_j,\qquad
 \pi_j(\nu)=c_\nu q_\nu^j/m_j .
\]
For each split \(l=1,\ldots,N-1\) let \(s_l(j)=\sum_{\nu\le l}\pi_j(\nu)\) be the share on the slower side of the split. This share is increasing and tends to one. Indeed the odds are multiplied at each step by the ratio of two averages of the \(q_\nu\). Every term in the numerator average exceeds every term in the denominator average.

**Search.** Find an integer \(b_l\ge0\) such that
\[
 s_l(b_l)>2/5,\qquad b_l>0\ \Longrightarrow\ s_l(b_l-1)<3/5 .
\]
At each query certify either \(s_l(j)<3/5\) or \(s_l(j)>2/5\), using either outcome in the overlap. Call these outcomes low and high. A high result at zero returns zero. Otherwise double from one up to a high result, then bisect between the retained low and high endpoints until adjacent. The overlap eliminates the need to determine exact equality. No monotonicity of the rounded labels is required. A split returning zero contributes no candidates. For each positive result retain
\[
             \{b_l-1,b_l,b_l+1,b_l+2\}\cap[2,\infty).
\]

**Coverage theorem.** The union contains every positive plateau depth, including arbitrarily small ones. To see this, fix \(i\) with \(d_i>0\), let \(a=\max(0,i-3)\), \(b=i+1\), and use the local drop \(R_{a+1}>30R_b\). Under \(\pi_a\) the mean of \(q_\nu\) is \(1/R_{a+1}\), and under \(\pi_b\) the mean of \(1/q_\nu\) is \(R_b\). Split at \(q_\nu\ge1/(5R_b)\). Markov's inequality in the two directions gives
\[
         s_l(a)\le5 R_b/R_{a+1}<1/6,\qquad
         1-s_l(b)\le1/5 .
\]
Both sides are nonempty. Monotonicity now forces \(a<b_l\le b\), as claimed. The case \(i=2\) uses \(a=0\). For one pole the list is empty.

The search makes \(O(N\log(2+B))\) split queries where \(B\) is the largest first index with share at least \(3/5\), using zero for the empty list. Direct sums cost \(O(N^2\log(2+B))\) real operations with exponential evaluation at a specified index counted as one operation. These are query and arithmetic counts. High precision and large exponents have additional costs. Cache the weights to reuse a repeated index. If \(s_l(0)\) is extremely small, a first crossing is still finite by the lower factor \(q_l/q_{l+1}>1\) for the odds.

Finally set \(T_i=R_2\) if \(i=3\) and \(T_i=R_{\max(1,i-2)}\) otherwise. Delete an index if \(T_i\le2400\) or \(T_i\le30R_{i+1}\) is certified, using the last part of Section 2 of the preceding supplement. Retain uncertain comparisons. Call the resulting set \(C\). These tests keep the entire possible support \(S_0\). A test that discards only depths below the requested width cannot justify the complementary slackness reductions below.

## Eliminating the proposed zero taps

Let \(n\ge5\) with \(n>1+\max(C\cup\{0\})\). Hold the unknown true value \(x_n\) fixed for the moment, and set \(x_0=0\). For trial heights \(y\) let \(K_y\) have those endpoint values and curvature \(p\) on each cell. Write \(A_j(y),B_j(y)\) for the two sign integrals against \(1-v,v\) in local coordinates, and put
\[
 \begin{aligned}
 F_j(y)&=B_{j-1}(y)+A_j(y),&
 M_j&=\int_0^\infty (1-|t-j|)_+p(t)\,dt,\\
 \beta_j(y)&=M_j+2y_j-y_{j-1}-y_{j+1},&
 J(y)&=\int_0^n |K_y|.
 \end{aligned}
\]
Only interior \(j\) are used. The true prefix uniquely minimizes \(J\) under just \(\beta_j(y)\ge0\) for \(j\in C\). In fact the gradient of \(J\) is \(F\) by dominated convergence. Its true value is \(F_j(x)=2d_j-d_{j-1}-d_{j+1}\), with \(d_0=d_n=0\). Thus
\[
 J(y)-J(x)\ge\sum_{j\in C}d_j(\beta_j(y)-\beta_j(x))\ge0
\]
by complementarity. If there is another minimum, equality at the midpoint disallows opposite kernel signs on any open part of a cell. The true kernel changes sign inside every cell. Since the difference is affine and vanishes at zero, the first interior crossing identifies the next endpoint and induction identifies all heights. This is why we can ignore taps outside \(C\) when validating a solution.

Propose a subset \(I\subseteq C\) of positive depths with no two consecutive indices. Enforce \(\beta_j(y)=0\) at \(j\in I\) by setting
\[
               y_j=(y_{j-1}+y_{j+1}-M_j)/2.
\]
The two neighbors are free. In the ordered list of free knots, including the endpoints, successive gaps have length one or two. The reduced derivative at an interior free knot is
\[
 G_j=F_j+\frac12\sum_{i\in I,\ |i-j|=1} F_i .
\]
It is continuous and depends only on this free variable and its two nearest free neighbors. Its dependence on all three variables is nondecreasing. Indeed on each of the two adjacent free intervals the interpolated height depends on the free endpoints with nonnegative coefficients. The sign integrals use nonnegative weights and the zero set of every cell is finite.

## Two alternating corners and two more tests

Give every free interior height a proposed closed interval of positive length, and the terminal height a proven enclosure. The following tests suffice.

* Evaluate at the two corners alternating lower and upper heights along the list of free knots. Require \(G_j<0\) when the chosen height is low and \(G_j>0\) when it is high. The initial endpoint is always zero. These two evaluations bound every face because the worst neighbors of a low site are both high, and conversely. Thus for every true terminal height in the given enclosure, the rectangular intermediate value theorem gives an interior zero of all the reduced derivatives.
* Extend the all-low and all-high free arrays by the elimination formula. For \(j\in C\setminus I\), require \(M_j+2 y_j^{\rm low}-y_{j-1}^{\rm high}-y_{j+1}^{\rm high}>0\). For \(i\in I\), require \(F_i(y^{\rm low})>0\).

At a zero of \(G\) define the multipliers to be \(F_i/2\) on \(I\) and zero elsewhere. The tests make these positive on \(I\), give feasibility on \(C\), and ensure the full stationarity equations \(F_j=2d_j-d_{j-1}-d_{j+1}\). The preceding optimality argument proves equality with the true prefix. The multipliers are unique, since the difference would have zero second differences and zero boundary data. It follows that \(I=S_0\) and
\[
            \boxed{\ F_i(y^{\rm low})/2\le d_i
                            \le F_i(y^{\rm high})/2\quad(i\in I).\ }
\]
Return a required lag when the lower endpoint is strictly above \(D\), exclude it when the upper endpoint is at most \(D\), and otherwise report it as unresolved. This verifies all widths from the same box. No uniqueness or accuracy assumption on the numerical proposal enters these tests.

**Terminal enclosure.** One may always use \([-m_{n-1},2m_n]\), by the height bounds proved below. For a sharper option, suppose \(p(n)>.98p(n-4)\). Then \(0<x_n<.16p(n)\). Indeed if \(x_j\le0\) for \(j=n-1\) or \(n\), balance and the terminal bound .312 give \(t_{j-1}>.94\) on the entering cell. The left height must be positive. The two root estimates give
\[
 .94p(j)/2<x_{j-1}\le
 \frac{.312}{1-.312}\big(m_{j-2}+m_{j-3}\big)
 \le \frac{.312}{.688}\,p(n-4),
\]
impossible since \(.94\cdot .98/2>.312/.688\). With both final heights positive the curvature comparison gives \(2x_n\le .312p(n-1)\), as required.

**Implementation.** The file locate.py uses ball arithmetic for the pole sums and every test, with exact rational input strings. A cell with endpoints \(x,y\) has kernel
\[
 (1-v)x+vy+\sum_\nu\frac{A_\nu e^{-\lambda_\nu j}}{\lambda_\nu^2}
       \big(e^{-\lambda_\nu v}-1-v(e^{-\lambda_\nu}-1)\big).
\]
A strictly negative interior anchor and convexity permit bisection from each endpoint. An inconclusive step keeps the wider bracket. With positive lengths \(t,e\) at the two ends, the moments are \(2t-t^2+e^2-1/2\) and \(t^2+2e-e^2-1/2\). Failure to find an anchor or verify a sign rejects the proposed certificate. Each successful corner pass has work linear in the cut length for fixed \(N\) and fixed bisection and precision budgets. The cost of finding a successful box is separate. The optional search in propose.py may enumerate several active sets, and can fail. It uses numerical least squares. The file twobox.py uses higher precision and a tridiagonal Newton step. Neither is trusted by the verifier.

## A certified change of support

For a concrete bank, normalize
\[
                p(t)=2e^{-.001t}+2^{149}e^{-43t}.
\]
The last record in lagboxes.json has \(n=51\) and gives
\[
 \begin{aligned}
 2.397837\cdot10^{-17} &<d_2<2.397839\cdot10^{-17},\\
 .000494872760 &<d_4<.000494872763.
 \end{aligned}
\]
All other depths vanish. Thus the required set is \(\{2,4\}\) at \(D=10^{-17}\), \(\{4\}\) at \(10^{-16}\), and empty at \(.0005\). The same box certifies all three answers. A width inside the computed enclosure of \(d_2\) leaves only lag 2 undecided.

As a separate test of location alone, take rates \(.001,43\) and amplitudes \(1,2^{62000000000}\). The search uses 61 comparisons and 65 distinct moment indices. It returns the four candidates \(999444758\) through \(999444761\). This computation does not certify positivity at any of those positions. A direct prefix check there would be very expensive. The next section gives finite accuracy guarantees for depth decisions, with work still depending on the last candidate.
