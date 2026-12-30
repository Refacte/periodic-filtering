# The number of necessary lags

## A local drop of moment ratios

Use the minimizing kernel at width \(1/16\). Its heights are \(x_j\) and its taps are nonnegative. On cell \(j\) write \(t_j,e_j\) for the lengths of the initial and terminal positive arcs, using length zero if missing, and \(A_j,B_j\) for the sign integrals against \(1-v,v\). The letters here refer to the original cells. Recall the contact facts from the preceding supplements. Every cell takes both signs. A depressed sample \(d_i>0\) is isolated, has strictly negative height, and has neighbors of positive height. The first two samples vanish. Set
\[
 m_j=\int_0^1 v p(j+v)\,dv,\qquad R_j=m_{j-1}/m_j\quad(j\ge1).
\]
At a cell root \(v\), the Green formula gives
\[
 0\le(1-v)x_j+v x_{j+1}
       =\int_0^1 G(v,w)p(j+w)\,dw\le(1-v)m_j,
 \qquad G(v,w)=\min(v,w)(1-\max(v,w)).
\]
In particular \(x_j\le2m_j\) for all \(j\). If \(x_{j+1}\ge0\), the root bound gives \(x_j\le m_j\). Otherwise \(x_{j+2}>0\) since cell \(j+1\) takes both signs. The nonnegative tap at \(j+1\) gives
\[
 x_j\le m_j+p(j+1)/2+2x_{j+1}-x_{j+2}\le 2m_j .
\]
Here the right half hat has mass at most \(p(j+1)/2\le m_j\). No size assumption on a previous ratio is needed.

**Local lemma.** At every \(i\) with \(d_i>0\),
\[
 \boxed{\ R_{\max(1,i-2)}>30 R_{i+1}\ } .
\]
In fact if \(i=3\), the stronger left index 2 works as well. A further consequence is that the sufficient test \(R_2\le600\) in the stability supplement can be relaxed to \(R_2\le700\).

To prove this put \(r=i-1,\ s=i+1\). Write \(a,b\) for the inward positive lengths at \(r,s\) and \(H=(1-a)^2\). The moment proof in the finite exhaustion supplement gives, with weak limits allowed,
\[
 \begin{gathered}
 0<b\le .30,\quad H\le .0025,\quad H\le b^4/1.95^2,\quad
 x_r\ge .91m_r,\\
 B_{r-1}+1/2\le H,\qquad
 x_s\ge b(1-b)^2m_{s-1}.
 \end{gathered}
\]
For the last inequality, integrate the curvature between the two central roots with the increasing linear weight zero at the left root and one at the right root. On cell \(i\) that weight dominates the local coordinate up to \(1-b\), since \(a+b\ge1\). Scaling and monotonicity give the factor \((1-b)^2\), followed by a tangent bound over length \(b\). Combining with the height estimate yields
\[
 b(1-b)^2R_s\le2,\qquad H R_s\le
          \frac{2(.30)^3}{(.70)^2(1.95)^2}<.03 .
\]

For the left inequality let \(\delta=e_{r-1}\). Then \(2\delta-\delta^2\le H\) and \(\delta/(1-\delta)\le.51H\), so
\[
 x_r\le .51 H(m_{r-1}+(-x_{r-1})_+).
\]
If \(x_{r-1}<0\), balance forces \(x_{r-2}>0\), hence \(r\ge3\). Indeed a nonpositive left neighbor would make the intervening cell nonpositive. If \(t\) is its initial positive length, balance gives \(t^2\ge1-\delta^2\). The lower root bound gives
\[
 -x_{r-1}\le(1-t)x_{r-2}/t\le2H^2 x_{r-2}\le4H^2m_{r-2}.
\]
The ratios are nonincreasing by log convexity of \(m_j\). Take \(T=R_{r-1}\) if \(r\ge3\), and \(T=R_r\) otherwise. In all cases
\[
 .91\le x_r/m_r\le .51(HR_r)(1+4H(HT)),\qquad R_r\le T.
\]
If \(T\le30R_s\), the right side is at most \(.51(.90)(1+4(.0025)(.90))<.91\). This proves the lemma, including its left-end cases. If \(i\ge3\) and \(R_2\le700\), then \(T\le700\) and the upper bound is at most \(.51(1.75)(1+4(.0025)(1.75))<.91\). Thus only lag two can be depressed at the plateau in that regime.

## Counting drops by rank

Write \(m_j=\sum_{\nu=1}^N c_\nu q_\nu^j\), where \(q_\nu\in(0,1)\) and the \(c_\nu\) are positive. This follows by separating the exponentials in the cell integral. Take any finite increasing list of \(m\) depressed knots. Select the first, third, fifth and so on, denoting them by \(i_1,\ldots,i_l\) with \(l=\lceil m/2\rceil\). Isolation separates the selected indices by at least four. Set \(a_0=0\) and \(a_j=i_j+1\). Since \(a_{j-1}+1\le\max(1,i_j-2)\), the local lemma gives
\[
 R_{a_{j-1}+1}>16R_{a_j}.
\]
Chaining these inequalities uses \(R_{a_j}\ge R_{a_j+1}\). Now form unit vectors in \(\mathbb R^N\),
\[
 v_a=\left(\sqrt{c_\nu q_\nu^a/m_a}\right)_{\nu=1}^N.
\]
For \(a=a_j<b=a_k\), shift one exponent up and the other down inside the scalar product. Cauchy--Schwarz gives
\[
 0\le \langle v_a,v_b\rangle
 \le\sqrt{\frac{m_{a+1}m_{b-1}}{m_am_b}}
 =\sqrt{\frac{R_b}{R_{a+1}}}\le 4^{-(k-j)} .
\]
The off-diagonal absolute row sums of the Gram matrix are bounded by \(2\sum_{j\ge1}4^{-j}=2/3\). The diagonal is one, so the vectors are independent. Indeed a nonzero relation is impossible on taking the inner product with a vector whose coefficient has largest absolute value. Thus \(l+1\le N\) and \(m\le2(N-1)\). Since this bounds every finite list, it also excludes infinitely many depressions. This proof needs no prior finite-prefix estimate.

The rank bound counts the entire plateau depression set. At a specified noise level the required lags form its subset \(S_D\). The next section constructs equality with all the required lags active at once.

## How width limits the count independently of the bank

Index the parameters of the local lemma by the depression they describe. Its proof gives \(H_kT_k>1.75\) at every depression, since the same substitution of 1.75 gives a contradiction. For any two depressed indices \(i<k\) we have
\[
                   d_i\le H_i< H_k^4/2 .
\]
Indeed if \(k=i+2\), the inward arc at the right of cell \(i\) gives \(b_i\le2b_i-b_i^2=B_i+1/2\le H_k\). Otherwise \(R_{i+1}\ge T_k\), giving
\[
 b_i(1-b_i)^2\le 2/R_{i+1}< (8/7)H_k.
\]
Using first \(b_i\le .30\) and \(H_k\le .0025\) gives \(b_i<.006\), then \(b_i\le1.16H_k\). In either case \(H_i\le b_i^4/1.95^2<H_k^4/2\). This bound relates auxiliary heights of the arcs. It does not replace \(H_k\) by the possibly smaller depth \(d_k\).

Define
\[
 u_1=1/400,\qquad u_{m+1}=u_m^4/2,\qquad
 u_m^3/2=(u_1^3/2)^{4^{m-1}}.
\]
If \(|S_D|\ge m\), applying the estimate backwards from the last of any \(m\) required coordinates gives \(D<u_m\). In particular for every bank, irrespective of the rates or their number, a single coordinate suffices at
\(D\ge 1/51200000000\). For three required lags one needs \(D<7.276\cdot10^{-44}\).
These are sufficient exclusions, without a claim of sharp numerical constants. The growth order and its leading coefficient will be sharp.

## A stronger exclusion from the sharp half-line proof

For convex nonincreasing raw densities, the comparison in the stability supplement gives the stronger bound
\[
                \boxed{\ 1-a<.027,\qquad H<.000729\ }
\]
at every depression. We spell out why the comparison extends to small \(d\). The first balance gives \((1-t_0)^2=h(b)+d+e_0^2\) with \(h(b)=2b-b^2\), as soon as the next height is positive. We verify that sign below. As in the stability supplement, put \(u_*=(1+U)b_*\), where \(d_c=U^2\) and \(b_*^2=2U+U^2\).

Suppose \(1-a\ge.027\). Since \(a^2+b^2=1+2d\), we have \(b^2\ge1-.973^2\), so \(b>.2308\). In particular
\[
 \begin{aligned}
 h(b)+d&>.40833>h(b_*)+d_c>.40808,\\
 (2-a)b&>.237>u_*>.23621,\qquad 2-a+b>1.256 .
 \end{aligned}
\]
For the numerical comparisons use \(.0261537<U<.0261538\) and \(.2301987<b_*<.2301988\) from the reference enclosure.

At \(s=i+1\) the sample is zero, so even before determining the next height, \((1-t_0)^2=h(b)+d+e_0^2-z_{s+1}\). Thus \(t_0<.37\). If \(x_{s+1}\le0\), its neighbors have zero samples, hence \(1\le t_0^2+e_1^2\) by balance, impossible since \(e_1\le.312\). This also shortens the original proof. The height is positive, giving the asserted balance.

The upward jump condition and convexity still give (S) of that supplement. Its entire entry test uses only the displayed bounds, the two secant inequalities, the first balances and the terminal rules. It yields \(e_0>.234\). The strict comparisons with \(u_*\) and \(h(b_*)+d_c\) now yield \(e_0<E_0,\ -.43(E_0-e_0)\le t_0-T_0\le.37(E_0-e_0)\) and \(E_0-e_0>.30\ell\) exactly as there. No later step uses \(d\ge d_c\). The local window starts at \(s\) and extends to \(s+n+3\). Alternating growth is impossible, proving the exclusion.

Consequently \(T_k>1.75/.000729>2400\). For \(k\ge3\), \(T_k\le R_2\), so the original lag-two theorem holds whenever \(R_2\le2400\). In the hierarchy one may start with \(u_1=.000729\), giving
\[
 |S_D|\ge2\ \Longrightarrow\ D<1.413\cdot10^{-13},
 \qquad
 |S_D|\ge3\ \Longrightarrow\ D<1.989\cdot10^{-52}.
\]
These sharpen the earlier elementary exclusions. Neither proof identifies the largest possible ratio cutoff.

