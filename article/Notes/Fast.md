# A two-step bound across fast gaps

A long interval dominated by fast rates may have alternating long and short positive arcs. A useful boundary datum is a sign moment, since the unknown heights can span an enormous range. We first give an explicit bound with a rate cap, including an affine refinement at the cut.

Write \(q_j=m_{j+1}/m_j\), \(\alpha_j=A_j+1/2\), \(\gamma_j=B_j+1/2\), and \(X_j=\gamma_j+d_j\) in the notation of the preceding supplements. Let \(L\ge1\) bound all natural exponential rates. On a stretch from \(u\) to \(h=u+2r\), suppose \(q_h\le q\) and choose \(s>0\) with
\[
             X_u\le s^2,\qquad 16q\le s^2,\qquad Ls\le .001.
\]
Then for \(j=u,u+2,\ldots,h-2\),
\[
 \boxed{\quad X_{j+2}\le X_j/4+11q,\qquad
 t_{j+2}\le \min\{\sqrt{X_j}/2,\,(32L X_j^2)^{1/3}\}.\quad}
\]
Consequently \(X_h\le4^{-r}X_u+(44/3)q(1-4^{-r})\). For a prefix starting at zero, one can take \(s=4\sqrt q\) and conclude \(X_h\le16q\) at every even cut satisfying the rate test. These bounds require no assumption about the absence of depressions in the stretch. All sites one step after a controlled site, including \(h+1\), have positive heights and zero depths.

**Proof.** The ratios \(q_j\) are nondecreasing by log convexity. For each \(i\) one has
\[
 m_i\ge p(i)\int_0^{1/L}v e^{-Lv}\,dv>p(i)/(4L^2),\qquad
 \int_0^1p(i+v)\,dv\le p(i)/L+Lm_i\le5Lm_i .
\]
For the second inequality split at \(1/L\). Use the bounds \(x_i\le2m_i\), \(d_i\le(6q_i)^4\), and \(e_i\le.312\) from the selected-lags supplement. At the origin \(X_0\le10q_0\).

Suppose \(X_j\le s^2\). Balance gives
\[
 (1-t_{j+1})^2=e_{j+1}^2+X_j+d_{j+2}-2d_{j+1}
 \le .312^2+s^2+.0017<1 .
\]
Thus \(x_{j+1}>0\), so \(d_{j+1}=0\). This also applies when \(j=h\).

Put \(i=j+2\le h\). If \(x_i\le0\) the claim about \(t_i\) is automatic. Otherwise \(d_i=0\). Set \(a=1-t_{i-1}\), \(b=e_{i-1}>0\), \(g=X_j\). Balance at \(i-1,i\) gives
\[
 a^2-b^2=g,\qquad
 t_i\le\alpha_i\le1-\gamma_{i-1}=(a-b)(2-a-b)
       \le\min\{2\sqrt g,g/b\}.
\]
In particular \(g>0\) and \(t_i\le.002\). The far endpoint \(x_{i+1}\) is positive. Otherwise \(e_i=t_{i+1}=0\) and the neighboring heights of the nonpositive knot are positive, so balance forces \(t_i^2+e_{i+1}^2\ge1\), impossible.

When \(b\le2\sqrt g\), we have \(a\le\sqrt{5g}<3s\). Compare the kernel on the preceding cell with the quadratic through its two roots and curvature \(p(i-a)\). This yields
\[
                 x_i\le p(i-a)ab/2\le p(i)ab .
\]
Here \(e^{La}<2\). The same comparison holds whenever \(La\le.01\). In the following cell the roots are \(t_i,1-e_i\). The negative derivative at the first root has magnitude
\[
 \int_{t_i}^{1-e_i}\frac{1-e_i-v}{1-e_i-t_i}p(i+v)\,dv
 \ge p(i)/(16L).
\]
Indeed, on the first \(1/(2L)\) of this interval the weight exceeds \(1/4\), and the curvature exceeds \(p(i)/2\), since \(Lt_i\le.002\). By convexity \(x_i\ge t_i p(i)/(16L)\). Thus \(t_i\le16Lab\le96Lg<\sqrt g/2\) in this case. For \(b>2\sqrt g\) use \(g/b\) directly.

For the refined estimate split instead at \(b_*=(g/(32L))^{1/3}\ge\sqrt g\). If \(b\le b_*\), then \(a\le2b_*\) and \(La\le2((Ls)^2/32)^{1/3}<.01\). Thus \(t_i\le32Lb_*^2\). If \(b>b_*\), then \(t_i\le g/b_*\). These expressions agree.

Finally, for \(x_i>0\) the first-root upper bound gives
\[
                x_i/m_i\le5Lt_i/(1-t_i)<.003 .
\]
This upper bound also holds for \(x_i\le0\), in which case \(x_{i+1}>0\) follows from both signs on the cell. The entering-root estimate now gives
\[
 2q_i\ge x_{i+1}/m_i\ge e_i((1-e_i)^2-.003)/(1-e_i),
 \qquad e_i\le5q_i .
\]
Since \((6q_i)^4\le q_i\), we get \(X_i\le X_j/4+11q\le s^2\). This closes the induction.

## An affine condition at the first retained site

Let \(h\ge u+2\) be the last controlled site. Put \(T=(32L G^2)^{1/3}\) for any \(0<G\le s^2\) bounding \(X_{h-2}\) from above. Then
\[
 \left|X_h-2x_{h+1}/m_h\right|\le
 T^2+25q^2+(6q)^4+
 \frac{10q}{1-5q}\left(10q+6LT+200L^2q^2\right).
\]
To see this, \(x_h/m_h\le6LT\) by the first root bound. If \(x_h<0\), put \(a=1-t_{h-1}\). Then \(e_{h-1}=t_h=0\), and balance with zero depths on either side gives \(a\le1-t_{h-1}^2\le e_h^2\le25q^2\). The negative-height estimate in the preceding construction gives
\[
 -x_h\le a p(h-a)\le2a p(h)\le200L^2q^2m_h .
\]
The two entering-root bounds with \(e=e_h\) imply
\[
 \left|x_{h+1}/m_h-e\right|
 \le\frac e{1-e}\left(2e+|x_h|/m_h\right).
\]
Substitute in \(X_h=t_h^2+2e-e^2+d_h\) and apply the bounds above.

The first retained equation at \(h+1\) uses the outside contribution \(X_h-1/2\), since the preceding depth enters stationarity with a plus sign on the left. One can use the constant interval directly. Alternatively, the affine enclosure replaces this contribution by \(2y_{h+1}/m_h-1/2\) plus a bounded constant. Freeze the true remainder. The extra term in the reduced objective is a convex quadratic \(y_{h+1}^2/m_h\) plus a linear term, so both monotonicity and the convex optimality argument are preserved. No constraint is needed at \(h+1\), whose true multiplier vanishes. The omitted depths need independent classification if the entire support is requested.

## A remote decision without a prefix solve

Use the example from the locator supplement with rates \(.001,43\), amplitudes \(1,2^{62000000000}\), and let
\[
                   h=999444758,\qquad i=h+2 .
\]
The script fast.py checks by ball arithmetic that \(q_h<1.7\cdot10^{-17}\), \(16q_{h-2}<3.5\cdot10^{-18}\), and the screen leaves just \(h,\ldots,h+3\). With \(L=43\), the prefix bound gives \(X_h<2.72\cdot10^{-16}\) and the affine remainder is below \(7\cdot10^{-22}\). Lag \(h\) cannot be depressed. Indeed at a depression the inward right arc \(b\) would satisfy \(b(1-b)^2\le2q_h\), \(b\le.30\), hence \(b<5q_h\). The local inequalities \(H\le b^4/1.95^2\), \(T_h\le e^{43}\) would contradict \(HT_h>1.75\).

For positivity at \(i\), divide the density and heights by the slow amplitude at \(h+1\). In these units \(p(i-.018)<1.01\) and \(p(i+2)>.99\). Suppose \(Z_i=X_h+d_i<.0003\). The last-lag calculation in the locator supplement gives \(e_i<.188\), \(t_i<.018\), \(X_i<.342\) and \(t_{i+1}>.335\). Curvature from below then gives
\[
              x_{i+1}>.99\cdot.335(1-.312)/2>.11 .
\]
If \(x_i<0\), the preceding crossing is within \(\sqrt{Z_i}<.018\), so \((-x_i)_+\le .018\cdot1.01\). The entering root with curvature bounded above gives
\[
             x_{i+1}\le .188\left(1.01/2+
                       .018\cdot1.01/(1-.188)\right)<.10 ,
\]
a contradiction. By isolation this settles all four candidates. In particular
\[
 \boxed{\quad S_0=\{999444760\},\qquad
         d_{999444760}\ge.0003-2.72\cdot10^{-16}.\quad}
\]
The same singleton is necessary for every width strictly below the displayed lower bound. No heights in the long initial gap have been computed.
