# Only even lags can be necessary

Write \(q_j=m_{j+1}/m_j\) and retain the notation \(X_j=\gamma_j+d_j\) of the locator supplement. Here \(m_j=\int_0^1 v p(j+v)\,dv\) for a positive exponential mixture \(p\). On the half-line plateau at width \(1/16\), let \(x_j\) denote the kernel heights and \(d_j\) the nonnegative sample depths. Write \(t_j,e_j\) for the lengths of the two positive end arcs on the cell starting at \(j\). Thus
\[
 \alpha_j=2t_j-t_j^2+e_j^2,\quad\gamma_j=t_j^2+2e_j-e_j^2,
 \quad\gamma_{j-1}+\alpha_j=1+2d_j-d_{j-1}-d_{j+1}.
\]
We use the contact bounds of the selected-lags supplement, in particular \(x_j\le2m_j,\ e_j\le.312,\ d_j\le(6q_j)^4\), and the local ratio and inward arc inequalities there. We prove that
\[
 \boxed{\quad j\ \text{even},\quad q_j\le1/2400
               \quad\Longrightarrow\quad X_j\le16q_j.\quad}
\]
There is no cap on the fastest rate. The estimate applies even if there are earlier depressed samples.

**Parity consequence.** If \(k\) is an odd depressed site then \(k\ge3\). Its local ratio test gives \(q_{k-3}<1/2400\), including \(k=3\) by monotonicity and the stronger left endpoint test. The incoming arc estimate gives \(\gamma_{k-2}\le H_k<.000729\), hence \(\alpha_{k-2}\le2\sqrt{\gamma_{k-2}}<.054\) by the weighted-length bound. The sample at \(k-1\) vanishes. Balance now gives
\[
 X_{k-3}=1+2d_{k-2}-\alpha_{k-2}>.946 ,
\]
contradicting the boxed estimate. Thus every depression occurs at an even index, and so does every necessary lag at every width.

## The two-step estimate

At zero \(X_0\le10q_0\). Take \(i=j+2\), with \(q_i\le1/2400\) and \(X_j\le16q_j\). Set \(L=\log(1/q_j)\), using the natural logarithm, and \(s=4\sqrt{q_j}\). Then
\[
 L\ge7.78,\qquad s<.082,\qquad Ls<.636,\qquad L^2s<5 .
\]
For the last two inequalities the functions \(L^\nu e^{-L/2}\), \(\nu=1,2\), are decreasing in this range. Log convexity gives \(q_j\le p(i)/p(i-1)\), since \(q_j\) is a weighted average of the one-step density ratios starting in \([i-2,i-1]\). Bounding secants of \(\log p\) gives
\[
 p(i-a)\le e^{La}p(i),\qquad
 p(i+v)\ge e^{-Lv}p(i)
 \quad(0\le a,v\le1).
\]
Consequently
\[
 p(i)\le L^2m_i/(1-(1+L)e^{-L})<1.01L^2m_i .
\]

We first show \(t=t_i\le.625s\). If \(x_i\le0\) this is automatic. Otherwise \(d_i=0\). With \(a=1-t_{i-1}\), \(b=e_{i-1}\), balance gives \(a^2\le b^2+X_j\le.312^2+s^2<1\). Thus \(x_{i-1}>0\), \(d_{i-1}=0\), and
\[
 a^2-b^2=X_j,\qquad
 (1-t)^2\ge (1-a)^2+2b-b^2\ge(1-a+b)^2 .
\]
This implies \(t\le a-b\le s\). For \(b\ge.51s\) we get \(t\le(\sqrt{1+.51^2}-.51)s<.625s\). For \(b<.51s\) we have \(a<1.123s\). Comparing the preceding cell with the quadratic through its roots on \([i-a,i]\), of curvature \(p(i-a)\) gives
\[
 x_i\le p(i-a)ab/2
 < .59s^2p(i)< .59\cdot1.01L^2s^2m_i<3s\,m_i .
\]
The first numerical constant uses \(e^{La}\le e^{1.123\cdot.636}\).

At the first crossing the Green identity gives
\[
 (1-t)(m_i-x_i)=t x_{i+1}+
               \int_t^1(w-t)p(i+w)\,dw.
\]
Extending the shifted integral to one full cell bounds it above by
\(m_i q_i^t\), by Jensen applied to the concave power \(z^t\) under the moment weights at \(i\). Since \(x_{i+1}\le2m_{i+1}\),
\[
 x_i/m_i\ge1-\frac{2400^{-t}+2t/2400}{1-t}\ge5t .
\]
For the last inequality, \(1-(6+2/2400)t+5t^2-2400^{-t}\) is concave on \([0,.082]\) and nonnegative at both endpoints. Thus \(t<.6s\) in this second case. This completes the bound on \(t\).

If \(x_{i+1}\le0\), then \(e_i=0\). Otherwise we need an upper bound for \(x_i\) only when \(x_i>0\). In the same Green identity substitute \(w=t+(1-t)v\). On \([i,\infty)\) every secant of \(\log p\) has slope at least \(-L\), so
\[
 x_i/m_i\le1-(1-t)e^{-Lt}<.37 .
\]
The terminal crossing therefore yields
\[
          e_i((1-e_i)^2-.37)\le2q_i .
\]
Using \(e_i\le.312\) first gives \(e_i<.009\), and reinserting this gives \(e_i<4q_i\). Finally \(d_i\le(6q_i)^4\le q_i\), hence
\[
 X_i\le (.625s)^2+8q_i+q_i\le15.25q_i.
\]
This proves the induction by monotonicity of the ratios.
