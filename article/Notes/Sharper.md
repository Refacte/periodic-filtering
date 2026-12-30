# Sharper invariants and the inverse construction

Use the notation of the seventh supplement, on the possible lag sets. Throughout, \(p\) is a positive finite exponential mixture on the raw half-line. All logarithms in the proofs are natural unless a base is displayed. Let \(m_j=\int_0^1 v p(j+v)\,dv\), \(q_j=m_{j+1}/m_j\). These ratios are nondecreasing. Write \(x_j,d_j\) for the plateau heights and depths, \(t_j,e_j\) for the initial and terminal positive lengths on cell \(j\), and
\[
 \alpha_j=2t_j-t_j^2+e_j^2,\quad
 \gamma_j=t_j^2+2e_j-e_j^2,\quad X_j=\gamma_j+d_j.
\]
The balance is \(\gamma_{j-1}+\alpha_j=1+2d_j-d_{j-1}-d_{j+1}\) for \(j\ge1\). The contact facts used below are the two signs in every cell, \(x_i\le2m_i\), \(d_0=d_1=0\), \(e_j\le.312\), \(0\le d_j\le(6q_j)^4\), and isolation with strictly negative height at a depression. The fourth-power estimate follows already from \(b(1-b)^2\le2q_j,\ b\le.30,\ d_j\le H\le b^4/1.95^2\) there.

## Parity from the elementary drop

**Theorem 1.** For every even \(i\) we have
\[
 q_{i+1}\le1/700\ \Longrightarrow\ X_i\le8q_i,\qquad
 q_i\le1/700\ \Longrightarrow\ X_i\le12q_i .
\]
Every positive depth is at an even site.

The original proof used the sharper arc exclusion at \(H=.000729\). We give an independent route using only the elementary \(H\le.0025\) and the local drop bound \(HT>1.75\). Here \(T=1/q_{i-3}\) for \(i\ge4\) and \(T=1/q_1\) at \(i=3\). The sharper threshold will still be useful for the later numerical screening theorem.

**Origin and lookahead.** From \(x_0=0\) and the terminal root, \(e_0(1-e_0)\le2q_0\), hence \(X_0\le2e_0<6q_0\). For any \(l\), the root bound with \(x_{l+1}\ge0\) gives \(x_l\le m_l\). Otherwise the tap at \(l+1\) gives \(x_l\le m_l+p(l+1)/2\). By log convexity and integration on the first half cell,
\[
 p(l+1)\le\sqrt{p(l+1/2)p(l+3/2)}\le8\sqrt{m_l m_{l+1}} .
\]
Thus \(x_l\le1.152m_l\) if \(q_l\le1/700\).

**Two steps.** Put \(i=j+2\), assume \(X_j\le8q_j,\ q_i\le1/700\), and set \(s=\sqrt{8q_j},\ L=\log(1/q_j)\). Then
\[
 s<.107,\qquad Ls<.701,\qquad L^2s<4.59 .
\]
The functions \(L^\nu e^{-L/2}\) for \(\nu=1,2\) decrease in the stated range. The ratio \(q_j\) is an average of \(p(j+v+1)/p(j+v)\) with weights \(v p(j+v)\). Therefore \(p(i)/p(i-1)\ge q_j\). Secants of \(\log p\) give
\[
 p(i-v)\le e^{Lv}p(i),\qquad p(i+w)\ge e^{-Lw}p(i)
 \quad(0\le v\le1,\ w\ge0).
\]
Integrating the latter gives \(p(i)/m_i\le L^2/(1-(1+L)e^{-L})<1.02L^2\).

Write \(t=t_i\). If \(x_i\le0\) then \(t=0\). Otherwise \(d_i=0\). Set \(a=1-t_{i-1}\), \(c=e_{i-1}\). By balance \(a^2\le c^2+X_j<1\), so \(x_{i-1}>0,\ d_{i-1}=0\). Thus
\[
 a^2-c^2=X_j,\qquad (1-t)^2\ge(1-a)^2+2c-c^2\ge(1-a+c)^2 .
\]
In particular \(t\le a-c\le s\). For \(c\ge.455s\), \(t\le(\sqrt{1+.455^2}-.455)s<.65s\). Otherwise \(a<1.10s\). Comparing the previous cell with the quadratic of curvature \(p(i-a)\) through its roots yields
\[
 x_i/m_i\le p(i-a)ac/(2m_i)
 \le e^{1.10\cdot.701}(1.10)(.455)(1.02)L^2s^2/2<2.56s .
\]
At the initial root the Green identity is
\[
 (1-t)(m_i-x_i)=t x_{i+1}+\int_t^1(v-t)p(i+v)\,dv .
\]
Extend the shifted integral to length one. Its ratio to \(m_i\) is then a weighted mean of \(e^{-\lambda t}\) with mean decay factor \(q_i\), hence at most \(q_i^t\) by concavity. This gives
\[
 x_i/m_i\ge1-\frac{700^{-t}+2t/700}{1-t}\ge4t.
\]
Indeed \(1-(5+2/700)t+4t^2-700^{-t}\) is concave and nonnegative at both ends of \([0,.107]\). This proves \(t\le.65s\) in all cases.

If the far height \(y=x_{i+1}\) is nonpositive then \(e_i=0\). Otherwise, for a positive \(x_i\), put \(v=t+(1-t)w\) in the same identity. Since \(p(i+v)\ge e^{-Lt}p(i+w)\),
\[
 x_i/m_i\le1-(1-t)e^{-Lt}<.412 .
\]
This upper bound is automatic for nonpositive \(x_i\). The terminal root gives
\(e_i((1-e_i)^2-.412)\le y/m_i\).
With lookahead \(q_{i+1}\le1/700\), use \(y/m_i\le1.152q_i\). Starting from .312, substitution gives \(e_i<.027\), then \(e_i<2.16q_i\). Without lookahead use \(2q_i\), giving .048 and then \(4.05q_i\). Finally \(d_i<.001q_i\), so the multipliers of \(q_i\) in the two bounds on \(X_i\) are respectively
\[
 8(.65)^2+4.32+.001<8,\qquad 8(.65)^2+8.10+.001<12 .
\]
Induct only on the first assertion. At a final site without lookahead the preceding even site has lookahead by monotonicity of the ratios, so one application of the second estimate suffices.

**Odd exclusion.** If \(k\ge3\) is odd with \(d_k>0\), the elementary drop and monotonicity give \(q_{k-3}<1/700\), also at three. The incoming arc satisfies \(\gamma_{k-2}\le H\le.0025\). For a positive set of length \(l\), \(\gamma\ge l^2,\ \alpha\le2l\). Thus balance and isolation imply \(X_{k-3}=1+2d_{k-2}-\alpha_{k-2}\ge.9\). This contradicts \(X_{k-3}\le12/700\), using the origin directly if needed. This proof does not use the eventual parity conclusion inside the induction.

# A larger common interval of realization

**Theorem 2.** For a finite set \(S\) of \(k\) positive even sites, let \(\ell_j\) be the run lengths on the even grid. Exactly
\[
 1+\sum_j\lceil\ell_j/2\rceil
\]
distinct poles suffice and are necessary to realize \(S_D=\{i:d_i>D\}=S\) simultaneously for \(0\le D\le 2^{-14\cdot4^k}\). The same lower bound applies whenever the prescribed set is realized, at any width.

**Proof.** Select alternate members of each run from the left. All selected sites are separated by at least four. The rank argument of the fifth supplement adds the initial vector at zero and proves the lower bound. One exponential handles the empty set.

Keep the grouping, first-moment normalization and affine functions of Section 2 of the seventh supplement. Explicitly group within runs in pairs from the left and take a last singleton if necessary. If the last site of a group is \(b+1\), write \(r=b-1\). Starting at the right with \(f(t)=-8t\), prepend a line of slope \(-L\) to a line of slope \(-K\), matching its value at \(r\) to the next value at \(b\) plus \(E\). Use
\[
 E=4K+17,\qquad L=4E+17\text{ for a pair},\qquad L=E+1\text{ otherwise}.
\]
For each line use density \(2^{f(t)}/\int_0^1 v2^{-Lv}\,dv\) with its own slope magnitude. The moment at integer \(i\) is the sum of \(2^{f(i)}\).

At \(r\) the advantage over the next line is \(E-K\ge41\), and at \(b\) it is \(E-L\le-1\). Thus each dominant moment term \(W\) satisfies \(W\le m\le3W\) by the two geometric tails. At each cut the slower share changes from at most \(2\cdot2^{-41}\) to at least \(1/2\). These are admissible adjacent labels. The coverage theorem and parity leave only the positive sites \(r,r+2\) per group. For an unwanted singleton predecessor the previous center is at most \(b-4\) if present. As in the earlier construction, \(T_r\le3\cdot2^L\) and \(q_r\le3\cdot2^{-E}\). At \(r=2\) use the initial quotient. A depression would give
\(1.75<HT_r<(15\cdot2^{-E})^4 6\cdot2^E\), impossible since \(E\ge49\).

For a requested last site \(i=b+1\) take \(\delta=J=K\), and for the first of a pair \(i=r\) take \(\delta=E,\ J=L\). The same dominance intervals as before give, with \(z=2^{-\delta}\),
\[
 q_{i-2}\le3z^4/2^{17},\quad q_i\ge z/3,\quad
 m_{i-1}\le3\cdot2^Jm_i,\qquad \delta\ge8,\quad 8\le J\le5\delta.
\]
Specifically the terminal test uses the next line at \(b,b+1\) and retains that line for the lower bound at \(b+2\). At \(r\) of a pair the same line dominates back through \(r-2\). This also proves the bounds at the first pair.

Put \(Z=X_{i-2}+d_i\). Suppose \(Z\le z^4/2048\). The contact bounds of the counting supplement give
\[
 e_i^2\le\alpha_i\le2\sqrt Z+2Z<(.211z)^2,\qquad X_i\le2\sqrt{\alpha_i}+Z<.0021 .
\]
Consequently \(t_{i+1}>.827\) by the short-arc lemma. The first crossing gives \(x_{i+1}\ge t_{i+1}^2m_{i+1}>.227zm_i\).

For \(x_i<0\), put \(v=\sqrt Z\le .0221z^2<1/J\). The previous crossing lies within \(v\). The density bounds \(p(i-1/2)\le24\cdot2^Jm_i\) and \(p(i+1/J)\le2J^2m_i\) follow by integration. The weight on the left endpoint at \(i-v\) is at most \(4/J\). Hence
\[
 p(i-v)\le 2J^2m_i(12\cdot2^J/J^2)^{4/J}\le32J^2m_i .
\]
The negative-height estimate gives \((-x_i)_+\le v p(i-v)<.018m_i\), using the maximum of \(\delta^2 2^{-2\delta}\) at eight. Thus the terminal root gives \(x_{i+1}/m_i\le1.018(.211z)/(1-.211z)<.216z\), a contradiction.

Now \(X_{i-2}\le16q_{i-2}\le48z^4/2^{17}\), so \(d_i>z^4/8192\). This exceeds the proposed width since \(4\delta+13\le L\), and \(L+6\le4(K+6)\) for a singleton or \(16(K+6)\) for a pair. The terminal value is \(8+6=14\). Strict inclusion holds at the width endpoint. The construction gives a sufficient width. Finding the largest common width remains open.

## A check on the construction

For \(S=\{2,4,1002,1004,1006\}\) the group endpoints are \(4,1004,1006\). The two runs have lengths 2 and 3. The separated list \(2,1002,1006\) forces four rates including the initial vector. Starting from 8, the singleton produces 50, then the two pairs produce 885 and 14245. The largest rate in bits is below \(14\cdot4^5=14336\). Moving the last run to the right by any even distance changes only the intercepts.

The program tighter.py uses the new increments of 17. The earlier program pattern.py retains 23 and corresponds to the conditional Lean theorem. In each case the last coordinate of a group is always requested. A singleton can leave the first candidate of the next cut already accounted for by the preceding group. Set membership is tested before any attempted exclusion.
