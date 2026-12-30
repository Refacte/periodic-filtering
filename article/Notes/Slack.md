# Uniform slack in the lag count

The previous floor estimate gives a strict inequality at each width. To bound the supremum of the error strictly below two we use a slightly closer spacing of the integer rates. For \(P=\log_4\log_2(1/D)\), \(0<D\le1/2\), and \(\sigma=\log_4(128/127)>0\), the improvement is
\[
 \boxed{\quad
 \min\{2(N-1),\max(0,\lfloor P-1+\sigma\rfloor)\}
 \le C_N(D)\le\min\{2(N-1),P\}.\quad}
\]
Thus the supremum of the additive error is at most \(2-\sigma\). Two remains the best integer constant. The optimal real constant is open.

**Construction.** For each positive count \(k\) we claim that \(1+\lceil k/2\rceil\) rates suffice, with necessary lags exactly \(2,4,\ldots,2k\), whenever
\[
             0\le D\le 2^{-(127/128)4^{k+1}} .
\]
Follow Section 1 of the preceding supplement on counting and locating necessary lags. Keep its centers, slow pole, normalization by the unit first moments, offset formula and terminal values \(E_n=14,\ L_n=62\). For \(i<n\) use
\[
 E_i=4L_{i+1}+4,\qquad
 L_i=4E_i+4=16L_{i+1}+20.
\]
The offsets remain between \(1/5\) and \(1/2\), since the numerator in the offset formula is between \(7.2L_{i+1}+4\) and \(7.5L_{i+1}+4\). Each \(L_i\theta_i\) remains integral. The gap \(E_i-L_{i+1}\) is at least 14, and the minimum rate among the spikes is still 62. Therefore both the moment comparison \(.99\,2^{F_j}\le m_j\le1.01\,2^{F_j}\) and the elementary density estimates hold with the same constants. In particular for large drops the next two knots have the same designated spike as each other. The only properties needed there are the offset interval, the distinct integer rates, the exponent gaps, the center spacing four and \(L_i\le17\delta_j\) on the two indicated sites of a block.

The last positive even-index drop is 14. Its predecessor, when present, is 62. For each positive even \(j\) with \(\delta_j\ge62\),
\[
                   \delta_{j-2}=4\delta_j+4 .
\]
With \(b=2^{-\delta_j}\) the previous estimate in the forward induction thus gives \(X_{j-2}\le(2.2/16)b^4\) at these sites. At the drop 14 the factor remains \(2.2/64\). In either case \(2048+2.2/16<2049\), so all upper estimates of the induction persist, including the constants \(2.2,4.3\) for \(X_j/b\). The starting argument uses only \(\delta_0\ge14\).

**Recovering the lower bound.** At the drop 14, when its index is positive, the earlier argument still gives \(d_j>2^{-63}\). At each positive even site with \(\delta_j\ge62\) we strengthen the intermediate estimate to \(Z_j\ge(10/64)b^4\). Otherwise
\[
 e_j^2\le2\sqrt{Z_j}+2Z_j<(.90b)^2,\qquad
 \sqrt{Z_j}<b^2/2<1/L_i.
\]
For a negative left height the entering-root and tap estimate of that supplement gives
\[
 (-x_j)_+\le (b^2/2)\,9L_i^2m_j<.002m_j .
\]
The last numerical bound already holds at \(\delta=14\) using \(L_i\le17\delta\) and decreases thereafter. It also holds for nonnegative heights. The upper estimate at the next crossing gives
\[
 x_{j+1}<\frac{.90\cdot1.002}{1-.90b}\,b m_j<.91 b m_j.
\]
But \(X_j<.0021\) forces positivity at the following midpoint. Thus
\[
 x_{j+1}\ge .98m_{j+1}-2m_{j+2}
           \ge .97m_{j+1}\ge .97^2 b m_j,
\]
a contradiction. Therefore
\[
 d_j\ge (10-4\cdot2.2)b^4/64
      >2^{-4\delta_j-6}=2^{-(\delta_{j-2}+2)}.
\]
The final zero-drop argument uses the same upper estimate at the preceding drop 14, so \(d_{2k}\ge .0003-4.3\cdot2^{-14}>2^{-15}\). Isolation and the terminal ratio test still exclude all other sites.

**Counting.** For \(k\ge3\) the even drops read backwards start with \(0,14,62,252\). Every earlier step sends \(\delta+2\) to \(4(\delta+2)-2\), so
\[
       \delta_0+2\le254\cdot4^{k-3}=(127/128)4^{k+1}.
\]
For \(k=2\) the largest needed exponent is 63, below \(63.5\), and for \(k=1\) it is 15, below \(15.875\). This proves the claim including the width endpoint. Solving the sufficient width inequality for integer \(k\), with zero as the fallback and the original pole cap, gives the displayed floor bound.
