# Exactly which sets can occur?

The plateau depths \(d_i\) determine \(S_D=\{i:d_i>D\}\), the smallest set of differing samples on which one comparison can charge the full minimax price of order preservation at width \(D\). The preceding section shows that all these indices are even. We now prove the converse, including the exact pole budget. The slopes and intercepts are integers, and the unnormalized component moments at integer knots are powers of two.

**Support theorem.** Let \(S\) be a finite subset of \(\{2,4,6,\ldots\}\), with \(k=|S|\). Decompose it into maximal runs of successive even numbers, with lengths \(l_1,\ldots,l_m\), and put
\[
        g=\sum_{\nu=1}^m\lceil l_\nu/2\rceil .
\]
Every realization of \(S_D=S\) requires at least \(g+1\) distinct poles. Conversely, one bank of exactly \(g+1\) poles has
\[
       \boxed{\quad S_D=S\qquad
             (0\le D\le 2^{-16\cdot4^k}).\quad}
\]
The sufficient width depends only on the count. The lag positions may be arbitrarily far apart. In particular this classifies the possible zero-width sets for each pole budget. For example \(\{2,4,1002,1004,1006\}\) requires exactly four poles. The statement does not assign a sharp transition width to a prescribed set.

For necessity take alternating members of each run, starting with the first. The selected \(g\) indices have gaps at least four, even across runs. Apply the Gram argument in Section 2 of the selected-lags supplement directly to these indices, adjoining the initial vector at zero. Each transition gives the required factor 16 in the moment ratios. Thus the \(g+1\) vectors are independent. For an empty set a single exponential suffices.

## The moment schedule

For \(k>0\) group each run into consecutive pairs from the left, with a final singleton if needed. Index the groups in increasing order by \(j=1,\ldots,g\). Write \(b_j+1\) for the final site of group \(j\), \(r_j=b_j-1\). A pair requests both \(r_j,r_j+2\), a singleton requests just \(r_j+2\). The positive odd integers \(b_j\) have gaps at least two. A pair has \(r_j\ge2\) and its center \(b_j\) is at least four beyond the preceding center if present.

Work backwards starting with \(L_{g+1}=8\). At group \(j\) set
\[
 E_j=4L_{j+1}+23,\qquad
 L_j=
 \begin{cases}
 4E_j+23 &\text{for a pair},\\
 E_j+1 &\text{for a singleton}.
 \end{cases}
\]
Use affine functions \(f_j(t)\) of slopes \(-L_j\). Start with \(f_{g+1}(t)=-8t\) and impose
\[
 f_j(r_j)=f_{j+1}(b_j)+E_j .
\]
For \(w(L)=\int_0^1 v 2^{-Lv}\,dv\) take, before normalizing the mass,
\[
           p(t)=\sum_{j=1}^{g+1} 2^{f_j(t)}/w(L_j).
\]
Thus \(m_i=\sum_j W_j(i)\) where \(W_j(i)=2^{f_j(i)}\). These are ordinary exponential poles with natural rates \(L_j\log 2\). Positive rescaling changes none of the depths.

At \(r_j\) the log advantage of component \(j\) over \(j+1\) is \(E_j-L_{j+1}\ge47\). At \(b_j\) it is \(E_j-L_j\le-1\). The advantage decreases with the index. Thus on integer positions from \(b_{j-1}\) through \(r_j\), component \(j\) is largest. Use zero as the first left endpoint and allow the final component to extend indefinitely. At each such position
\[
             W_j(i)\le m_i\le 4W_j(i).
\]
Indeed adjacent terms on either side decrease by at least a factor of two moving away from the largest. For the split between \(j\) and \(j+1\), the share of the slower side at \(r_j\) is at most \(2\cdot 2^{-47}\), and at \(b_j\) is at least \(1/2\) since the faster side sums to at most \(W_{j+1}(b_j)\). We can take the cut to be \(b_j\). The coverage and parity theorems leave only \(r_j,r_j+2\) when positive.

## A local test for positive depth

Here is the quantitative step. At an even site \(i\ge2\), suppose \(\delta\ge8,\ 8\le L\le7\delta\) and
\[
 q_{i-2}\le4\cdot2^{-4\delta-23},\qquad
 q_i\ge 2^{-\delta}/4,\qquad
 m_{i-1}\le 4\cdot 2^L m_i .
\]
Then \(d_i>2^{-4\delta-17}\). Put \(z=2^{-\delta}\). The preceding parity estimate gives \(X_{i-2}\le 2^{-17}z^4\). We prove \(Z_i=X_{i-2}+d_i>2^{-16}z^4\).

Suppose the reverse weak inequality. By the local and short-arc estimates from Section 1 of the counting supplement,
\[
 X_i\le5Z_i^{1/4}\le5z/16<.0021,\quad
 t_{i+1}>.827,\qquad e_i\le2Z_i^{1/4}\le z/8 .
\]
The first root in cell \(i+1\) gives \(x_{i+1}\ge t_{i+1}^2m_{i+1}\). Indeed in local coordinates with \(t=t_{i+1}\) the height is \(\int_0^t v p(i+1+v)\,dv-tK'(t)\). The derivative at this first crossing is nonpositive. Scale the integral and use monotonicity. Hence \(x_{i+1}>.17 z m_i\).

If \(x_i<0\), the preceding root is within \(v=\sqrt{Z_i}\le z^2/256<1/L\). To control the local density use
\[
 p(i-1/2)\le8m_{i-1},\qquad p(i+1/L)\le2L^2m_i.
\]
These follow by short integrations. In the log convex interpolation at \(i-v\) the weight of the left endpoint is at most \(4/L\). Thus
\[
 p(i-v)\le 2L^2m_i(32\cdot2^L)^{4/L}
             \le256L^2m_i .
\]
The negative-height inequality from the counting supplement gives
\[
 (-x_i)_+\le v p(i-v)\le z^2 L^2m_i<.05m_i .
\]
Here \(49\delta^2 2^{-2\delta}\) is decreasing from \(\delta=8\) onward. The bound holds also for \(x_i\ge0\). The terminal root in cell \(i\) now gives \(x_{i+1}\le 1.05m_i(z/8)/(1-z/8)<.14 z m_i\), impossible. Subtracting the incoming bound proves the local test.

## Closing the construction

For the last site \(i=b_j+1\) of each group take \(\delta=L=L_{j+1}\). The moment bracket gives
\[
 q_{r_j}\le4\cdot2^{-E_j},\quad
 q_i\ge 2^{-L_{j+1}}/4,\quad m_{i-1}/m_i\le4\cdot2^{L_{j+1}} .
\]
The lower quotient uses the single component \(j+1\) in the numerator even when the next center is close. For a pair also test \(i=r_j\) with \(\delta=E_j,\ L=L_j\). Here \(r_j-1\) and \(r_j\) are in the dominance region of \(j\), giving
\[
 q_{r_j-2}\le4\cdot2^{-L_j},\qquad
 q_{r_j}\ge 2^{-E_j}/4,\qquad
 m_{r_j-1}/m_{r_j}\le4\cdot2^{L_j}.
\]
In this case \(L_j\le7E_j\). Thus every requested site passes.

If a singleton leaves an extra positive candidate \(r_j\) outside \(S\), the previous center, if any, is at most \(b_j-4\). The left test ratio \(T_{r_j}\) is at most \(4\cdot2^{L_j}\) by dominance at \(r_j-3\) and \(r_j-2\), using knots zero and one for \(r_j=2\). At a depression the inward right length would be less than \(5q_{r_j}\), giving
\[
 H T_{r_j}< (20\cdot2^{-E_j})^4\,4\cdot2^{E_j+1}<1.75
\]
since \(E_j\ge55\). This contradicts the local ratio lemma. If \(r_j=0\) it cannot be depressed. If it was requested by a previous pair no exclusion is needed.

Each depth just obtained exceeds \(2^{-L_1}\), since \(4\delta+17\le L_j\) in the corresponding tests. A singleton has \(L_j+8=4(L_{j+1}+8)\), and a pair has \(L_j+8\le16(L_{j+1}+8)\). Therefore \(L_1+8\le16\cdot4^k\), proving the stated uniform range. The procedure uses just one affine update per group. The binary lengths of the rate and amplitude exponents grow at most linearly in \(k+\log(2+\max S)\). Literal expansion of the amplitudes can be prohibitive.
