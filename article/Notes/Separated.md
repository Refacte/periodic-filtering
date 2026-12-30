# Explicit sharpness with separated rates

## A counterexample with only two poles

For a concrete instance, normalize to mass one the function
\[
             p(t)=2^{-t/8}+2^{8192(17/8-t)} .
\]
At width \(1/16\) its maximizing signal has exactly two nonzero samples, at lags 2 and 4. Their depths exceed \(2^{-6241}\) and \(2^{-385}\), respectively. In fact the estimates below give at least \(2^{-6240}\) and \(2^{-384}\). At \(D=2^{-6241}\), or at zero and every intermediate width, the full price requires both coordinates. Every comparison differing at just one coordinate has strictly smaller price. This disproves the unconditional single-coordinate assertion even with freedom to choose the coordinate.

The exponents make this a proof example. No floating-point evaluation of the density is needed. The slow and fast masses in the example are very different. The earlier result allowing an arbitrary prescribed mass split concerns the universal clipping threshold, a separate assertion.

## Two local estimates with no smallness assumptions

Keep the notation of Section 2. At every cell write
\[
 \alpha_j=A_j+1/2=2t_j-t_j^2+e_j^2,\qquad
 \gamma_j=B_j+1/2=t_j^2+2e_j-e_j^2.
\]
The integral against the two linear hats gives
\[
 \gamma_{j-1}+\alpha_j
       =1-d_{j-1}-d_{j+1}+2d_j\qquad(j\ge1).
\]
We use \(d_j\le .0017\) and \(e_j\le .312\), both already available independently of the sharp half-line result. We also use
\(\gamma_j\le2\sqrt{\alpha_j}\) and \(1-\gamma_j\le2\sqrt{1-\alpha_j}\).
Indeed the two moments of the positive set are each twice a weighted length. For any set of length \(u\) in the unit interval its left weighted length after doubling is at least \(u^2\), by packing it at the right edge. Its right weighted length after doubling is at most \(2u\). Apply the same argument to the negative set.

Put \(X_j=\gamma_j+d_j\) and \(Z_j=X_{j-2}+d_j\) for \(j\ge2\). Here \(X\) is a local moment quantity, distinct from the constant-curvature profile in the preceding supplement. Our two estimates are
\[
 \boxed{\quad X_j^4\le625 Z_j,\qquad
 Z_j\ge \left(\frac{p(j+2)}{256p(j-1/16)}\right)^4 .\quad} \tag{1}
\]
For the first, assume \(Z_j\le1\), since otherwise \(X_j\le1.0017\) suffices. Then
\[
 1-\alpha_{j-1}\le Z_j,\qquad
 1-\gamma_{j-1}\le2\sqrt{Z_j},\qquad
 \alpha_j\le2\sqrt{Z_j}+2d_j\le4\sqrt{Z_j}.
\]
It follows that \(\gamma_j\le4Z_j^{1/4}\) and \(X_j\le5Z_j^{1/4}\).

For the second inequality assume \(Z_j<2^{-32}\), as otherwise it follows from monotonicity. Put \(P=p(j-1/16)\) and \(q=p(j+2)\). Then \(e_j\le2Z_j^{1/4}\) and
\[
 1-\alpha_{j+1}\le X_j+.0017\le 5/256+.0017.
\]
Since \(e_{j+1}\le.312\), this forces \(t_{j+1}>1/2\). The curvature comparison at that root gives
\[
                 x_{j+1}\ge q t_{j+1}(1-e_{j+1})/2\ge q/8.
\]
If both endpoints are nonnegative, compare with the quadratic of curvature \(q\) through the two roots. If the far endpoint is negative, use the chord identity at the first crossing.

It is important to control a large negative \(x_j\) without paying the entire preceding moment. In that case \(e_{j-1}=0\), so \(1-t_{j-1}\le\sqrt{Z_j}<1/16\). The root identity at \(t=t_{j-1}\) yields
\[
 x_{j-1}\ge\int_0^t v p(j-1+v)\,dv\ge m_{j-1}-P .
\]
The nonnegative tap at \(j\) gives
\(x_{j-1}\le m_{j-1}+P/2+2x_j-x_{j+1}\). Hence \((-x_j)_+\le P\) in all cases. As \(x_{j+1}>0\), the terminal crossing in cell \(j\) now gives
\[
 \frac{q}{8}\le x_{j+1}
 \le\frac{e_j}{1-e_j}\left(m_j+(-x_j)_+\right)
 \le6Z_j^{1/4}P .
\]
This proves (1), including the case of a vanishing trial deficit by contradiction.

We need two starting estimates,
\[
 X_0\le10m_1/m_0,\qquad d_j\le(6m_{j+1}/m_j)^4 . \tag{2}
\]
Indeed \(x_0=0,\ t_0=0\), and the root at \(1-e_0\) gives
\(x_1\ge e_0(1-e_0)^2m_0\) by retaining only the part of the Green integral to the left and scaling. Use \(x_1\le2m_1\), \(e_0\le.312\) and \(X_0\le2e_0\). For any depression, Section 2 gives \(d_j\le H\le b^4\) and
\(b(.70)^2m_j\le x_{j+1}\le2m_{j+1}\). Otherwise the second estimate is automatic.

## Realizing any prescribed count

Fix \(k\ge1\) and \(n=\lceil k/2\rceil\). For \(i=1,\ldots,n\) let
\[
 r_i=4(i-1)+
 \begin{cases}2& k\ \text{even},\\0& k\ \text{odd},\end{cases}
 \qquad L_i=8192\cdot256^{n-i}.
\]
Before normalization take the \(n+1\) poles
\[
             p(t)=2^{-t/(4n+4)}+
                    \sum_{i=1}^n2^{\,L_i(r_i+1/8-t)} . \tag{3}
\]
Positive scaling changes no maximizing signal. We prove that the nonzero samples are exactly at \(2,4,\ldots,2k\).

For one block write \(r=r_i,\ L=L_i,\ w=2^{-L/256}\le2^{-32}\). The following bounds hold at every block, with entries at negative arguments omitted:
\[
 \begin{aligned}
 p(r-1)&\le2^{1.125L+2},&
 p(r-1/16)&\le2^{(3/16)L+2},\\
 p(r+1)&\le2^{.013L+2},&
 p(r+2-1/16)&\le2^{.009L+2}.
 \end{aligned} \tag{4}
\]
To check them, all earlier spikes at these arguments are bounded in total by one, since their exponents are at most minus twice their rates in base two, which grow geometrically going backwards. At the two right arguments include the current spike among the small terms, for a combined sum at most one. The slow term is at most one. Among the remaining positive exponents, the first is at most the indicated multiple of \(L\). At the right arguments this uses \(3.125/256<.013\) and \(2.1875/256<.009\). Consecutive positive exponents decrease by a factor of at least ten, since their distance factors increase by four and the first distance is at least \(3/16\). For the smallest distance the direct ratio is \((4+3/16)/(256\cdot3/16)<1/10\), which is the worst case. All positive exponents exceed two. Thus the corresponding powers of two sum to at most twice the first. This proves (4) uniformly in the number of poles.

The slow term gives \(p(r+2),p(r+4)\ge1/2\). Integrating the current term over just \(0\le v\le1/L\) gives
\(m_j\ge 2^{L(r+1/8-j)}/(4L^2)\).
Combining this with \(m_{j+1}\le p(j+1)/2\) yields
\[
 m_{r+1}/m_r\le8L^2 2^{-.112L},\qquad
 m_{r-1}/m_{r-2}\le8L^2 2^{-L}\quad(r\ge2).
\]
For these \(L\), \(80L^2\le 2^{3L/512}\), since it holds at 8192 and a multiplication of \(L\) by 256 multiplies the left side by \(2^{16}\) and the right by at least \(2^{48\cdot255}\). Hence (2) gives
\[
 d_r\le w^{108},\qquad d_{r-2}\le w^{1000}\ (r\ge2).
\]
At \(r=0\) we also have \(X_0\le w^{26}\), and at \(r=2\) we have \(X_0\le w^{240}\).
By (1) and (4),
\[
 Z_r\ge w^{194}\ (r\ge2),\qquad Z_{r+2}\ge w^{11}.
\]
Indeed the powers lost in the bounds are at most \(.75L+44\) and \(.036L+44\), respectively.

We now induct in block order. Each block ends with \(X_r\le w^{26}\). For \(r=0\) this was just proved. Otherwise the entering bound is \(X_{r-2}\le w^{240}\). It is available directly at \(r=2\). For \(r\ge4\), the previous block gives \(X_{r-4}\le(w^{256})^{26}\), and
\[
 X_{r-2}^4\le625\big((w^{256})^{26}+w^{1000}\big)\le w^{960}.
\]
At positive \(r\) it follows that
\[
 d_r\ge w^{194}-w^{240}\ge w^{195},\qquad
 X_r^4\le625(w^{240}+w^{108})\le w^{104}.
\]
In every block \(d_{r+2}\ge w^{11}-w^{26}\ge w^{12}\). Thus all desired even lags have strictly positive depth. All remain necessary for any \(0\le D<2^{-195L_1/256}\).

By isolation there is no intervening depression. With \(r=r_n\), a further depression would have index \(j\ge r+4\). But \(R_{j-2}\le R_{r+2}\le p(r+1)/p(r+3)\le 4\), since after the last block only the slow component and decaying tails remain, and \(R_{j+1}\ge1\). This contradicts the local drop lemma. The count is exact. For \(k=0\) a single exponential suffices by the upper bound. The pole counts claimed in Section 1 follow.

## Moving the sharp obstruction to any even lag

Fix a fast mass \(0<\theta<1\) and an even integer \(r\ge2\). Take a sequence of arbitrarily large positive \(L\) and use, before normalization,
\[
 p_L(t)=e^{-\varepsilon t}+2^{L(r+1/8-t)},\qquad
 \varepsilon=\frac{\theta L\log 2}{(1-\theta)2^{L(r+1/8)}} .
\]
The fast and slow integrals are \(2^{L(r+1/8)}/(L\log 2)\) and \(1/\varepsilon\), giving the stated split. We claim
\[
                d_{r+2}\longrightarrow d_c,\qquad
                \sup_{j\ne r+2}d_j\longrightarrow0 .
\]
For fixed \(0\le j\le r\) we have \(m_{j+1}/m_j\to0\), by the same short integration as above. Thus \(d_j\to0\) through \(r\) and \(X_0\to0\) by (2). Iterating (1) at even knots gives \(X_r\to0\). In particular \(B_r\to-1/2\). The lower bound in (1) at \(r+2\) has a strictly positive limit, so \(d_{r+2}\) is bounded away from zero. By isolation \(d_{r+1}=d_{r+3}=0\) eventually. A later depression is excluded by \(R_{r+2}\to1\) and the local drop.

Here the whole prefix may have very large heights. Only the suffix from \(r+1\) is needed. Its first height is positive and at most \(2m_{r+1}\), and the tail maximum gives uniform bounds thereafter. Pass to a coordinate subsequence. On compact subintervals of this suffix the curvature tends uniformly to one. Sign moments pass to the limit by domination since the limiting quadratics have finite zero sets. Write \(d>0\) for the limiting depth at \(r+2\). Balance gives \(A_{r+1}=1/2-d\) and \(B_{r+1}+A_{r+2}=2d\). The tap at \(r+2\) vanishes for every sufficiently large \(L\), hence the limiting quadratic continues through that knot. Its middle height is nonpositive. Each neighbor is positive, since a nonpositive neighbor would contribute \(-1/2\) to the sum \(2d\).

Cell \(r+2\) cannot be nonnegative, since then \(B_{r+2}=1/2\) and the positive next height implies \(A_{r+3}>-1/2\), contradicting balance. Cell \(r+1\) has a negative point by its left moment. The common quadratic therefore has strictly negative middle height. Its two positive lengths satisfy
\[
 a=1-\sqrt d,\qquad b^2=2\sqrt d+d,\qquad
 2x_{r+3}=(1+\sqrt d)b .
\]
All later samples vanish. The doubled heights starting at \(r+3\) solve the bounded reference problem of the stability supplement with \(U=\sqrt d\). Its uniqueness forces \(d=d_c\). This identifies every subsequential limit and proves the claim.

For every fixed \(0<D<d_c\), two poles with these prescribed masses can thus have \(S_D=\{r+2\}\). Lag two itself follows from the original sharp family. There is no finite list of candidate lags depending only on this width and the masses that captures the full price. For \(r=2\) and \(L=8192\cdot256^v\) with sufficiently large integer \(v\), the one-block proof of (3) also still applies because the slow term lies between \(1/2\) and one through knot six. Thus even at a prescribed split the same family needs two coordinates at sufficiently small positive widths depending on \(L\). The quantifiers differ in these two conclusions.

