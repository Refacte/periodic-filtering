# Exact derivative margins and the four smallest orders

[Checker](../computations/derivative116.py) · [Transcript](../computations/derivative116.log) · [Input expansion](Further115.tex) · [Interior grid](Grid115.md)

This is a sufficient criterion under Theorem 144. It applies to the same eleven exact terms as Theorem 149, for a variable geometric amplitude. The margins below do not supply a physical derivative bound.

## Statement

For \(n\ge229\) write \(m=n-2\), \(a=n-4=m-2\), \(s_n=m(m-1)/(227\cdot226)\), and \(p_n=a s_n=(m)_3/(227\cdot226)\). Write \(b=L-K\), \(U_n=U_n^*/b\) for the complete eleven-term expression of Section 560 and \(g_n=w_nR^{-n}n^{-3/2}/b\). Let \(C\) vary in \(I=[.0485,.056]\). In Section 568 replace the amplitude .0485 by \(C\). The retained high series is
\[
 H_C(z)=\sum_{n\ge229}s_n\big(w_n x_n/b-U_n+Cg_n\big)z^{n-4}.
\]
Theorem 144 and geometric decay give coefficients \(O(a^{-9})\), so
\[
 \|H_C'\|_2^2
 =\sum_{n\ge229}p_n^2|w_nx_n/b-v_n(C)|^2,\qquad v_n(C)=U_n-Cg_n .
\]
This is the Hardy norm with normalized angular measure. Define \(\tau_n(C)=p_n|v_n(C)|\).

**Proposition.** The four smallest margins throughout \(I\) are the two at 229 and 230 in either order, then 231, then 310. The comparison sign at 229 is negative, and every later comparison sign is positive. For any \(C\in I\),
\[
  \|H_C'\|_2<M(C):=\min\{225(Cg_{229}-U_{229}),\,228(U_{230}-Cg_{230})\}
  \quad\Longrightarrow\quad N_{\rm alt}=230 .
\]
For the unrestricted derivative-norm comparison this is the sharp open-ball threshold. The thresholds and the optimization in this note refer to norms, not their squares.

At \(C=.0485\), rigorous bounds on the individual margins are

| \(n\) | \(a\) | \(\tau_n(.0485)\) |
|---:|---:|---:|
|229|225|\((2300.8854,2300.8870)\)|
|230|226|\((3403.6627,3403.6643)\)|
|231|227|\((5831.315,5832)\)|
|310|306|\((6127.716,6127.72)\)|

Consequently an independently established bound \(B\ge\|H_{.0485}'\|_2\) below or equal to 2300.8854 would suffice by itself. For \(B\le3403.6627\) at most the coefficient at 229 needs a separate sign check. The corresponding lists at \(B\le5831.315\) and \(B\le6127.716\) are \(229,230\) and \(229,230,231\). These lists can be used for individual grid tests. In particular, the synthetic energy allowance 1954 in Section 568 already meets the derivative-only criterion numerically for that synthetic series. A useful physical bound at that level remains to be established.

## Proof of the ordering

Run python -B derivative116.py from the [computations directory](../computations/README.md) with assertions enabled. The script uses exact rational operations, integer square roots and the recorded decimals of [the model](../computations/diag114-34.txt). The endpoint inputs are the two intervals for \(K,L\) from [the earlier certificate](../computations/endpoint111.log) and the relative \(10^{-7}\) enclosures of Theorem 144 through term ten. The leading term is exactly 1 on odd \(n\) or \(1+2K/b\) on even \(n\). Every \(j\ge1\) coefficient is positive and its lower bound uses \(2p^2\) for \(A\), the upper endpoint \(q\) for the denominator \(\pi\), and the upper endpoint of \(b\). The reverse bounds give the upper enclosure. The independent \(\pi\) check uses \(\pi=8\arctan(1/3)+4\arctan(1/7)\), obtained by the tangent addition formula and the first-quadrant angle, with 24 and 25 alternating terms. For \(g_n\), the integer floor of \(10^{20}\sqrt n\) and its successor enclose the square root after rescaling.

For \(1\le j\le10\) let \(\alpha_j\) be the smaller lower bound over the two parities for \(A^jh^*_{n,j}/(\pi b)\). From \(m=238\),
\[
 m Cg_{m+2}<2^{238-m}
\]
since the initial value at \(C=.056\) is below one and the consecutive ratio is at most \(A/(Rm)<1/2\). For \(d\ge m Cg_n\) it follows that
\[
 p_n v_n(C) \ge E_d(m):=
 \frac{(m)_3+(\alpha_1-d)(m-1)(m-2)
 +\alpha_2(m-2)+\alpha_3+
 \sum_{j=4}^{10}\alpha_j/(m-3)_{j-3}}{227\cdot226}.
\]
The finite tests use \(C=.056\) directly for \(232\le n\le239\) and \(E_1\) for \(238\le m\le267\), giving a margin above 6200 on these ranges.

Use \(d=2^{-30}\) for \(m\ge268\). This *common* real-variable minorant is strictly convex there. The cubic has positive second derivative, \(\alpha_1-d>0\), and each reciprocal product \(u(m)=\prod_{i=3}^{j-1}(m-i)^{-1}\) satisfies
\[
 u''=u\left[\left(\sum_{i=3}^{j-1}\frac1{m-i}\right)^2+
                      \sum_{i=3}^{j-1}\frac1{(m-i)^2}\right]>0 .
\]
In particular its integer forward differences increase. The checks give \(E_d(307),E_d(309)>6127.85\), while
\[
 6127.716<E_d(308)\le p_{310}v_{310}(C)<6127.72 .
\]
The upper bound even drops the geometric subtraction. Hence every other integer \(m\ge268\) gives a larger margin than the true value at 308. This proves the asserted minimum at \(n=310\) among \(n\ge232\), with both parities covered.

The finite endpoint comparisons at the extremal amplitudes establish \(5544< p_{231}v_{231}(C)<5832\), the opposite signs at 229 and 230, and both absolute margins below 5544 there. The remaining sign implication follows from the derivative norm controlling each retained coordinate. Any increase in the open-ball radius would allow a single coefficient change at a minimizing order to violate the sign. If only 229 minimizes, equality in the bound could give \(x_{229}=0\), which still permits onset at 230. When 230 minimizes, a zero at 230 defeats the claim. This sharpness statement allows general residuals and makes no assertion about realizability by the physical recurrence.

## Optimizing the available ball and the actual test

Let \(t=228/225\). The two affine lines defining \(M\) meet inside \(I\) at
\[
 C_*=\frac{U_{229}+tU_{230}}{g_{229}+t g_{230}},\qquad
 M(C_*)=225t\frac{g_{229}U_{230}-g_{230}U_{229}}{g_{229}+t g_{230}} .
\]
The first line increases and the second decreases. Therefore the maximum is unique. The checker encloses the intersection and height by rational bounds on the positive numerator and denominator separately. It gives
\[
 .0522038993<C_*<.0522039095,\qquad
 3072.2886<M(C_*)<3072.2902 .
\]
The fixed decimal \(C=.0522039044\) gives \(M(C)>3072.2886\) without needing the precise intersection. Its derivative residual must be measured at that same amplitude.

To optimize the actual criterion write \(Y_n=p_n(w_nx_n/b-U_n)\), \(Z_n=p_n g_n\). As in Section 565 the exact test minimizes
\[
 \|Y+CZ\|^2-(\beta+\gamma C)^2
\]
on each of the two intervals with active line \(\beta+\gamma C\). The quadratic coefficient is \(\|Z\|^2-\gamma^2>0\) because \(|\gamma|\) is a single coordinate of \(Z\). The minimum is at the projection of \((\gamma\beta-\langle Y,Z\rangle)/(\|Z\|^2-\gamma^2)\) onto that interval. At least one minimum must be negative for the strict test to succeed.

The direction satisfies \(230580.0537<\|Z\|<230580.0538\). The script sums squared interval bounds through 244, then uses \(Z_{n+1}/Z_n<A/(R(n-4))<1/2\). With only a norm bound at some old center, the triangle-inequality transport cost \(|\Delta C|\|Z\|\) therefore exceeds the largest possible increase of \(M\) for every nonzero shift. A better result from changing the center requires more physical information, for example the scalar product with \(Z\) or a new norm measurement.

