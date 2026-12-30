# A constant-curvature boundary value problem

Here is a scalar constant defined by a bounded infinite solution. It gives a sharp obstruction even when the two positive pole masses are specified in advance.

## The reference profile

For a unit cell of curvature one and doubled endpoint heights \(x,y\), put
\[
 k(x,y;v)=(1-v)x+vy-v(1-v),\quad 0\le v\le1 .
\]
Write \(A(x,y),B(x,y)\) for the integrals of its sign against \(1-v,v\), respectively. When \(0<x,y<1/4\) there are two interior crossings because \(k(x,y;1/2)<0\). With \(r=1+x-y,\ g=\sqrt{r^2-4x}\), the initial and terminal positive lengths are
\[
 T=(r-g)/2,\qquad E=1-(r+g)/2.
\]
Thus \(x=T(1-E),\ y=E(1-T)\) and
\[
 A=1/2-(2-r)g,\qquad B=1/2-rg.
\]
For arbitrary real heights the integral definitions still give continuous functions, nondecreasing in both heights. Continuity follows by dominated convergence since no cell polynomial vanishes identically.

For \(0<U<.05\) set \(b_*=\sqrt{2U+U^2}\), \(X_0=(1+U)b_*\). Seek a bounded sequence \(X_n\), \(n\ge0\), solving
\[
 A(X_0,X_1)+2b_*-b_*^2-1/2+U^2=0,\qquad
 B(X_{n-1},X_n)+A(X_n,X_{n+1})=0\quad(n\ge1).
\]
There is exactly one such pair of parameter and sequence. Write \(d_c=U^2\) and let \(T_n,E_n\) be the arc lengths of cell \(n\). Then
\[
 0.000684016857231876833851 < d_c <
 0.000684016857231876833852 .
\]
The arc enclosures are
\[
 .314<T_0<.315,\quad .248<E_0<.249,\qquad
 .22<T_n<.27,\quad .245<E_n<.255\quad(n\ge1).
\]

## Existence and exact enclosure

The file flat.py contains rational centers for \(U,X_1,\ldots,X_{55}\) and uses \(3/16\) thereafter. Take radius \(10^{-24}\) in every height coordinate after zero and one fifth of that radius in \(U\). The product box is entirely in the stated parameter range and the heights, including \(X_0\), lie in \((0,1/4)\).

Every equation is strictly negative on the lower face of its own coordinate and strictly positive on the upper face. For the first equation its own coordinate is \(U\). By monotonicity it suffices to test each face with its neighbors at the opposite extremes. In the first equation both \(2b_*-b_*^2+U^2\) and \(X_0\) are increasing. The script brackets square roots by integer squaring at denominator \(10^{40}\). To lower-bound a sign moment it uses an upper bound on \(g\), and conversely. All 116 tests for \(n=0,\ldots,57\) have strict margin greater than \(10^{-24}/2\). The remaining tests repeat the last pair. The script also bounds the arc formulas over the entire box, using enclosures of \(r\) and \(g\).

For the first \(m+1\) equations fix \(X_{m+1}\) at its center. A zero exists by the rectangular intermediate value theorem. Equivalently, subtract the continuous vector of residuals from the coordinate vector and project back onto the box. Brouwer's fixed point theorem gives a fixed point, and the strict face signs imply that it is interior. Diagonal extraction as \(m\to\infty\) solves the infinite problem in the box. The seeds themselves need no assumption of accuracy.

## Uniqueness among all bounded solutions

Compare this solution with any other bounded solution in the stated parameter range. Denote differences by \(\Delta\), consistently in either direction. At each cell define
\[
 L_n=\Delta X_n\,\Delta A_n+\Delta X_{n+1}\,\Delta B_n
 =\int_0^1\Delta k_n\,\Delta\operatorname{sgn} k_n\ge0 .
\]
Summing from \(0\) through \(m-1\) cancels all interior terms, giving
\[
 \sum_{n<m}L_n=\Delta X_0\,\Delta A_0+\Delta X_m\,\Delta B_{m-1}.
\]
The right side is bounded, hence \(L_n\to0\). This implies \(\Delta B_n\to0\). Otherwise take a subsequence with differences bounded away from zero and extract limits of the four endpoint heights. Continuity passes \(L=0\) to the limiting pair. Its polynomials have the same signs almost everywhere since the integrand is nonnegative, strictly positive at opposite signs and each zero set is finite. This gives equal right moments, a contradiction.

The boundary term at infinity therefore vanishes. The first equation makes \(\Delta X_0\,\Delta A_0\) strictly negative if the parameters differ. They must agree, and all \(L_n=0\). The signs coincide almost everywhere on each cell. Each interior crossing of the reference polynomial is consequently a root of the other polynomial. Their difference is affine, so the two distinct crossings identify both heights. This proves uniqueness without imposing initial bounds on the competing heights beyond boundedness of its sequence.

## Sharpness from two poles

Fix the desired fast mass \(0<\theta<1\). Take
\[
 p_\lambda(t)=e^{-\varepsilon t}+\lambda^3 e^{-\lambda t},
 \qquad \varepsilon=(1-\theta)/(\theta\lambda^2).
\]
The full masses of the two terms are \(1/\varepsilon\) and \(\lambda^2\). Normalizing therefore gives the stated split. Scaling affects heights and taps but preserves maximizing signals and their sample depths. Work before normalization, at width \(1/16\). For each bank choose its half-line minimizing heights \(x_j\) and the paired limiting samples \(z_j\) from the finite records. At this width all taps are nonnegative by clipping at a strictly smaller width and repricing. We use the contact, balance, tail maximum and isolation results from the earlier supplements. For clarity, the half-line tail bound at each fixed starting knot follows by passing each two-knot comparison to the limit. Also if \(z_i<0\), the finite lower bound of the moment proof passes to
\[
 x_{i-1}\ge .91\int_0^1 v p_\lambda(i-1+v)\,dv .
\]

The heights from knot one onward are bounded uniformly as \(\lambda\to\infty\). Indeed \(p_\lambda(1)\to1\), \(x_0=0\), and \(x_1>0\) since cell zero takes both signs. If \(x_2\ge0\), a negative point in cell one implies \(x_1\le p_\lambda(1)/2\) by the chord lower bound, and the tail maximum applies from one. If \(x_2<0\), let \(M\) be the full hat mass at two, bounded by \(p_\lambda(1)\). The nonnegative tap at two gives
\[
 x_1\le M+2x_2-x_3,\qquad -x_3\le\max(-x_2,p_\lambda(2)/4).
\]
This bounds both \(x_1\) and \(-x_2\), hence every later height.

Pass along a diagonal subsequence of the arrays as \(\lambda\to\infty\), using the same letters for limits. On every fixed cell from one onwards \(p_\lambda\) tends uniformly to one, so the limiting kernels there are the constant-curvature quadratics. Sign moments converge by dominated convergence. On the first cell the right sign integral tends to \(-1/2\). Indeed for fixed \(0<t<1\) the subtracted Green term is at least
\[
 (1-t)\lambda^3\int_0^t v e^{-\lambda v}\,dv
 =(1-t)\lambda\left(1-(1+\lambda t)e^{-\lambda t}\right)\to\infty .
\]
Consequently \(A_1=1/2+z_2\), with indices here referring to the original cells.

We justify strict depression at two even though strict signs can be lost in limits. For every \(i\ge2\) a strictly negative limiting sample has a nonpositive height and zero neighboring samples. Its positive balance sum forces strictly positive neighboring heights, since otherwise the shared quadratic cell is strictly negative inside. Hence at a nonpositive height with index at least two both neighboring samples are zero. No limiting cell \(j\ge2\) can be nonnegative. Such a cell would have a positive endpoint, with zero sample, and its sign contribution \(1/2\) there could not be cancelled by the adjacent cell, which is positive near that knot. Nor can a limiting cell \(j\ge2\) be nonpositive. Balance at its right endpoint would force the next cell to be nonnegative. If \(z_2=0\), cell one would be nonnegative, so \(B_1=1/2\). Balance at two would imply \(A_2\le-1/2\), impossible. Thus \(z_2=-d<0\).

The tap at two vanishes by complementarity, so the limiting kernel is a single quadratic on \([1,3]\). Its endpoint heights are positive, its middle height nonpositive and \(A_1<1/2\). In fact the middle height is strictly negative, since at height zero the second cell must also contain a negative point, impossible on both sides of a zero of a strictly convex quadratic. Let \(a,b\) be the inward positive lengths on these two cells. The balances at one and two give
\[
 (1-a)^2=d,\qquad a^2+b^2=1+2d .
\]
Hence \(U=\sqrt d,\ b=\sqrt{2U+U^2}\), and the common quadratic gives \(2x_3=(1+U)b\). Here \(d\le .0017\) by the earlier nonincreasing bound, so \(U<.05\) and \(x_3<1/4\). The tail maximum from three gives \(|x_j|\le1/4\) for every \(j\ge3\). There can be no further depression. Knot three has positive height, and a depression at \(i\ge4\) would require \(x_{i-1}\ge .91/2\) by the displayed moment bound.

The balance at three and every subsequent knot is therefore precisely the reference system with \(X_n=2x_{3+n}\). Uniqueness gives \(d=d_c\). Every convergent subsequence has this same depth, so the actual depth at knot two tends to \(d_c\). By the finite prefix bound in the preceding supplement, the supremum of depths of this witness is a maximum. The least clipping width of each bank is at least that depth by uniqueness of its maximizing signal at width \(1/16\). This proves the lower bound \(d_c\) for every prescribed positive mass split.
