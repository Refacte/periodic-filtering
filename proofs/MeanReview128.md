# A sharp price for the mean absolute secant

[Radial tests](../paper/Chord127.tex) · [Comparison with the jump fixed](../paper/Balance127.tex) · [Transfer estimates](TransferReview128.md) · [Arithmetic](../computations/meancheck128.py) · [Transcript](../computations/meancheck128.log)

Throughout this note the stronger numerical prefix uses the [corrected mean](Mixed128.md) where applicable. The first sufficient threshold below needs only the original terminal argument.

## Result

Use Sections 754 and 758, with the physical hypotheses of the collar result, the original terminal test through 256 in [the transfer review](TransferReview128.md), and **no analytic model subtraction**. Write \(V=(F_s-F_0)/s,\ s=2^{-236},\ R=e^s\). Use normalized angular measure. Define

\[
 {\cal M}(V)=\inf_{\deg L\le249}\int |V-L|,\qquad
 a_k=\widehat V(k),\qquad a=a_{250},\qquad \epsilon=10^{-690}.
\]

Here \(L\) ranges over complex trigonometric polynomials supported on \([-249,249]\). Real Taylor coefficients and conjugation on the two banks give real Fourier coefficients for \(V\). Write \(B_s\) for the sharp projected price in Section 758. Then

\[
 .6642204<a<.6642250,\qquad
 \boxed{ {\cal M}(V)\le 1.04060\ \Longrightarrow\ N_{\rm alt}=230 }.
\]

Even the lower bounds in Theorem 262 alone, with the earlier prefix and the same collar assumptions, give the sufficient price \(1.03684\).

For sharpness consider real polynomial additions divisible by \(z^{255}\) to the primitive, preserving the entire jump and all coefficients through degree 254. Denote the resulting secants by \(V'\). The infimum \(I\) of \({\cal M}(V')\) with at least one failure \(C_m+d_m\le0,\ m\ge249\), satisfies

\[
 \left|I-\left(a+\frac{B_s^2}{4a}\right)\right|\le\epsilon,
 \qquad 1.040601<I<1.040604.
\]

Without requiring a failure, the same infimum \(I_0\) satisfies \(a<I_0\le a+\epsilon\). Both statements remain valid if one instead fixes through degree 259 under the stronger terminal and mean tests in the transfer review. These infima are for the comparison class. They do not measure the full actual secant, and the polynomial changes need not solve the stationary equations.

## 1. The two banks control every negative coefficient

For \(k\ge250\), use the formula of Section 754 with \(M_m=0,\ m=k-1\). A failure forces
\[
 a_k\le-H(k),\qquad
 H(k)=C_{k-1}\gamma(ks)+e^{ks}J_k/s,\qquad
 \gamma(x)=(e^x-1)/x.
\]
In particular \(H(k)\ge B_s\). This applies to each comparison secant with the same \(H\). The mode \(a\) itself is positive. Its enclosure follows from the position test \(28.5505749<X_{251}<28.5505750\) using
\[
 d_{249}=226\cdot227X_{251}/(249\cdot248)-C_{249}.
\]
At the first five modes the correction \(e^{ks}J_k/s\) is below \(10^{-740}\). The original lower bound \(X_{251}>28.54\) alone gives \(a>.6554\).

For a negative frequency \(-j,\ j\ge1\), the inward contour has no residue. Thus with \(G\) of the corresponding parity,
\[
 a_{-j}=-\frac{R^{-j}}{bs}\int_0^{R-1}G(u)(1+u)^{j-1}\,du.
\]
The sign of the contribution from the negative cut is given by the same integer parity rule, since \(z^{j-1}\) is single valued. Both parity combinations are positive on the open cut. By the collar bounds \(0<G(u)\le 6.327\cdot10^{28}u^{11}/11\) and \(R-1<2s\). Integrating the power exactly gives
\[
 0<-a_{-j}\le D/j,\qquad
 D=\frac{6.327\cdot10^{28}(2s)^{11}}{11bs}<10^{-689}.
\]
Write \(Q\) for the projection to \(k\le-250\). Then \(\|Q\|_1\le\|Q\|_2\le D/\sqrt{249}<\epsilon\). In every comparison \(Q\) stays unchanged.

## 2. A two-frequency lower bound with no hidden low modes

Take any comparison secant with a failure at \(k\) and any allowed \(L\). Suppress primes on \(V'\). For \(250\le k\le749\), [the checker](../computations/meancheck128.py) confirms \(C_{k-1}>2\). That single coefficient forces \(\|V-L\|_1>2\), ample for the claimed lower bound with the measured interval for \(a\). In using only the weaker estimate \(a>.6554\), it still excludes this whole range for the price \(1.03684\).

Now \(d=k-250\ge500\). Rotate \(V-L-Q\) by multiplying by \(z^{-250}\), \(|z|=1\), and call the result \(W\). The freedom from \(L\) is exactly the index interval \([-499,-1]\). The subtraction of \(Q\) kills every coefficient of \(W\) at indices \(\le-500\). For \(0<\lambda<1\), use the unit-modulus function

\[
 \omega(z)=\frac{1-\lambda z^d}{1-\lambda z^{-d}}
       =-\lambda z^d+(1-\lambda^2)\sum_{j\ge0}\lambda^j z^{-jd}.
\]

All strictly negative indices of this test lie at or below \(-500\). In particular \(d=499\) would be invalid. Pairing with \(\overline\omega\) gives
\[
 \|V-L\|_1+\epsilon\ge\|W\|_1
 \ge \Re\int W\overline\omega
 =(1-\lambda^2)a-\lambda a_k
 \ge (1-\lambda^2)a+\lambda B_s.
\]
Since \(2a>B_s\), choose \(\lambda=B_s/(2a)\). This proves the lower bound. The expression \(a+B_s^2/(4a)\) increases in \(a\) for \(a>B_s/2\), giving both stated sufficient prices. For the weaker price one may directly set \(\lambda=1/(2\cdot .6554)\) and use \(B_s\ge1\).

## 3. Positive extension of the measured modes

For \(r=4\) take the measured \(a_{250+j},\ 0\le j\le r\) using the lower and upper transfer bounds for orders 251 through 255. For \(r=9\) additionally use the stronger conditional table for the first ten modes. Set
\[
 c_j=\frac{500}{500-j}a_{250+j},\quad
 T_{ij}=c_{|i-j|}\quad(0\le i,j\le r).
\]
In either case \(T\) is positive definite for every admissible set of entries. Indeed, with \(S\) the lower shift and \(D_0=I-.95S\), the real symmetric matrix \(D_0 T D_0^{\mathsf T}\) has every diagonal entry above the sum of the off-diagonal moduli by more than .05. The check uses the interval boxes, including the endpoint and analytic errors.

Choose real vectors \(u_0,\ldots,u_r\) with Gram matrix \(T\). The map \(u_j\mapsto u_{j+1}\) on the first \(r\) vectors is an isometry by equality of the two principal blocks. Extend it to an orthogonal map \(U\) by completing orthonormal bases. Put
\[
 p(z)=\frac1{500}\left\|\sum_{h=0}^{499}z^h U^h u_0\right\|^2\qquad (|z|=1).
\]
This is an even nonnegative trigonometric polynomial of degree at most 499. For \(0\le j\le r\) its coefficient is \((500-j)c_j/500=a_{250+j}\). In particular \(\int p=a\). The number 499 ensures that the lowest mode of \(z^{250}p\) is \(-249\), still available to the low subtraction.

## 4. Matching upper bound in the specified comparison class

Choose a minimizing \(k_*\) in Section 758. Section 759 places it far enough that \(d=k_*-250>998\). With \(\lambda=B_s/(2a)\), let
\[
 W_0(z)=z^{250}p(z)(1-\lambda z^d)^2 .
\]
The three translated bands are disjoint. The first reproduces every fixed coefficient at \(250,\ldots,250+r\), the middle coefficient at \(k_*\) is \(-2\lambda a=-B_s\), and there are no modes below \(-249\). Nonnegativity of \(p\) and \(\deg p<d\) give
\[
 \|W_0\|_1=\int p|1-\lambda z^d|^2
         =a(1+\lambda^2)=a+B_s^2/(4a).
\]
The equality at \(k_*\) is exactly a failure. A strict failure can be obtained by increasing \(\lambda\) slightly and taking a limit.

Make the unprescribed coefficients of the secant agree with \(W_0\) up to a cutoff beyond its support. This uses a real polynomial in the primitive starting at degree \(251+r\), since a monomial at degree \(k\) has secant multiplier \((e^{ks}-1)/s>0\). On modes \([-249,249]\) choose \(L\) to leave precisely the corresponding coefficients of \(W_0\). The only additional terms in the resulting difference are the fixed \(Q\) and the old high positive-frequency tail. The latter tends to zero in \(L^2\) as the cutoff increases. This proves the upper bound, with error at most \(\epsilon\). The choice \(\lambda=0\) gives \(I_0\le a+\epsilon\).

## 5. The small bank term really can obstruct equality

Clearly \(I_0\ge a\). For strictness, restrict the bank integral to \(R^{1/2}-1\le u\le R-1\). The two \(G\)'s have a common strictly positive lower bound there by the collar estimate. Hence some \(c>0\) satisfies \(-a_{-j}\ge c/j\) for all \(j\ge1\), using \(1-R^{-j/2}\ge 1-R^{-1/2}\).

Suppose a sequence of comparisons and subtractions yielded \(W_\nu=z^{-250}(V'_\nu-L_\nu)\) with \(\|W_\nu\|_1\to a\). The means equal \(a\), so Cauchy–Schwarz gives
\[
 \|W_\nu-|W_\nu|\|_1
 \le\sqrt{2\|W_\nu\|_1(\|W_\nu\|_1-a)}\longrightarrow0 .
\]
Pair the nonnegative \(|W_\nu|\) with the Fejér kernel of order \(N\ge500\) at angle zero, using weights \(1-j/(N+1)\). At \(-j,\ j\ge500\) the coefficients of \(W_\nu\) are exactly \(a_{250-j}\), while the first 499 pairs of coefficients of \(|W_\nu|\) are bounded by its norm. First let \(\nu\to\infty\) with \(N\) fixed. Positivity would imply
\[
 0\le999a+2\sum_{j=500}^N(1-j/(N+1))a_{250-j}.
\]
The right side tends to minus infinity by the lower harmonic bound, a contradiction. Thus \(I_0>a\). Even a very small fixed negative-frequency tail matters for exact equality.

The unmodeled square test fails on the measured modes alone, as shown in [the transfer review](TransferReview128.md). The unmodeled mean test survives those same measurements in the comparison class. Establishing it for the physical secant still requires control of the remaining angular information.
