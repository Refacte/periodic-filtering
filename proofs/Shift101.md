# A rate for the motion of the singularity

The separate [measure argument](Weak101.md) improves the log power to one. This direct quadrature proof gives a second route to quantitative control.

Use the hypotheses, notation and constants of [the effective onset argument](Effective101.md). Keep \(\eta=-\log(1-\epsilon)\), \(d=\eta/\epsilon\), \(L=\log(e/\epsilon)\). In the original §352 variable the exponent of Theorem 87 obeys
\[
 \boxed{|\omega_\epsilon-\omega|\le10^{4000}\epsilon L^{13}.}      \tag{S1}
\]
This bound is useful primarily for its order. It implies
\[
 \frac{R_\epsilon}{\sqrt{\epsilon/(2W)}}=
 1-\frac{\epsilon}{2}\{\rho\log(1/\epsilon)+b+\omega\}
   +O(\epsilon^2 L^{13})
\]
with \(b=\gamma_0-\gamma/2\) from §351. The exponent of the logarithm is an upper estimate. We have no sharpness claim for it.

## 1. Matching the leading singular samples

We compare only on bounded heights \(|\Im y|\le 30\), without redoing the argument on the expanding Fourier interval. Choose the even integer
\[
        N=2\lceil10^{260}L\rceil,\qquad N\le x=\Re y\le N+30 .
\]
On this strip the starting transforms differ by at most \(10^{400}\epsilon L\). The improvement over the square-root mesh cost in (4) of Effective101 uses the exact discrete weights in the first odd term.

First, tails at \(S_n>\delta\) or \(s>\delta\) in the transforms cost at most \(10^{-5}\epsilon^2\) each, by (1) there and \((N-b)\delta>10^{159}L\), where the symbol \(b\) in this inequality denotes \(B/2\) in Effective101. On odd indices remove the leading term with constant vector \(w=l(A_*,1)\). On the full grid and continuum its transforms are respectively
\[
 \sum_{m\ge0}w\sqrt\epsilon\, C_m e^{-y\eta(m+1/2)}
       = w\sqrt{\frac{\epsilon}{e^{\eta y}-1}},
 \qquad
 \int_0^\infty e^{-ys}\frac{w}{\sqrt{\pi s}}\,ds=w y^{-1/2}.
\]
Use positive roots on the real axis and continue on the indicated strip. The sign of the odd contribution reverses for the minus character. Extending these leading terms past \(\delta\) has the same negligible tail by decreasing real majorants. Since \(|\eta y|<.01\), the exponential series gives
\[
 \left|\left(\frac{\eta y}{e^{\eta y}-1}\right)^{1/2}-1\right|
 \le 3|\eta y| .
\]
Together with \(|d-1|\le2\epsilon\) this bounds the leading difference by \(100\epsilon\sqrt{N+31}\).

For clarity, let \(Z_i\) be the normalized continuum width and center from the [grid review](Grid-review101.md), and \(\mathcal L(s)=s^{\rho s}\). Here \(Z_1(0)=(A_*,1)\). Put \(D_1(s)=\mathcal L(s)Z_1(s)-Z_1(0)\) and \(D_0(s)=\mathcal L(s)Z_0(s)\). On \(0<s\le\delta\), their derivatives are bounded by \(10^{100}(1+|\log s|)\), by Cauchy on the normalized disk of radius \(10^{-96}\). In particular \(|D_1(s)|\le10^{101}s(1+|\log s|)\). After subtracting the leading odd term, the remaining sample weights are \(l\sqrt\epsilon C_m\) on odd indices and \(\epsilon l^2\) on even ones. The errors made by replacing their normalized factors by \(D_i(S_n)\) sum to at most \(10^{310}\epsilon L\), by the grid estimate \(10^{300}\epsilon L\), \(|s_n-S_n|\le2\epsilon S_n\), the derivative bound just given, and summation of the undamped weights through \(\delta\).

To replace the residual weights by \(\eta l/\sqrt{\pi S_n}\) and \(\eta l^2\), respectively, the relative cost is at most \(30\epsilon/S_n\) on odd indices by Wallis, and \(2\epsilon\) on even ones. The extra zero in \(D_1\) is essential here. Using the combined mesh \(\eta/2\) to bound the odd sum, the error is at most
\[
 10^{105}\epsilon\sum_{S_n\le\delta}\eta S_n^{-1/2}(1+|\log S_n|)<10^{107}\epsilon
\]
by a decreasing integral comparison. The even error is smaller. Finally both residual functions \(lD_1(s)/\sqrt{\pi s}\) and \(l^2D_0(s)\) have variation below \(10^{106}\) on \([0,\delta]\), using the integrable derivative majorant \(10^{104}s^{-1/2}(1+|\log s|)\). Multiplication by \(e^{-ys}\) adds at most \(10^{107}\) to this variation since \(\int_0^\delta |y| e^{-xs}\,ds\le2\). Thus either offset quadrature costs at most \(10^{109}\eta\), including the end cells. These estimates prove the asserted starting comparison for both characters.

## 2. Polynomial transport and the fold

The following scale comparisons hold throughout the stated range. \(L\ge 1+100000\log 10\), \(N+31\le10^{261}L\), and
\[
                   10^{4001}\sqrt\epsilon\, L^{14}<10^{-1000}.
\]
For the last inequality differentiate the log of \(e^{(1-L)/2}L^{14}\) and check the left endpoint. Use the same frame as in (5) of Effective101 for \(20\le\Re y\le N+1\). In the Lipschitz estimate replace the trial radius \(10^{-38000}\) by \(\sqrt\epsilon\), restricting the incoming error to \(\sqrt\epsilon/100\). The bound \(.01/W_y\) persists since \(W_y\le N+50\) on this strip and the displayed scale comparison holds. The unchanged continuum contribution to this bound is at most \(10^{11}\cdot36\cdot10^{-17}/W_y\).

The estimate for any propagated frame error is therefore at most
\[
 \big(10^{410}\epsilon L+10^{14}(N+1)\epsilon\big)
                   (1+(N+1)/36)^{12}<10^{3600}\epsilon L^{13}.
\]
This validates the incoming hypothesis inductively. Since \(N>B\), the already constructed transforms are available. Uniqueness on the right, then on each overlapping analytic strip, identifies them with these more accurate continuations. In particular the actual seed discrepancies for the compact rectangles and the parameter errors are below \(D=10^{3610}\epsilon L^{13}<10^{-250}\).

The induction in [the axis review, Part IV](Axis-review101.md) gives \(10^{6j}D\) through \(j\le23\), linear in the supplied tolerance. In the scalar collar the five input errors are thus at most \(10^{138}D\). The fixed-coordinate derivative bound \(10^{10}\) in [the moving fold review, Part II](Fold-review101.md) gives a scalar value error at most \(5\cdot10^{148}D\). Take minima on the common real interval \([-1,1]\) and use the stationary slope bound .098, yielding
\[
        |\widetilde\omega_\epsilon-\omega|\le10^{151}D .
\]
This comparison of minima is Lipschitz even though the root itself generally has only square-root sensitivity at the collision. Returning to \(\omega_\epsilon=d\widetilde\omega_\epsilon\) gives (S1). The radius expansion follows from §379 by Taylor's inequality, since the exponent there is \(O(\epsilon L)\).

On any moving orders with \(S_n\to\infty\) and \(S_n\epsilon L^{13}\to0\), (S1) allows replacement of the exponential in Theorem 87 by \(e^{\omega s_n}\) with relative error tending to zero. For unrestricted orders the moving exponent still belongs in the formula.
