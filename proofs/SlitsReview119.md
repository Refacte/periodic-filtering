# The short slit, the spatial chart and two stronger tests

References to lines count blanks in [Slopes118.tex](../paper/Slopes118.tex), [RowsReview118.md](RowsReview118.md), [Research118.tex](../paper/Research118.tex), [wide118.py](../computations/wide118.py) and [rawlog103.py](../computations/rawlog103.py). [Supplementary tests](../computations/slitscheck119.py) use the same analytic input enclosures as edition 118.

## 1. Theorem 168

**Slopes118 lines 4–14.** The slit assumptions include a holomorphic disk cut on the two full segments, continuous outer traces up to each lip and a common analytic multiplier and analytic remainder on a neighborhood of each closed segment, on both sides of that slit. See [Revised113, lines 3–15](../paper/Revised113.tex). Local derivatives at the two singularities do not suffice. The outer norm is the normalized circle norm modulo complex polynomials through degree 2050. For real-symmetric data the orthogonal projection is itself real-symmetric. The grid assumes real signed coefficients, \(N=2048,\ q=r^N=.041\), readings only in the retained rows, and the eleven **fixed comparison** coefficients used to define those readings. Varying the log jets does not change these reference weights. The largest width refers to an initial interval of admissible widths. The necessity argument permits arbitrary analytic remainder and free higher log jets. The argument for the optimal uniform constant also permits the ten prescribed higher jets. Neither necessity conclusion refers to the smaller class selected by an independent dynamical equation.

**Lines 17–22 and RowsReview118 lines 85–98.** At \(k=a+3\), multiply the Taylor coefficient by \((-1)^{k+1}k/b\), \(b=L-K>0\). The leading logs give 1 at even \(k\) and \(1+2K/b\) at odd \(k\). Deforming the contour for the subtracted function gives an outer Fourier coefficient multiplied by \(\rho^{-k}\) and two cut integrals. The full jump of a logarithm is \(2\pi i\) up to orientation. After the leading term is removed its contribution divided by \(2\pi i\) has modulus at most \(P_\pm u\). The small inner circles disappear by integrability and the outer joins by the trace assumptions. Since \(k\ge2051\) in the tail, orthogonal projection of frequencies 0 through 2050 leaves each targeted outer coefficient unchanged. Bessel bounds their square sum by \(E_0^2\), including \(E_0=0\). Differentiation of the integrand gives \(k(1-ku)/(1+u)^{k+2}\). Its maximum on the positive half-line is \((1+1/k)^{-k-1}<1/\mathrm e\). This proves both asserted bounds and the strict tail signs under the open budget.

**Lines 24–32 and RowsReview118 lines 100–150.** The geometric alias sum enters before taking adverse signs. In the notation of Section 590 the exact identity is
\[
 r^{-j}d_j(H)=h_j+G_j-C_j+\sum_{\ell\ge1} F_a R_a,\qquad
 R_a=w_{a+4}x_{a+4}/b-u_0(a).
\]
The cut cost is \(pX_j\), with \(X_j=\delta\sum F_a k/2\), and the outer cost is \(cY_j\). For successive terms \(F_a k\) the ratio is at most \(q(1+1/\ell)^3\), by comparing each of the three factors separately. The first ratio is below \(8q\), subsequent ones below \(27q/8\). The resulting bound on \(X_j/Y_j\) is below one uniformly, using \(t\ge\delta/(1+\delta)\), \(k\le2N+2\) in the first alias. This proves the claimed debit including the special row 225. At the exact crossing equality of the capacity with the signed tolerance is sufficient because the budget is open.

In the derivative of \(Y_j^2\) divided by \(2t\), terms through alias eight are positive for the entire width range. After alias eight bound the absolute negative part by the square of the geometric sum of \(F_a k\) starting at alias nine, with ratio below .06. The first positive term alone exceeds this sum, as checked by slopes118.py lines 116–124. The derivative has positive sign for \(t>0\), so a unique crossing of the critical row and the strict checks on all other rows suffice. The calculation keeping 16 aliases is valid because \(J_a<1\) on both parity branches by positivity and the explicit first values, and \(\mathrm e\,kt e^{-kt}\le1\). Each omitted sum is bounded by the same geometric tail. For the geometric term \(\Gamma_a\), successive ratios are at most \(98/(a+1)\) for \(a\ge500\), after using the positive degree factors. The errors assigned to its truncation have ample slack.

**Line 34 and RowsReview118 lines 152–192.** For the radius obstruction the retained row \(j=2047\) has sign \(-1\). Its adverse Fourier coefficients are proportional to the positive alias row after restoring the real factor \((-1)^{k+1}\). The finite polynomial in lines 156–162 realizes the claimed norm. The powers \(\rho^{-k}\) undo evaluation on the outer circle. Fitting a retained reading uses exactly one distinct Taylor slot, \(j+3\) between 228 and 2050, and the leading coefficient of this fit is nonzero. The change costs nothing in the projected outer norm. Even a growing sequence of comparison coefficients defines an absolutely convergent interior grid series. This verifies the adverse sign at 2051.

For the constant obstruction one may kill any sufficiently large even \(k\) in the free comparison class at \(t=1/k\) with cost exactly \(\mathrm e\). The hidden residue is convenient but unnecessary because of the free heads. With prescribed log jets, the correction killing the \(k\)-th Taylor coefficient must also keep its outer Fourier coefficient under control. The defect is at most \(P\delta^2/2\) before multiplying by \(\rho^k=\mathrm e\). For the negative Fourier frequencies the two segment contributions have total bound \(P\delta\min(\delta,1/m)\), by integrating \((1+u)^{m-1}\) and bounding \(u\) by \(\delta\). This gives an \(\ell^2\) norm \(O(P\delta^{3/2})=o(1/k)\). Finite real polynomial changes can remove all but \(k^{-2}\) of the norm at other positive high frequencies by Parseval, without changing the target Taylor slot. Thus the budget tends to \(\mathrm e\). This proves failure for every larger uniform constant, without claiming failure at equality for every fixed set of higher jets.

**Line 36.** The sample radius passes the combined bound by slopes118.py line 112. No proof of the actual sample or contour hypotheses is supplied.

## 2. Exact strength of the combined budget at a fixed short slit

Keep the broader comparison class of Section 590. At any \(0<\delta\le.0000485\), take arbitrary finite real caps \(\sigma_jd_j(H)\le\tau_j\) and an open budget \(p+c<B\) with \(B>0\). Let
\[
 W(t)=\max_{\substack{k\ge2052\\k\ {\rm even}}} kt e^{-kt},\qquad
 M_j=m_j+\sigma_j(G_j-C_j)-r^{-j}\tau_j .
\]
**All admissible functions have onset 230 if and only if**
\[
 BW(t)\le1,\qquad B Y_j(t)\le M_j\quad (225\le j<2048).
\]
Only the two even integers adjacent to \(1/t\) can maximize the tail expression, by unimodality. The factor \(W\) can be strictly smaller than \(1/\mathrm e\) at a fixed width.

To prove the tail claim put \(x=kt\), substitute \(u=e^v-1\) in the jump integral and use convexity, \(e^v-1\le\delta v/t\). The jump debit per unit of \(p\) is at most
\[
 \frac{1-(1+x)e^{-x}}{x}<\frac13.
\]
For the last inequality multiply by \(3xe^x\). The difference \((3-x)e^x-3(1+x)\) is at most \(-x+x^2/2-x^4/24\), strictly negative because the quotient by \(x\) has maximum \(-1/3\) at 2. The nearest even integer \(k\) to \(1/t\) is at least 2052, with \(kt=1+s\), \(|s|\le t\). Integrating \(u/(1+u)\) gives
\[
 \log(1+s)-s\ge-\frac{t^2}{2(1-t)},\qquad
 W(t)>\frac{1-3\cdot10^{-9}}{\mathrm e}.
\]
Thus \(W(t)>1/3\). Also \(2K/b>10^{-7}\), so the outer debit divided by \(u_0\) at any odd \(k\) is strictly below \(W(t)\). This bounds all normalized tail debits by \((p+c)W(t)\). If \(BW(t)>1\), choose the maximizing even \(k\), use only the leading logs, and add \(b x^k/k\) in the original function variable \(x\). The resulting zero has cost \(1/W(t)<B\). Refit the heads. This proves both directions for the tail.

For each retained row the maximum normalized adverse debit per unit open budget has supremum \(Y_j(t)\) by \(X_j<Y_j\). Polynomial witnesses approaching that supremum use the formula of RowsReview118 lines 156–162 with the factor \(-\sigma_j\) applied to the coefficient and with \(c\) approaching \(B\) from below. If any displayed head inequality fails there is a strict violation with finitely many aliases. Conversely the inequalities suffice by the open budget. Neither this argument nor the tail obstruction requires attaining several adverse extrema at once.

For the independent calculation in slitscheck119.py let \(P(\ell)=((a+1)(a+2)(a+3))^2\), \(a=j+\ell N\) and \(v=q^2 e^{-2Nt}\). Newton's forward-difference formula and the geometric sum give
\[
 Y_j(t)^2=\frac{t^2e^{-2(j+3)t}}{(226\cdot227)^2}
      \sum_{h=0}^{6}\Delta^h P(1)
          \left(\frac v{1-v}\right)^{h+1}.
\]
Indeed the generating series of \(\binom{\ell-1}h\) starting at \(\ell=1\) is \((v/(1-v))^{h+1}\). This exact seven-term expression avoids an exponential tail estimate for the row. Direct falling products, twelve aliases and a .05 ratio tail suffice for \(C_j\). The retained geometric term beyond 499 and the geometric alias total each cost below \(10^{-95}\). The margins, using the earlier certified amplitude intervals, give the stronger enclosure
\[
 .000048421184<\delta_*<.000048421186 .
\]

## 3. Theorem 169

**Research118 lines 4–18 and wide118.py lines 9–38.** The required sum is over separate component suprema, including both fields. Every bound scales the whole nonconstant Wiener sum at .01 by \(100D\), or at .05 by \(20D\) on the single auxiliary circle. See [Gauge117](Gauge117.md), lines 92–120. The saved .01 row gives the nonconstant upper bounds .012443, .00962 and .03205 used for the rate, exponent and scale. The .05 row gives .065980 for the rate alone. These are strict at the printed outer endpoints. The construction never uses a .027 extension of the regular chart through all spatial degrees. The physical parameter germs and the exact matching and removability from Section 420 remain analytic inputs.

**Research118 line 21 and wide118.py lines 39–75, 85–98.** At equilibrium \(c=\tanh a,\ b_0=\sinh a,\ d=a\cosh a-b_0,\ r_0=e^{-4a},\ z=-\sqrt{1-\epsilon}\). Denote the pencil variable by \(x\). Multiplying the two rows of rawlog103.py lines 19–24 in the determinant gives constant \(2cd+(c^2-3)ab_0\), and quadratic coefficient \(r_0\) times this constant. The rate equation gives the exact root \(z\). Consequently the normalized determinant is \((1-x/z)(1-r_0zx)\). The coefficient enclosures on 64 rate squares bound the constant term away from zero and the modulus of the second factor below by .54. For \(x=z^n\), \(y=x/z\), \(v=-(n-1)h/2\), one has \(y=(-1)^{n-1}e^v\). The condition \(|v|<\pi\) holds on the full disk for each degree and radius checked at its own stage. The first factor has a simple zero at zero in odd degree greater than one and no other zeros. Degree one uses \(|z+1|\le D\) and \(|2c|>|2-c|D\). A product of at least two positive degrees costs at most \(\lfloor(n-2)/2\rfloor\) poles. Adding one only for odd \(n\) gives \(d_n=\lfloor(n-1)/2\rfloor\), verifying the scaling inductively.

**Research118 line 23 and wide118.py lines 128–161.** The rate initialization uses the bracket with endpoint signs and negative derivative in [cycle104.py](../computations/cycle104.py), lines 45–73. Subsequent selected lines of rawlog103.py solve the rate series with the derivative in the rate variable at the fixed point \((a_c,-1)\). The exact zero at the origin is an analytic identity. For mesh slot \(i\ge1\) the shift at order \(i\) changes the residual at that order by just this constant derivative times the shift. A lower-order change would invalidate that argument. The final numerical inclusion of zero is a diagnostic. The digests identify the extracted code.

For a split \(n=i+(n-i)\), direct substitution of \(d_n\) gives exponent \(d_n-d_i-d_{n-i}\) equal to zero exactly for even \(n\) and odd \(i\), and equal to one otherwise. Differentiating \(\exp(a(T\pm(1+A)))\) gives the \(i/n\) convolution weights in rawlog103.py lines 42–50. Multiplication by \(1+A\) gives the quotient recurrence with both negative product terms. For the nonlinear second-row residual, extracting the common multiplier \(1-r_0x\) from \(R_- -r_0xR_+\) leaves \(-4F\), since the two signs differ by four. The product \(TF\) is required here, whereas the other row uses \(AT\). The signs of the Cramer numerators in lines 68–73 follow by negating both residuals. All nonlinear terms have an exact mesh factor in odd degree. Division loses one mesh slot there and the precision check after the last division still certifies 128 retained coefficients for every initialized field. This does not rely on testing a ball for inclusion of zero as proof of exact divisibility.

On the auxiliary circle the raw weight \(X=.001\) and integer slot sum \(Y_n/S\) yield \(W_n=R^{d_n}Y_n/(SX^n)\) separately for both scaled fields. Cauchy then bounds all omitted Taylor slots by \(W_n(D/R)^{128}/(1-D/R)\). Only after restriction to \(|\epsilon|=D\) can the factor \(D^{-d_n}\) be applied. The upper bound for degree one is recalculated directly on the smaller circle.

**Research118 line 25 and wide118.py lines 56–127.** Two potentially delicate estimates are the even numerator ratios and the remainder update. For even \(n\), \(|1-y|\ge(1+|y|)\cos(w/2)\), \(w=(n-1)(-\log(1-D))/2\). To justify the bound in lines 114–115, use
\[
 \frac{\max(1,|y|)}{1+|y|}\le\frac{1}{1+e^{-w}}.
\]
Bounding only the denominator by \(1+e^{-w}\) and then dropping \(|y|\) in the numerator would lose a factor. The \(Q\) bound uses the triangle inequality with \(\tanh(v/2)\), controlled by \(\tan(w/2)\) via its power series. In odd degree the principal logarithm is single valued at \(e^{\pm v}\). Applied to both signs this gives \(\max(1,|y|)/|1-y|\le (1-e^{-m})^{-1}\) on the target circle, with \(m=(n-1)(2D+\log(1-D))/2\).

The basic positive tensors through degree three are exactly the coefficients of \(e^{aT}(G+(c\pm2-T)F)\), by Taylor division in \(A\) and direct multiplication in \(T\). With \(Y=A+T\) in nonnegative bounds, the higher absolute sums use \(J=Y^4/(24(1-Y/4))\) for total degree at least four and \(4J\) for the extra factor of \(T\) times terms starting at degree three. The factor six in \(24J=Y^2Y^2+6YJ\) is essential. The .001 auxiliary run updates these arrays from degree two, and the target run fills them even over the separately initialized degrees. This covers mixed products straddling the cutoff at 45. The integer convolution never requires the current slot because all factors have zero constant. Nonnegative recurrence coefficients and ceilings in units of \(2^{-512}\) preserve each bound.

For the inner series use \(|\binom{-\beta}k|\le (|\beta|)_k/k!\) and \(|h|\ge2D+\log(1-D)\) on the mesh circle. Raising the resulting common majorant to power \(n\) handles a raw coefficient of degree \(n\). Each composed coefficient is regular by the independent identity in Section 420, so the maximum principle applies before summing the separate bounds. This validates the theorem on its stated hypothesis. The adapted proof does not infer analyticity of an infinite spatial series at any fixed mesh radius.

## 4. Larger finite degrees

The new checks call the unmodified signed initialization and the same outward recurrence with different target parameters. Each row gives \(B_M(D,s)<.20\).

| \(D\) | \(s\) | \(M\) |
|---:|---:|---:|
|.005|.0356|1001|
|.004|.0338|1201|
|.0033|.0313|1501|
|.0025|.0278|2001|

These bounds remain valid when any of the three arguments decreases. A spatial truncation estimate on a smaller disk can use the corresponding power of the spatial radius ratio. The chart bounds do not give the actual signed terminal coefficients or the physical readings by themselves.
