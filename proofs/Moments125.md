# The physical differences and the moment cone

[Sections 718–722](../paper/Moments125.tex) · [Earlier contour](DistantReview125.md) · [Four physical coefficients](Jets125.md) · [All-order majorant](Gevrey125.md) · [Checks](../computations/moments125.py)

## Three routes to the eventual sign

The estimates below always use the critical branch and the analytical identifications in the earlier paper. They share the new degree-14 computation. They differ in which tail proof they need.

**1. Keep the original contour and the original starting orders.** This route needs neither Theorem 241 nor the earlier start of Theorem 246. In Section 703 continue the Cauchy estimate on the same circles \(M^{-5}\) to derivative 15. The coefficient of order \(j\le14\) costs at most \(M^{5+5j}\) and the Taylor remainder on each cut at most
\[
 2M^{80}u^{15} e^{2^{13} A M^4 u}.
\]
This follows from the bound on the whole disks in that proof, rather than from the statement about degree twelve. The two higher logarithmic subtractions on each end cost altogether below \(4\cdot200\cdot3^{14}M^{75}\) on the outer circle. This is absorbed within the same bound \(e^{202Y}\), using the initial \(e^{201Y}\).

At \(m\ge K_0=2^{245}M^{45}\) put \(l=m,m-2\), \(k=l+1\). The coefficient estimate of Section 704 now has an outer term \(k^{-16}\) and a combined bank term \(4M^{80}15!(4/k)^{16}\). The geometric charge \(500l^{11}(300/l)^l\) is below \(l^{-4}\). Multiplication of the first two terms by \(k(l)_{11}/(bF)\le k^{12}\) gives
\[
 Z_l=a_0+\frac{a_1}{l-11}+
       \frac{a_2}{(l-11)_2}+\frac{a_3}{(l-11)_3}+R_l,\quad
 |R_l|\le M^{81}/l^4 .
\]
No assertion that the Taylor series of the whole Borel transform converges on the contour is involved. The polynomial attached to each logarithm has known coefficients there. The entire terms are charged separately. Here \(a_s=A^{11+s}h^*_{n,11+s}/(\pi b F)\) as in Section 708.

The \(a_0\) terms are identical on the two sites. For \(i=2,3\), interpolate the rational function \(1/(x-11)_i\) on \(m-2\le x\le m\). Its absolute two-step change is at most \(2i/(m-15)^{i+1}\). Thus
\[
 |m^2 u_m+2a_1|
 \le \frac{52a_1}{m}+
 \frac{4a_2 m^2}{(m-15)^3}+\frac{6a_3 m^2}{(m-15)^4}
 +\frac{17 M^{81}}{m^2} < .01 .
\]
This gives the strict sign and the bracket in Theorem 248 at \(K_0\). It also proves the same limiting constant. The last term here supports the displayed .01, without needing the \(10^8/m\) estimate at \(K_0\).

**2. Lower the starting index without the absolute majorant.** With the [earlier contour, Part 5](DistantReview125.md) use \(S^{136}\) in place of \(M^{81}\) in the same calculation. Starting at \(S^{72}\) the final term is at most \(17 S^{-8}\), giving the same bracket. For \(m\ge S^{60}\) the less demanding \(|u_m|<1\) already follows there without the four new slots. A failure of the absolute majorant would therefore leave these conclusions available on their own premises.

**3. Use both improvements.** Sections 718–720 move the bracket to \(K_*=2^{245} S^{12}\), with explicit rate, and Sections 721–722 also give growing windows. The bank \(G\) is the primitive of the actual residual there. In particular the coefficient of the first nonconstant term of \(W\) is \(a_2\), and the coefficient of its next term is \(a_3/2\). Extending the constant in the difference to infinity contributes the negative reciprocal difference, not a positive derivative. The two measures for the adjacent indices have the same density \(W\) before multiplying by the kernel, because the parity does not change.

## Sensitivity of the growing-window proof

The order of operations matters. For \(h=10^{-180000}\), \(N\le mh/1000\), use **the entire collar** through \(\delta\) in the integrations by parts. Cutting the integral at \(h\) before testing the moment functional and then charging independent errors of size \(e^{-mh/4}\) would force an extra factor involving \(\log(1/h)\) in the window length. Instead, beyond \(h\) and up to \(\delta\) the adverse term is a single integral of the rescaled test polynomial. Only the much smaller outer charge is multiplied by the coefficient norm in \(x\).

Here are some details of the strict margins. On the short positive subinterval \(z=(1-(1+u)^{-2})/h\) has derivative \(2/(h(1+u)^3)\), greater than \(1/h\) and at most \(2/h\). Thus \(1/100<\ell<1/50\). Lagrange interpolation contributes
\[
 2^N(2(N+1)/\ell)^N \sum_{i=0}^N\frac1{i!(N-i)!}
  = (8(N+1)/\ell)^N/N! .
\]
This is at most \((48/\ell)^N\), including \(N=0\). The mass of the integral against any nonzero nonnegative polynomial, after the specified normalization, exceeds \(e^{-mh/20}\). The sum of the adverse and independent costs is at most \(\delta e^{-mh/3}+e^{-m\delta/6}<e^{-mh/20}\). The case of a polynomial vanishing on the chosen interval identically is excluded by the nonzero hypothesis.

The cone is full dimensional by the Vandermonde determinant on \(N+1\) distinct points. A positive definite Hankel conclusion concerns the exact coordinates after all errors. Positivity of an approximating density alone would not imply this. The theorem also holds with \(Z\) in place of \(Z-a_0\), since it adds positive mass at 1. The finite-window conclusion is compatible with the obstructions at earlier indices in Theorem 224. An interval moving to infinity cannot supply a single representing measure for a tail with a fixed first index.

## What remains for the onset

The bracket for \(m^2u_m\) is a quantitative result on the physical solution, subject to its listed premises. No full interval up to \(u=.10\) is supplied by the absolute Taylor argument. A one-sided condition on the negative part of the jump suffices for the signs even without any bound on its positive excursion, provided one controls the other part of the contour as well. See [Part 4 of the comparison audit](RadiusReview125.md).
