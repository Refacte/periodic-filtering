# Sharpness with prescribed pole masses

For each fixed \(0<\theta<1\), the least universal clipping width on four cells for the restrictions of
\[
 (1-\theta)\varepsilon e^{-\varepsilon x}+\theta\lambda e^{-\lambda x},
 \qquad 0<\varepsilon<\lambda,
\]
is the same \(d_*\) as for all nonincreasing densities. Here the two masses on the whole half-line are held fixed.

**Proof.** The upper bound is immediate from monotone clipping. Fix any \(0\le D<d_*\). In the four-cell construction of the sharp clipping supplement take \(\max(D,0.0016)<d<d_*\). Retain its \(a,b,r=1-\delta,C=a(2-b)/2\), and put
\[
 U=Cr-r\delta/2>0,\qquad
 T=\frac{U}{(\delta e^\lambda+r-e^{\lambda\delta})/\lambda^2-r\delta/2}.
\]
The auxiliary density equals \(1-T+Te^{\lambda(1-x)}\) up to 1 and 1 thereafter. Its first-cell kernel has endpoint values \(0,C\) and root \(r\) by substitution. Strict convexity preserves the signs. The two central cells are unchanged. Their two roots are separated by \(2-a-b>0\), so the gap between widths \(d\) and \(D\) is at least \(\gamma=(2-a-b)(d-D)^2/32>0\), uniformly in sufficiently large \(\lambda\).

Dividing the denominator by \(e^\lambda/\lambda^2\) gives
\[
 0<T<1\ \text{eventually},\qquad T\to0,\qquad
 Te^\lambda/\lambda^2\to U/\delta .
\]
Now choose
\[
 \varepsilon=\frac{\theta}{1-\theta}\frac{\lambda(1-T)}{Te^\lambda},
 \qquad
 \lambda\varepsilon\longrightarrow\frac{\theta\delta}{(1-\theta)U}.
\]
This is positive and smaller than \(\lambda\) for large \(\lambda\), and tends to zero. Replace the auxiliary density by \((1-T)e^{-\varepsilon x}+Te^{-\lambda(x-1)}\) on the whole record. On the first cell the fast term cancels exactly. From 1 to 4 the fast term lies in \([0,T]\). Thus the uniform difference is at most \(4\varepsilon+T\). Interpolation gives \(|f|\le W+1/8\) for any width-\(W\) competitor, so the sum of the two value errors is at most
\[
 4(d+D+1/4)(4\varepsilon+T)\longrightarrow0 .
\]
For each fixed pair this is eventually below \(\gamma\). Dividing both objectives by the same positive full mass \((1-T)/\varepsilon+Te^\lambda/\lambda\) preserves the strict gap and gives precisely the stated density. The normalized gap can tend to zero. This proof fixes the desired widths before sending the fast rate to infinity. It gives neither a uniform numerical tolerance nor a half-line lower bound.

# Four explicit normalized banks

These examples use only four unit cells, with no terminal taper. Normalize
\[
p(x)=e^{-\lambda x}+A e^{-\mu x},\qquad M=1/\lambda+A/\mu,\qquad \rho=p/M.
\]
The normalization integrates over the entire positive half-line. The value uses the restriction to \([0,4]\). The exact arithmetic in two_poles.py gives the following strict inequalities.

| \(\lambda\) | \(\mu\) | \(A\) | \(d\) | \(D\) | \(C_d(\rho)-C_D(\rho)\) exceeds |
|---|---|---|---|---|---|
| 0.001 | 16 | 52184237 | 0.00161 | 0.0016 | \(3\cdot10^{-18}\) |
| 0.01 | 10 | 290669.5654 | 0.001 | 0 | \(3\cdot10^{-12}\) |
| 0.0000004 | 16 | 40000000 | 0.0016104160210852296 | 0.0016 | \(2\cdot10^{-18}\) |
| 0.00005 | 10 | 200000 | 0.00078337919276199968 | 0 | \(10^{-12}\) |

The last two rows have equal half-line masses. Thus \(1/625\) fails for a literal restriction of two positive exponentials. This is consistent with the bound for tapered records. Even here the first gap is tiny. The following argument compares one feasible signal with an arbitrary test kernel, requiring no numerical optimality check.

**Signal.** For the indicated \(d\), use the rational number \(b\) specified in the script and set
\[
 a=\sqrt{1+2d-b^2},\quad r=\sqrt{1-(1-a)^2+d},\qquad q=1-\sqrt{1-(1-b)^2+d}.
\]
Use successive signs \(-,+,-,+,-\) on \([0,4]\) switching at \(r,1+a,3-b,3+q\), defining a function \(\sigma\). Let \(g''=\sigma\) a.e. and \(g(0)=g(4)=0\), taking two iterated primitives with these boundary values. The second differences are \(1-r^2-(1-a)^2=-d,\ a^2+b^2-1=2d,\ 2q-q^2-(1-b)^2=-d\). Thus \(g\) has samples \((0,0,-d,0,0)\) and \(\operatorname{Lip}(g')\le1\). In particular it is feasible at width \(d\).

**Trial kernel.** Use the five rational heights \(x\) given in the script, including the deliberate downward shift at knot 2. With
\[
 G(t)=\frac{e^{-\lambda t}}{\lambda^2}+A\frac{e^{-\mu t}}{\mu^2},
\]
define \(K\) as \(G\) plus the piecewise linear interpolant of \(x_j-G(j)\). It has \(K''=p>0\) on each open cell. Its jumps \(\beta_i=K'(i-)-K'(i+)\) include the usual one-sided boundary taps. The central jump is negative with
\[
 -\beta_2=2(G(2)-x_2)-(G(1)-x_1)-(G(3)-x_3)\ge m>0.
\]
Each cell contains a point with \(K<0\), certified at \(1/2,2,2,7/2\), respectively, with the middle two interpreted as endpoint values. Since \(x_0=x_4=0\), \(x_1,x_3>0\), strict convexity forces the taps at 0,1,3,4 to be positive. Each cell has exactly one interior crossing, going from negative to positive on cells 0,2 and from positive to negative on cells 1,3.

**Comparison.** Integrating by parts gives
\[
 M(C_d(\rho)-C_D(\rho))\ \ge\
 m(d-D)-\int_0^4 (|K|-K\sigma).
\]
Indeed the signal contributes \(-d\beta_2+\int K\sigma\) at width \(d\), whereas any competitor contributes at most \(-D\beta_2+\int|K|\) at width \(D\).

**Enclosure.** On each cell a rational interval \([l,h]\) contains the prescribed switch. Opposite endpoint signs on \([L,H]=[l-w,h+w]\) bracket the true crossing. The previously indicated more negative value lies strictly to the left of \(L\) in increasing cells, and to the right of \(H\) in decreasing cells. Convexity makes \(K\) monotone throughout this bracket. The disagreement length is at most \(w+h-l\). Throughout the disagreement, \(|K|\le\max(|K(l)|,|K(h)|)\), since it varies monotonically between zero and the value in absolute magnitude at the prescribed switch. Summing \(2(w+h-l)\) times this maximum bounds the integral loss above. The script encloses square roots by integer squaring and exponentials by Taylor polynomials of degrees 259 and 260. The Lagrange remainder has the required sign for every nonnegative argument, including arguments beyond the region of decreasing initial series terms. Only the printed diagnostics use floating point. All inputs to the assertions are rational.
