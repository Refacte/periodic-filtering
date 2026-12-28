# Interior grid proof and stress tests

[Theorem 149](Further115.tex) · [Checker](../computations/grid115.py) · [Replay](../computations/grid115.log) · [Envelope checks](../computations/collar115.py)

## What the grid needs

Set \(a=n-4\), \(m=n-2\), \(k=n-1\). Use the exact eleven terms including both parities. In the high part \(H\) of \(f=D_*''/(b\cdot227\cdot226)\),
\[
 h_a=[z^a]H=\frac{m(m-1)}{b\cdot227\cdot226}
        (w_nx_n-U_n^*+w_nG_n),\quad a\ge225.
\]
The projection removes all degrees below 225. For the exact eleven terms the signs and scaled margins through 239 follow from collar115 using the certified relative errors for the numerators. From 240, the argument of Section 565 uses lower bounds \(577,206000,56\cdot10^6,13\cdot10^9\) for the first four normalized corrections, valid for the exact terms by that same file. The remaining terms through ten are positive. Thus \(\|H\|_2<10.22\) suffices. A practical estimate of \(\|H'\|_2\) is the main extra input if we use interior samples.

Theorem 149 uses low coefficients only through a polynomial that the DFT annihilates exactly. The high coefficients are absolutely summable by Cauchy–Schwarz with weights \(a\). Hence values on the closed circle are unambiguous even in the limit. Each omitted index contributes to at most one retained alias sum. The test needs an upper enclosure for the norm of the vector of retained DFT ordinates. The code uses forward transform divided by N for samples at positive angles. For uncertain sample values it charges outward magnitude bounds before the sum of squares. This matters in the adversarial example where all retained bins contain zero and a naive square root can receive a ball crossing the negative axis.

## A physical energy bound at the inherited scale

An explicit, impractically large allowance can be proved from Sections 541, 547 and 549 using the scale of Theorem 139. Use \(Y=(2^{S^2})^{45}\), \(d=2^{-116}\), \(\delta=2^{-235}\). Before differentiation take \(-B_\epsilon(-Az)\), remove its two logarithmic Taylor polynomials times their logs through degree ten, then add the entire series with coefficients \(A^kG_{k+1}/k!\) for \(k\ge228\). Call the resulting function \(U\). Its third derivative divided by \(b\cdot227\cdot226\) differs from \(H\) by a polynomial of degree at most 224. No derivative of an unbounded outer value is needed.

The two logarithmic multipliers on normalized disks of radius \(2d\) cost at most \(e^{200Y}\) each by the moment estimate before regrouping. On the outer circle the constant-log-subtracted function costs at most \(e^{201Y}\). Each additional Taylor coefficient of order \(j\le10\) is bounded by \(e^{200Y}d^{-j}\). There \(|1\pm z|\le3\) and the two log moduli are each below \(200\) since \(|1\pm z|\ge\delta\). The geometric entire series costs at most \((.0485/R)e^{2A/R}<e^{201}\). Thus \(|U|\le e^{202Y}\) on the outer circle. Along the two cut segments the sum of the jump magnitudes divided by \(2\pi\) costs at most \(4e^{200Y}(u/d)^{11}\) by Taylor summation, since \(\delta/d<1/2\). These are bounds for the full cuts, using both lips.

For \(k\ge228\), the coefficient contour of \(U\) now gives
\[
 |[z^k]U|\le e^{202Y}\left[(1+\delta)^{-k}+
            \frac{4\cdot11!}{d^{11}(k)_{12}}\right]
       < e^{203Y} k^{-12}.
\]
Indeed \((k)_{12}\ge(k/2)^{12}\), and the first term in brackets is at most \(12!(2/\delta)^{12}k^{-12}\) by the exponential series. The constants fit in \(e^Y\) with room to spare, already for \(Y>3000\). Applying the three derivatives and the coefficient weight \(a\le k\) costs at most \(k^4\). Consequently
\[
 \|H'\|_2\le e^{203Y}\left(\sum_{k\ge228} k^{-16}\right)^{1/2}
 <e^{203Y}.
\]
This gives a finite allowance without knowing the transition coefficients. Substituting it into Theorem 149 would require an infeasible number of samples for a small error. In particular it gives no physical value of the grid norm. A rigorous small bound localized to the high projection, or another estimate of the tail, remains necessary for a useful grid calculation.

## Synthetic experiment and attempted falsification

For a controlled test use **only** the fixed omitted terms 11 through 33, divided by the exact test constant 4503063780 in place of \(b\). Define
\[
 h_a^{\rm test}=\sum_{j=11}^{33}
   \frac{A^j h_{a+4,j}}{\pi\cdot4503063780\cdot227\cdot226\,(a)_{j-2}},
 \qquad a\ge225.
\]
Add \(10^{80}z^{224}\). This isolates the risk of leakage from a large low mode. Both parity sums at the denominator of index 225 are positive and below 2.17. For later indices every term decreases relative to that denominator by a factor at most \((225/a)^9\), since \(j-2\ge9\). The direct energy tail after \(M=8192\) is at most \(2.17^2 M (225/M)^{18}/17\). The omitted absolute sum is at most \(2.17 M (225/M)^9/8\). These bounds use decreasing integral tails. Also
\[
 \left(\sum a^2|h_a^{\rm test}|^2\right)^{1/2}
 \le2.17\cdot225\sqrt{1+225/15}<1954.
\]
With \(N=2048\), \(r=1-2^{-15}\) the direct norm is in \((7.3664,7.3665)\), the observed DFT norm is about 7.31351 and the certified upper bound is below 8.77. The input is constructed by folding a finite polynomial into residue classes and inflating both coordinates for the entire omitted tail. This is a stress test of the method using synthetic data.

A second test places a single term \(11z^{N+224}\) on the circle. Its samples coincide with those of the removable low term \(11r^Nz^{224}\). Ignoring aliasing would report zero against a true norm of 11. The derivative norm \(11(N+224)\) prevents the false certificate. This example also shows why an upper estimate based only on finitely many values cannot work on an unrestricted analytic class.
