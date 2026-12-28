# A bound using only the largest upward excursion

Supplement to [Sections 696–699](../paper/Tilt124.tex) · [Arithmetic](../computations/rise124.py) · [Output](../computations/rise124.log)

This is a second route to the signs. It uses the last two certified lower bounds from [Theorem 230](../paper/Decimal124.tex). It allows a discontinuous jump density and charges no constant level, downward motion or local derivative. It also removes twenty more modes of the outer integral. **The physical extension, outer bound and excursion bound are still open.**

## 1. How much is needed after the last two readings

Under the hypotheses of Theorem 230 we have \(Z_{247}>90,\ Z_{248}>-153\). These use only \(X_{249}>29.1055,\ X_{250}>26.58\), the upper estimates for \(C_i\) and the positive factors \(\phi_i\). In particular the second anchor is allowed to be negative. Apply the prefix test separately starting from these two lower substitutes. From \(m=249\) onward **either** \(u_m\ge-453\) at every step **or** \(\|(u_m^-)_{m\ge249}\|_2\le1630\) suffices for onset at 230.

Indeed, for \(i=247,248\), \(m=i+2k,\ k>0\), the program checks
\[
   \phi_m C_m+z_i>\max(453k,1630\sqrt k),\qquad
   z_{247}=90,\quad z_{248}=-153
\]
through 599. For \(m\ge600\) use \(C_m>.99\), \(.99\phi_{600}-153>1630\cdot600\), increasing \(\phi_m/m\) and \(k<m\). The argument needs no continuation to 1.10. Under the separate assumptions of Theorem 237 either the step bound or the square norm bound can be restricted to \(249\le m<K_0\) for this implication. In the square norm case use the prefix argument only up to \(K_0-1\) and the sign from Theorem 236 thereafter. This does not assert that truncation preserves the square norm.

## 2. A single crossing

Assume the continuation and connector hypotheses of Section 566 at \(\rho=1.10\). Let \(E_{246}\) be the outer normalized angular square norm **before** division by \(b\), after optimizing over polynomials through degree 246. Here square norm means the \(L^2\) norm, with the square root. Section 696 now gives its formula with \(\sum_{j\ge247} h_j^2\le E_{246}^2\). Subtracting any such polynomial has no jump and leaves all required outer coefficients unchanged. On each parity let \(q\) be the real part of the normalized oriented jump sum on the two cuts. Assume only
\[
             q(v)-q(u)\le V\quad(0<u<v<.10)
\]
almost everywhere, with \(V\ge0\). We need integrability under the conditional laws in Section 696. Neither extension by zero nor monotonicity on the opposite side of the join is imposed.

Write \(P_j^a\) for the probability law restricted to \(0<u<a=.10\) and divided by \(p_j\). For \(m>i\ge247\) of matching parity the likelihood ratio is
\[
 \frac{dP_m^a}{dP_i^a}
     =\frac{\phi_m p_i}{\phi_i p_m}(1+u)^{i-m}.
\]
It is continuous and strictly decreasing, and its mean is one. There is exactly one crossing at
\[
 t=(\phi_m p_i/(\phi_i p_m))^{1/(m-i)}-1 .
\]
Let \(D_{mi}=P_m^a(0,t)-P_i^a(0,t)\), the total variation distance. The positive part of the difference of the laws is on the left of the crossing and its negative part on the right. Both have mass \(D_{mi}\). Integrate the excursion condition against their product and divide by that mass. This proves
\[
                 \mathbb E_m q-\mathbb E_i q\ge -V D_{mi}.
\]
The constant for this one comparison is exact. The function zero on the left and \(V\) on the right attains it. A decreasing function can have arbitrarily large absolute values while satisfying the condition with \(V=0\).

## 3. Two ways of using the comparison

Put \(S_0=10!/(bF)\), \(A_m=\phi_m C_m\), and \(\eta_j=\phi_j\rho^{-j}/b\) as in the paper. The table entries are simultaneous upper bounds. Each row suffices for its indicated conclusion.

| Conclusion | \(E_{246}/10^{21}\) | \(V/10^{31}\) |
|---|---:|---:|
| All \(u_m\ge-407\) from 245 | 0 | 6.36 |
| Same | .10 | 2.91 |
| Same | .15 | 1.18 |
| Onset at 230 | 0 | 7.60 |
| Same | .50 | 6.73 |
| Same | 1 | 5.69 |
| Same | 1.25 | 4.99 |
| Same | 1.40 | 1.78 |

For the first three rows use \(i=m-2,\ r=p_m/p_i,\ k=\lfloor(m-249)/2\rfloor\). Theorem 230 covers the first four steps through 248. Given the earlier steps, \(Z_i\ge-153-407k\). Subtracting the two contour identities as in Theorem 233 gives
\[
 -u_m\le(153+407k)(r-1)+E_{246}\sqrt{\eta_m^2+r^2\eta_i^2}
                + S_0 p_m V D_{mi}.
\]
The negative initial allowance cannot be dropped. The largest upper bounds below 600 are all at 249 and less than 406.95. Induction proves the assertion once the large indices are accounted for below.

For the last five rows take \(i=247\) or \(248\) of the same parity as \(m\). Direct comparison divided by the two masses proves the sign whenever
\[
 \frac{z_i}{p_i}+\frac{A_m}{p_m}>
 E_{246}\sqrt{(\eta_i/p_i)^2+(\eta_m/p_m)^2}+S_0 V D_{mi}.
\]
Both Fourier modes are charged to the same square budget. The program verifies the inequality up to 599, computing the CDF at the crossing by the finite sum of Section 696 with upper limit \(t\) and then dividing by \(p_j\). With \(E_{246}\le10^{21}\), the smallest permissible upper threshold for \(V/10^{31}\) in this finite test exceeds 5.6977 and occurs at \(m=271\). Only lower estimates on the available margins are used.

## 4. Remainders of both tests

For \(m\ge600,\ i=m-2\), write \(C(j)=j(j-1)/((j-11)(j-12))\), unrelated to the coefficient \(C_j\). With the unconditioned laws,
\[
 p_m D_{mi}=\int_0^a(dP_m-r\,dP_i)_+
 \le \tfrac12\int_0^\infty |dP_m-dP_i|
 \le \tfrac12\sqrt{C(m)/C(m+2)-1}<.006 .
\]
The first bound uses \(r\ge1\) and equality of the full masses. For the second apply Cauchy–Schwarz and evaluate the second moment of the density ratio by the beta integrals. The ratio \(C(m)/C(m+2)\) decreases since it is the product for \(s=m,m-1\) of \(1+22/((s-11)(s+2))\). By Section 697, \(mT_{m-2}(10)<.0001\) and \(10^{21}\eta_{m-2}<.0001\). The first two terms in the step test then cost less than one together. Even the largest excursion charge fits.

For the direct comparison take only \(D_{mi}\le1\). The left side is at least \(.99\phi_{600}-154\), while the right side costs at most \(1.4\cdot1700+7.60\cdot10^{31} S_0\), strictly less. Here \(p_{247}>.998\), \(10^{21}\eta_{247}<1638\), and \(\eta_j\) decreases from that index since \((j+1)/(j-10)<1.10\). All displayed numerical comparisons use \(b>4503063779\) in the error terms. These bounds complete both conditional arguments. In particular an isolated rapidly rising jump need not be excluded by a Lipschitz bound.
