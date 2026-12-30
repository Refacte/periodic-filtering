# An inverse of any prescribed order

Consider the increasing orbit \(F_v(x)=x+(x^2+v)/2\) starting at \(-1\). Its escape rate is \(G(v)=\lim_{s\to\infty}2^{-s}\log(1+F_v^s(-1))\). Given a rational significand \(1\le t\le2\) and an integer \(J\ge20\), we seek
\[
             v_*=G^{-1}(t2^{-J}),\qquad \lambda_*=\frac{2\pi}{\sqrt{v_*}}.
\]
Theorem 33 gives \(J<\lambda_*<J+3\). One can compute the answer from the orbit itself or use the successive phase coefficients of Theorems 38--50. We give a single algorithm that works also when the desired order grows. The main step is to solve for a polynomial derivative at all parameter layers together. The error can then be charged to distance travelled along the real orbit.

**Theorem 51 (prescribed accuracy and order).** For every integer \(b\ge1\), the function bridge in bridge.py returns positive rational \(l,u\) satisfying
\[
                l\le v_*\le u,\qquad u/l-1\le 2^{-b}.              \tag{1}
\]
With \(H=b+\operatorname{bits}(J)+\operatorname{bits}(t)\), the algorithm uses \(O(H^6\log^2(2H))\) bit operations with schoolbook arithmetic and \(O(H^3\log(2H))\) working bits. Both parts of the rational input count towards its bit length. The constants are independent of the requested order.

In particular for every integer \(k\ge0\) the function order guarantees
\[
                      u/l-1\le J^{-(2k+3)}.                         \tag{2}
\]
For fixed \(k\), sufficiently large \(J\) needs only \(O(k+1)\) updates, each using \(O((k+1)\log J)\) real orbit steps implemented on an integer grid. No tables of \(\Xi_j\) are needed.

The function compressed handles the full input \(R2^{-M}\) of Theorem 30, with the same bound as in (1) on the returned mantissa ratio and with a separate binary exponent. In the bit estimates take \(H=b+\operatorname{bits}(M+1)+\operatorname{bits}(R)\). This improves the previous conservative \(O(H^9)\) upper bound for work. The space bound here allows an additional logarithmic factor.

We prove the theorem in three steps. The first controls the entire discarded middle, the second bounds the sensitivity of the two ends, and the third accounts for all rounding. Section 5 gives a separate consequence of the earlier phase calculations for polynomial relations.

# A divided difference for the long middle

Use the functions \(C,B,\mathcal E_v,H_v\) of Theorem 39. In particular
\[
\begin{aligned}
 C(v)+i\sqrt v\,B(v)&=\frac{i\sqrt v}{\log(1+i\sqrt v)},\\
 \mathcal E_v(x)&=C(v)\frac{2}{\sqrt v}\arctan\frac{\sqrt v}{2+x}
            +B(v)\log\frac{(2+x)^2+v}{4}-1,\\
 H_v(x)&=C(v)\frac{2}{\sqrt v}\arctan\frac{\sqrt v}{x}
            -B(v)\log(x^2+v)\qquad(x\ne0).
\end{aligned}
\]
Use continuous values at \(v=0\). For \(F_v(x)-x=\Delta=(x^2+v)/2\) set \(A=\mathcal E_v/\Delta\). Write \(w=i+2j\) for the weight of \(x^iv^j\). Our norm at radius \(r\) is the sum of the absolute coefficients times \(r^w\). It is submultiplicative. Projection on weights below \(m\) is written \(\Pi_m\).

**Theorem 52 (uniform divided residual).** For every integer \(m\ge7\), set \(r=1/m\). There is a unique polynomial \(P(x,v)\) of weight at most \(m\), normalized by \(P(0,v)=0\), with
\[
 \mathcal E_v(x)-P(F_v(x),v)+P(x,v)=\Delta\,D_m(x,v)
\]
where \(D_m\) has no terms of weight below \(m\). Moreover
\[
        \|P_x\|_r\le172,\qquad \|P\|_r\le172r,\qquad \|D_m\|_r\le172.
                                                                    \tag{3}
\]
Consequently the absolute sum of the residuals along any consecutive real segment from \(a\) to \(b'\), whose starts satisfy \(\max(|x|,\sqrt v)\le\theta r,\ 0\le\theta\le1\), is at most \(172\theta^m(b'-a)\).

**Proof.** As in Theorem 39, \(\mathcal E_{-x^2}(x)=0\). For example at \(x=i\sqrt v\), the angle factor is \(\log(1+i\sqrt v)/(i\sqrt v)\) and the logarithmic term is \(\log(1+i\sqrt v)\). The identity extends as a germ. Subtract this zero series before dividing. Each monomial of weight \(w\) with \(j\ge1\) gives \(2j\) as an upper bound on the sum of the absolute multipliers, with weight reduced by two. Since \(2j\le w\) and \(r\le1/7\),
\[
   \sup_{w\ge2}\frac{w r^{w-2}}{(3/4)^w}\le\frac{2}{(3/4)^2}.
\]
The absolute norm of \(\mathcal E\) at \(3/4\) is below 12 by Theorem 45. Thus the quotient series converges at \(r\) and \(\|A\|_r<43\).

For \(Q=P_x\), ordinary Taylor expansion gives
\[
 \frac{P(F_v(x),v)-P(x,v)}{\Delta}=Q+\mathcal TQ,\qquad
 \mathcal TQ=\sum_{s\ge1}\frac{\Delta^s\partial_x^s Q}{(s+1)!}.
\]
The \(s\)-th term increases weight by \(s\). Solve \(Q=\Pi_m(A-\mathcal TQ)\) successively in increasing weight. This proves existence and uniqueness for even and odd \(m\) alike. It also supplies the parity detail for the variable degree in Theorem 50.

For a polynomial of weight below \(m\), differentiation \(s\) times costs at most \((m/r)^s\) in norm, and \(\|\Delta\|_r=r^2\). Therefore
\[
               \|\mathcal TQ\|_r\le
              \sum_{s\ge1}\frac{\|Q\|_r}{(s+1)!}
              \le (3/4)\|Q\|_r .
\]
The factorial sum is bounded by a geometric series starting with \(1/2\) and ratio \(1/3\). Hence \(\|Q\|_r\le172\), and integration in \(x\) gives the second estimate. For the third use \(D_m=(1-\Pi_m)(A-\mathcal TQ)\). This projection removes the entire unshifted \(Q\), so \(43+(3/4)172=172\) suffices here as well. On the smaller box every power gains \(\theta^m\) or better. Sum the absolute errors with the factor \(\Delta\ge0\) left in place. The increments telescope to \(b'-a\), regardless of how many starts occur or whether one is zero. \(\square\)

## Integer construction of the polynomial

The program constructs all layers exactly once for a given \(m\). Let \(q_{nj}\) be the coefficient of \(x^{n-2j}v^j\) in \(Q\). At weight \(n\), obtain the source \(a_{nj}\) by starting with \(a_{n,-1}=0\) and using
\[
                 a_{nj}=2[x^{n+2-2j}v^j]\mathcal E-a_{n,j-1}.
\]
The extra final slot vanishes by divisibility and is checked. Now start the row at \(a_{nj}\). For \(s\ge1,\ n-2j\ge2s,\ 0\le h\le s\), subtract
\[
        q_{n-s,j}\binom{n-s-2j}{s}\binom{s}{h}
                           \big/((s+1)2^s)                           \tag{4}
\]
from slot \(j+h\). These are precisely the terms of \(\mathcal T\). Integration divides entry \(q_{nj}\) by \(i=n+1-2j\), placing it at \(x^iv^j\). The polynomial agrees by uniqueness with the corresponding layers of phasepoly.py.

Use the common row multiplier \(D_n=2^{n+2}(2n+4)!\). To justify integrality, write \(\alpha_j=[z^j]z/\log(1+z)\). Then \((2j)!\alpha_j\) is integral by induction using
\[
        \alpha_0=1,\qquad
        \alpha_j=\sum_{s=1}^j(-1)^{s+1}\alpha_{j-s}/(s+1).
\]
Indeed \((2j)!/(2j-2s)!\) is a multiple of \((2s)!\), which contains \(s+1\). For the terms of \(\mathcal E\) of weight \(w=n+2\), expand the two elementary factors as in Theorem 44. For spatial power \(i\) and parameter layer \(h\) in the angle factor, the remaining scalar has index \(k=w-i-2h\). The denominator besides \((2k)!\) divides \(2^{2h+i}(2h+1)\). For the log factor the scalar index is \(k=w-i-2h+1\). For \(h>0\) the extra denominator divides \(2^{2h+i}h\), and for \(h=0,\ i>0\) it divides \(2^i i\). There is no constant log term. In each case the odd or integer divisor divides \((2(w-k))!\), including the unit divisor when \(w=k\). Hence \(2^w(2w)!\) clears the entire source. Finally \(D_n/D_{n-s}\) is divisible by \(2^s(s+1)\), so (4) preserves the scaling.

There are \(O(m^4)\) integer operations in this construction. The scaled entries have \(O(m\log(2m))\) bits by (3) and the factorial bound. The scalar, binomial and intermediate products have the same bound by the explicit formulas, which add only polynomially many terms per entry. The table occupies \(O(m^3\log(2m))\) bits. This controls the actual recurrence without a product over all paths.

# The short chains and the phase map

Set \(p\ge1,\ m=\lceil(p+12)/2\rceil,\ N=10m\). Assume \(J\ge32N\) for now. For every trial \(0\le v\le41/J^2\) start the left chain at \(a_0=-1\) and iterate \(F_v\) for \(N\) steps. Start the right chain at \(b_0=z(v,t)\), the point with escape rate \(t/4\) of Theorem 39. Take \(N\) steps by
\[
                       b_{i+1}=\sqrt{1+2b_i-v}-1.
\]
Denote the two ends by \(a=a_N,\ c=b_N\), with their parameter dependence understood. Define continuous functions on the nonnegative axis by
\[
 \psi(s)=\int_0^1\frac{dy}{1+sy^2},\qquad L(s)=\int_0^1\frac{dy}{1+sy}.
\]
Thus \(\psi(s)=\arctan(\sqrt s)/\sqrt s\) and \(L(s)=\log(1+s)/s\) for \(s>0\). Directly from the definition of \(C,B\),
\[
 A_0=1/C=\psi(v)+\frac{vL(v)^2}{4\psi(v)},\qquad
 A_1=B/C=\frac{L(v)}{2\psi(v)}.
\]
Write \(T(v,x)=2\psi(v/x^2)/x\) and define
\[
\begin{split}
 W(v)={}& A_0\big(J-2-2N+P(c,v)-P(a,v)\big)\\
        &+T(v,c)-T(v,a)- A_1\log\frac{c^2+v}{a^2+v},\\
 \mathcal F(\lambda)={}&W((2\pi/\lambda)^2),\qquad J\le\lambda\le J+3 .
\end{split}                                                       \tag{5}
\]

**Theorem 53 (uniform contraction and consistency).** The two ends exist on the whole trial interval. The map in (5) has Lipschitz constant at most
\[
          q=2048(N/J)^3+256/J^2\le1/8 .
\]
At the physical inverse,
\[
              |\lambda_*-\mathcal F(\lambda_*)|<2^{-p}/128.       \tag{6}
\]
The same bounds hold after projection of the output onto \([J,J+3]\).

**Proof.** At zero, negative magnitudes have reciprocal increments between \(1/2\) and one. On the positive chain the increments are \(1/(2+b_i)\) for new site \(b_i\). Since \(b_0(0)>4/5\), both critical magnitudes through step \(N\) are at least \(1/(N+2)\). By Theorem 47, \(b_9(0)\le.253\). Thus \(1/b_N(0)\ge1/.253+(N-9)/2.253\ge N/2.5\) for \(N\ge70\). The negative end has magnitude at most \(2/N\).

Up to a first zero the left derivative lies between zero and \(i/2\), the right one between \(-(5/8+i/2)\) and zero, by the chain recursions and the initial bound of Theorem 39. The starting signs therefore persist. Indeed before any loss of sign the displacement from the critical site is at most \(Nv\le41/(1024N)\). This is smaller than \(1/(N+2)-.9/N\). A reverse radicand cannot vanish earlier since the new ordinate is \(1+b_i\). Consequently
\[
          .9/N\le\min(-a,c)\le\max(-a,c)\le2.5/N,\qquad
          |a'|,|c'|\le N .                                         \tag{7}
\]
At \(v_*\) the chains agree with the two ends of the physical orbit of length \(J-2\). All intervening starts are between \(a\) and \(c\). Both their magnitudes and \(\sqrt{v_*}\) are at most \(1/(4m)\). Each exterior chain telescopes by the same-sign identity for \(H_v\) in Theorem 39. Equivalently one can telescope with \(H_v+P\) and the remaining residual. This yields (5) at the root with the additional term \(A_0\sum\Delta D_m\) over the middle. No primitive at an interior zero is needed. Theorem 52 gives an absolute error at most
\[
          2\cdot172\,(5/N)4^{-m}\le (1720/70)2^{-p-12}<2^{-p}/128 .
\]

Here are derivative bounds with room for grid errors. In the larger end boxes \(.8/N\le |x|\le3/N\) and \(v\le41/J^2\), one has \(v/x^2<1/4\). For the scalar functions at \(v\), use \(1-v/3\le\psi(v)\le1,\ 0<L(v)\le1,\ |\psi'|\le1/3,\ |L'|\le1/2\). The formulas above give
\[
  0<A_0\le2,\quad |A_0'|\le1,\qquad 0<A_1\le1,\quad |A_1'|\le2 .
\]
From (3), \(|P_x|\le172,\ |P_v|\le172m\), where the second subscript here denotes differentiation. For the latter use \(v/r^2\le1/2\) and \(j(1/2)^{j-1}\le1\). Also
\[
 |T_x|=2/(x^2+v),\quad |T_v|\le 2/(3|x|^3),\quad
 |\partial_x\log(x^2+v)|\le2/|x| .
\]
The log ratio has magnitude below three since each ratio or reciprocal is at most \( (9+41/1024)/.64<16\). In (5), treating both ends as separate arguments, each end derivative is bounded by \(6N^2\). The partial derivative in \(v\) at fixed ends is bounded by
\[
       J+2N+2+344/m+688m+
           \frac43(N/.8)^3 + 6 +2(N/.8)^2 \ \le\ J+6N^3.
\]
The total is at most \(J+18N^3\) by (7). Finally the change from \(\lambda\) to \(v\) has derivative magnitude below \(80/J^3\). Multiplying gives the claimed bound. Projection is nonexpansive and fixes the true answer. \(\square\)

# A finite precision algorithm

We give explicit rounding details because a very long central orbit could amplify a small error in a direct propagation proof. The calculation here uses a fixed number of ends, and each consists of at most \(N\) steps in the slow region.

**Theorem 54 (one computed update).** Put \(n=\operatorname{bits}(J),\ p=\max(1,b+7-n)\), and take \(m,N\) as above. Set
\[
 D=b+2n+8\operatorname{bits}(b+n)+70,\quad h=2^D,\quad
 \delta=1/h,\qquad M_0=D+N+32 .
\]
For \(J\ge32N\), the rounded update in bridge.py on an input grid point in \([J,J+3]\) differs from the exact projected update by less than \(2^{-p}/512\).

**Proof.** All grid integers represent multiples of \(\delta\), except for explicit counts, exact polynomial data and the integer products before rescaling. The two small-argument series are computed as
\[
          \sum_{j=0}^{D-1}\frac{(-z)^j}{1+ej},\qquad
          e=2\ \text{for }\psi,\quad e=1\ \text{for }L.
\]
For \(0\le z\le1/4\), the truncation costs at most \(4^{-D}\), and rounding coefficients and products in Horner's rule costs at most \(2\delta/(1-1/4)\). Flooring \(z\) first costs at most \(\delta\) by the derivative bounds. Thus \(5\delta\) suffices. Use \(\pi=2\psi(1/4)+(4/3)\psi(1/9)\), from addition of the two angles. The computed \(\widehat\pi\) is within \(32\delta\) including the last division. Form \(\hat v\) by flooring \((2\widehat\pi/\lambda)^2\) on this grid. Its error is at most \((1+1024/J^2)\delta\le2\delta\), and \(0\le\hat v\le41/J^2\). The derivative estimate in Theorem 53 pays \(2(J+18N^3)\delta\) for this change. From now on compare with the chains at \(\hat v\).

## Rounding the sites

One forward step with downward rounding adds at most \(\delta\) to absolute error because \(F_{\hat v}\) has derivative in \([0,1]\) on \([-1,0]\). The rounded iterates stay there, starting at \(-1\) and advancing by nonnegative grid increments. The total error is at most \(N\delta\).

For the reverse chain put \(k_0=\lceil\log_2 D\rceil,\ u=2^{k_0}t\). At level \(k_0+2\) above the escape endpoint the true ordinate \(y=1+x\) lies in \([2e^u-2,2e^u]\). Start at twice the upward exponential of Theorem 30, with relative excess at most \(8\delta\) over \(2e^u\). It is exactly on the grid. Since \(D\le u\le4D\), the log excess over the true ordinate is at most \(10\delta\). Descend \(k_0+2+N\) times using
\[
     Y\longmapsto\left\lceil\sqrt{(2Y-h-V)h}\right\rceil,
      \qquad V=h\hat v ,
\]
on integer ordinates \(Y\). The ceiling is \(1+\operatorname{isqrt}((2Y-h-V)h-1)\). This gives an upper approximation. On each real step the log derivative of the unrounded map is \(y/(2y-1-\hat v)\le1\) because the old true ordinate is at least \(1+\hat v\). Indeed the new true ordinate is at least \(1+.9/N\) in the slow region, and at least \(9/5\) above the endpoint. The same derivative bound holds above the true value. Each ceiling adds at most \(\delta\) in log coordinates. Thus the final log error is at most \(M_0\delta\), and the absolute height error at most \(4M_0\delta\). Both rounded ends stay in the larger end boxes. The two site errors cost at most \(30M_0N^2\delta\) by the partial derivative bounds.

## Rounding the terminal expression

Evaluate \(P\) using \(X=mx,\ V'=m^2\hat v\) at the rounded sites. Both scaled inputs are exact grid points, of magnitude below \(1/2\). The table consists of the exact coefficients of \(P\) divided by \(m^{i+2j}\), then floored on the grid. Horner evaluation first in \(X\) and then in \(V'\) costs at most \(4\delta\) per inner evaluation and \(10\delta\) overall, since the outer multiplication adds at most \(\delta\) per stage. Negative grid products are rounded by arithmetic right shifts.

For the log ratio use powers of two to reduce to \(1\le z\le2\), requiring at most five shifts. For \(w=(z-1)/(z+1)\le1/3\), evaluate
\[
                   2w\sum_{j=0}^{D-1}\frac{(w^2)^j}{2j+1}.
\]
The tail is below \(\delta\). Flooring \(w\) costs at most \(3\delta\) in the full log. Flooring its square costs at most \(2\delta\) since the derivative of the inner series is bounded by \((1-w^2)^{-2}\). Coefficient, product and final rounding add less than \(5\delta\). With the shifts and the evaluation at two, the total log error is below \(100\delta\).

Use the small-argument series above for \(\psi(\hat v/x^2)\), \(\psi(\hat v)\) and \(L(\hat v)\). The remaining fixed number of operations in (5) use exact fractions until the output grid floor. The scalar denominators \(\psi(\hat v)\) and its approximation exceed \(.9\). Substituting the \(5\delta\) bounds in both rational formulas gives errors below \(40\delta\) in \(A_0,A_1\) each. Each angle contribution costs at most \(10N\delta/.8\). Thus the terminal evaluation, including the table, log and final floor, costs less than \(1000(J+N+1)\delta\), using \(|P|\le172/m\). Projection onto the interval cannot increase the error.

The preceding errors together are below \(2^{16}M_0^5(J+1)\delta\). Directly from the definitions \(M_0\le128(b+n)\), \(J+1\le2^n\), \(p\le b+2\). Substitution gives the asserted bound, and also \(4M_0\delta<.1/N\) as used for the end boxes. \(\square\)

## Completing the inversion

**Proof of Theorem 51.** For \(J<32N\) use the direct algorithm of Theorem 30. Otherwise first try the whole window \([J,J+3]\) with the enclosing values \(\widehat\pi\pm32\delta\). If the exact ratio test passes, stop. In the remaining case put
\[
 s=\left\lfloor\log_2\left\lfloor\frac{J^3}{2048N^3+256J}\right\rfloor\right\rfloor,
 \qquad R_0=\lceil(p+4)/s\rceil .
\]
Then \(s\ge3,\ q\le2^{-s}\). Start at \(y_0=J\) and perform \(R_0\) rounded projected updates. Theorems 53 and 54 give for \(e_i=|y_i-\lambda_*|\)
\[
 e_0\le3,\qquad e_{i+1}\le q e_i+2^{-p}/16,\qquad
 e_{R_0}\le(3/16+1/14)2^{-p}<2^{-p}.
\]
Intersect the interval of radius \(2^{-p}\) about the last point with \([J,J+3]\), obtaining \([L_0,U_0]\). Return the squares of
\[
           \frac{2(\widehat\pi-32\delta)}{U_0},\qquad
           \frac{2(\widehat\pi+32\delta)}{L_0}.
\]
Both are positive, and inclusion follows from monotonicity. Since \(2^{-p}\le J2^{-b}/64\), we have \(U_0/L_0\le1+2^{-b}/32\). The lower circular constant exceeds three and \(64\delta\le2^{-b}/64\). Thus the ratio is at most
\[
           \big((1+2^{-b}/32)(1+2^{-b}/192)\big)^2\le1+2^{-b}.
\]
For (2) take \(b=(2k+3)n\). For fixed \(k\) and large \(J\), \(N=O((k+1)\log J)\) and \(q=O(J^{-2})\), so \(s\) grows at least as fast as \(\log_2 J\) and \(R_0=O(k+1)\).

## Cost in bits

In the long branch \(m,N,D=O(H)\). Constructing the integer table in Section 2 costs \(O(H^6\log^2(2H))\) bit operations, including the exact divisions. Scaling the table to the grid fits the same bound. Keep just one table between calls. The exponential seed has \(O(H)\) bits even before descent because \(u\le4D\). Its upward evaluation takes \(O(H)\) multiply and divide steps, as does the circular constant. Each update uses \(O(H^2)\) arithmetic operations on \(O(H)\)-bit integers, counting an integer square root by \(O(H)\) trial squares. The Horner sums have bounded real magnitude by (3) and the rounding proof. There are only a fixed number of final fraction operations. The \(O(H)\) updates together cost \(O(H^5)\) bit operations. The table dominates the working space.

On the short branch \(J<32N=O(H)\). In the direct algorithm the terminal index, bisection count and precision are \(O(H)\), by the formulas of Theorem 30. Each trial uses \(O(H)\) single steps on \(O(H)\)-bit integers with a cutoff, giving \(O(H^4)\) work. To handle \(R2^{-M}\), normalize \(R\) by bit lengths and one comparison. This only adds a signed shift of size at most the bit length of \(R\) to \(M\). When the resulting \(J\) is below 20, \(M\le20+\operatorname{bits}(R)\). Use the original direct code. If its terminal index is one, retain the exponent separately as there. The sum for \(\log 2\) then has \(O(H)\) terms, each with \(O(H)\) bits, so even unreduced denominators have \(O(H^2)\) bits. Ordinary rational arithmetic including gcd costs \(O(H^5)\) in total, and the reduced exponential argument is bounded. This proves all the claims. \(\square\)

## A reproducible comparison

The following are median wall times in milliseconds for three runs of bridgebench.py, with \(t=4/3\), CPython 3.12.14 on one AMD64 machine. The bridge column includes table construction. The earlier automatic solver is phasefast.solve, and direct uses inverse in plain mode. A dash denotes an omitted measurement.

| \(J\) | bits | bridge | automatic | direct | steps in bridge |
|---|---|---|---|---|---|
| 200 | 48 | 7.71 | 9.63 | 8.54 | direct |
| 10000 | 48 | 8.89 | 176.89 | 286.81 | 6600 |
| 30000 | 64 | 9.06 | 709.60 | 1070.97 | 5520 |
| 100000 | 80 | 11.02 | 2879.62 | 4503.05 | 5810 |
| 1000000 | 72 | 6.06 | 20278.72 | --- | 2190 |

The intervals intersect and meet the same tolerance. Their actual widths differ. For example, at the last input the relative widths are about \(6.94\cdot10^{-24}\) and \(4.14\cdot10^{-25}\). The automatic solver took 45000315 individual steps and selected no blocks. At 200 the bridge calls the direct code itself. The times include machine load and do not imply a universal speed ratio or a lower bound for the previous method.

# Detecting polynomial relations by Fourier moments

Write
\[
 g(\alpha)=\big(\Phi(2^\alpha)+\alpha,\ \Xi(2^\alpha),\
                 \Xi_2(2^\alpha),\ \Xi_3(2^\alpha)\big).
\]
The linear independence used in Theorem 49 extends to all polynomials of total degree at most four. Moreover, the low frequencies alone detect each such polynomial.

**Theorem 55 (independence through degree four).** Let \(1\le d\le4\) be integral and \(n_d=\binom{4+d}{4}\). For a real polynomial \(Q\) in four variables of total degree at most \(d\), take the moments
\[
          \int_0^1 Q(g(\alpha))\,w(\alpha)\,d\alpha
\]
against the first \(n_d\) functions in the list
\[
 1,\quad \cos(2\pi\alpha),\quad\sin(2\pi\alpha),\quad
 \cos(4\pi\alpha),\quad\sin(4\pi\alpha),\quad\ldots .
\]
This is a linear isomorphism onto \(\mathbb R^{n_d}\). The same holds if the moments are formed by the discrete mean on the 352 equally spaced phases \(i/352\), \(0\le i<352\). In particular the 70 monomials through degree four remain linearly independent after projection onto the frequencies through 35. The highest frequencies \(2,7,17,35\), respectively, are minimal for injectivity.

## The analytic error for the moments

**Proof.** Use the complex rectangle of Theorems 44 and 48, with \(|\Im\alpha|\le1/2\). All four components are holomorphic and periodic there and bounded by \(10^{28}\). Use \(\alpha\) itself in the first component. On the continued positive chain the spatial logarithm in the coefficients of \(Z_v\) is the holomorphic logarithm on \(\Re x>0\), real on the positive axis. On the fixed negative chain it is \(\log|x|\). Here are details to include the first two components. Use \(m=32,\ N=1024\) as in Theorem 48. For each \(j=0,1,2,3\), the coefficient of degree \(j\) in the finite expression
\[
 Z_v(b_N(v,t))-Z_v(a_N(v))-2N-2
\]
is completed by the two residual tails starting at indices \(N+1\) on the positive side and \(N\) on the negative side. For \(j=0\) add \(\alpha\). This follows by telescoping the first \(N\) edges on each side in Theorem 39. In particular a change of the positive cutoff alone to \(N+1\) decreases the constant in the expression by one. The identity \(b_{i+1}(v,2t)=b_i(v,t)\) on the real overlap then gives precisely the required shift, compensated at degree zero by \(\alpha\mapsto\alpha+1\).

The bound \(10^{14}(64/i)^{28}\) from Theorem 48 dominates the absolute value of each continued positive tail summand for all four coefficients. Indeed, the lower-order compositions use a subset of the terms in the majorant and have extra powers of \(2|x|\le1\). Thus the series converge locally uniformly, and the overlap identities extend by holomorphy. At either terminal site the derivative bounds of Theorem 48 give an upper bound \(2\cdot10^{27}\) for each composed coefficient. For example, for the cubic term use \(W_{js}=10^4\,2000^{2j+1+s}\), \(h_*=513,\ k_*=3\cdot10^8,\ l_*=5\cdot10^{14}\) and sum
\[
 W_{30}+h_*W_{21}+(h_*^2W_{12}+k_*W_{11})/2
   +(h_*^3W_{03}+3h_*k_*W_{02}+l_*W_{01})/6.
\]
The lower orders have smaller bounds term by term. Both tails cost less than one each. These estimates imply the stated common bound including the constant and \(\alpha\).

A monomial of degree at most four therefore has Fourier coefficients bounded by \(10^{112}22^{-|k|}\) at frequency \(k\), by the contour shift in Theorem 44. Replace each integral by the mean over \(\alpha=i/352,\ 0\le i<352\). For a complex exponential test of frequency \(|k|\le35\), absolute convergence permits summing first over the nodes. Only frequency differences divisible by 352 survive. Thus the error, also for either real test, is at most
\[
             2\cdot10^{112}\sum_{r\ge1}22^{35-352r}
           < 4\cdot10^{112}22^{-317}<10^{-307}.
\]

## The real evaluations

For these evaluations use \(m=134,\ N=8192\), retaining four layers through weight \(m\). We specify the tail allowance since a norm estimate uniform in the degree is unnecessary for this fixed computation. As in Theorem 48 set
\[
 y=5/8,\qquad L=4+\sum_{j=0}^3\sum_{i=1}^{m-2j}
 |p_{ij}|y^i\left(1+\sum_{s=0}^3\binom is(2y)^{-s}\right),\qquad K=2(m+2).
\]
This bounds each residual layer in absolute coefficient norm at radius \(1/2\) by \(L\). For \(q=2|x|\le1/4\),
\[
 |U_j^{(s)}(x)|\le L K^s q^{m+2-2j-s},\qquad 0\le s\le3-j.
\]
Indeed the layer vanishes through spatial degree \(m+1-2j\) and the falling factorial times the remaining power of \(q\) decreases from the first allowed degree. With \(A=4,\ D=64,\ E=3072\) from the real derivative bounds of Theorem 48, put
\[
 M=1+2KA+2K^2A^2+4KD+\tfrac43K^3A^3+8K^2AD+\tfrac{16}3 KE .
\]
The chain rule bounds every composed coefficient through degree three by \(LMq^{m-4}\). Using \(q\le8/N\) and summing the squares as in Theorem 48 gives the common two-tail allowance
\[
                   LM(48/N)(8/N)^{m-6}<2\cdot10^{-314}.
\]

The exact rational calculation in modes.py obtains the coefficients of \(u/\log(1+u)\) by integrating \(\binom{s}{n}\) over \(0\le s\le1\). It forms the angle and logarithm series from the imaginary part divided by \(\sqrt v\) and the real part, respectively, of \(2\log(1+(x+i\sqrt v)/2)\). It subtracts successive columns \(F_v(x)^i-x^i\), multiplied by the parameter power and the coefficient determined as in Theorem 44. It checks all the required zero coefficients by direct polynomial arithmetic and evaluates the displayed allowance as a rational.

On the negative chain propagate the series in \(v\) through degree three. On the positive chain use the level 14 ordinate
\[
          y\in 2\exp(4096t)+[-2,0].
\]
The first three Taylor coefficients \(h,k,l\) of the ordinate lie in \([-1,1]\) by the derivative bounds above the endpoint in Theorem 48. These are ordinary power series coefficients, so the second and third derivatives have already been divided by \(2\) and \(6\). Reverse \(14+N\) steps in the order
\[
 y\gets\sqrt{2y-1},\qquad h\gets(h-1/2)/y,\qquad
 k\gets(k-h^2/2)/y,\qquad l\gets(l-hk)/y .
\]
This follows by comparing coefficients in \(2y_{\rm next}=1+y^2+v\). Evaluate both terminal series by substitution through degree three into
\[
 Z_v(x)=2C(v)\sum_{j=0}^3\frac{(-v)^j}{(2j+1)x^{2j+1}}
           -B(v)\log(x^2+v)+P_v(x)\pmod {v^4}.
\]
Add the tail allowance to each component before forming any products.

## The four finite tests

Use one column per monomial, ordered first by degree, then lexicographically by its nondecreasing list of factor indices in the displayed order of \(g\). The first column uses the empty list. Use the tests in the order of the theorem as rows, with no extra factor of two. The script uses 1408-bit ball arithmetic for the samples and products, then 1376 bits for the transform and determinants. It adds \([-10^{-307},10^{-307}]\) to every computed moment before taking the four leading principal determinants \(\Delta_d\) of sizes \(n_d\). The enclosures give
\[
\begin{array}{rcrcl}
 -1.112&<&10^{49}\Delta_1&<&-1.111,\\
 4.063&<&10^{411}\Delta_2&<&4.064,\\
 -2.139&<&10^{2111}\Delta_3&<&-2.138,\\
 3.223&<&10^{8151}\Delta_4&<&3.224 .
\end{array}
\]
All four determinants exclude zero. The same intervals enclose the determinants of the exact discrete means, since adding zero to each discrete entry lies within the stated allowance. Thus the real evaluations alone certify independence of the monomials as functions. The complex estimate is needed for the stronger conclusion about the integrals. Through frequency \(k\) there are just \(2k+1\) real moments, so a smaller highest frequency cannot suffice for any of the four dimensions. In dimension 70 the last test used is the cosine at frequency 35. \(\square\)

The result rules out every nonzero polynomial relation of total degree at most four. It gives no conclusion about unrestricted algebraic independence or the numerical conditioning of reconstruction from measured moments.

## A fourth-degree polynomial with exactly seventy simple zeros

**Corollary.** There is a polynomial \(Q\) of degree four such that \(f=Q(g)\) has precisely 70 zeros per period, all simple.

**Proof.** In the moment system \(A\) of size 70 prescribe the last coordinate vector \(e\). Thus \(f\) has zero mean and zero harmonics through 34, with cosine moment one at frequency 35. Its degree must be four by the theorem at \(d=3\).

We bound the higher moments by a separate calculation in signcheck.py. Repeat the real evaluation with 576 equally spaced samples and the same precisions and error allowance for \(A\). To enclose \(c=A^{-1}e\), take as \(X\) the midpoint of a ball inverse of the midpoint matrix at 2800 bits. The rest of the calculation uses 1408 bits. Direct interval products give
\[
        \|I-XA\|_\infty<10^{-70},\qquad \|Xe\|_\infty<10^{232}.
\]
Consequently \(c=Xe+(I-XA)c\) gives \(\|c-Xe\|_\infty<2\cdot10^{162}\). Adding these radii gives \(\|c\|_1<2\cdot10^{232}\).

For \(36\le j\le288\) compute the discrete cosine and sine moments of the 70 monomials first, then multiply each row by the enclosure for \(c\). Each resulting entry has a further allowance \(4\cdot10^{112}22^{-288}\|c\|_1\) for aliasing by the preceding argument, also at 288. Writing \(a_j,b_j\) for the true cosine and sine moments, the check gives
\[
 \sum_{j=36}^{288} j(|a_j|+|b_j|)<.000105 .
\]
Beyond 288 the sum is at most \(8\cdot289\cdot10^{344}22^{-289}<10^{-39}\) by geometric comparison. Hence \(f/2\) is \(\cos(70\pi\alpha)+b_{35}\sin(70\pi\alpha)\) plus a remainder whose magnitude and derivative divided by \(2\pi\) are both below .000106. The displayed sinusoid has amplitude at least one. Where its magnitude exceeds \(1/2\) it fixes the sign of \(f\). On each of the seventy complementary arcs it has opposite signs at the endpoints and its derivative divided by \(2\pi\) has magnitude at least \(35\sqrt3/2\). Each arc therefore contains exactly one simple zero. \(\square\)

# Extracting the inverse coefficients

The preceding algorithm certifies a specified width independently of the growth of the formal coefficients. We now give the coefficients themselves at every fixed order.

**Theorem 56 (both inverse series).** Put \(H=J+\Phi(t),\ p_0=4\pi^2,\ a_j=p_0^j C_j,\ b_j=p_0^j\Xi_j(t)\), and form the formal series
\[
             A(z)=1+\sum_{j\ge1}(a_j z^{2j}-b_j z^{2j+1}).
\]
For every fixed integer \(r\ge1\), the coefficients of \(H^{-r}\) are
\[
  [H^{-r}]\lambda_*=-\frac1r[z^{r+1}]A(z)^r,\qquad
  [H^{-r}]v_*=\frac{2p_0}{r}[z^{r-2}]A(z)^r .                       \tag{7}
\]
A negative index means zero. The leading term of \(\lambda_*\) is \(H\) and the constant term is zero. In both series the error after retaining terms through \(H^{-r}\) is uniformly \(O_r(H^{-r-1})\). In particular \(\Xi_j\) first enters \(\lambda_*\) at order \(2j\) with multiplier \(p_0^j\). It first enters \(v_*\) at order \(2j+3\) with multiplier \(-2p_0^{j+1}\).

**Proof.** Put \(z=1/\lambda_*,\ x=1/H\). Theorem 39 to arbitrary fixed order gives \(Hz=A(z)\) to that order. In formal series solve \(z=xA(z)\) with initial term \(x\). To justify this procedure for the actual root, truncate \(A\) after degree \(r+1\). The resulting equation \(z-xA_{\le r+1}(z)=0\) has residual \(O_r(x^{r+3})\) at the true point by Theorem 39 with sufficiently large fixed order. The formal solution through degree \(r+2\) has the same residual by construction. Both points are asymptotic to \(x\) uniformly. The derivative of the truncated left side is uniformly close to one between them, since all the finitely many coefficients are bounded. The two points differ by \(O_r(x^{r+3})\), which costs \(O_r(x^{r+1})\) on taking reciprocals.

For any integer \(h\) and \(r>0\), formal differentiation and change of variable give the Lagrange inversion identity
\[
 r[x^r]z(x)^h
   =\operatorname{Res}_{x=0}x^{-r}\,d(z(x)^h)
   =h\operatorname{Res}_{z=0}z^{h-1-r}A(z)^r\,dz.
\]
Here a residue extracts the coefficient of the inverse first power. The substitution preserves it because all monomial differentials except \(dx/x\) are exact, and \(dx/x=dz/z-dA/A\). Apply the identity with \(h=-1,2\). The first appearances follow by degree, since the indicated factor can only be accompanied by constant terms. \(\square\)

The program revert.py checks (7) by independently composing with \(xA(z)\), keeping all scalar and periodic coefficients as distinct indeterminates. It recovers the six terms of Theorem 49 and checks through orders 18 and 21 for the two series. Formula (7) is an asymptotic result at fixed order. It makes no convergence claim. The error test in (1) remains valid for any requested order, even if it varies with the input.
