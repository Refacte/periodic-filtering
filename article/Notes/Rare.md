# The effective length when a probability tends to zero

Let \(t_n\) denote the minimax squared error for estimating an unknown integer from \(1,\dots,n-1\) after addition of one Bernoulli bit. Use the convention of Theorem 20 in the preceding binary supplement. Reflection of the input and the reading interchanges the probabilities. We therefore take \(0<p\le1/2\), \(q=1-p\), \(c=2pq\). All logarithms are natural unless a base is shown. Define
\[
 w=\sqrt{pq-t_n}/c,\qquad z=w^2,\qquad X_j=(b_j-p)/c .
\]
Thus \(X_1=-1/(2q)\), \(X_n=1/(2p)\). For \(X=X_j,\ Y=X_{j+1}\) we have
\[
 \Delta=Y-X=z+qX^2+pY^2,\qquad Y-pY^2=X+qX^2+z.                 \tag{1}
\]
All steps are positive. The issue is the large right endpoint.

**Theorem 24 (uniform expansion).** Set \(H_0=1/(2p)\). Follow the critical backward recursion
\[
 H_{i+1}+qH_{i+1}^2=H_i-pH_i^2
\]
using the positive root. Stop at \(k=k(p)\), the first index with \(H_k\le1\). Write \(m=n-k\) and \(N=n+\gamma_p\), with the shift of Theorem 21. Then
\[
 k=\log_2\log(1/p)+O(1),\qquad \gamma_p=-k+O(1).
\]
As \(m\to\infty\), the expansion of Theorem 22 is uniform after scaling. For every fixed integer \(M\ge1\),
\[
 \frac{\pi C_p(z)}{w}=N+\sum_{j=1}^{M-1}d_j(p)z^j+O_M(z^M),\qquad
 C_p(z)=1+z/3+O(z^2).                                          \tag{2}
\]
Here \(C_p\) is analytic on a common neighborhood of zero, \(d_j(p)=c^{2j}g_j(p)\) are bounded for each \(j\), and the constants and lower cutoff for \(m\) are independent of \(p\). In particular,
\[
 \frac{pq-t_n}{4p^2q^2}=\tan^2(\pi/N)-\frac{2\pi^4d_1(p)}{N^5}
 -\frac{2(q-p)^2\pi^6}{3N^6}+O(N^{-7}).                         \tag{3}
\]
The full expansion in \(1/N\) is an asymptotic statement at every fixed order.

## Trimming at a critical index

**Proof.** The critical heights decrease to zero. If \(k>0\), then \(H_{k-1}>1\), so \(H_{k-1}-pH_{k-1}^2>1/2\) and \(H_k>1/3\). This lower bound also holds for \(k=0\). For consecutive heights \(Y\) and \(X\) going backwards,
\[
 Y/2\le X+qX^2\le Y .
\]
When \(X\ge4\), \(X^2/2\le Y\le4X^2\). The last height at least four, if one exists, is at most 40. Counting outwards from it, the logarithm of the height after \(i\) steps is between \(2^i\log 2\) and \(2^i\log160\), by iteration of the two inequalities. The number of steps between four and one is bounded, since a step ending above one has size at least \(qX^2\ge1/2\). This proves the estimate for \(k\).

Take \(m\ge2\). At the physical value \(z\), the first \(k\) backward steps give \(B=X_m\le H_k\), by monotonicity on \([-1/(2q),1/(2p)]\). The remaining \(m-1\) steps imply \((m-1)z\le2\). Thus \(z\) is uniformly small for sufficiently large \(m\).

From now on take \(m\) large enough that \(z\le1/64\). For \(0\le Z\le1/64\) define \(H_i(Z)\) by the same backward equation with \(Z\) subtracted on its right side, starting at \(H_0\). Through the fixed index \(k\) these iterates satisfy
\[
 0\le H_i-H_i(Z)\le4Z,\qquad
 \sup_{i\le k}|\partial_Z^r H_i(Z)|\le C_r\quad(r\ge1).
\]
Indeed, if the preceding discrepancy is at most \(4Z\), the new right side is at least \(H_{i+1}+qH_{i+1}^2-5Z>0\). Its positive root lies above \(1/4\), as follows by comparing \(1/3+q/9-5/64\) with \(1/4+q/16\). Subtracting the equations bounds the new discrepancy by \(5Z/(1+q/2)\le4Z\). Differentiation gives the leading multiplier
\[
 \frac{1-2pH_i(Z)}{1+2qH_{i+1}(Z)}\in[0,4/5].
\]
All forcing terms are bounded by induction on the derivative order, since only products of lower derivatives and the first derivative of \(Z\) occur. The fixed initial height has zero derivatives. In particular \(B_p(Z)=H_k(Z)\) has uniformly bounded derivatives, takes values in \([1/4,1]\), and \(B_p(z)=B\) by uniqueness. The comparison uses \(k\) from the critical orbit even if the physical orbit crosses height one at a different index.

## A uniform phase on the remaining cells

Put \(a=1/(2q)\), \(v=(X+Y)/2\), \(A=1+qX-pY\). For \(n\ge3\), the risk equation on the physical chain gives
\[
 cA=qb_j+p(1-b_{j+1})\ge t_n\ge pq/2.
\]
For the last inequality use strict growth and \(t_3=pq/(\sqrt p+\sqrt q)^2\). Also
\[
 c(1-2pv)=p(2-b_j-b_{j+1})\ge p(1-\sqrt p)\ge pq/2,
\]
and \(c(1+2qv)=q(b_j+b_{j+1})\ge q(1-\sqrt q)\ge pq/2\). Here \(b_j\le\sqrt p\), \(1-b_{j+1}\le\sqrt q\) follow from the two risk terms. This controls the angle branch even on a strict crossing. With
\[
 T=\frac{\arctan(w/A)}w,\qquad L=\log\frac{1+2qv}{1-2pv},
\]
the quantities \(wT\) and \(L\) are successive differences of \(\arctan(X/w)\) and \(\log(z+X^2)\), respectively. Indeed \(z+XY=A\Delta\), and the other two factors multiply \(\Delta\) to give \(z+Y^2\) and \(z+X^2\).

Write \(u=i\sqrt z\), \(\ell(u)=\log(1+2qu)-\log(1-2pu)\), and put
\[
 C_p=u\left(\ell(u)^{-1}-\ell(-u)^{-1}\right),\qquad
 D_p=\tfrac12\left(\ell(u)^{-1}+\ell(-u)^{-1}\right).
\]
Since \(\ell'(0)=2\) and \(0\le p\le1/2\), the removable even combinations are uniformly analytic in \(z\) near zero, including the limiting parameter \(p=0\). These are the scaled coefficients \(C(c^2z)/c,D(c^2z)\) of Theorem 22. Let \(E=C_pT+D_pL-1\). The exact identity over the \(m-1\) remaining cells is
\[
 \frac{\pi C_p}w=m-1+\sum E+
 C_p\frac{\arctan(w/a)+\arctan(w/B)}w
 -D_p\log\frac{z+B^2}{z+a^2}.                                  \tag{4}
\]
The endpoint terms are uniformly smooth in \(z\) since \(B=B_p(z)\).

Near \(v=z=0\) the small solution of
\[
 (1+(q-p)v)\Delta-\Delta^2/4=v^2+z
\]
is uniformly analytic. On \(z=-v^2\) it is zero, and \(T=\ell(v)/(2v)\), \(L=\ell(v)\). Hence \(E\) vanishes there. Taylor expansion in \(z+v^2\) shows \(E/\Delta\) is analytic with uniform bounds on a smaller fixed neighborhood. This is division by a simple coordinate, since \(1+(q-p)v-\Delta/4\) is a unit. On actual core edges small \(v,z\) force the small branch because \(\Delta\le2\). Off this neighborhood \(\Delta\) is bounded below since \(X^2\le2\Delta\), \(Y=X+\Delta\), \(z\le\Delta\). The denominator bounds therefore give \(|E|\le C\Delta\) everywhere on the core. Summing and using (4) gives
\[
 \pi/w=m+O(1),\qquad z\asymp m^{-2}.                            \tag{5}
\]

## Uniform Taylor estimates at a moving junction

Give \(v\) weight one and \(z\) weight two. From \(E/\Delta\) remove successive Taylor monomials of weight at most \(2M-1\) by subtracting averages of monomials \(s^i z^j\) on \([X,Y]\). Each such average starts with \(v^i z^j\), since the other terms replace an even positive number of midpoint factors by powers of \(\Delta\) of weight two. Coefficients stay uniformly bounded. Thus for a polynomial \(P\)
\[
 R=E-\int_X^Y P(s,z)\,ds
\]
has weighted order at least \(2M+2\). The subtracted integrals sum exactly to the integral from \(-a\) to \(B_p(z)\), whose derivatives of each fixed order are uniformly bounded.

Follow the nonpositive part forward from \(-a\), and the nonnegative part backwards from \(B_p(Z)\). Keep the numbers of same-side steps from the physical record fixed while varying \(0\le Z\le z\). In magnitudes each chain has the form
\[
 U_{i+1}+(1-b)U_{i+1}^2=U_i-bU_i^2-Z
\]
with \(b=q\) on the left and \(b=p\) on the right. The magnitudes decrease with \(Z\) and stay nonnegative by monotonicity, since \(bU_i\le1/2\) and the physical endpoints are nonnegative. At \(Z=0\) consecutive magnitudes have ratio at least \(1/4\). Their difference is between the squares of the smaller and larger heights. Reciprocal differences are therefore bounded above and below by positive constants. Consequently, uniformly on both sides,
\[
 U_i(0)\asymp(i+1)^{-1},\quad U_i(Z)\le U_i(0),\qquad
 |\partial_Z^r U_i(Z)|\le C_r(i+1)^{2r-1}\quad(r\ge1).
\]
The derivative multiplier lies in \([0,1]\). Differentiating the quadratic equation \(r\) times gives forcing of size \(O_r((i+1)^{2r-2})\) by the product rule, including the constant forcing for \(r=1\). The starting derivatives were controlled before (4).

Each side contains order \(m\) steps. In fact the last magnitude on either side is at most \(2z\), since on a crossing \(qX^2+pY^2\le\Delta/2\). This also holds at an exact zero. For \(I\) steps on one side, the derivative estimate gives \(1/(I+1)\le C(I+1)z\), proving the lower bound by (5).

Evaluate \(R\) with the original increasing orientation on both sides. Its \(r\)-th derivative along edge \(i\) is bounded by \(C_M(i+1)^{-2M-2+2r}\) for \(0\le r\le M\). Indeed \(v=O((i+1)^{-1})\), \(Z=O((i+1)^{-2})\), and each explicit parameter derivative costs two weights. Each midpoint derivative of order \(j\) costs one weight and contributes \(O((i+1)^{2j-1})\). The uniformly convergent local series applies beyond a fixed index. The remaining finitely many edges have bounded derivatives by the physical denominator bounds, the derivative estimates and continuity for \(0\le Z\le z\) with \(m\) sufficiently large.

The top bound is summable. Taylor expansion through degree \(M-1\) therefore costs \(O_M(z^M)\) after summation. Extend each coefficient along its critical chain to infinity. The derivative bounds at zero hold at every fixed index by taking arbitrarily long records at that probability. Their constants were uniform in the probability. The weighted tail at order \(r<M\) is \(O_M(z^r m^{-2M-1+2r})=O_M(m^{-2M-1})\). A strict crossing is a single extra edge of weighted residual \(O_M(z^{M+1})\). An exact zero contributes no extra edge. These estimates never differentiate the cutoff.

Equation (4) now has right side \(m\) plus a polynomial in \(z\) through degree \(M-1\) with uniformly bounded coefficients, up to \(O_M(z^M)\). For each fixed \(p\), uniqueness of coefficients along \(z\to0\) identifies the constant correction as \(k+\gamma_p\) and the rest as \(d_j(p)\). This also proves the claimed bound on the shift. For inversion multiply by \(w/N\). Every finite truncation has derivative in \(w\) of magnitude at least \(1/2\) sufficiently near the limiting root, uniformly by the coefficient bounds. The mean value theorem transfers its remainder. In particular
\[
 C_p(z)=\frac{w}{\arctan w}-\frac{(q-p)^2}{3}z^2+O(z^3)
\]
by the reciprocal logarithm expansion of Theorem 22. Substitution gives (3). \(\square\)

# One approximation valid at every length

For the regime in which the remaining length can be short, change the normalization. Write
\[
 x_j=b_j/p,\qquad \xi=(pq-t_n)/p^2=4q^2 z,\qquad
 f_v(x)=(1+v+x^2)/2 .
\]
For \(v\ge0\) let \(y_1(v)=0,\ y_{j+1}(v)=f_v(y_j(v))\). Define
\[
 G(v)=\lim_{j\to\infty}2^{1-j}\log y_j(v).
\]
This scalar function is independent of the noise probability and record length.

**Theorem 25 (all lengths).** Let \(0<p\le e^{-16}\), \(A=\log(1/p)\) and \(n\ge2\). Define
\[
 h=\min\{n-2,\lfloor\log_2(A/4)\rfloor\},\qquad
 r_j=2^{1-2^{1-j}}p^{1-2^{-j}}\quad(1\le j\le h),
\]
\[
 S=\sum_{j=1}^h2^{j-1}r_j,\qquad B=A-\log4-S,\qquad
 Z=G^{-1}(2^{1-n}B).
\]
The inverse exists and the following relative estimate holds uniformly.
\[
 \boxed{\displaystyle
 e^{-400p}\ \le\ \frac{pq-t_n}{p^2 Z}\ \le\ e^{400p}.}      \tag{6}
\]
Thus even when \(n\) depends arbitrarily on \(p\), the approximation has relative error \(O(p)\) for the small gap. The numerical constant in (6) is conservative.

## Inverting the escape rate

**Proof.** For \(j\ge2\),
\[
 \log y_{j+1}=2\log y_j-\log2+
       \log(1+(1+v)/y_j^2).
\]
The last term is uniformly bounded since \(y_j\ge(1+v)/2\). Summation with geometric weights gives a continuous limit, with
\[
 0\le 2^{j-1}G(v)-\log(y_j/2)
 \le \log(1+(1+v)/y_j^2).                                    \tag{7}
\]
The orbit at zero increases to one. For \(v>0\) the increments are at least \(v/2\), so the orbit eventually exceeds four, after which it at least doubles. Hence \(G(0)=0\), \(G(v)>0\) for \(v>0\), and \(G\) is nondecreasing and unbounded.

For \(0<a<b\) we claim
\[
 G(b)-G(a)\ge \tfrac18\min(G(a),1)\log(b/a).                   \tag{8}
\]
Put \(u_j=v\,\partial_v y_j\), so \(u_{j+1}=y_j u_j+v/2\). Then \(u_j\ge0\) and \(u_j\ge y_j-1\), by splitting at \(y_j=1\) and using \(y_{j+1}-1=y_j-1+(y_j-1)^2/2+v/2\). Below one, \(y_{j+1}-1\le v/2\). Let \(l\) be the first index with \(y_l\ge4\). For \(j\ge l\),
\[
 \frac{u_{j+1}}{y_{j+1}}\ge\frac{2u_j/y_j}{1+(1+v)/y_j^2}.
\]
The product of the reciprocal factors is at least \(\exp(-2/3)>1/2\), since \(1+v\le2y_l\) and \(y_{l+i}\ge2^i y_l\). Thus \(2^{1-j}u_j/y_j\ge(3/8)2^{1-l}\). If \(l>2\), then \(v<7\), \(y_l<12\) and \(y_{j+1}\le y_j^2\) from \(l\) onwards. Hence \(G(v)\le2^{1-l}\log12\). If \(l=2\) use \(3/16>1/8\). For all \(v\in[a,b]\), take the same \(j\) at least the first hitting index for \(a\). Integrate the finite logarithmic derivative and pass to the limit. This proves (8), strict increase and invertibility. No exchange of a derivative and a limit is needed.

## Comparison up to the last few readings

From (1) or the risk equations,
\[
 \begin{split}
 2x_{i+1}-p x_{i+1}^2&=1+\xi+q x_i^2,\\
 (x_{i+1}-x_i)(2-b_i-b_{i+1})&=(x_i-1)^2+\xi,\\
 f_\xi(x_i)&=x_{i+1}(1-b_{i+1}/2)+p x_i^2/2 .
 \end{split}                                                   \tag{9}
\]
In particular \(y_i(\xi)\le x_i\). Keep the final \(h+1\) steps separate. Set \(e_j=b_{n-j}\), so \(e_0=1\) and \(e_{n-1}=0\). The exact reverse relation is
\[
 q e_j^2=2p e_{j-1}-p e_{j-1}^2-p^2(1+\xi).                     \tag{10}
\]
For \(n\ge3\), \(h\ge1\). We prove, for \(1\le j\le h\),
\[
 50p\le r_j\le 2\sqrt p,\quad e_j\le r_j/q,\quad
 |e_j-r_j|\le12p,\quad e_j\le\sqrt p .                         \tag{11}
\]
Indeed \(50<e^4<55\), \(q>.99\), \(p<1/4000000\) and \(A/2^j\ge4\). The first inequality follows from the definition. Also \(e_1^2=p-p^2\xi/q\), and \(r_1=\sqrt p,\ r_j^2=2p r_{j-1}\) for \(j\ge2\), giving the upper bounds by induction and monotonicity of the physical corrections. Since \(n-h\ge2\),
\[
 p(1+\xi)\le 2b_2\le2e_h\le2r_h/q.
\]
Subtracting squares gives \(|e_1-r_1|\le2p/q^2\), and for \(2\le j\le h\)
\[
 |e_j-r_j|\le\frac{2p}{q r_j}|e_{j-1}-r_{j-1}|
   +\frac{p r_j^2+p e_{j-1}^2+p^2(1+\xi)}{q r_j}.
\]
The first multiplier is at most \(2/(50q)\), and the second term is less than \(3p\) by \(r_j\le.001\), \(e_{j-1}^2\le p\), \(r_h\le r_j\). This proves (11). For \(j<h\), \(r_{j+1}/r_j=2p/r_{j+1}\le1/25\), hence \(e_{j+1}/e_j<1/16\) by (11). It follows that \(0\le S\le 2\sqrt p\).

Put \(k_0=n-h-1,\ \eta=112p,\ C=1/(1-\eta)\). We claim
\[
 y_{k_0}(\xi)\le x_{k_0}\le y_{k_0}(C^2\xi).                  \tag{12}
\]
When \(k_0=1\) both comparisons are equalities. Otherwise \(h=\lfloor\log_2(A/4)\rfloor\), and (10) gives \(b_{k_0}\le r_{h+1}/q\le2e^4 p/q<\eta\), extending the formula for \(r_j\) one more step. Also \(x_{k_0}>1\). Otherwise \(1+\xi\le2x_2\le2\), so \(x_{k_0+1}\le1+\xi+x_{k_0}^2\le3\) by (9), contradicting \(x_{k_0+1}=e_h/p\ge38\).

For \(2\le i\le k_0\) use \(V_i=1+C(x_i-1)\). We have \(V_2\ge1-C/2>0\), and
\[
 V_2\le1-C+C(1+\eta)(1+\xi)/2\le(1+C^2\xi)/2,
\]
because \(C(1-\eta)\ge1\) and \(C\ge1+\eta\). By the second equation of (9), \(V_{i+1}\le f_{C^2\xi}(V_i)\) for \(i<k_0\) with \(i\ge2\), since \(C(2-b_i-b_{i+1})\ge2\). The transformed chain is increasing and \(V_{k_0}\ge x_{k_0}\). This proves (12). Starting this affine comparison at the zero input would give a negative transformed value, so the first step needs its own estimate.

## The logarithmic error of the terminal steps

Start a comparison orbit at \(v_{k_0}=x_{k_0}\) and put \(v_{i+1}=f_\xi(v_i)\) for all later steps. For \(0\le j\le h\) define
\[
 D_j=\log(x_{n-j}/v_{n-j}),\qquad
 d_j^*=\log(x_{n-j}/f_\xi(x_{n-j-1})).
\]
These quantities are nonnegative, \(D_h=d_h^*\), even when the starting value is zero. For \(j\ge1\),
\[
 d_j^*=-\log(1-e_j/2+e_{j+1}^2/(2e_j)),\qquad
 d_0^*=\log2-\log(1+e_1^2).
\]
In the first formula the argument is \(1-u\) with \(0\le u\le e_j/2\) and \(e_{j+1}^2/(2e_j)\le p/q\). The estimate \(0\le-\log(1-u)-u\le u^2/(2(1-u))\) gives
\[
 d_j^*\le e_j,\quad |d_j^*-r_j/2|\le8p,\quad |d_0^*-\log2|\le p .
\]
The logarithmic derivative of \(f_\xi\) with respect to its argument is at most two in logarithmic coordinates. Thus \(D_j\le2e_j\) for \(1\le j\le h\) by backwards induction, and \(D_0\le\log2+4\sqrt p\). More precisely,
\[
 0\le 2D_j+d_{j-1}^*-D_{j-1}
 \le\frac{(1+\xi)(\exp(2D_j)-1)}{x_{n-j}^2}
 \le16p\qquad(1\le j\le h).
\]
For the middle inequality factor the leading squares out of the two values of \(f_\xi\) and use \(\log(1+a)-\log(1+b)\le a-b\) for \(a\ge b\ge0\). For the last use \(\exp(2D_j)-1\le4D_j\), \(x_{n-j}=e_j/p\) and \(p(1+\xi)\le2e_h\le2e_j\). Unrolling the recursion costs at most
\[
 |D_0-\log2-S|\le p+8p\sum_{j=1}^h2^j+16p\sum_{j=1}^h2^{j-1}
 \le 33\cdot2^h p .                                            \tag{13}
\]
For \(n=2\) take \(h=0,\ k_0=1,\ v_2=1/(2p)\). Then \(D_0=\log2\) exactly, so (12) and (13) hold without any positive intermediate height.

## A quantitative uniform bound

By the bound on \(D_0\), \(v_n\ge1/(3p)\). Continue the comparison orbit with \(f_\xi\). The telescoping estimate of (7), now started at \(v_n\), gives a terminal error at most \(9p\) since \(1+\xi\le1/p\). By (12), monotonicity of the map in both variables brackets this entire continuation between the orbits at parameters \(\xi\) and \(C^2\xi\). With \(E=42\cdot2^h p\) this proves
\[
 2^{n-1}G(\xi)\le B+E,\qquad 2^{n-1}G(C^2\xi)\ge B-E .
\]
Here \(B-E\ge A/2\ge 2^{h+1}\) since \(2^h\le A/4\), \(S\le2\sqrt p\) and \(A\ge16\). In particular \(B\) is positive. Use (8) on \([Z,\xi]\) if \(\xi>Z\), or on \([C^2\xi,Z]\) if \(C^2\xi<Z\). The smaller endpoint in either case has \(G\) at least \(2^{2-n+h}\le1\), so the respective logarithmic distances are at most \(168p\). In the intervening case \(Z/C^2\le\xi\le Z\). Altogether
\[
 -168p-2\log C\le\log(\xi/Z)\le168p.
\]
Since \(2\log C\le2\eta/(1-\eta)\le225p\), (6) follows. \(\square\)

# The crossover and sharpness

**Theorem 26 (classification).** Let \(p\to0\), allow \(n\ge2\) to vary and set \(\Lambda=2^{1-n}\log(1/p)\). Then the following regimes exhaust subsequential limits.
\[
 \begin{array}{ll}
 \Lambda\to0 & \xi\sim 4\pi^2/(n-\log_2\log(1/p))^2,\\[2pt]
 \Lambda\to\lambda\in(0,\infty) & \xi\to G^{-1}(\lambda),\\[2pt]
 \Lambda\to\infty & \xi\sim 4(4p)^{-2^{2-n}} .
 \end{array}                                                     \tag{14}
\]
For \(n\to\infty\) the usual leading equivalent \(pq-t_n\sim4\pi^2p^2q^2/n^2\) holds exactly when \(\log_2\log(1/p)=o(n)\). For example, \(p=\exp(-2^{\alpha n})\), \(0<\alpha<1\), changes the leading coefficient by \((1-\alpha)^{-2}\).

For the simpler approximation \(Z_0=G^{-1}(2^{1-n}(A-\log4))\), the uniform relative error is \(O(\sqrt p)\), and the exponent is sharp at \(n=3\). For \(Z\) of Theorem 25, the uniform relative error has sharp order \(p\), attained in order at both \(n=2\) and \(n=3\).

**Proof.** The first regime is equivalent to \(m\to\infty\), so (5) gives the result. In the second, \(n\to\infty\) and the adjusted argument tends to \(\lambda\). In the third use (7) at \(j=3\) to get
\[
 G(v)=\tfrac12\log((1+v)/4)+\tfrac14\log(1+4/(1+v))+O(v^{-3})
 =\tfrac12\log((v+3)/4)+O(v^{-2}) .
\]
Thus \(G^{-1}(t)=4\exp(2t)-3+O(\exp(-2t))\) at infinity. Now \(S\to0\) and (6) applies. Conversely, for the usual leading equivalent to hold as \(n\to\infty\), \(\xi\to0\) is necessary. By the second and third cases every subsequential limit of \(\Lambda\) must be zero. The first case now gives the stated equivalence.

Inequality (8) gives \(0\le\log(Z_0/Z)\le8S\) since \(B\ge1\). At \(n=3\), the exact risk gives
\[
 \xi=\frac{2q^{3/2}}{\sqrt p(1+2\sqrt{pq})}=2/\sqrt p-4+O(\sqrt p),
 \qquad Z_0=2/\sqrt p-3+O(\sqrt p).
\]
Hence \(\xi/Z_0=1-\sqrt p/2+O(p)\). At \(n=2\), \(S=0\) and \(\xi=p^{-1}-1\), whereas \(Z=p^{-1}-3+O(p)\). Thus \(\xi/Z=1+2p+O(p^2)\). Even excluding the singleton, the linear order is necessary. Keep the first two logarithms in the expansion of \(G\) together as \(\tfrac14\log(((v+3)^2-4)/16)\). The remaining error is \(O(v^{-3})\), so
\[
 G^{-1}(t)=\sqrt{16\exp(4t)+4}-3+O(\exp(-4t)).
\]
At \(n=3\) put \(r=\sqrt p\), so \(4t=A-\log4-r\). Then \(Z=2/r-4+5r/4+O(r^2)\), while \(\xi=2/r-4+5r+O(r^2)\). Hence \(\xi/Z=1+15p/8+O(p^{3/2})\). Sharpness refers to these specific formulas with the stated range of lengths. \(\square\)

## Limiting least favorable priors

**Theorem 27.** Extend the least favorable masses \(a_j\) of Theorem 20 by zero off \(1\le j<n\), with the rare error oriented as above. As \(m=n-k(p)\to\infty\), uniformly over \(0<p\le1/2\),
\[
 \max_{0\le j\le m}|m a_j-2\sin^2(\pi j/m)|\to0,\qquad
 \sum_{j\ge m}a_j=O(m^{-2}).
\]
If \(p\to0\), \(\Lambda\to\lambda\in(0,\infty)\), the priors converge in total variation on the positive integers to the normalized positive sequence with successive ratios \(a_j^*/a_{j-1}^*=1/y_j(G^{-1}(\lambda))\), \(j\ge2\). When \(\Lambda\to\infty\) they converge in total variation to unit mass at 1.

**Proof.** The ratio at a shared reading \(j\) is
\[
 a_j/a_{j-1}=(1-2pX_j)/(1+2qX_j).
\]
For \(j\ge m\) on the support it is at most \(2/3\), since \(X_m\ge1/4\) and \((1-2pX)/(1+2qX)\le1/(1+2X)\) for \(X\ge0\). The energy identity gives
\[
 \sum_{j=1}^{n}(\sqrt{a_j}-\sqrt{a_{j-1}})^2
 \le\sum_{j=1}^{n}\frac{(a_j-a_{j-1})^2}{p a_{j-1}+q a_j}
 =4z\sim4\pi^2/m^2 .
\]
Thus \(a_{m-1}=O(m^{-2})\) by the edge at \(m\), also when \(m=n\). The geometric ratio gives the tail bound.

Interpolate \(\sqrt{m a_j}\) linearly on the grid \(j/m\) through \(j=m\). Its squared derivative integral is uniformly bounded by \(4m^2z\), its endpoint traces tend to zero and its squared norm tends to one by the tail estimate and Riemann sums. Along any sequence with \(m\to\infty\), pass to a uniformly convergent subsequence with weakly convergent derivatives. On compact subintervals of positivity of the limit, the ratio of the energy density to the square-root difference energy, interpreted by continuity at equal positive values, tends uniformly to four even as \(p\to0\). Indeed the ratio is \((x+y)^2/(p x^2+q y^2)\) at consecutive square-root heights. Exhaust the positive set as in Theorem 14, using that the derivative vanishes almost everywhere on the zero set. The limiting derivative integral is at most \(\pi^2\). The Dirichlet inequality forces equality and the unique normalized nonnegative sine. This argument avoids an upper estimate by \(1/(pq)\), which would lose uniformity.

In the second regime each fixed \(x_j\to y_j(G^{-1}(\lambda))\) by (9), taking the small root, and the prior ratios equal \((1-px_j)/(q x_j)\). The limiting orbit escapes. Beyond a fixed index the ratios are at most \(1/2\) for all sufficiently small \(p\), by monotonicity and fixed-index convergence. Dominated convergence of the ratios' partial products and normalization proves total variation convergence. In the final regime \(x_2\ge(1+\xi)/2\to\infty\) whenever \(n\ge3\). Every ratio is at most \(1/(q x_2)\), giving concentration. The singleton is immediate. \(\square\)

# Reproducible tests and formal scope

For \(p=2^{-b}\), rarecheck.py takes an exact rational risk bracket from Binary.py. The approximate shooting decision only selects a candidate. The upper bound uses its worst risk, and the lower bound follows from a matching prior making it a Bayes rule. Given the resulting enclosure for \(\xi\), the checker tests logarithmic error directly. At a trial value \(r\), compare \(2^{n-1}G(\xi\exp(-pr))\) to \(B\). The left side decreases in \(r\), so certified signs give a bracket for \(\log(\xi/Z)/p\). The orbit is followed to reading \(n+2\) with ball arithmetic, and (7) encloses the infinite remainder. An undecided comparison stops the procedure. No decimal approximation is used as a proof of an inequality.

The tests include neighboring powers of two at which the number of terminal corrections changes. The following bounds for \(\log(\xi/Z)/p\) are rounded outwards. The full run contains 92 cases with \(24\le b\le256\) and \(2\le n\le73\).

|Exponent \(b\)|Readings \(n\)|Terms \(h\)|Lower|Upper|
|---|---|---|---|---|
|24|2|0|1.999999|2.000002|
|24|3|1|1.875371|1.875372|
|24|5|2|\(-5.028437\)|\(-5.028436\)|
|46|5|2|\(-43.648054\)|\(-43.648053\)|
|256|7|5|2.464926|2.464927|
|256|8|5|\(-13.880164\)|\(-13.880163\)|
|256|73|5|\(-2.316874\)|\(-2.316873\)|

The proof of (6) covers all allowed inputs. The tests illustrate how much smaller the errors can be in individual cases. The formula uses a scalar inverse and the result concerns its exact value. No uniform complexity or floating-point stability claim for a general implementation is made.

The Lean theorem PhaseMinimax.result proves a separate finite inequality for the actual minimax value. For paper length \(n\ge3\), choose \(l=n-1\) when the smaller probability \(p\ge1/4\). Otherwise take an integer \(j\ge0\) with \(4^{2^j}\le1/p\le 4^{2^{j+1}}\) and set \(l=n-3-j\). If \(l>0\), then
\[
 \left|\frac{2\pi pq}{\sqrt{pq-t_n}}-l\right|\le6\sqrt{l}+36 .
\]
The two orientations are formalized. This length differs from \(m\) in Theorem 24 by a bounded amount. Thus the inequality independently implies the uniform leading equivalent when the effective length diverges. The Lean files also establish the angle identity, several algebraic comparisons for the escape map and a separate proof that the series coefficient in Theorem 23 satisfies \(0.37784<K<0.37785\). The uniform series expansion, quantitative escape approximation and limiting distribution arguments here have written proofs. See the Lean guide for precise statements and indexing.
