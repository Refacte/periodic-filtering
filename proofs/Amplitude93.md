# Certified logarithmic derivative of the orbit amplitude

This is the real-variable proof accompanying [amplitude93.py](../computations/amplitude93.py). Run Python with **-B -S** from this directory. It uses the directed integer arithmetic and cell tests of [finite93.py](../computations/finite93.py) and the proposed first row from proposals93.json. All tests work with Python optimization enabled. The [recorded result](../computations/amplitude93.log) is
\[
 \boxed{-317546388307686 < 10^{15}\frac{\mathcal A'(\lambda_0)}
            {\mathcal A(\lambda_0)} < -317546388307683 .}
\]
Here \(\mathcal A(\lambda)=\lim_{j\to\infty}|X_j-q|/\mu^j\) is the positive amplitude of §106. Primes always differentiate the **full** rate \(\lambda\). The local smoothness results of §§212–213 are used for the actual orbit. The numerical bounds below do not require an effective starting budget in Theorem 47.

## Stationary quantities and the reference box

The first pair of sign tests brackets the threshold using the function of §198. The uniqueness assertion there identifies the root. Set \(r=e^{-\lambda}\), \(s=\sqrt r\), \(c=\lambda^{-2}\), \(l=1/(2(1+s))\) and
\[
 F=1-(1-r)l,\qquad A=c e^{-\lambda l}/F,\qquad q=c-A.
\]
Here \(A\) is the stationary offset and differs from \(\mathcal A\). The checker differentiates these expressions using \(l'=s/(4(1+s)^2)\). For each stationary switch \(u=l,l+1/2\), the slope is \(k=(1-r)A-e^{-\lambda u}/\lambda\). The derivative of \(2/|k|\) is \(-(2/|k|) k'/k\). Applying these rules to the coefficients \(a,b\) of §74 and using \(b/a=1/\mu+r\mu\) gives
\[
 \mu=\frac{2a}{b+\sqrt{b^2-4ra^2}},\qquad
 \eta=\frac{\mu'}{\mu}
       =\frac{-r\mu-(b'-ba'/a)/a}{1/\mu-r\mu}.
\]
The square-root enclosure takes the integer square root of the scaled lower endpoint and one unit above the integer square root at the upper endpoint. The program verifies \(1/2<\mu<3/5,\ |\mu'|<1,\ 0<A<1,\ |A'|<2\).

Use the 183 proposed heights at physical sites 1 through 183, preceded by \(Y_0=0\) and followed by the **exact** stationary continuation \(Y_i=q\) for \(i\ge184\). Define the box \(\|X-Y\|_\infty\le10^{-48}\), \(X_0=0\), in the complete affine space of sequences tending to \(q\). The floating-point origin of the initial proposals is immaterial. The bracketing, residual and derivative tests below take them only as rational inputs.

## Uniform orbit enclosure

Let \(G_i\) denote the normalized gradient from §212, for \(i\ge1\). A cell of heights \((x,y)\) has kernel
\[
 \Phi(t)=(1-t)(x-c)+rt(y-c)+c e^{-\lambda t}.
\]
The signed integrals against \(1-t\) and \(t\) supply the left and right normalized derivatives. The right derivative has already been divided by \(r\), so that the rate derivative of the normalization is included. With \(w=2/|\Phi_t(u)|\), each switch contributes \(w(1-u)^2,\ wr(1-u)u\) to the left row's own and right coefficients, and \(wu(1-u),\ wru^2\) to the right row's left and own coefficients. At the fixed origin \(u=0\) is stationary. Its terms involving the varied right height vanish, and there is no row at the origin.

The function rows in the checker evaluates
\[
 a_i=\partial_{i-1}G_i,\qquad b_i=\partial_iG_i,\qquad
 c_i=\partial_{i+1}G_i,\qquad
 f_i=\partial_\lambda G_i|_{X\text{ fixed}},\qquad G_i.
\]
Set \(a_1=0\) to encode the fixed boundary. For \(f_i\), multiply the weight \(w\) at each switch by its signed-hat factor \(1-u\) or \(u\) and the following partial at fixed heights and fixed switch argument:
\[
 \Phi_\lambda(t)=
 \frac{2c}{\lambda}(1-t+rt-e^{-\lambda t})
       -rt(y-c)-ct e^{-\lambda t}.
\]
This follows either by implicit differentiation or the derivative of the sign integral. Every interval calculation relies on verified brackets of simple switches. The checker treats the fixed first zero separately.

There are only 185 distinct row tests because row 185 uses three stationary coordinates and covers every later row, even when the heights in those intervals vary independently. The program verifies on the entire box
\[
 a_i,c_i\ge0,\qquad b_i<16,\qquad b_i-a_i-c_i>3,
 \qquad\text{and at }Y,\quad \sup_i|G_i(Y)|<10^{-48}.
\]
In the supremum norm the map \(X\mapsto X-G(X)/16\) has Lipschitz constant at most \(13/16\) by the row sums. It maps the box into itself since its displacement at \(Y\) is less than \(10^{-48}/16\). It preserves the stationary limit by continuity. Its fixed point is the actual optimum. Indeed the hat equations give a globally minimizing integral by convexity and absolute convergence for bounded sequences. The bounded unpenalized optimizer of §70 must coincide, since the local curvature at the fixed point is strictly positive on each mixed cell, with the origin fixed. Equivalently one can invoke §147. In particular
\[
 \sup_i|X_i-Y_i|<10^{-48}.
\]

## Validating a sensitivity vector

Select a bounded trial vector \(V\) with \(V_0=0\) and \(V_i=q'\) for \(i\ge184\). The program obtains the 183 remaining coordinates by a tridiagonal elimination at \(Y\), rounding each substituted coordinate to an interval midpoint. This elimination supplies proposals only. Independently, for the coefficients and rate partials on the full box, the program verifies
\[
 \sup_{i\ge1}|a_iV_{i-1}+b_iV_i+c_iV_{i+1}+f_i|<3\cdot10^{-43}.
\]
Again row 185 covers the infinite remaining part. The true bounded derivative exists by §212 and satisfies the differentiated hat equations. The row margin above yields \(\|X'-V\|_\infty<10^{-43}\), by the Neumann series for the operator divided by 16 or by the supremum inequality. This estimate needs no accuracy assumption on the elimination.

Let \(J=100\), \(y_i=X_i-q\), \(R_i=y'_i/y_i\). Directed tests give
\[
 3.9\cdot10^{-28}<-y_J<4\cdot10^{-28},\qquad
 |y'_J|<2\cdot10^{-26},\qquad
 \sup_{i\ge J}|y_i|<4\cdot10^{-28}.
\]
The program forms the interval \(R_J-J\eta\) using the two independently checked errors above. To finish, the following explicit tail estimates justify padding it by \(10^{-15}\).

## Bounds on derivatives of the centered row coefficients

Center the three sites at the moving stationary height. Write their deviations as \(\xi=(\xi_-,\xi_0,\xi_+)\) and let \(g(\lambda,\xi)=G_i\) at such a late triple. Thus \(g(\lambda,0)=0\). In this section the rate derivative fixes \(\xi\), in contrast to the earlier residual test which fixed \(X\). Denote directional derivatives in any \(\xi\)-direction of supremum norm at most one by \(D\), and rate derivatives at fixed \(\xi\) by a dot.

In the cube \(\|\xi\|_\infty\le10^{-12}\) the program verifies the switch slope moduli exceed \(1/10\) and the three entries \(p\) of \(g_\xi\), in order, lie in
\[
 (5.4,5.6),\qquad(10.9,11),\qquad(1.7,1.8).
\]
The left and right incident cells are covered independently by the **same** rectangle of height pairs, even if their deviations differ. We claim, at the central rate,
\[
 |Dp|\le 2\cdot10^4,\qquad
 |\dot p|\le10^5,\qquad |D\dot p|\le5\cdot10^7.                 \tag{1}
\]
For details use the centered kernel
\(\Phi=(1-t)(\xi_1-A)+rt(\xi_2-A)+c e^{-\lambda t}\).
At fixed \(t\in[0,1]\) we have
\[
 \begin{array}{ll}
 |D\Phi|\le1,\quad |D\Phi_t|\le2,\quad D\Phi_{tt}=0,
    &|\Phi_{tt}|\le1,\quad|\Phi_{ttt}|\le2,\\
 |\dot\Phi|\le8,\quad|\dot\Phi_t|\le8,\quad|\dot\Phi_{tt}|\le1,
    &|D\dot\Phi|,|D\dot\Phi_t|\le1 .
 \end{array}
\]
These use \(r<0.318,\ 1<\lambda<2,\ A<1,\ |A'|<2\). For the moving switch \(u\), \(k=\Phi_t(u)\), implicit differentiation gives
\[
 |Du|\le10,\quad |Dk|\le12,\quad |\dot u|\le80,\quad|\dot k|\le88.
\]
Indeed \(k\dot u=-\dot\Phi(u)\). Differentiating this identity gives \(|D\dot u|\le10(1+8\cdot10+12\cdot80)<11000\). Differentiating \(\dot k=\dot\Phi_t(u)+\Phi_{tt}(u)\dot u\) gives \(|D\dot k|\le 1+10+2\cdot10\cdot80+11000<13000\). For \(w=2/|k|\), the resulting bounds are
\[
 |w|\le20,\quad |Dw|\le2400,\quad|\dot w|\le17600,\quad
 |D\dot w|\le2\cdot13000\cdot100+4\cdot12\cdot88\cdot1000<7\cdot10^6.
\]
Each row coefficient is a sum of at most four terms \(wP(u)\) with \(P=(1-u)^2,u(1-u),ru(1-u)\) or \(ru^2\). The polynomial and its first two argument derivatives are bounded by \(1,2,2\), with the same bounds on the explicit rate partials. Hence
\[
 |DP(u)|\le20,\quad|\dot P(u)|\le161,\quad
 |D\dot P(u)|\le20+2\cdot10\cdot80+2\cdot11000=23620.
\]
The product rule gives (1), including all four terms.

## Decaying estimates on the true heights and their derivatives

For the triple ending at site \(i+1\), \(i>J\), average \(g_\xi\) on the segment from zero to the actual centered triple. Denote this average by \((\bar a_i,\bar b_i,\bar c_i)\). It satisfies the same three bounds as \(g_\xi\) and
\[
 \bar a_i y_{i-1}+\bar b_i y_i+\bar c_i y_{i+1}=0.
\]
Since \((5.6+1.8)/10.9<0.7\), taking the supremum starting at each subsequent site gives
\[
 |y_{J+l}|\le Y_*\,0.7^l,\qquad Y_*=4\cdot10^{-28},\quad l\ge0.
\]
If any site vanished, the entire subsequent tail would vanish, and the positive preceding coefficient would force \(y_J=0\), impossible. Thus \(t_i=-y_i/y_{i-1}\) is well-defined and satisfies \(0<t_i\le0.7\) by the equation and the absolute ratio bound.

The true differentiated equation in centered coordinates has coefficients \(g_\xi\) at the actual triple and right side \(-\dot g\), whose modulus is at most \(3\cdot10^5\|\xi\|_\infty\) by (1) and \(\dot g(\lambda,0)=0\). Consequently
\[
 |y'_{J+l}|\le D_*\,0.9^l,\qquad D_*=2\cdot10^{-22},\quad l\ge0.
\]
To verify the comparison, this bound holds at \(l=0\). For \(l\ge1\) the proposed majorant is a supersolution since
\[
 (10.9\cdot0.9-5.6-1.8\cdot0.9^2)D_*\,0.9^{l-1}
 >3\cdot10^5Y_*\,0.7^{l-1}.
\]
A positive supremum of the difference between the absolute derivative and this majorant contradicts the row ratio bound \(0.7\). Boundedness follows from §212.

## Ratio differentiation and the infinite sum

Put \(H(a,b,c,t)=a/(b-ct)\). On the rectangular domain above with \(0\le t\le1\), \(b-ct\ge9.1\). Each first and second partial of \(H\) has modulus below 1, and \(0\le H_t<0.2\). For example the absolute second partials in the last three variables are at most \(5.6(2\cdot1.8^2/9.1^3+1/9.1^2)\), since only the \(c,t\) mixed derivative of the denominator is nonzero. Write \(i=J+1+l\) with \(l\ge0\). Then
\[
 t_i=H(\bar a_i,\bar b_i,\bar c_i,t_{i+1}),\qquad
 \mu=H(a,b,ra,\mu).
\]
Each \(t_i>5.4/11>0.45\). By averaging (1), each difference of a coefficient from its stationary value is bounded by \(2\cdot10^4Y_*\,0.7^l\). Thus
\[
 |t_i-\mu|\le3\cdot 2\cdot10^4Y_*\,0.7^l+0.2|t_{i+1}-\mu|
 \le3\cdot10^{-23}0.7^l,
\]
where the last inequality follows by iteration and boundedness.

For the **total** rate derivative of each averaged coefficient, the difference from its stationary derivative is bounded by
\[
 (5\cdot10^7Y_*+2\cdot10^4D_*)\,0.9^l=4.02\cdot10^{-18}0.9^l .
\]
The first term uses the mixed bound in (1) at fixed centered coordinates. The second comes from moving the actual triple along the segment. The sum of the four argument differences in the two \(H\) formulas is at most \(5.4\cdot10^{-23}0.7^l\). Subtract the two differentiated equations. The stationary argument derivatives have absolute sum at most \(3\cdot10^5+1\) by (1) and \(|\mu'|<1\). Hence
\[
 |t'_i-\mu'|\le0.2|t'_{i+1}-\mu'|+
 \big(3\cdot4.02\cdot10^{-18}+(3\cdot10^5+1)5.4\cdot10^{-23}\big)0.9^l
 \le0.2|t'_{i+1}-\mu'|+3\cdot10^{-17}0.9^l.
\]
The terminal term vanishes on iteration because \(t'_i=t_i(R_i-R_{i-1})\) is bounded by §213. Equivalently the crude \(O(\mu^{-i})\) from §§75 and 212 suffices since \(0.2<\mu\). This yields
\[
 |t'_i-\mu'|\le 4\cdot10^{-17}0.9^l.
\]

Finally the derivatives of \(\log(|y_n|/\mu^n)\) converge uniformly on a neighborhood by the summable increments in §213. Their limit is the derivative of the limiting log amplitude. At the tie, with the full signed ratios retained,
\[
 \begin{aligned}
 \left|\frac{\mathcal A'}{\mathcal A}-(R_J-J\eta)\right|
 &\le \sum_{i>J}|t'_i/t_i-\mu'/\mu|\\
 &\le10\left(\frac{4\cdot10^{-17}}{0.45}
             +\frac{3\cdot10^{-23}}{0.45\cdot0.5}\right)<10^{-15}.
 \end{aligned}
\]
This is the analytic tail pad in the integer test. The final comparison checks strict endpoints after the pad. The test certifies this one infinite-orbit factor. A full interval enclosure of the displacement additionally needs the independent local price derivatives and quartic coefficients.
