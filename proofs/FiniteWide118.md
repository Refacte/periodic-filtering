# The wider finite recurrence at \(2^{-12}\)

The quotient algebra, exact fold differential, regular signs, block bookkeeping and transposed identity are those of [the first finite enclosure](FiniteOther118.md). The bounds here concern \(K=229,\ J=2450,\ r=2^{-12}\). Assume the terminal comparison with the degree-269 polynomial at the exact large root, in the moving frame, uniformly on the position ball of norm at most three. The input required below is \(10^{-58}\), with holomorphic dependence and identification with the selected orbit.

## Time, branch and data

At this radius the previous time proof needs a change of variable. Write
\[
 v=\frac{\log(1+hu)}h,\qquad
 u=v\,\operatorname{exprel}(hv),\qquad
 v=J+y+\sigma\log\left(v\operatorname{exprel}(-hv)\right),
\]
where \(\operatorname{exprel}(z)=(e^z-1)/z\) is entire. Both transformations hold in the finite jet algebra by the removable power series identities. The last equation uses \(\log(u/(1+hu))\). Every logarithm used here takes the real value at the positive scalar center and continues from that value.

Take \(\|v-J\|\le .02J\). Then \(\|hv\|\le 1.02Jr/(1-r)<.611\), and \(\|\operatorname{exprel}(\pm hv)-1\|<.379\) by the exponential series. Thus the last map has relative displacement at most
\[
 \frac{3+2(\log J-\log .98-\log .621)}{J}<.009 .
\]
A bound obtained by inverting exprel at \(hv\) in one step loses too much for the spatial disk. Instead put \(z=hv/2,\ t=.3055\). Use
\[
 u=v e^z\frac{\sinh z}{z},\qquad
 \|s\|=\|u^{-1/2}\|
 \le\left(\frac{e^t}{.98J(2-\sinh(t)/t)}\right)^{1/2}<.024.
\]
Indeed the inverse square roots of \(v/J\) and \(\sinh(z)/z\) are bounded by their absolutely convergent binomial expansions, and the exponential factor costs at most \(e^{t/2}\). This selects the positive sign at the even site. The derivative of the last map in \(v\) is \(\sigma/u\), of norm at most \(2(.024)^2<.0012\). This gives uniform contraction, uniqueness and holomorphic dependence in \(y\).

From the .01 parameter disk, the omitted slots above 62 in each of the rate and \(\sigma\) cost at most
\[
 2 (r/.01)^{63}/(1-r/.01)<6\cdot10^{-102}.
\]
The norm of \(\sigma\) is below two by the .01 disk bound and the low-degree test. The nonconstant part of the rate is below .00032 by \(.01245(r/.01)/(1-r/.01)\). For the retained spatial polynomial of degree 269 the missing mesh slots cost at most
\[
 .207(r/.007)^{63}/(1-r/.007)<4\cdot10^{-93}
\]
on the .024 spatial disk, by the degree-641 coefficient majorant at mesh radius .007 and spatial radius .040. This application uses the sum of the individual bounds. No padding error for the state proposals is inferred from this estimate.

The time center \(\widehat u\) passes \(\|\widehat u-J\|<.45J\) and \(\|\operatorname{res}(\widehat u)\|<10^{-80}\) using the retained parameter. Thus \(\|h\widehat u\|<.87\), and the absolute norm of the difference of logarithms is at most \(\log J-\log .55-\log .13<11\). The true time residual \(\rho_t\) costs below \(2\cdot 10^{-80}\). For \(\widehat v=\log(1+h\widehat u)/h\), use the residual identity itself to infer
\[
 \|\widehat v-J\|\le 3+2\cdot11+2\cdot10^{-80}<.02J .
\]
Consequently this is exactly the selected time at \(y+\rho_t\). The extra logarithm slot and division by \(h/\epsilon\) are justified as in the first enclosure.

The slope remains \(-s(1+hu)/(2(u-\sigma))\). Replacing \(\sigma\) by the retained polynomial at the same time changes this by below \(10^{-107}\), since \(\|1/(u-\sigma)\|<.001\) for both and \(\|1+hu\|<1.87\) at the center. The checked absolute chart norm below one at .026 bounds its derivative on .024 by 500. For the chart composed with the time solution, use Cauchy on the position disk of radius \(1/2\). The position has norm below two and the value costs below one there. As before, the shift and slope errors together cost below \(10^{-76}\) and the quadratic error costs at most \(5d^2\), for position displacements at most \(d\le .01\).

Thus in the finite frame the terminal nonlinear charge, including the unknown infinite-end error and the omitted chart slots, is at most
\[
     9\cdot10^{-58}+3(4\cdot10^{-93}+10^{-76}+5d^2).
\]
The first term includes both frame conversions. The uniform bound on the infinite-end error is applied directly at the displaced position, without differentiating it.

## Perturbation of the rate

The same regular and fold Taylor estimates hold with wider parameter allowances. Take \(\|\Delta\|\le d\), and framed state displacements of norm at most \(V\) with \(3V+d\le10^{-8}\). Use
\[
 A=10^9 V^2+10^{-88},\qquad
 L=2\cdot10^9 V+10^{-80},\qquad
 A_0=10^{20}(3V+d)^2+10^{-88}.
\]
Here \(A\) is the maximum preconditioned regular remainder, \(L\) its Lipschitz constant and \(A_0\) the fold remainder. On a .001 rate disk the total perturbation from \(\alpha_c\) is below .00132. With \(.95<\alpha_c<.958\), the norm of \(e^{2\alpha}-e^{2\alpha_c}\) is below \(e^{1.916}(e^{.00264}-1)<.019\). The geometric inverse about \(1+e^{2\alpha_c}\) therefore gives \(\|\chi\|<.8\) and the delayed prefactor \(e^{-4\alpha}\) costs below .03. The same state disks, removable integral formula and derivative estimates as before apply. A regular residual or derivative bounded by \(10^5\) changes after the 3000 preconditioner by at most
\[
 3000\cdot10^5\frac{6\cdot10^{-102}}{.001-6\cdot10^{-102}}<2\cdot10^{-90}.
\]
The estimate for \(L\) covers both state blocks and their frame conversions. At the fold the independent rate disk of radius \(10^{-7}\) with the residual bound \(10^4\) costs at most \(10^4(6\cdot10^{-102})/(10^{-7}-6\cdot10^{-102})<10^{-90}\). The larger additive floors in \(A,L,A_0\) cover these changes.

## Closing the two contractions

The larger-radius guard values for [the finite computation](../computations/transwide118.py) are
\[
\begin{array}{lll}
 P_*<190000,& C_*<1.3\cdot10^8,& \|z_J\|<4\cdot10^{-67},\\
 \max_{1\le i<J}\|z_i\|<2\cdot10^{-68},&
 \max_{1\le i\le J}\|p_i\|<.09,&\|b_1\|<10^{-80},\\
 \|f_0\|<4\cdot10^{-80},&\|H\|<10,&\|I_0\|<8 .
\end{array}
\]
In particular the small bound for \(b_1\) is a separate test. It does not follow by absolute value propagation of the local residuals. The slope bound includes the terminal slope. Use
\[
 d=V=10^{-46},\qquad E=10^{-57},\qquad \rho=2\cdot10^{-52}.
\]
The charge at the end of the time calculation is strictly below \(E\). In the affine state model \(e_i=b_i+p_i\delta\), 
\[
 \max_i\|b_i\|\le P_*\|z_J\|+C_*\max_{1\le i<J}\|z_i\|
   <2.7\cdot10^{-60},\qquad
 2.7\cdot10^{-60}+.09 d+\rho<V .
\]
With the position held fixed, the triangular correction of the nonlinear remainders therefore closes on the same type of ball about the affine states as before, since
\[
 P_* E + C_* A < \rho,\qquad C_* L<3\cdot10^{-29}.
\]
Both bounds apply at every intermediate site. In the eliminated fold system the fixed point map is bounded on the full ball of radius \(d\) by
\[
 8(4\cdot10^{-80}+10\cdot10^{-80}+10\rho+A_0)
     <1.61\cdot10^{-50}.
\]
This is below \(d/2\). On the half ball Cauchy gives gain below \(.00033\). Thus the displacement in both position and fold center costs less than \(1.61\cdot10^{-50}\). The branch and uniqueness argument is unchanged. Neither estimate uses derivatives of the unknown infinite-end error.

## Readouts

The transposed calculation bounds \(\sum_{1\le i<J}\|R_i\|<7\cdot10^7\) and \(\|R_J\|<70000\). The norm of the stripped output error after the linearized correction is bounded by
\[
     7\cdot10^7 A+70000 E+.501\cdot8 A_0<7.01\cdot10^{-53}.
\]
For the two multipliers in Part 4 of the first enclosure replace \(2^{14j}\) by \(2^{12j}\). At \(j=228,229\) the guarded upper bounds are \(3.1\cdot10^{671}\) and \(1.2\cdot10^{674}\). Both scaled linearized values cost less than \(10^{440}\), and the comparison terms each cost below 40. This gives
\[
 \boxed{|S_{225}|<2.2\cdot10^{619},\qquad |S_{226}|<8.5\cdot10^{621}.}
\]
The gain over the first enclosure comes chiefly from the larger mesh radius. The comparison signs remain undetermined. An uncertainty of order \(10^{-53}\) in the scaled algebra still becomes enormous when a coefficient of order 228 or 229 is extracted.
