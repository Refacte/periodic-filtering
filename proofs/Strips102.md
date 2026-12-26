# A larger certified interval by vertical continuation

Supplement. The result uses the [new initial block](Measure-review102.md) Part I, [Infinity100](Infinity100.md), [Bridge100](Bridge100.md), and the explicit regular and fold estimates of [Axis-review101](Axis-review101.md) and [Fold-review101](Fold-review101.md). For the elementary majorants and conventions see [Effective101](Effective101.md), abbreviated E, and the [review of Theorem 88](Fourier-review102.md). This proof avoids Taylor subtraction. It trades the high-frequency fourth moment for holomorphic continuation on disks whose radii grow like the square root of frequency.

**Result.** For
\[
                    0<\lambda_c-\lambda\le10^{-840}
\]
every positive degree of \(t,a,J,-X\) has strictly positive coefficient. The proof certifies a neighborhood analytically. It does not enumerate orders or classify the complementary compact interval.

Set \(\epsilon=1-\mu^2,\ \eta=-\log(1-\epsilon),\ d=\eta/\epsilon,\ s_n=n\epsilon/2,\ S_n=ds_n,\ H=\pi/\eta\), with \(1\le d\le1+2\epsilon\). The initial block gives \(\epsilon\le10^{-840}\) and \(|\alpha-\alpha_c|\le3\epsilon\). Use the §352 hats and \(u_n=\epsilon(\widehat a_n,\widehat t_n)\). Define \(F^\epsilon_\pm(y)=\sum_{n\ge1}(\pm1)^nu_ne^{-yS_n}\) and \(F_\pm(y)=\int_0^\infty e^{-ys}(U_0\pm U_1)(s)\,ds\), where \(U_i\) are the limiting vector profiles. The scalar observables \(F_{\pm,f}\) and their perturbed versions correspond to \(t,J-J_0\), with each constant subtracted at its own parameter. Translation by one exchanges characters in the delayed term.

## 1. Right boundary

Use
\[
 \delta=10^{-20},\quad B=10^{90},\quad b=B/2,\quad V=10^{280},
 \qquad L=\log(e/\epsilon).
\]
With the weighted norms of E §1,
\[
                     \|u\|_{1,b},\ \|U\|_{1,b}\le10^{-41}.
\]
Indeed through \(\delta\) the cost is at most \(100/\sqrt b\) by the new startup estimates and right sums. The determinant lower bound \(.9\delta\) and adjugate bound \(10^6\) give inverse norm below \(10^{28}\) for the tail, including the perturbation of norm at most \(10^{10}\epsilon\). The nonlinear contraction on this ball costs at most \(10^{28}10^9 10^{-41}=10^{-4}\). This also proves invariance. Triangularity identifies the grid, and the one-unknown-slot argument on successive short intervals starting at \(\delta\) identifies the continuum as in E §1.

For \(B\le x\le B+30,\ |v|\le2V\), both characters satisfy
\[
 |F^\epsilon_\pm(x+iv)-F_\pm(x+iv)|\le 10^{-730}(1+|v|).             \tag{1}
\]
The part with \(s,S_n>\delta\) costs less than \(10^{-2000}\) by spare damping. Write the remaining continuum integrand as the bare even or odd density \(1\) or \(1/\sqrt{\pi s}\) times
\[
        g_i(s)=e^{-(x+iv)s}l^{2q_i}s^{\rho s} Z_i(s),
 \quad q_i=1-i/2 ,
\]
where \(Z_i\) is the normalized vector. The bare grid rules have weights \(\eta\) at \(\eta m,\ m\ge1\), and \(\sqrt\eta\,C_m\) at \(\eta(m+1/2),\ m\ge0\), with \(C_m=\binom{2m}m4^{-m}\). In the actual integrand at \(S_n\) the undamped factor is instead \(d^{-q_i}l^{2q_i}s_n^{\rho s_n}Z_n^\epsilon\). Its difference from the undamped limiting factor at \(S_n\) is bounded by \(10^{85}\epsilon L\). Indeed the normalized discrepancy is at most \(10^{81}\epsilon L\), the dilation changes the argument by at most \(2\epsilon s_n\), and the derivative of the undamped factor is bounded by \(10^{22}(1+|\log s|)\) by Cauchy from the normalized disk of radius \(10^{-19}\). Summing the cost gives less than \(10^{90}\epsilon L\) even without damping.

The primitive discrepancies of the bare rules through \(s\) are bounded respectively by \(\eta\) and \(20\eta/\sqrt{s+\eta}\) by [Weak101](Weak101.md) (W3), from \(\sum_{j<m}C_j=2mC_m\) and Wallis. Integrate by parts against \(g_i\), using \(|g_i|\le10\) and
\[
 |g_i'(s)|\le10^{95}(1+|v|)(1+|\log s|).
\]
The endpoint at zero vanishes, and the cost at \(\delta\) is at most \(400\eta/\sqrt\delta\) in total. Since \(\int_0^1s^{-1/2}(1+|\log s|)\,ds=6\), the combined cost is below \(10^{99}\eta(1+|v|)\). Monotonicity of \(\epsilon L\) and the chosen endpoint give (1).

## 2. Transfer with frequency dependence

On \(1\le x=\Re y\le B+1,\ |v|=|\Im y|\le2V\) take the portion \(x\ge20\) or \(|v|\ge25\). Define
\[
 X=x+5,\qquad m=\max(X,|v|),\qquad W=x+.8|v|+20.
\]
The large solution of \(u=y+\rho\log u\) in Infinity100 has \(|u|\ge25\), \(\Re u\ge x+1.88\log25\) and \(|\Im u|\ge |v|\), hence \(|u|\ge m\). The key point is to retain this improved denominator in the derivative norm.

Let \(E_y\) be the larger of the two frame errors \(|P(\xi_\pm(y))^{-1}(F^\epsilon_\pm-F_\pm)(y)|\) as in E §3. We claim
\[
 E_{y+1}\le10^{-210}\quad\Longrightarrow\quad
 E_y\le(1+5/m+.1/X^2)E_{y+1}+10^{14}\epsilon.                  \tag{2}
\]
Use the trial ball \(10^{-200}\) at the current point. The polynomial frame bounds are \(\|P\|\le3,\ \|Q^{-1}\|\le2.5,\ \|P^{-1}\|\le10^7\) by \(P^{-1}=Q^{-1}\mathcal C'(f(\xi))\). The delayed derivative at the polynomial trajectory has norm at most \(1+5/|u|\). In current and delayed variables the additional cost from the two derivative perturbations is at most
\[
 10^{11}\big(10^{-17}(36/W)^{20}+10^{-200}+3\epsilon\big)<.01/X^2.
\]
For the last inequality multiply by \(X^2\), use \(X\le W,\ W\ge36,\ X\le B+6\), and note \(10^{-6}36^2=.001296\). The first inequality uses precisely the block derivatives of E §3, including the inverse and frame factors. The rate residual is at most \(10^{12}\epsilon\). The current map preserves the trial ball and contracts there. Dividing by \(1-.01/X^2\) yields (2), with room since \(X\ge6\).

Through any \(j\le B+1\) steps the product is bounded by
\[
          10^7 (1+B/(1+|v|))^5 .
\]
Indeed the factors from \(.1/(X+i)^2\) cost less than two. While \(X+i<|v|\) the other factors cost at most \(e^5\). The rest telescope using \(1+5/(X+i)\le(1+1/(X+i))^5\) with starting denominator at least \(\max(6,|v|)\). The resulting allowance \(2e^5\,4^5\) is below \(10^7\). By (1) the initial frame error is bounded by \(10^{-723}(1+|v|)\), and even the entire unamplified forcing is at most \((B+1)10^{14}\epsilon\). Thus, writing \(D=1+|v|\),
\[
 E_y\le 10^{-715}D(1+B/D)^5\le 10^{-713}(D+B^5/D^4)<10^{-262}.
\]
This validates (2) inductively and identifies the analytic continuations strip by strip through uniqueness with the seed on \([B,B+1]\). The scalar discrepancy, including the parameter variation in \(J-J_0\), is bounded by
\[
                 10^{-705}(D+B^5/D^4).                         \tag{3}
\]

The compact seed disks and adjoining initial strip meet the \(10^{-250}\) hypotheses of [Axis-review101](Axis-review101.md) Part IV, including the parameter bounds. Thus all its finite columns in Part V apply. The [moving fold bounds](Fold-review101.md) apply as well. In particular the plus cut has positive jump from \(29/16\) to the moving fold, except for zero at the latter endpoint. Each branch agrees with the frame on their common region by matching from the right.

On \(x=21,\ |v|\le V\) and \(x=3/2,\ 26\le|v|\le V\) use disks of radius .4 in (3). The integrated absolute second derivative discrepancy on each line in the specified range is less than \(10^{-130}\) per character by Cauchy. For example a bound is
\[
      \frac{2}{.4^2}\,16\cdot10^{-705}(4V^2+2B^5),
\]
using \(.6D\le 1+|\Im y'|\le1.4D\) throughout each disk. No loss proportional to \(V\) times the worst error at frequency zero is incurred.

## 3. Growing disks at high frequency

Let \(V\le |v|\le H\) in the grid model, \(V\le |v|<\infty\) in the continuum, and set
\[
                         h=10^{-34}\sqrt{|v|}.
\]
For every \(|w-v|\le h\), one has \(.99|v|\le |w|\le1.01|v|\), and \(\eta|w|\le\pi+.1\) on the grid. At all \(x\ge h\),
\[
 |F^\epsilon_\pm(x+iw)|,\ |F_\pm(x+iw)|\le10^7/\sqrt{|v|}         \tag{4}
\]
in their respective ranges. To check this, first discard the part beyond \(\delta\) at cost at most \(\exp(-(h-b)\delta)\le1/\sqrt{|v|}\), by \(h\ge10^{106}\) and monotonicity after multiplication by \(\sqrt{|v|}\). On the grid replace \(u_n\) up to \(\delta\) by \(\eta U_{n\bmod2}(S_n)\). The total absolute cost is at most
\[
                       10^{90}\epsilon L+10^4\sqrt{\eta}.
\]
Indeed the first term was derived before (1). For the second, the odd bare rule relative to its density sample has error at most \(10\eta/S_n\) by Wallis, also at the first node. Sum \(100\eta^2 S_n^{-3/2}\) using \(\sum n^{-3/2}\le3\). These two costs together are below \(10^5/\sqrt{|v|}\), since \(\eta|v|\le\pi\) and \(\sqrt\epsilon L\) increases up to our endpoint.

Split at \(q=1/|w|\). The initial mass through \(q+\eta\) is at most \(200\sqrt{q+\eta}\). For each parity on the rest, the variation of the damped function including endpoint jumps is at most \(10^3/\sqrt q\). This uses \(|U_i(s)|\le10s^{-1/2},\ |U_i'(s)|\le100s^{-3/2}\) and monotone damping. The partial geometric sums have modulus at most \(10/(|w|\eta)\), even if \(|w|\) just exceeds \(H\). Thus summation by parts costs below \(10^6/\sqrt{|w|}\) including the initial mass. In the continuum split at \(q\) and integrate by parts with the same variation bound. This proves (4).

We now extend the small solutions to
\[
                    \Re y\ge 1-h,\qquad |\Im y-v|\le h.
\]
In the coordinates \(P_0\) of E §4 write \(q_0=P_0^{-1}F\), using the appropriate character at each step. The single-step map has the bound
\[
        |q_{\rm new}|\le |q_0|+10^{20}(|\alpha-\alpha_c|+|q_0|)|q_0| . \tag{5}
\]
Here E (7) applies because the arguments and parameter changes are below \(10^{-40}\). For these inputs the current solution is unique even among current vectors of radius \(10^{-38}\) in these coordinates, by the derivative bound there applied on the larger ball. On \(\Re y\ge b\) the known solution is within \(10^{-40}\) by the weighted sum and \(\|P_0^{-1}\|\le10\).

Begin at \(y+k\) with \(k=2\lceil h\rceil\le3h\). By (4) the initial norm is at most \(10^8/\sqrt{|v|}\). The parameter change is at most \(10/\sqrt{|v|}\), being zero for the continuum and bounded by \(3\epsilon\) on the grid. While all norms are bounded by \(2\cdot10^8/\sqrt{|v|}\), the total growth under (5) is at most
\[
       3h\,10^{20}\frac{(3\cdot10^8)(2\cdot10^8)}{|v|}
                         \le1800/\sqrt{|v|}.
\]
This closes the induction throughout the strip. The resulting analytic functions agree with the known ones for \(\Re y>b\) by uniqueness, and hence agree on every overlapping strip by continuation from the right. The same reasoning identifies them with the previous frame wherever the two constructions overlap. At the endpoints of the grid band the exchange after translation by \(2iH\) also continues from the right. These assertions only need open interiors, since the disks used below are strictly smaller.

The observables have modulus below \(10^{16}/\sqrt{|v|}\) on the strips using \(\|P_0\|\le10\) and the local derivative bounds. On the two lines \(x=21,3/2\) the disks of radius \(h/2\) give
\[
           |F_{\pm,f}''(x+iv)|,\quad |(F^\epsilon_{\pm,f})''(x+iv)|
                     \le 8\cdot10^{84}|v|^{-3/2}.
\]
Hence the absolute second derivative integral beyond \(V\) on any one ray for either model is below \(10^{-54}\). The integral is over the physical part of the ray for the grid. This step gives a bound independent of the expanding period, using a continuation farther left only at very large heights.

## 4. Two inversions

For \(S=S_n<\delta\) use the startup signs, since \(s_n\le S_n\). For \(\delta\le S\le3\) use the regular line at 21. Fold the two characters with the factor \(p=(-1)^n\) on the minus one, and integrate twice by parts **before** estimating the discrepancy. At \(\pm H\) the two grid characters exchange, as do their first derivatives, and \(e^{2iHS}=p\). All boundary contributions cancel in the sum, including the horizontal sides of the contour deformation. In the continuum the values and first derivatives vanish at vertical infinity by Infinity100. The combined absolute second derivative error, integrating the discrepancy through \(V\) and taking the remaining grid and continuum integrals separately, is less than \(10^{-52}\) by Parts 2–3. The folded inverses recover \(4\pi e^{-21S}\widehat f_n/d\) and \(4\pi e^{-21S}f_{n\bmod2}(S)\), respectively. Therefore
\[
           |\widehat f_n/d-f_{n\bmod2}(S)|
              \le \frac{10^{-52}e^{21S}}{4\pi S^2}<10^{-11}.
\]
Indeed \(e^{21S}/S^2\) takes its maximum at an endpoint and is below \(2\cdot10^{40}\). The continuum lower bounds exceed \(10^{-7}\) by E §6 and Bridge100.

For \(S\ge3\) take both characters to \(c=3/2\) with the plus slit. The upper ray from 26 to \(H\) has combined absolute second derivative integral at most \(2(.00785)+10^{-50}<.03\) for \(t\), and \(2(.01833)+10^{-50}<.05\) for \(J-J_0\), by Infinity100 and Parts 2–3. Thus the final column of Axis-review101 Part V also holds. At the real endpoint keep the boundary terms when integrating by parts on the two half-bands. After multiplication by \(S^2 e^{-cS}\) they contribute \(S B(c)+\Im F_+'(c+i0)\) from the plus character, with \(B=-\Im F_+(x+i0)\) for the scalar in question. The minus terms vanish by reality. The jump contribution with kernel \(S^2e^{S(x-c)}\) increases on the retained cut and the remainder of the cut is nonnegative. The lower bounds in these units are greater than
\[
 \begin{aligned}
  .375+3(.130)+.212-.31-.54-.03&=.097,\\
  1.617+3(.562)+.905-1.29-1.82-.05&=1.048.
 \end{aligned}
\]
This proves both signs throughout. The hat and chord identities in §308 give the remaining positive coefficients by induction.
