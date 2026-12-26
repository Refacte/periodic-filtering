# The signed common price and displacement of the tie

Independent review of Theorems 45 and 46 against Tie91.tex, Fixed87.tex and Phase90.tex. Line references below are to those sources before revision. I found no contradiction to the two asymptotic statements. The estimates below make explicit which parts of the argument require uniformity.

## From the two half lines to an optimized value

* Tie91 lines 3–32. The two $B=N-K$ differ. Price before common scaling is the excess divided by $p_B$. Price after scaling is the excess divided by $p_N$. The factor $R$ has already converted relative error to excess. It must appear exactly once. Positive $P_{N,2}-P_{N,1}$ favors stride one.
* Lines 110–118. For the left geometric sums the weight is $r^{-\ell}$. The quadratic, pure cubic and mixed terms have successive ratios $rz^2,r^2z^3,rz$ respectively, because the mixed derivative has two copies of the displacement and one of the reference. Reversing the base and direction in $DT$ changes the term. The omitted quadratic tail times $\delta^2$ is bounded by $O(r^B\delta^4)$ using $|z|^B\asymp|\delta|$. The omitted mixed tail has the same bound. Cutting the displacement at the very first cell costs at most a fixed multiple of that bound. The prefix optimization estimate itself has a separate audit.
* Lines 120–128. A tangent subtraction for the homogeneous cubic gives $T(H)+DT(H)[x]$ exactly. Its first-order term in $H$ at $x$ cancels. For $Q$ the additional derivative is $DQ(H)[J]$. In the large-displacement extension the quartic controls even the cubic on the complement of a fixed ball. In the near expansion the mixed error $|x|^2|H|^2$ must also be retained. On the right the reference is uniformly $O(\delta)$ and the majorant with $rM^4<1$ is summable.
* Lines 132–138. Dropping the nonnegative noise penalty gives the uniform lower bound. A positive-tap reference gives zero penalty for every noise width, including unbounded sequences. The strictly positive minimum eigenvalue on the compact rate interval and bounded first derivatives of the cubic give $c\delta^2 x^2-C|\delta|^3x\ge -C^2\delta^4/(4c)$. This estimates the infimum even if an individual optimum is never selected. The uniform bounded-competitor reduction in Section 204 is needed first.
* Lines 140–152. In Fixed87 lines 89–109, minimize first in $u$ and set $x=\alpha d$. The resulting cost is $\pi_K^2[\Omega(1+x)^2+D_1x^2]$. Indeed $D_K/(\Omega+D_K)=\pi_K^2$ and $t/((1-t)^2\alpha^2)=\pi_K^2$. Thus $x=0$ if prescribed and $x=-\Omega/(\Omega+D_1)=\pi_1^2-1$ if free. Back substitution gives $u=1-\pi_K^2(1+x)$ and $Q_K=\Omega\pi_K^2(1+x)$. At $K=2$ the dual vector for the translated constraint is $(z,1/r)$ with squared dual norm $\mu^2+1/r$. Undoing the translation yields the displayed $w_1$ including the negative drift correction.

## Common normalization without inversion

Lines 155–167. Write the third-order trajectory residual and fourth-order price residual as bounded coefficients $a_*,b_*$. Use $u_*=\beta m(m-1)+a_*\delta$ and $g=m+u_*\delta$. Then
\[
 \epsilon=g\delta,\qquad tP=Q\delta^2+C\delta^3+b_*\delta^4.
\]
The factor $t$ is forced by $p_N=t p_B$. Squaring and cubing directly yields
\[
 t(P-L\epsilon^2-M\epsilon^3)=
 \delta^4\{b_*-tL(2ma_*+u_*^2)-tMu_*(g^2+gm+m^2)\},
\]
where $tLm^2=Q$ and $tMm^3=C+2\beta Q(1-m)$. In particular $m^3$ is negative for stride one. The inverse in line 159 is correct as well, since the second coefficient of the inverse is $-\beta(m^2-m)/m^3$.

Choose $t\ge t_0>0$, $2c\le |m|$ and take $|\delta|$ small enough that $|u_*\delta|\le c$ and $|g|\le1$. This is uniform since there are just two strides and $0<\mu<1$ on a compact interval. If $A,B,U,V,W$ bound $|a_*|, |b_*|, |u_*|, |tL|, |tM|$, respectively, the absolute price error is at most
\[
 \frac{B+V(2A+U^2)+3WU}{t_0c^4}\epsilon^4 .
\]
This proof needs neither a differentiable inverse for the orbit nor relative signs on the two remainders. The first six theorems of lean/Normalize92.lean verify these algebraic and inequality steps.

## Integer certificate

* low88.py lines 8–72. The scale is $10^{24}$. The lower endpoint rounds by Python floor division and the upper endpoint by negative floor of the negative. Endpoint products include all sign combinations. Reciprocal requires a positive lower bound. The integer square root rounds outward. The degree-22 exponential remainder on the checked domain is below $2/23!<10^{-21}$, covered by 1000 units. Monotonicity reverses the endpoints for the negative exponential. The operational checks survive optimized Python execution.
* tie91.py lines 5–33. Both signs bracket a root of the inner factor in Phase90 lines 109–123. The analytic monotonicity argument selects it uniquely. Equality $b=2a$ is used only at that root, so taking the smaller root $\mu=1/(1+\sqrt{1-r})$ is legitimate. The two signs on the switch slopes and all lower bounds are strict.
* Lines 35–49. The formula for dc is $DT$ with both derivatives of the squared affine increment and the derivative of its slope. Its diagonal is $3T$. The preceding-cell derivative in beta has the factor $1/r$ and the following cell has none.
* Lines 51–80. The seed and drift formulas agree with the two-square calculation. The second-order coefficient of site $nK+j$ follows by expanding $v^n$ with $v=1-\delta d/A$. Both $ndw_j$ and $\binom n2d^2$ enter with a minus sign. The site uses signed powers. The left mixed derivative and all three right terms appear with the correct arguments.
* Lines 81–86 and Tie91 lines 169–172. For $j=i+2$, the two-component norms of $H,J,x$ are bounded by $3j,220j^2,1$ from the interval bounds and $n\le i+1$. With inverse slope below 20, $Q$ is bounded by $360j^2$ and $|DQ[J]|$ by $52800j^3$. Use $|T|\le 2(2\cdot20^2+20^3/3)(3j)^3$ and $|DT[x]|\le2(6\cdot20^2+20^3)(3j)^2$. The stated $10^9j^3$ dominates either summand. From index 100 the ratio is at most $(103/102)^3/3<0.35$. The tail fits one interval unit before price scaling. Lines 85 and 97 test consistency by overlap only. The exact identities follow from the analytic minimization and Phase90 lines 98–103.
* Lines 88–107. The two switch positions have numerators $1,2+s$ over $2(1+s)$ and their complements have numerators $1+2s,s$. The two absolute slopes have common factor $2\exp(-\lambda l)/\lambda^2$ times $h-1+s,1-s-hs$, respectively. Clearing denominators in $(b-2a)/a$ gives the numerator in Phase90 line 112 and the positive denominator in line 90 of the checker. Thus if $F(h)$ is the inner factor, $b/a-2=(1-s)F(h)/\mathrm{den}$. Differentiating at the zero eliminates both the derivative of the prefactor and that of the denominator. With $s'=-s$ one obtains $F'=2r(r+4s-1)-(1-r)(2r+4s)-s(r+3)+hs(3r+3)$. Line 92 correctly includes $dh/d\lambda=1/2$. Both stated strict cubic intervals and both strict shift intervals passed with optimized Python. In-memory mutation runs rejected each of six errors separately, namely replacing the signed inverse power by its absolute value, dropping the beta correction, differentiating in half rate, deleting the seed-times-drift coefficient, interchanging the left cubic derivative arguments, or dropping $t$ from the leading price.

## The moving rate

Tie91 lines 174–195. Write $e=\epsilon_0$ and $a_*=\epsilon/e$. Section 106 gives
\[
 a_*=\frac{A_{\rm orb}(\lambda)}{A_{\rm orb}(\lambda_0)}
     \exp\big(N[\log\mu(\lambda)-\log\mu(\lambda_0)]\big)(1+o(1)).
\]
Here $A_{\rm orb}$ is the positive orbit amplitude, distinct from the parameter $A$ in Section 204. The two signs agree. Uniformity in Section 106, continuity and positivity of the amplitude, and $N|e|\to0$ imply $a_*\to1$ uniformly for $|\sigma|\le S$. Differentiability of this amplitude is unnecessary. No extra derivative of $p_N$ occurs since both prices use the current rate.

Lines 196–202. The square root is positive. Factoring $1-\mu^2$ and $1-(r\mu)^2$ gives $(1/\mu-1)/(1-r\mu)$. Subtracting one uses $1/\mu+r\mu=b/a$. The derivative of $L_1$ multiplying the vanishing difference drops out. The result is the stated $J$ including the factor two. In particular the convention factor in $L_1$ must remain.

Write $q_*=(L_2-L_1)/e$, $c_*=M_2-M_1$, $G=(P_{N,2}-P_{N,1})/e^3$ at the displaced rate. For a uniformly bounded fourth-order residual difference $b_*$,
\[
 G=q_*a_*^2+c_*a_*^3+b_*e a_*^4.
\]
The last three theorems in lean/Normalize92.lean verify this algebra and the following finite estimate for $|a_*|\le2$ and $J\sigma_*=-\mathcal C$,
\[
 |G-J(\sigma-\sigma_*)|
 \le 4|q_*-J\sigma|+8|c_*-\mathcal C|+16|b_*e|
       +(3|J\sigma|+7|\mathcal C|)|a_*-1|.
\]
The first term tends to zero uniformly by the fundamental theorem of calculus along the segment of length $|\sigma e|$, including $\sigma=0$. The other three vanish by continuity, boundedness and the ratio estimate. This handles moving bounded $\sigma$ and arbitrary varying noise widths. The Lean module verifies the finite inequalities under their displayed hypotheses. The analytic hypotheses and limiting argument are separate.

Lines 185–191 and 204–206. At $\sigma=0$, $G<0$ in both conventions eventually. At $-20$ it is eventually negative if prescribed and positive if free. The sign of $e^3$ is positive for odd budgets and negative for even budgets. Signs of price differences therefore reverse exactly as claimed. The odd and even lists in Phase90 bound every other stride from the third and fourth entries in stride order onward. Their positive gaps persist near the crossing, with Section 106 uniform in the stride for $B\to\infty$. Bounded $B$ requires the separate determinant obstruction cited in Section 209. The comparison decides signs a fixed positive distance from $\sigma_*$ on bounded intervals. It gives no sign at $\sigma_*$, no uniqueness result for finite-budget crossings and no effective common starting budget.

## Numerical attack away from the central rate

I used tiecheck91.py as an imported module at 80 decimal digits. I solved $b-2a=0$ from the two switch slopes as in lines 109–118, using a reference section of length 90 at that rate to compute $e$. For each budget I then solved a new reference section of length 90 at $\lambda_0-20e$ and solved both stride problems in both conventions there with 115 additional tail cells. The last two columns are $(H_2-H_1)/(\lambda r^N e^3)$, with $\lambda,r$ evaluated at the new rate.

| Budget | Signed $e$ | $\epsilon/e$ | Prescribed | Free |
|---:|---:|---:|---:|---:|
| 24 | $-2.9726358\,10^{-8}$ | 1.00000503110 | −321.65633214 | 137.26923721 |
| 25 | $1.6277938\,10^{-8}$ | 0.99999712592 | −321.64031720 | 137.27063028 |

Raw prescribed differences were approximately $1.0624\,10^{-32}$ and $-5.5375\,10^{-34}$. Raw free differences were approximately $-4.5340\,10^{-33}$ and $2.3633\,10^{-34}$. These are finite truncation diagnostics based on Newton stationarity. They do not certify global minima or rigorous tail errors.
