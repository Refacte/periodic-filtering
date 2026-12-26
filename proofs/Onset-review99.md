# Onset review and the first nontrivial parity transition

Working note. All degree references and constants are in the normalization of [Onset98.tex](../paper/Onset98.tex), including \(t_1=1\) for §§322–326. I found no blocking error in Theorems 73, 74, 75 or 80. The old equivalents have a sharp limitation. The first part derives the missing drift and a uniform second-order bound for the log profiles on the same growing block. The final part contains the line audit and implementation details.

## Centered profiles

Let \(C_m=4^{-m}\binom{2m}{m}\), \(b_m=C_m(2W_*)^m\), \(H_j=\sum_{i=1}^j 1/i\). Define
\[
 T_m^o=-m/2+\tfrac34(2m+1)(2H_{2m+1}-H_m-2),
 \quad
 T_m^e=-(m-1)/2+\tfrac32 m(H_m-1).
\]
The claimed improvement for \(1\le m\le M\) under Theorem 74 is
\[
 \begin{split}
 \log(P_{2m+1}/b_m)&=\epsilon(\gamma T_m^o+\gamma_0 m)+O((\epsilon m)^2),\\
 \log\frac{K_{2m}}{K_*(2W_*)^{m-1}}&=
 \epsilon\left(\gamma T_m^e+\gamma_0(m-1)+\frac{K_1m+K_0}{K_*}\right)+O((\epsilon m)^2).
 \end{split}
\]
Here \(K_1,K_0\) on the right denote linear correction constants, distinct from coefficients of the even series. To avoid that clash below, write \(\mathcal K(m)=K_1m+K_0\), and similarly for the width corrections. Both estimates are uniform. The [verifier](../computations/drift99.py) with [transcript](../computations/drift99.log) gives
\[
 1.88094<3\gamma/2<1.88095,\qquad
 .32979<\gamma_0<.32980,\qquad
 K_1\simeq-.28784953,\quad K_0\simeq.02526081 .
\]
The computations use Python 3 and python-flint 0.9.0, with power series at zero for constants and linear derivatives only. The 186 comparisons in the last part of the verifier use the separate unscaled switch equations. Their threshold 3 applies only to the listed direct checks.

**Consequence.** If \(\epsilon m\log m\to s\in[0,\infty)\) with \(m\to\infty\), the two ratios converge to \(\exp((3\gamma/2)s)\). If \(\epsilon m\log m\to\infty\) while \(\epsilon m\le.001\), the two ratios diverge. More generally their log equals \((3\gamma/2)\epsilon m\log m+O(\epsilon m)\). In particular, the relative equivalence condition of Theorem 75 is sharp along growing orders in this block. The correction has positive sign.

For a boundary condition at the start of a continuum limit, write \(x=\epsilon m\) and \(\gamma_E\) for Euler's constant. Subtract
\[
 x\{(3\gamma/2)\log(1/\epsilon)+\gamma_0+
          \gamma(3\log 2+3\gamma_E/2-7/2)\}
\]
from both log ratios. Then the first becomes \((3\gamma/2)x\log x\) and the second becomes
\[
 (3\gamma/2)x\log x+\big(\gamma(3/2-3\log2)+K_1/K_*\big)x
\]
up to errors \(O(x^2+\epsilon\log(em))\) in both cases. This follows by the elementary harmonic number estimate. These formulas do not give an \(o(1)\) error at a fixed positive \(x\) in the interval.

## Proof of the local linear expansion

Keep the notation of §§322–324 and let \(G(\alpha,x)=\eta-c\), \(D=G_x\). For four scalar inputs write
\[
 Q_d(\alpha,x;A,B,K)=[y^d]\sum_{j+\ell\ge2}
 F_{j\ell}(x)(Ay+By^2)^j(y+Ky^2)^\ell.
\]
Only terms with \(j+\ell\le d\) enter. In this proof unmarked scalar \(A,B,K\) in a value \(Q_{d,\pm}\) mean \(a_*,0,K_*\) at \(\alpha=\alpha_c=\lambda_c/4,\ x=\pm1\). Write \(A_*=a_*, W=W_*, \kappa=K_*\), \(V=G_+\). In particular \(Q_{2,+}=V\kappa\), \(Q_{3,-}=D_- W\). All derivatives below hold the other arguments fixed.

The linear switch equation gives \(G(\alpha,-\sqrt{1-\epsilon})=0\). The interval calculation checks \(G_{\alpha,-}>0\), so
\[
 \alpha=\alpha_c+a_0\epsilon+O(\epsilon^2),\qquad
 a_0=-D_-/(2G_{\alpha,-}).
\]
The expansions below use bounded second derivatives in neighborhoods of the indicated scalar arguments. For the uniform estimates it is enough to prove them for small \(\epsilon\). For \(\epsilon\) bounded away from zero, the positive upper and lower bounds of Theorem 74 suffice with enlarged constants. All errors are absolute unless a log or normalization is shown.

### Replacing the first extra pair

For \(p=2,3\), \(n=2m,2m+1\) respectively,
\[
 \frac{[P^{p+2}]_n}{[P^p]_n}
  =\frac{m-1}{pW}+O(\epsilon m^2).
\]
To prove this, write \(P^{p+2}=P^3P^{p-1}\). By §325, the ratio \([P^3]_{2i+1}/P_{2i+1}=i/W+O(\epsilon i^2)\) including \(i=0\). The normalized product with \(P^{p-1}\) gives an average over \(p\) ordered odd indices \(2i_j+1\) whose positive weights are \(\prod_j P_{2i_j+1}/[P^p]_n\). Since \(\sum_j i_j=m-1\), symmetry gives the exact displayed first term. This identity also works when \(m=1\), in which case the numerator vanishes.

Using §323 with the factor \(8m\epsilon\) left explicit shows that all weights \(q\ge p+4\) together contribute \(O((\epsilon m)^2)\) to the normalized forcing. For \(q=p+2\), replacing the coefficient ratios by their limiting values incurs a further \(O(\epsilon m)\) on top of the explicit first-pair factor \(O(\epsilon m)\). This follows from §325 at each earlier degree, including the \(A/P\) estimate at index one. At weight \(p\), first-order input shifts add with their multiplicities, since products of two shifts cost \(O((\epsilon m)^2)\). No division by the limiting zero \(B\) is used.

### Width and even center

The local expansions are
\[
 A_{2m+1}/P_{2m+1}=A_*+\epsilon\mathcal A(m)+O(\epsilon^2(m+1)^2),
\]
\[
 B_{2m}/[P^2]_{2m}=\epsilon\mathcal B(m)+O((\epsilon m)^2),
 \qquad K_{2m}/[P^2]_{2m}=\kappa+\epsilon\mathcal K(m)+O((\epsilon m)^2).
\]
In the first equation \(m=0\) is allowed. The two width corrections are the affine functions
\[
 \mathcal A(m)=a_0 c_{\alpha,-}+\tfrac12 c_{x,-}
             +A_*^2(\kappa/W-1)m,\qquad
 \mathcal B(m)=\tfrac14(\kappa+A_*)m .
\]
In fact \(c_{x,-}=-A_*^2,\ c_{x,+}=-1/4\). The odd width term \(\epsilon[AK+BP]_{2m+1}/P_{2m+1}\) equals \(\epsilon A_*\kappa m/W+O((\epsilon m)^2)\). The even multiplier \(c\) vanishes at \(+1\) for every rate, so only the unperturbed terms \(K+AP\) matter to first order at even degrees.

For the even center, use a formal variable \(u\) for linearization, \(\alpha(u)=\alpha_c+a_0u\). The result is
\[
 \mathcal K(m)=[u]\frac{
 Q_2(\alpha(u),1-mu;A_*+u\mathcal A((m-1)/2),0,\kappa)
       +uQ_{4,+}(m-1)/(2W)}{G(\alpha(u),1-mu)} .
\]
Here \([u]\) extracts the coefficient of degree one. Indeed the two odd input indices have mean size \((m-1)/2\) by symmetry. The weight-four term follows from the first extra pair calculation. This proves the even assertion and shows that \(\mathcal K\) is affine. Formula evaluation at \(m=0\) defines the intercept of this affine expression only.

### Odd center

For \(m\ge1\) the divided linear factor is
\[
 \frac{G(\alpha,z^{2m+1})}{\epsilon m}
   =D\big(\alpha,-1+(m+1)\epsilon/2\big)(1-m\epsilon/2)
     +O((m\epsilon)^2).
\]
Indeed \(z=-1+\epsilon/2+O(\epsilon^2)\) and \(z^{2m+1}=-1+(m+1/2)\epsilon+O((m\epsilon)^2)\). Use the midpoint average of \(G_x\) on the segment between them, with second derivative error bounded by a constant times the squared length. The difference quotient of the arguments is \(\mu(1-(1-\epsilon)^m)/(m\epsilon)=1-m\epsilon/2+O((m\epsilon)^2)\). Taking the midpoint avoids any nonuniform expansion across the canceled divisor.

Write \(o=(m-1)/3\) and \(e=(2m+1)/3\). Set
\[
 \begin{split}
 R_m(u)=Q_3\big(&\alpha(u),-1+(m+1/2)u;\\
 &A_*+u\mathcal A(o), u\mathcal B(e),\kappa+u\mathcal K(e)\big),
 \end{split}
\]
\[
 \gamma m+\gamma_0=
 \frac1W [u]\frac{R_m(u)+uQ_{5,-}(m-1)/(3W)}
 {D(\alpha(u),-1+(m+1)u/2)(1-mu/2)}.
\]
The odd input of a weight-three product has mean size \(o\). An even pair of two odd slots has mean size \(2o+1=e\). This justifies substituting the two distinct means into the affine shifts, including terms with one factor \(B\). The weight-five estimate comes from the first extra pair. Taking logs, the gain from §325 therefore satisfies
\[
 \theta_m=\log \frac{mP_{2m+1}}{W[P^3]_{2m+1}}
         =\epsilon(\gamma m+\gamma_0)+O((\epsilon m)^2).
\]
The log is permissible uniformly by §324. As for \(\mathcal K\), the right side defining \(\gamma m+\gamma_0\) by coefficient extraction is affine, so its values at zero and one determine it.

## Centering the random tree and controlling the fluctuations

In the tree of §325 let \(T_m\) be the sum of subtree sizes and let \(S_m\) be the sum of their squares. The total number of internal vertices is exactly \(m\) by induction. Denote \(M_m=\mathbb E T_m\), and let \(F(x)=\sum_m C_m M_m x^m\). The marginal in §326 and \((2m-1)C_{m-1}=2m C_m\) give
\[
 m C_m M_m=m^2 C_m+\tfrac32\sum_{i<m} C_i M_i .
\]
For \(C(x)=(1-x)^{-1/2}\) this means
\[
 F'=C'+x C''+\tfrac32 F/(1-x),\qquad
 F=(-x/4-\tfrac34\log(1-x))(1-x)^{-3/2}.
\]
Taking coefficients by differentiating the binomial identity in its exponent yields \(M_m=T_m^o\) above. At an outer pair of sizes \(i+j=m-1\) the weights are \(C_i C_j\), already normalized. Its mean \(\mathbb E(M_i+M_j)\) is \([x^{m-1}]2FC=T_m^e\).

For a first ternary split put
\[
 Y=(m+M_i+M_j+M_k-M_m)/m,\qquad
 Z=1-(i^2+j^2+k^2)/m^2 .
\]
Then \(\mathbb E Y=0\) and \(|Y|\le H\) for a fixed \(H\), since \(M_m=(3/2)m\log m+O(m)\), the child fractions sum to \(1-1/m\) and \(-v\log v\) is bounded for \(v\in[0,1]\). Also \(0<Z\le1\). If \(Z<u<1/2\), then the largest child exceeds \((1-u)m\) because \(\sum i^2/m^2\le\max(i/m)\). Thus \(\Pr(Z<u)\le C'u\) by §326, so \(\mathbb E Z\ge c>0\) uniformly by choosing fixed small \(u\).

In particular \(\mathrm{Var}(T_m)\le H^2 m^2/c\) by conditioning on the first split, using independent subtrees and the variance of the conditional mean bounded by \(H^2 m^2\). This follows inductively since the bound on the sum of the expected child variances is at most \(H^2m^2(1-c)/c\). The same argument without centering gives \(\mathbb E S_m\le m^2/c\). The variance bound alone does not suffice for the exponentiation step.

Fix \(x_0=.001\) and let \(R>0\) dominate the constant in the local log error. For some finite \(L\) and both signs,
\[
 \mathbb E\exp\{\pm\gamma\epsilon(T_m-M_m)+R\epsilon^2 S_m\}
 \le\exp(L\epsilon^2m^2),\qquad \epsilon m\le x_0 .
\]
To prove this inductively it suffices to show for \(x=\epsilon m\) that
\[
 \mathbb E\exp(\pm\gamma xY-Lx^2 Z)\le e^{-Rx^2}.
\]
The centering and boundedness give \(\mathbb E e^{\pm\gamma xY}\le 1+A x^2\), with \(A=\tfrac12\gamma^2 H^2 e^{|\gamma|H x_0}\). Subtracting the loss from the \(Z\) term improves this by at least
\(e^{-|\gamma|H x_0} c(1-e^{-Lx^2})\)
by concavity in \(Z\). Pick \(0<x_1<x_0\) such that \((A+R)x_1^2<c e^{-|\gamma|H x_0}/2\), then take \(L\) large enough that \(1-e^{-Lx_1^2}\ge1/2\). Concavity in \(x^2\) gives the desired estimate for \(x\le x_1\) by comparison with \(1-Rx^2\). For \(x_1\le x\le x_0\), split at \(Z=u\). The left side is at most
\(e^{|\gamma|H x_0}(C'u+e^{-Lx_1^2u})\).
Take \(u\) small and then increase \(L\) to make this at most \(e^{-Rx_0^2}\). Conditional independence now proves the exponential bound, including the deterministic initial sizes.

The odd ratio is \(\mathbb E\exp(\sum_h\theta_h)\), summing over internal vertices of size \(h\). The upper bound after subtracting \(\epsilon(\gamma M_m+\gamma_0m)\) from its log follows from the exponential estimate. Jensen's inequality and \(\mathbb E S_m\le m^2/c\) give the lower one. For the even ratio first multiply the two odd ratios for the outer pair. After centering on \(T_m^e\), the additional split variable \((M_i+M_j-T_m^e)/m\) is bounded and mean zero, giving an upper correction \(O(x^2)\) by the same exponential Taylor bound and a lower bound by Jensen. The two odd error terms add to \(O(x^2)\) uniformly. Multiply by \(K_{2m}/(\kappa[P^2]_{2m})\), using its expansion above. This proves both centered estimates.

## Line audit of Theorems 73–75

Line references include blank lines. The audit treats the certified branch enclosures of §§294–295 and the switch recursion of §§313–314 as prior inputs. I matched the relevant formulas in the older programs and the new checks to those inputs.

### Theorem 73 and the normalization

* [Onset98.tex](../paper/Onset98.tex) lines 3–10, 12–17. The odd sheet parts of the switches have factors \(1,k\). The center definition gives \(-2(U+V)\) in positive degrees, hence the required factor two and sign. At fixed rate the norm bounds guarantee \(h_C(\rho)>.38-.07=.31\). For \(1\le j\le12,\ n\ge48\), \(\rho^j b_{n-j}/b_n\le1\) by the one-step ratios, since \(.93(74/71)<1\). For the other terms including \(j=n\), §295 gives \(4n^2(.93)^{n-1}<320\). The resulting lower constant is \(.29399968>.29\). For convergence, the ratios on \(j\le n/2\) are bounded by the binomial asymptotic. On \(j>n/2\) use the exponential \(\rho^{n/2}\) and \(O(n^2)\), with the uniform absolute coefficient sum. The corresponding weighted diagonal term from the analytic part also tends to zero. A nonzero polynomial cannot vanish at infinitely many distinct \(z^n\), proving the strict Hankel assertion with the initial-site measure of §319.
* [center98.py](../computations/center98.py) lines 2–7 reuse the sign of the root already selected by recheck96. The constant, remainder and both tail tests use the same scaled coefficient norm. The integer check on line 7 uses denominator \(10^9\), with \(.00005+10^{-9}=50001/10^9\). Lines 9–11 compute the exact scaled convolution in degrees 1–47, using \(\rho^j\) on the source coefficient of degree \(j\), including the isolated term at \(j=n\). Its negative sign is the required one.
* Onset98 lines 20–26. Expanding \(\beta\mu-r\mu^2=1\) gives the first identity. The numerator of \(\beta-1-r\) after putting it over \(a+s/2\) is \(4sa-s(1+r)\), giving the second. At the nonzero crossing, the derivative of \(\tanh(\lambda/2)\) is strictly below its secant from zero, hence the comparison with the inverse gap follows using \(1-r\mu>0\).

### Theorem 74

* Lines 30–48. The coefficient normalization gives \(P_{2m+1}=\epsilon^m t_{2m+1}\) and \(K_{2m}=\epsilon^{m-1}t_{2m}\), including \(P_1=1\). The cubic inequalities at \(m=0\) reduce to zero on both sides.
* Lines 50–59. Eliminating \(a_n\) adds \(+c\) to \(F_{11}\) and gives \(\eta-c\) on the left. The degree-one identity uses the nonzero first switch coefficient. Since \(\epsilon\le.001\), the odd shift from \(-1\) is at most \(.501\epsilon+m\epsilon\le1.501d\). The extra slack to \(1.51d\) is legitimate. Even powers have the stated bound by Bernoulli.
* Lines 63–70. Each odd factor costs one half power of epsilon, each even factor one full power. After division every surviving excess is integral. Each contraction of a triple leaves another strictly positive index, because it is made only at \(q>p\). This prevents using the current coefficient to prove its own bound. The inequality \(1/.18<8\) is enough. The normalizing \(P^p\) has positive coefficient at the indicated degree by the earlier strict odd signs.
* Lines 72–81. The binomial choices of the two kinds of even slots give the displayed multiplicities. The two omitted tails start at \(q=14\) and 13, with exponents 6 and 5 respectively. The derivative bound follows by the integral for \(S\). Summing the absolute exponential majorant at total width 1.3506 and center 1.12 gives the stated bound under 1000. The \(F_{11}\) correction is accounted for separately.
* Lines 83–88. The even leading weight consists only of two odd inputs. The extra pair in the even width term has coefficient \(\epsilon[BK]_n\) and contracts with cost at most \(.008JH\). Strict width positivity follows from \(c>0\) at the physical \(x<1\), including when the enclosure of the larger box extends across \(x=1\).
* Lines 92–110. The derivative of \(\eta\) with respect to \(k\) is \((S^2-(S')^2)/g^2\), and \(c_x=-4/(2(1+x)+\chi(1-x))^2\). The remaining geometric average including \(\mu\) is at least \((1-\epsilon)^m\ge.999\). In the grouped weight-three terms the coefficients \(F_{11},2F_{02}\) multiply the same center factors, and \(F_{11},2F_{20}\) the same even width factors. Taking their weighted ratios before the interval bound is valid. In particular \([PB]_n>0\) by the already completed even step. The width estimate at the end uses the current cubic inequality after it has been proved. Positive switch coefficients force positive height perturbations by the chord equation with multiplier \(1-rz^n>0\).
* Lines 112–118. At the limiting even point \(c(+1)=0\), so the denominator is \(\eta_+\). At the limiting odd point the geometric factor tends to one. These are limits in the rescaled recursion.
* [critical98.py](../computations/critical98.py) lines 2–23. The Taylor arrays use divided derivatives in the width variable, so only the center factorial remains. The two calls to G capture their own \(k,c,g\) in the lambda. The outer globals are changed only after the original tests finish, and fresh calls compute both limiting functions. Lines 24–39 enumerate exactly the above weights including both parities and the tail exponents. Lines 40–55 first bound the tails, then use the looser .012 and .006 constants for the induction. The base enclosure for \(c\) covers the entire odd box. Lines 56–65 recompute all necessary data in the narrower rate box and check both limiting constants.

### Theorem 75

* Onset98 lines 122–146. The estimates refer to the two different positive scalings of the physical coefficients. Keeping the first contraction factor at its actual value makes the nonlinear remainder \(O(m\epsilon)\). Earlier normalized inputs are averaged against positive weights of the \(P\) slots, with the absolute values of their scalar multipliers bounded. This permits their replacement by the limiting ratios at an error \(O(m\epsilon)\), even for a negative scalar multiplier. Uniform lower bounds on the odd gain permit the log.
* Lines 148–160. The factor \(W_*\) in the recurrence is obtained by differentiating \((1-2W_*x)^{-1/2}\). The multiplicative probability formula follows by induction in size, with local factors deterministic. The marginal normalizing sum is \((2m-1)C_{m-1}\), also equal to \(2mC_m\). The strict threshold for an unbalanced child leaves at most \(um\) candidate indices, each with mass \(O(1/m)\). This is uniform even when \(um<1\).
* Lines 162–168. Since each child is at most \((1-u)m\) on the good event and the sizes sum to \(m-1\), the lower bound on the entropy deficit follows. The choice \(u<1/2\) ensures \(-\log(1-u)<1\). Log convexity and the exact value at zero interpolate the estimate at \(x_0\). Conditional independence and \(si\le sm\) justify the induction. Cauchy–Schwarz supplies the reciprocal lower bound. Convolution of the pair of odd ratios uses a probability distribution and the exact unperturbed sum, so it introduces no extra power of \(m\).

## Theorem 80

* [Joint98.tex](../paper/Joint98.tex) lines 4–11 and [joint98.py](../computations/joint98.py) lines 4–21. The previous low-rate proof and the new cells share the endpoint \(1/4\). The modified successful return in jets97 is unique and the integer returns for incomplete runs are rejected. In positive degrees the width coefficients are \(2(V_j-U_j)\), while those for \(\chi-t\) are \(2(U_j+V_j)\). The constant of the latter is \(\tanh\alpha\). The variable named b in the code means \(\alpha\) for the constant of \(b=\alpha h\).
* Joint98 lines 13–21 and joint98.py lines 22–34. Subtracting the two input scaling powers from the output scaling gives exactly the factor in wt. The derivative recursion never reads the just-created coefficient in the other series since \(i\ge1\). The quotient recurrence for \(S\) omits only the current unknown multiplied by \(h_0=1\). The identity \(bS'=\cosh b-S\) gives the correct linear factor in the last determinant term. Both endpoint terms must be present in the two final products and both are included. The constant \(v_0^2-3\) includes the stationary width square.
* Lines 22–24 and code 35–53. The bisections retain shared endpoints and integer interval bounds. Every success requires positive interval coefficients throughout the cell. In jets97 products absorb the omitted polynomial tail into the constant ball, inverse and square-root use full polynomial residuals, and exponentiation is used only on affine inputs. The inputs with nonpositive epsilon at or beyond criticality have no physical interpretation in this proof. The strictly subcritical part alone uses a positive rescaling and the conclusion is limited to the first 64 coefficients. Theorem 79 is necessary for the statement about a finite first obstruction.
