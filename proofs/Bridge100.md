# A validated bridge for the transition profiles through scaled order three

This extension uses the equations, reconstruction and exact low-degree cancellation of §§352–356 of [Transition99.tex](../paper/Transition99.tex), and the independent uniqueness argument in §§360–362. The file [bridge100.py](../computations/bridge100.py) calls the original triangular solver in [profiles99.py](../computations/profiles99.py) and the scalar enclosure in [drift99.py](../computations/drift99.py). The complete [transcript](../computations/bridge100.log) is reproducible with Python 3.12 and python-flint 0.9.0. The finite computations use outward balls. Analytic tails and contraction are proved here.

**Result.** For \(0<s\le3\) each parity of each of the two limiting observables \(f=t,J\) satisfies
\[
 \Gamma(1+q_i+\rho s)\,s^{1-q_i-\rho s}f_i(s)>.014,
 \qquad q_i=1-i/2.
\]
Thus Theorem 84 gives strict signs of \(t,a,J,-X\) at every \(1\le n\le6/\epsilon\) for all sufficiently close subcritical rates. As in that theorem the neighborhood remains implicit. If an independent tail proof applies from three onward, the two results cover the full positive axis.

## 1. Keep the approximate solution and change the error weight

Take the degree-210 pair \(a^0,t^0\) of §§355–356. The zero enclosures through that degree check consistency. Exact cancellations follow from those sections and the degree-five identity. Evaluate the residual and observable images through 600. Use the complete sup space in §357, with
\[
 L_i(s)=s^{q_i-1+\rho s}(s/3)^{84},\qquad
 (\omega_{0,a},\omega_{0,t},\omega_{1,a},\omega_{1,t})=(.12,.58,.24,1).
\]
The correction radius in the weighted norm is \(10^{-9}\). Keep the four components continuous on \(0<s\le3\). The initial polynomial solutions transform by \(\xi^j\mapsto E_{j/2}\) with the parity of \(j\). The fixed point of subtraction of \(M(x)^{-1}R\) then solves the true equations on this interval. It has the prescribed boundary data and is unique by the grid-free comparison of §361 followed by §362.

Put \(D_j=3^{j/2}/\Gamma(j/2)\) and \(p=j/2\). The proof of §356 on \(|\xi|\le1/4\) still applies, since the input norm on radius .27 is below .60. The elementary bound \(10^5\) applies to the residuals and \(J\), also for independent additive perturbations of the two inputs of modulus at most \(1/4\). All relevant images except the input pair are evaluated by series through degree 600. The tail estimate beginning at \(j=601\) uses \(10^5 4^j\) by Cauchy, with two-step ratio \(96/j\) after including \(D_j\). Each resulting sum is below \(10^{-100}\). The defect
\[
 \sum_{j=211}^{600}D_j\big(|[\xi^j]R_0|+|[\xi^j]R_1|\big)
\]
is below .40. This unweighted bound alone is much too large for the ball.

By convexity of \(\log\Gamma\), \(\psi(1+p)\ge\log p\). Hence
\(\Gamma(1+p+\rho s)\ge\Gamma(1+p)p^{\rho s}\). For \(j\ge211\) with parity \(i\) we obtain
\[
 \frac{E_p(s)}{s^i L_i(s)}
 \le D_j\,3^{-q_i-i}(s/3)^{p-q_i-i-84}p^{-\rho s}
 \le \frac{D_j}{3}\left(\frac{20}{3e\cdot1.88\log(105)}\right)^{20}.
\]
The exponent before simplification is at least 20. The final bound maximizes \(s^{20}e^{-1.88s\log(105)}\) on the whole positive axis. With \(\|s^i M^{-1}\|_\infty<5\) as checked below, the weighted displacement from the defect, including the tail and output weights, is bounded by
\[
 \frac{.41}{3}\frac{5}{.12}
 \left(\frac{20}{3e\cdot1.88\log(105)}\right)^{20}<5.2\cdot10^{-11}.
\]

## 2. Derivative and nonlinear tail

Use the two differentiated columns of §357 exactly as there, replacing the power 104 by 84. The convolution inequality follows from \(\prod y_j^{\rho y_j}\le s^{\rho s}\) for positive summands totaling \(s\), and from the beta integral. The coefficient of analytic degree \(j\) acts on input parity \(k=i\oplus(j\bmod 2)\). The multiplier on the absolute value of an entry of the column preconditioned by \(s^i M^{-1}\) is
\[
 \frac{\omega_{k,c}}{\omega_{i,d}}\,
 s^{q_k+j/2-q_i-i}\frac{\Gamma(84+q_k)}{\Gamma(84+q_k+j/2)}.
\]
The exponent is nonnegative at \(j\ge1\). The 120 cells of length \(1/40\) give \(\|s^i M^{-1}\|_\infty<5\) and every weighted row sum through \(j=168\) below .87. At the odd endpoint use monotonicity of \(s/(1-e^{-s})\).

For any integer \(j\ge0\) and \(y\ge84.5\) the ratio \(\Gamma(y)/\Gamma(y+j/2)\le84^{-j/2}\) by log convexity and the gamma recurrence. Put \(u=4\sqrt{3/84}<1\). Cauchy in the analytic variable and each input perturbation gives coefficient bound \(10^5 4^{j+1}\) for the differentiated residual entry, treating the shift on the product as the scalar \(x\) of modulus at most one. Since \(s^{q_k+j/2-q_i-i}\le \sqrt3\,3^{j/2}\), including both inputs and the inverse costs below
\[
 10^9\frac{u^{169}}{1-u}<.01 .
\]
The constant here covers \(2\cdot 5\cdot4\cdot10^5\sqrt3/.12\).

For \(d\ge2\) perturbation slots define \(B_j=84+q_{i_j}\) and \(Q=\sum B_j\). The same beta integral as in §358, now allowing \(0<s\le3\), gives the bound
\[
 3^{d+j/2}\frac{\prod_\nu\Gamma(B_\nu)}{\Gamma(Q+j/2)}
 \le 3^{d+j/2}\,4^{-83.5(d-1)}84^{-j/2}
\]
for analytic degree \(j\). This estimate includes the odd inverse power when needed. Each beta integral uses \(v(1-v)\le1/4\) and both parameters at least 84.5. Including the choices of input coordinate and parity, the Cauchy estimate of order \(d\), and the derivative on the ball of radius \(r_0=10^{-9}\), the remaining Lipschitz cost is bounded by
\[
 50\cdot10^5\frac{48}{1-u}\sum_{d\ge2}d v^{d-1},
 \qquad v=48r_0\,4^{-83.5}.
\]
Here \(50>5/.12\) and \(48=4\cdot4\cdot3\). The sum is below \(3v\) for \(0<v<.01\). The program verifies a cost below .01, so the map contracts by less than .89 and preserves the ball.

## 3. Signs of the two observables

For the polynomial part of \(t,J\) the Horner test of §359 applied through 600 on 192 closed cells of width \(1/64\) gives lower bounds above .025 after multiplication by \(\Gamma(1+q_i+\rho s)s^{1-q_i-\rho s}\). The omitted analytic sum in these units is bounded by \(5040\cdot10^{-100}\) using \(1.5\le1+q_i+\rho s\le8\). For the center polynomial there is no omitted tail.

To bound the change in \(J\), use its actual first derivatives at the unperturbed low input. On the disk \(|\xi|\le1/4\) we have \(|h|,|\chi-t|\le1.6\). The functions \(\cosh,\sinh,S,S'\) at \(\alpha h\) are bounded by \(e^{1.6}<5\), using the integral for \(S\). In \(J\) write \(v=\chi-t\). Then
\[
 J_a=2hS+\{\alpha(h^2+v^2-4)-2v\}S'+2v\sinh(\alpha h),\qquad
 J_t=-2vS-2(\cosh(\alpha h)-S)/\alpha.
\]
Each derivative has modulus below 100. Thus \(100\cdot4^j\) suffices at analytic degree \(j\). Without an inverse or division by output coordinate weights, the two columns give derivative gain at most \(400/(1-u)\) in units \(L_i\), since \(2\sqrt3\cdot100<400\). The nonlinear Lipschitz bound from Part 2 also applies. The resulting change in \(J\) is below \(2\cdot10^{-6}L_i\). The corresponding estimate for \(t\) is at most \(10^{-9}L_i\).

Multiplying by the normalizing factor costs at most 5040 in units \(L_i\), since \((s/3)^{84}\le1\). The entire loss is below .011. The strict lower bound .014 follows after subtraction. The discrete sign claim uses §362 with the enlarged compact interval. It makes no assertion about orders with \(\epsilon n/2\to\infty\).

