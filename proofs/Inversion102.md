# From the deformed transform to signs

This is the second part of the new proof. Read [Chart102.md](Chart102.md) for the analytic solution on the right and on the upper and lower bands. Write \(h=-\log\mu^2,\ S=nh/2,\ H=\pi/h\), use \(0<h\le10^{-20}\), and remove the scalar unit of the observable \(J\) on both grids. A superscript zero indicates the limiting transform of [Infinity100.md](Infinity100.md). In this note \(F\) denotes either scalar observable and \(Q=F_++(-1)^nF_-\). The variables \(a,t\) of the implicit system are called the inputs.

## 1. Compact continuation without a prescribed fold location

Run [compact102.py](../computations/compact102.py) after the edition 100–101 checks. We use [Contour100.md](Contour100.md) §§1–3 with the same proposals and regular preconditioners. The right seeds are analytic on the required disks with the same component error \(2\cdot10^{-16}\). Indeed \(23\le x\le26,\ |y|\le40\) on the seeds, where the bound in Chart102 gives an input difference below \(1.1\cdot10^{-16}\) including both corrections. For the limiting polynomial at the exact coordinate the seed recurrence, coefficient projection and degree-30 tail use less than \(10^{-17}\) altogether by Contour100. The analytic solution on the band and that on these disks coincide on the right. The identity theorem continues the agreement across the common upper and lower rectangles, starting on the right.

At fixed input polynomials the two residuals differ by less than \(10^{-16}\) on the unit disk. Use Part IV of [Axis-review101.md](Axis-review101.md) with the changes in \(\alpha,\chi,r\) each at most \(2h\), and sharpen the residual constant to \(10^3\). Indeed on inputs of modulus at most 1.36 the unscaled compact formulas use \(|e|,|b|\le22\) and rate derivatives bounded by \(22(1+1.36+2.36)\). For the current row the multiplier of \(b\) is below 2.63, for the delayed row below 4.36 with \(r<.023\). Add the derivative of \(\chi\) and \(|r'|\le.092\). The resulting row sums of rate derivatives are below \(10^3\), including when both rows' contributions at current and delayed arguments are combined within the same equation. This perturbation is added as an **unprojected** error before preconditioning. The code adds \(10^{-12}\) to the preconditioned current derivative error. For precision on this last allocation the coarse \(10^8\) derivative constant of that review would be insufficient with a factor 34. Instead differentiate the residual perturbation on input disks of radius .009 around the proposals of modulus at most 1.35. Its entrywise bound is \(2\cdot10^{-17}/.009\) by the same direct estimate throughout these disks. Hence even two entries times 34 cost less than \(10^{-12}\). Equivalently freeze the parameter perturbation for self-mapping, paying it on the whole input ball, then use the derivative allowance for uniqueness. In particular the delayed gain can stay unchanged. The calibrated \(1000\) second-derivative bound in the regular calculation can be used at the original parameters. For \(J\) the direct \(10^8\) change bound gives \(2\cdot10^{-12}\), also for the subtracted constant.

The original edge checks plus uniqueness on the larger common balls glue all regular disks, as in Axis-review101. The error is below \(5.1\cdot10^{-11}\) per input on all tiles and below \(7\cdot10^{-12}\) on those abutting \(x=2\) from the right. The same error applies to each solution relative to its **common** proposal. Thus for either observable on the vertical segments of height 26 the differences, including subtraction of constants, are bounded by
\[
 3\cdot10^{-9}\quad(x=2),\qquad 2.1\cdot10^{-8}\quad(x=3/2).
\]
Use \(200\) per input pair in max norm as in Axis-review101. All tails of fixed proposals cancel in these differences.

For the delayed disk centered at \(1+233/128\) the input error is below \(4.4\cdot10^{-13}\). In the collar test the code adds \(10^{-16}\) to the delayed data allowance **before** taking its Cauchy derivative, and enlarges current \(\alpha,\chi\) by \(2.1\cdot10^{-20}\) around the limiting enclosures. The center polynomial uses nominal delayed data as before, with the uncertainty in those data absorbed by the slack of Contour100 §3. In particular the derivative with respect to the continuation variable uses the full delayed uncertainty. All strict tests of that section pass. The right anchor at \(117/64\) picks the smaller real root. There is a single real simple fold within the collar, the upper lip gives a positive jump \(B_h=-\Im F_+(x+i0)\) for both observables up to the moving endpoint, and no contour crosses a pole. On the remaining real edges through \(29/16\) the tighter estimates of axis101.cut pass with the enlarged regular errors. The \(J\) test there uses the nominal parameters in the polynomial, so also subtract \(2\cdot10^{-12}\) from its jump bound. The constant is real. We can use
\[
 9\int_{3/2}^{29/16} e^{3(x-3/2)} B_h(x)\,dx >
 \begin{cases}.375 & t,\\ 1.617 & J.\end{cases} \tag{1}
\]
The computed lower bounds before the last allowance exceed .376 and 1.618. This argument only needs the sign beyond that interval. It does not compare the two singular functions at the old fold.

## 2. High-frequency comparison

Take \(x=3/2\) or 2. In this section use the direct \(10^4h\) allowance on the change of the constant-subtracted observable at fixed input, by the formula for \(J\) with input moduli at most .7. For \(26\le v\le60\), the bound on the input polynomials of Chart102 and the two corrections give
\[
 |F_\pm(x+iv)-F^0_\pm(x+iv)|< 5\cdot10^{-14}.
\]
For \(60\le v\le L=10^{17}\), take disks of radius \(.08v\). They stay in the band since \(v_*\), the absolute imaginary part reduced modulo \(2H\), is at least \(.92v\) and the real part is at least \(-.08v\). There \(W\ge20+.64v\) by the exponential formula for \(W\) (here \(hv\le10^{-3}\)). Apply the chart comparison and the input derivative bound 200 for the observable. The parameter error including the subtracted constant can here be bounded by \(10^4 h\), by direct differentiation of the formula for \(J\) on inputs of modulus at most .7. This gives the disk estimate
\[
 |F_\pm-F^0_\pm|\le D(v):=
 2\cdot10^5 h\sqrt v+3\cdot10^{-14}(36/(20+.64v))^{18}.
\]
For \(L\le v\le H\) the same disks still have folded imaginary part at least \(.92v\) even if they cross the half-period. There \(|u|\ge .3v\) by Chart102. The polynomial has zero constant and coefficient sum below .7 on radius .27. The correction \(3E\) costs less than \(1/\sqrt v\), by \(W\ge .1v\) there. Thus \(|F_\pm|\le5000/\sqrt v\) by the derivative estimate and removal of the scalar constant. This last argument for \(F_\pm^0\) continues to infinity.

On the positive vertical ray use the **real part** of the integral of \(e^{ivS} Q\). The endpoint terms at \(H\) in two integrations by parts vanish in the real part after the characters are combined. Indeed the corresponding integrands at \(H\) and \(-H\) coincide including the phase and for first derivatives, by the translation by \(2iH\) and \(e^{2iHS}=(-1)^n\). The two oriented full-band terms cancel. At infinite height the continuum terms vanish. Integrate by parts on the whole tail from 60, splitting only the resulting absolute derivative integral at \(L\). Cauchy's inequalities give the following bound on the difference of the two tails
\[
 2D(60)(S^{-1}+(4.8 S^2)^{-1})
 +\frac4{.08^2 S^2}
 \left(\int_{60}^L D(v)v^{-2}dv+
        10^4\int_L^\infty v^{-5/2}dv\right).
\]
For \(S\ge.001\) this is less than \(3.4\cdot10^{-7}\). Indeed the first integral is at most \(4\cdot10^{-15}/\sqrt{60}+3\cdot10^{-14}(36/58)^{18}/60\). In particular there is no term involving the phase at the artificial breakpoint \(L\).

## 3. Inversion and margins

On \(x=2\) the continuum vertical real integral is \(2\pi e^{-2S}f_i(S)\) by Contour100 §5, with \(i=n\bmod 2\). Its grid counterpart is \(2\pi e^{-2S} [w^n]f(w)\,\tau_h^n/h\) by one-period inversion and folding as in §379. The grid here uses the scale of Chart102. The original integration lines may be moved to 2 because horizontal terms cancel or vanish as above and the fold is to the left of 2.

For \(.001\le S\le3\) the continuum value exceeds \(10^{-6}\) for both parities and both observables. By [Bridge100.md](Bridge100.md) use the lower bound
\[
 .014\,(2\pi)e^{-2S} S^{q_i-1+\rho S}/\Gamma(1+q_i+\rho S).
\]
Split at 1.5 and 2.5. The gamma upper bounds are \(24,720,5040\) by log convexity, using \(\rho<2\). Lower bounds on the power are \(.45,1.5^{2.3},2.5^{4.2}\) since \(\rho>1.88\) and \(S^{2S}\ge e^{-2/e}\) below 1. Using the right endpoint in the exponential gives the assertion. The absolute grid error is below \(6\cdot10^{-7}\) by the tail estimate and \(2(26\cdot3\cdot10^{-9}+34\cdot5\cdot10^{-14})\) on the rest. The small orders are treated in [Startup102.md](Startup102.md).

For \(S\ge3\) use \(c=3/2\), move the plus line around the slit and the minus line without a slit, and divide by \(e^{cS}\). The cut contribution has positive sign by orientation. Keep the **grid cut** from (1), and compare only the vertical real integral with the limiting vertical real integral. The difference is less than \(2\cdot10^{-6}\) uniformly by the same estimates on this line. The continuum vertical part alone has lower bound
\[
 \frac{S b+d-A}{S^2},\qquad
 (b,d,A)=(.130,.212,.88)\quad\text{or}\quad(.562,.905,3.16),
\]
respectively, by Part V of Axis-review101. Both numerators are increasing, and their possibly negative lower values at three may be divided by 9. The grid cut alone is at least \(.375/9\) or \(1.617/9\) by monotonicity of its kernel. Thus even the smaller total margin exceeds .009 before subtracting the comparison error. There is no multiplication of a fixed error by an unbounded \(S^2\) without a compensating increase of the jump bound.

Together these arguments prove strict positivity in every degree. Reconstruction by the hat and chord identities gives the remaining two signs. This does not bound the cost of testing the intermediate parameter interval.
