# Final residuals, terminal accuracy and the angular tests

[Theorem 262](../paper/Checks127.tex) · [Transfer and Fourier check](../computations/transfer128.py) · [Conditional arithmetic transcript](../computations/transfer128.log) · [Scalar replay](../computations/arg128.py) · [Replay transcript](../computations/arg128.log)

## What the actual data establish

[Read the two-stage calculation](Mixed128.md) before using the table. The original 215 incoming upper bounds fail the last mean test. In that row and in all subsequent claims using the stronger mean, use the effective incoming charges on 27 positions after the proved return to the old Fourier centers. All 215 original positions and maxima are preserved. The two raw readers deliberately report the failure on the original records. The stronger lower bound from the measured corrected price is 4.41232 at 261. The alternative cost comparison for 262 at radius 1.102 is a separate conditional target.

## What each claim uses

Theorem 262 passes under its stated assumptions. Its numerical hypothesis is stronger than the final assertions in the individual path program. The 215 position comparisons, measured maxima **and successful executions** are required. A line reading PASS in isolation is insufficient.

Use Sections 655–661, 676–678, 705–706 and 747, including the physical identification, the analytic branch, the certified charts and preconditioner, the selected terminal root, the path and homotopy tubes and correct outward arithmetic. A successful direct proof sweep at the exact proposed position makes the old decimal reconstruction dispensable for the new readings. The following prices are sufficient. Here \(R_i\) and \(F_i\) denote the largest **raw complex modulus** on ordinary rows and the fold at node \(i\). \(T_i\) is an error bound on each physical terminal coordinate at that fixed position. A bar denotes the average over the full 429-node circle.

| Result | Raw tests at every independent node | Terminal and other conditions |
|---|---|---|
| Section 747 through 254 | \(R_i<10^{-1148}, F_i<10^{-1138}\) | \(T_i<10^{-1150}\), the original terminal allowance |
| \(X_{229}<-4.30,\ X_{230}>16.88,\ X_n>24.52\) through 256 from 231 | \(R_i,F_i<10^{-1160}\) | Same terminal allowance and the Section 676 disk |
| \(X_n>26,\ 257\le n\le260\) | \(R_i,F_i<10^{-1171}\) | \(T_i<3\cdot10^{-1172}\), the scalar replay and midpoint model below, and the finite disk estimate below |
| \(X_{261}>.50\) and the finite secant table below | Same peak bounds and \(\overline R<1.68\cdot10^{-1173}\) | Same stronger terminal and finite disk assumptions |

Run from the [computations directory](../computations/README.md) with assertions enabled. The default calculation tests these implications without asserting the raw tests. The version with a directory reads all 215 logs, checks their exact positions, tests the tolerances, and prints the tighter costs using the observed upper bounds. Inspect the mean test outcome separately. Neither calculation generates paths. The terminal program separately evaluates all 215 scalar inputs. Use [reachcheck124.py](../computations/reachcheck124.py) for the inherited enlarged-disk comparisons, [native125.py](../computations/native125.py) for the moving frame and [pilotcheck127.py](../computations/pilotcheck127.py) with the directory as an additional check. The 215 original or repeated path runs require [residual127.py](../computations/residual127.py) with a separate node index per invocation.

~~~text
python -B transfer128.py
python -B transfer128.py circle128
python -B arg128.py
~~~

## Section 747 line review

* **Lines 43–48 in Checks127.tex.** The branch and the position must agree between the terminal calculation, the regular rows and the fold. The position is an exact dyadic proposal. The computation never assumes that it solves the fold. The replacement in [SampleReview127](SampleReview127.md) is still a comparison with the infinite physical jets. The new residual thresholds alone cannot replace it.
* **Lines 50–59.** In [fast122.sweep](../computations/fast122.py) the terminal proof state is reset to the newly evaluated midpoint. The loop computes residuals at \(M-1,\ldots,1\), followed by the fold at zero. The pair norm is the maximum of the two moduli. The last sweep does not update the proposed position. The collecting wrapper in [residual127](../computations/residual127.py) replaces the global function in fast122. The guard and difference checks resolve their own station121 globals. On successful assertions this gives exactly 20,999 ordinary evaluations followed by one fold evaluation. No source is counted at \(M\). The final comparisons in residual127 use \(10^{-1140}\) for both maxima. This suffices for the fold in 262 and does **not** suffice for the ordinary bound. The logged upper endpoints must be checked. The printed interval for each upper endpoint is parsed outward, including its radius. An incoming value of \(10^{-1145}\) illustrates the danger of trusting the last PASS alone.
* **Lines 61–65.** In units \(10^{-1147}\), the terminal allowance becomes \(4\cdot10^{-1150}/10^{-1147}=.004\) in each moving component. The factor four is a frame conversion. The first step means \(M-1\) from \(M\), not a first step taken at the other end. The positive matrix row sums are below two and the source costs at most \(.1(1.087)\), already including the raw second-coordinate normalization. So both new components are below .1167, whereas both old majorants after that step are at least 1.087. Subsequent steps follow by positivity. The older initial number \(4\cdot10^{-20}\) cannot simply be kept in the new units.
* **Lines 65–68.** At the fold the original unit changes to \(10^{-1137}\). The ratio \(10^{-10}\) of the two units remains the same. The ordinary rows pay 3.38, the converted block 1.359 and the fold 3.94 in Section 706. Correct the **right** defect after applying the projected row to the polynomial inverse. The previously available reconstruction allowance \(10^{-1186}\) is negligible even after changing units. The direct transform below uses exact positions. The old tube and segment validations only need weaker pointwise controls than these improved maxima.
* **Lines 70–86.** The independent transform below encloses all four center lower bounds, fixed cost upper bounds and multipliers. It verifies the four lower endpoints even using the rounded entries of the table. With the Section 747 choice of fixed cost the cost alone exceeds 5390 at 255. This is a limitation of that estimate. Section 676 gives a different comparison on the same positions.

## Price the endpoint separately

Use \(J=2450,\ M=21000,\ \rho=6381510/10^{12}\). At fixed position let \(A_j\) be the nonnegative matrix of Section 705. Its \(b_j\) is bounded above by replacing \(E(t)\) with \(1+t/2+t^2/(6(1-t/4))\), using the ratios of the remaining series. The upper matrix takes the cone \(v\ge w\ge0\) into itself. Its first column and its row sums have the larger entry on top. This is enough despite the reversed inequality in the second column.

Start a row \(\ell=(1,0)\) at \(J\), and an accumulator at zero. For \(j=J,\ldots,M-1\) add \(1.087(\ell_1+\ell_2)\) to the accumulator and then set \(\ell\gets\ell A_j\). This is the transpose calculation of the ordinary and endpoint weights. All entries are nonnegative. The accumulator is below 294000 and \(4(\ell_1+\ell_2)<143\). Both components at \(J\) therefore cost at most \(U=294000R_i+143T_i\). In these estimates the factor \(1.086/.9998<1.087\) uses the already normalized inverse in [NativeReview125](NativeReview125.md). The delayed charge is paid on the averaged blocks at a fixed argument.

For the averaged lower derivative \(D\) and the old polynomial inverse \(B\), use \(D^{-1}=B(I+(DB-I))^{-1}\). The defect is below \(2\cdot10^{-42}\). The output polynomial tail and the correction together cost below \(2\cdot10^{-30}\max(3.38R_i,1.359U,F_i)\), using Section 706. Hence the stripped error at the node satisfies

\[
 E_i\le 77000000(3.38)R_i+59120(1.359)U+3.94 F_i+
 2\cdot10^{-30}\max(3.38R_i,1.359U,F_i)
 \le 2.39\cdot10^{10}R_i+1.15\cdot10^7 T_i+4F_i .
\]

This yields stripped upper prices \(1.151\cdot10^{-1143}\) with the original terminal input and the second row of the table, \(2.4\cdot10^{-1161}\) pointwise with the third, and \(4.05\cdot10^{-1163}\) **in the mean** with the last. The homotopy and inverse arguments use the pointwise tests throughout. Only the final linear Fourier functional uses the mean.

## Independent terminal comparison

The basic physical input \(T_i<10^{-1150}\) is the assertion on the full ball in [station121.start](../computations/station121.py), with the substitutions of [grid121.setup](../computations/grid121.py). At degree 2001 there is no omitted terminal part relative to the finite problem. The true selected time is inside the proof ball by the small residual, the local gain and the earlier branch proof. The proof sweep uses the midpoint of the entire terminal evaluation. No step in Theorem 262 requires a terminal accuracy estimate based on the requested number of digits.

The stronger comparison uses a further execution assumption. Replaying the deterministic scalar instructions with identical inputs, precision, versions and elementary arithmetic must give the same scalar midpoints as in each successful run. This is checkable on a run with intermediate data. The five-line logs alone do not certify it. Use the pinned python-flint 0.9.0 and FLINT 3.6.0 model of [MidReview124](MidReview124.md), including the usual correctly rounded midpoint operations for scalar addition and multiplication. The transfer calculation and the first two rows of the table do not require this extra midpoint model.

[The scalar check](../computations/arg128.py) uses the exact mesh, the regenerated parameter model and the solve of [accelerate122.chart](../computations/accelerate122.py) at \(3540+40\) digits. For the real node the real parts are taken at the same 2710-digit stage. The other chart operations determine the coefficient arrays, which are absent from the scalar expression. At 1180 digits the check uses the actual proof-pass source through the last spatial square root, including the twelve midpoint steps and the enlargement \(2\cdot10^{-1160}\) in each relevant component. Its computed normalized argument is \(u\). The proof only uses the midpoint of \(u\) below.

For the midpoint time \(v\), evaluate independently at 1450 digits

\[
 U(v)=\mathrm{expm1}(hv)/h,\qquad
 f(v)=v-M-Y-\sigma(\log U(v)-hv).
\]

Every residual modulus is below \(4\cdot10^{-1177}\). On the square with coordinate radii \(2|f(v)|\) the check finds \(\Re U>19000\) and \(|\sigma/U|<.001\), the derivative bound for the fixed-point map. The disk of twice the residual bound maps into itself, giving the same nearby root by uniqueness. These squares lie inside the old tube and the principal logarithm and inverse square root remain on the selected branch. Enclose the exact argument \(q=U^{-1/2}/.00724\) there. At every node, \(|q|,|\operatorname{mid}u|<.995\) and \(|q-\operatorname{mid}u|<7\cdot10^{-1171}\). The observed maximum is below \(6.799\cdot10^{-1171}\). Using the full radius of \(u\) for the latter number would fail, since a radius can exceed \(7\cdot10^{-1164}\).

For each row write the exact rescaled polynomial as \(\sum_{j=0}^{2001}A_j x^j\). Its coefficient sum at spatial radius .026 is below \(.131/(1-\rho/.003)<.14\) by Section 605. Thus the sum at the terminal scale is below .14, and

\[
 \sum j|A_j|\le .14\max_{j\ge1}j(.00724/.026)^j<.04.
\]

The chart assembly bounds the sum of the differences of the exact coefficients from the input midpoints by \(2\cdot10^{-1190}\), allowing both components. For the Horner midpoint recurrence only sums and products of scalar balls occur. They use the operand midpoints with rounding at the requested precision. See [real addition](https://github.com/flintlib/flint/blob/8d5454b96761fafe4d5a9da76a369a602f500f49/src/arb/add.c), [real multiplication](https://github.com/flintlib/flint/blob/8d5454b96761fafe4d5a9da76a369a602f500f49/src/arb/mul.c) and [complex multiplication](https://github.com/flintlib/flint/blob/8d5454b96761fafe4d5a9da76a369a602f500f49/src/acb/mul.c). Axis cases of multiplication reduce to real products. The slope in the second recurrence is unused here. At 3923 bits an absolute charge \(10^{-1178}\) per sum or product in complex modulus more than covers rounding at modulus below one. Each exact Horner suffix at the argument midpoint has modulus below .14. Starting from the last coefficient, the errors add because \(|\operatorname{mid}u|<1\), and the same bound plus the accumulated error keeps each intermediate below one. All 2001 pairs of operations and the coefficient differences together cost below \(5\cdot10^{-1175}\). Adding \(.04(7\cdot10^{-1171})\) gives the claimed \(3\cdot10^{-1172}\) per terminal coordinate. No similar midpoint assumption on intermediate Newton positions is needed. The residuals are evaluated at the resulting proposals.

## A sufficient disk for the alias price

For the step beyond 256 one can use only a portion of [ReachReview124](ReachReview124.md). Here are the details so that no interpolation between two coefficient tables and no intermediate 951-degree chart is required. The larger disk is for the **finite** scalar function. The comparison with infinity stays on the original moving disks.

In Sections 676–678 take \(\gamma=1.08,\ x=\gamma/4096\). Use the parameter, shift and local derivative checks at 1.102 in [reachcheck124.py](../computations/reachcheck124.py), Part 3.1 of the review. Restriction decreases the coefficient sums and the displacement estimates. Divide the nonconstant coefficient sum by the radius before using the \(.02x\) bound. The ratio is nondecreasing because all terms are nonnegative and start at degree one. The rate bound .00034, \(|\sigma|<1.89\), time displacement below 31.70, shift radius \(2.1/J\) with gain \(4.25/J\), and derivative bounds at .024 still apply. We have \(\pi<t_M<2\pi,\ -\sin t_M>.67\), where \(t_j=(j+32)x/(1-x)\). Section 676 gives \(|s_j|<.02382,\ |s_M|<.0199\) by the same decreasing two-arc envelope. For the surcharge with the smaller \(x\), the checker reevaluates the Section 626 inequality using .00034 and the current argument .0239. Thus

\[
 G=(1+2.4(.0239)^2+1.75x+.05/J)^{M-J}<8.17\cdot10^{14}.
\]

Using the unsplit degree-2001 bound \(.131/(1-x/.003)<.15\), the endpoint change from degree 641 and the normalized residual of the intervening rows in the Section 627 homotopy cost at most

\[
 H=3G\left(.6(.0199/.026)^{642}
       +2(M-J)\,200000(.024/.038)^{642}\right)<4.2\cdot10^{-60}.
\]

The shift allowance on the independent .038 disk keeps both arguments in .040 as in Part 3.1. This bound prevents exit along the homotopy. The converted terminal change at \(J\) is at most
\[
 c=3\left(H+.22(.02382/.040)^{270}
       +.207(x/.007)^{63}/(1-x/.007)\right)<1.3\cdot10^{-59}.
\]
For the omitted rate use \(10^{-86}\) from the .001 disk and the 63-slot remainder at .01. The ordinary product tail of Section 677 is below \(10^{-86}\) as well. With \(v=(\gamma/2)^{230}/(1-\gamma/2)\), pay \(\gamma^{229}\) once as in Section 678, with the following residual vector

\[
 o=1.8\cdot10^{-67}\gamma^{229}+2\cdot10^{-86},\quad
 t=4\cdot10^{-66}\gamma^{229}+10v+c,\quad
 f=4\cdot10^{-66}\gamma^{229}+10^6v+10^{-86}.
\]

The Section 641 defect is below \(10^{-9}\) with \(v\) for the product tail. The step costs \(1.5\cdot10^{10}\max(o,t,f)<10^{-37}\). The same frozen contraction and uniqueness on the overlap give the extension. The projected cap \(77000000o+88000t+4.008f+8\max(o,t,f)\) is below \(6.43\cdot10^{-52}\). We use the weaker \(10^{-51}\).

## Direct Fourier calculation

At \(z_i=\rho\exp(2\pi\mathrm i\,i/429)\) take the exact proposal \(Y_i\). For \(k=n-1\) compute the negative-phase coefficient of \(h(z_i)Y_i/(2z_i)\) with \(h(z)=-\log(1-z)\), using conjugate pairs. Divide by \(\rho^k\) and apply \((-1)^k\) to this term. This includes the held polynomial \(y\). For the latter, the alias slots \(k+429j,\ j\ge1\) after division by \(\rho^k\) cost at most

\[
 4096^{62}\rho^{429}/(1-\rho^{429})<10^{-2004}.
\]

Indeed \(\sum|y_l|4096^{-l}<2\), \(\deg y\le62\) and each coefficient of \(h/(2z)\) is at most \(1/2\). The estimate is charged before multiplication by the normalization \(a_k=(2\pi^2)^k/((k-3)!\,226\cdot227\,b)\). The signed analytic addition precedes normalization. With \(A=2\pi^2\), \(D=226\cdot227\) the scaling is \(X_n=A^{n-1}(-1)^n B_n/((n-4)!D b)\) as in [Window122](../paper/Window122.tex). It preserves the signed coefficient's sign. By [Section 569](../paper/Energy116.tex) the scaled gauge amplitude increases to a limit below .15443108733. Its [order-229 value](../computations/gauge116.log) exceeds .15060864. The critical radius is strictly between .202895118378028313 and .20290 by [the critical calculation](../computations/signs104.py). Thus for every order used here the analytic addition lies between
\[
 \frac{.15060864}{n^{3/2}(.20290)^n}
 \quad\text{and}\quad
 \frac{.15443108733}{n^{3/2}(.202895118378028313)^n}.
\] This direct route avoids reconstructing the held coefficients numerically.

For the original table use the Section 747 costs. For the new comparisons replace the homogeneous exponent \(k+33\) by \(k+5\) as in Section 678 and [JetReview123](JetReview123.md), Part 4.4. The initial tube proof may retain \(k+33\). Even at the diagnostic \(k=261\), \(320-k-33\ge26\), \(1/(1+26/j)\le1-10/j\) at \(j\ge2450\), \(k+1<312\), and \(2(k+1)(1.5\cdot10^{10})/.81<10^{13}\). The substitution smallness bounds are checked at each slot. For \((\gamma,U)=(1.033,10^{-55})\) through 256 or \((1.08,10^{-51})\) thereafter use the price

\[
 a_k4096^k\left[
 \frac{18(k+1)88008}{.81}
 \left(\frac MJ\right)^{k+5}10^9M
 \left(\frac{1.156}{.0259\sqrt M}\right)^{2002}
 +\frac{U}{\gamma^k((\gamma/(4096\rho))^{429}-1)}
 \right]
 +\frac{a_k}{\rho^k}\overline E.
\]

The last term uses \((E_0+2\sum_{i=1}^{214}E_i)/429\). Complex rotations have norm one. At 261 the center exceeds 26.17558 and the first two costs together are below .195. The mean test gives a lower bound above .506. At 262 this particular fixed charge exceeds 67 and the allowed mean charge is also prohibitive. No sign at 262 follows.

### The original terminal allowance already covers the whole sign prefix through 256

With \(R_i,F_i<10^{-1160}\), the direct transform uses \(k=228,\ldots,255\), exactly the physical range of Section 678. The proof requires only that the proposals and residuals correspond to one another, plus the listed analytic and arithmetic premises. The former decimal writer and its reconstruction do not enter. The signed bounds are \(X_{229}<-4.30,\ X_{230}>16.88\) and \(X_n>24.52\) throughout \(231\le n\le256\). In particular the comparison at 248 uses \(k=247\), the denominator \(244!\), the negative sign on the transformed position, the positive analytic addition and the same 429-point alias. Retaining every fixed and nodal charge gives the following outward intervals.

| Order | Strict lower | Strict upper |
|---|---|---|
| 248 | 29.3948986 | 29.3948990 |
| 249 | 29.1057470 | 29.1057473 |
| 250 | 28.8243946 | 28.8243948 |
| 251 | 28.5505749 | 28.5505750 |
| 252 | 28.2840336 | 28.2840338 |
| 253 | 28.0245262 | 28.0245263 |
| 254 | 27.7718194 | 27.7718196 |
| 255 | 27.525 | 27.526 |
| 256 | 24.52 | 30.05 |

## What the physical prefix says about the angular bound

Assume the collar, primitive and identification hypotheses of Sections 754–758. Put \(s=2^{-236}\). The correction \(e^{ks}J_k/s\) is positive and below \(10^{-740}\) here by the Section 758 jump estimate.

**A genuine obstruction.** Even the original four-order implication of 262 already rules out the *unmodeled* \(\mathcal A\le1\) secant hypothesis of Section 754. For \(k=250,251,252\) put \(m=k-1\) and bound \(d_m\) below using \(226\cdot227 X_{m+2}/(m(m-1))-C_m\) and just \(28.54,28.28,27.98\) for the three \(X\)'s. With these lower bounds,

\[
 \left(\sum_{k=250}^{252}\big((250/k)d_{k-1}-10^{-660}\big)^2\right)^{1/2}>1.065.
\]

The actual unmodeled secant has at least this much norm since \((e^{ks}-1)/(ks)\ge1\). The same obstruction applies to **every** common-threshold covering of Section 756 using \(\mathcal A\) with \(P_0=0\). An interior stencil covering 250 with threshold \(\tau\) has \(g(kh)\ge(250/k)g(250h)\ge(250/k)\tau\). Its three coefficients alone cost more than \(1.065\tau\). If instead the exterior stencil covers 250, its multiplier \(f\) is increasing and the jump error divided by \(f(250s)\ge250s>10^{-70}\) is below \(10^{-660}\). Thus its cost also exceeds \(1.065\tau\). This argument does not rule out the separate mean-absolute-value test, an analytic subtraction, or removing newly certified modes.

**Measured modes with subtraction.** Under the mean test above let \(a_k^{(0)}\) be the unmodeled real secant coefficient and \(a_k^{(1)}\) the same coefficient after the explicit geometric model of Section 757, \(M_m=.7354(.95)^{m-247}\) for \(m\ge227\). Apply the exact multiplier \((e^{ks}-1)/(ks)\) to \(d_m-M_m\) and charge the small jump separately. The checker gives

\[
 2.925<\sum_{250}^{259}(a_k^{(0)})^2<2.935,\qquad
 \sum_{250}^{259}(a_k^{(1)})^2<.000265.
\]

Consequently the modeled test of Section 754 would pass with a remaining norm at most .99986 starting at \(k=260\). The remaining norm has not been bounded. Alternatively, the new signs allow starting a fresh sufficient test after the certified prefix. The comparison argument of Section 758 also gives a sharp unmodeled infimum with this prefix fixed. If only monomials of degree at least 260 can be added, the infimum for a failure is \(\sqrt{B_s^2+\sum_{250}^{259}(a_k^{(0)})^2}\), strictly between 1.981 and 1.984. The minimizing order in Section 759 survives the restriction. The first ten terms are fixed and the remaining paid coefficients can again be zeroed up to a finite cutoff. This is a comparison-class statement. The actual stationary solution has additional constraints.
