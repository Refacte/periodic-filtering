# Theorem 230 | Writer, two-component propagation and sensitivity to residuals

[Statement and proof](../paper/Decimal124.tex) · [Writer source audit](MidReview124.md) · [Independent checks](../computations/native125.py) · [Reproducible transcript](../computations/native125.log)

**Finding.** Theorem 230 survives under the specified execution, physical and analytic premises. Under these same hypotheses a componentwise estimate gives \(28.3528<X_{250}<29.2960\). A second refinement gives \(28.4069<X_{250}<29.2419\) and \(-46.220<u_{248}<44.150\). The 251 interval still crosses zero. A new obstruction below shows why. With independent residuals of the permitted sizes in the finite equations, the possible displacement of the scaled 251 coefficient exceeds 4542 in either direction, even with all lower Taylor coefficients fixed. This concerns sensitivity of the finite comparison problem. The actual deterministic arithmetic and physical infinite series impose additional structure.

## Line review of Decimal124.tex

**Lines 4–22.** The accepted writer is [fast122](../computations/fast122.py) with the adjusted [station121](../computations/station121.py) setup prepared by [grid121](../computations/grid121.py). There are 215 independent successful outputs at a common radius, including the real node. The other 214 nodes come by conjugation of the mathematical problem. For each original file the new checker matches [the archived digest](../computations/Timings122.csv), parses the printed center as a rational and repeats the outer size test at 1180 decimal places. The archive cannot itself establish that the prescribed internal arithmetic ran. Retain the successful execution assumption including state, residual, parameter, guard and chart assertions, and the selection and continuation premises of Theorem 221. The dyadic positions are the scalar \(Y\)'s only. Neither the other states nor their unrounded residuals are present in the output. Without the writer assumptions the older interval argument through order 247 is still available.

**Lines 25–31.** The positions used here are proposals. In particular \(q=h(Y-y)/(2z)\) uses the mathematical \(h,z,y\) at that proposal. The coarse writer containment before invoking any sharper midpoint bound already puts both the true proposal value and the computed midpoint within \(1.02\cdot10^{-1106}\) per coordinate of the printed center. The size and nonzero tests have ample slack even after adding that amount. For example, at node zero \(q>2\cdot10^{-80}\), whence \(h(Y-y)=2\rho q>2\cdot10^{-85}\). At all nodes \(|h|>6\cdot10^{-6}\). The independent calculation also checks these inequalities by forward evaluation of the saved candidates.

**Lines 33–40.** The setup first reads the held coefficients at 340 bits and installs 1200 decimal digits before evaluating the trial. Later it uses 240 bits only for the reference states. The final two Newton sweeps use 1176 decimal digits. The proof pass leaves that last position alone, recomputes the terminal state and restores 1180 decimal digits after the final guard. These are respectively 3990, 3910 and 3923 bits at the three relevant stages. A proposal has at most 3910 significant bits, including the case of trailing zeros. The exact held sums at \(2^{-12}\) are below two and, excluding the constant, .00007. The absolute derivative sum at \(10^{-5}\) is below .277. Thus after scaling slot \(i\) by \(4096^{-i}\) the error at the input midpoint is at most \(6\cdot10^{-1200}/(1-.027)\). Add the node term \(.277(2\cdot10^{-1190})\). This also gives the required positive-index scaled bound .0001. Using the readout precision throughout this calculation would lose the stated budget.

**Lines 45–49.** The numerator subtraction is near cancellation. Its final absolute rounding is charged on the small difference after allowing the Horner input error. The bound uses \(\widehat h(\widehat d-d)+(\widehat h-h)d\), where \(d=Y-y\). With \(x=hd,\ v=2z\), the quotient error before division rounding is at most
\[
 (|\widehat x-x|+|q||\widehat v-v|)/|\widehat v|.
\]
It costs less than \(2\cdot10^{-1190}\). The routine named arithmetic in the new checker uses exact rational inequalities for this and the subsequent scalar budgets.

**Lines 51–60.** At the nonreal nodes both denominator components have modulus above \(2\cdot10^{-8}\), so neither coordinate axis dispatch applies. A dyadic complex number has dyadic squared modulus. Here \(4\rho^2\) in lowest terms has a factor five in its denominator, so exact denominator dispatch is excluded by inclusion. The [complex inverse](https://github.com/flintlib/flint/blob/8d5454b96761fafe4d5a9da76a369a602f500f49/src/acb/inv.c#L34-L184) uses the rounded positive sum of squares at \(p+3\), two real floating divisions at \(p\), then the caller multiplies by the numerator. With \(e=10^{-1180}\), the relative charge \((1+e)^2/(1-e/8)-1\) is below \(10e\). This estimate works in modulus, including a zero component. At node zero [real division](https://github.com/flintlib/flint/blob/8d5454b96761fafe4d5a9da76a369a602f500f49/src/arb/div.c#L293-L439) depends on relative accuracy. The real Horner radius induction in Part 5 of [the source audit](MidReview124.md) allows twice the input radius cost and an ulp per elementary operation, including two such allowances per Horner slot. The scaled bound \(10^{-1189}\) closes. The numerator radius is below \(10^{-1191}\) against a midpoint larger than \(10^{-85}\). Both input accuracies exceed 3671 bits since \(4\cdot2^{3672}<10^{1106}\). With the 30 magnitude bits this gives at least 3702 bits here. Even \(5\cdot10^{-80}2^{-3701}<10^{-1190}\). Do not apply the nonreal dispatch argument at zero.

**Lines 62–69.** Adding the zero-centered radius preserves the midpoint. The [formatter](https://github.com/flintlib/flint/blob/8d5454b96761fafe4d5a9da76a369a602f500f49/src/arb/get_str.c#L276-L408) with extra digits avoids the two accuracy-based truncations. The [decimal scaling](https://github.com/flintlib/flint/blob/8d5454b96761fafe4d5a9da76a369a602f500f49/src/arb/get_fmpz_mid_rad_10exp.c#L33-L102) uses an integer shift \(m\). The strict nonintegrality of \(10^{1191}c_s\) for every nonzero printed center coordinate rules out \(m<1192\). This argument is independent of trailing zeros. For the other end retain Part 6 of the source audit, including the successful finite conversion, 64-bit implementation and its coarse bound \(m<2^{60}\). The [power routine](https://github.com/flintlib/flint/blob/8d5454b96761fafe4d5a9da76a369a602f500f49/src/arb/ui_pow_ui.c#L64-L331) has enough precision for the odd part through 1250, by \(5<8\) and \(5^{1250}<2^{3730}\). Beyond this range the relative radius allowance against its midpoint is \(2^{-3728}\). Changing to the exact power and including one product rounding costs less than \(2^{-3726}\). The integer truncation and final decimal rounding fit the stated allowance. As a diagnostic I also printed padded synthetic inputs on both sides of every nonzero center, 858 tests in total. Each pair brackets the original output. The proof does not assume empirical monotonicity or a particular cache history.

**Lines 71–80.** I reversed the direction of the recovery test. Starting from [the proposed positions](../computations/positions124.csv), direct powers of the mathematical node and the exact dyadic coefficients at 1360 decimal digits give \(|q-c|<10^{-1190}\) at every proposal. Each nonzero saved coordinate has the form \(n2^a\), \(2^{3909}<|n|<2^{3910}\), \(2^a>1.39\cdot10^{-1185}\). Even toward the lower power of two the first possible different 3910-bit value is at least one full step away. Hence a writer error of just \(10^{-1186}\) per coordinate would already imply uniqueness, since
\[
 \frac{2(6.4\cdot10^{-6})}{6\cdot10^{-6}}
 (1.42\cdot10^{-1186}+10^{-1190})<1.39\cdot10^{-1185}.
\]
This uses the exact real-axis constraint for the one zero coordinate. The old \(10^{-1189}\) bound more than suffices. An outward radius alone does not suffice.

**Lines 85–97.** Recompute the two midpoints of the lower row of \(P\) after retaining all 230 slots at 340 bits, before reducing to shorter series. This removes a possible dependence on how a series exponential is implemented at different lengths. The output agrees with the independent constant pass using [larger119](../computations/larger119.py). The conversion at .024 is below 1.361197. The first two preconditioner coefficients in the variable \(\epsilon/2^{-11}\) cost below 2.86 and .01 at each of the 2449 rows. Here the scale of the first held state coefficient is \(2^{18-11}=128\), whereas the rate uses \(2^{16-11}=32\). At \(t=2048\rho\) the old bounds \(50+3000t<90\) and \(58733+88000t<60000\) follow. The terminal constant is the 1-norm of the two entries of the stripped row, between 58732 and 58733.

**Lines 98–114.** Write the averaged Jacobian as \(D\) and the evaluated polynomial inverse as \(B\). Section 641 bounds \(E=DB-I\), so \(D^{-1}=B(I+E)^{-1}\). This order of factors is essential. Apply the stripped output to \(B\) first. Multiplication by the full \(h_e/2\) leaves a tail beyond degree 229 whose cost is at most \(1.4\cdot10^{10}2^{-229}\) per unit input. The projected row is bounded by \(77000000+60000+4.008\), leaving room for that tail inside \(78000000\). Thus the additional Neumann cost is \(78000000/(10^9-1)\). In the old calculation the debit \(2\cdot10^{-1121}\) fits, including both coordinates. With direct candidate evaluation it is unnecessary. With printed centers one can instead allow \(2\cdot10^{-1189}\) from Section 691. Rotation preserves complex modulus, so pay the nodal charge once in the mean. In the new direct real transform the conjugate pairs use the negative phase, the held term is \(\sum_{\ell}y_\ell/(2(n-\ell))\), and \(k=n-1\). Interval phases are used directly. The alias and cutoff costs both still need \(4096^k\), while the nodal cost uses \(\rho^{-k}\).

**Lines 115–120.** Signs through 250 combined with the strict failure at 229 give the stated alternative. If permanence fails, a nonpositive signed coefficient has index at least 251. This leaves 252 as the earliest possible later onset. The bounds on \(X_{249}\), \(X_{250}\) and all four increments are independently recovered below. No extrapolation to 251 is justified.

## An improved charge on the same path data

Write \(a=\rho=6381510/10^{12}\), \(J=2450\), \(M=21000\). Work first at a **fixed proposed position**. The previous continuation proves that the two paths lie in the \(10^{-11}\) moving-frame tube about the 641 chart. The segment between them is in the same tube. Its physical discrepancy from that chart is at most \(3\cdot10^{-11}\). With the notation of [Section 626](../paper/Descent120.tex) and [Part 2 of the transfer review](TailReview120.md) set
\[
 x=.02a+4\cdot10^{-11},\quad h_0=.013a+.0001/J,\quad
 y_0=x+2.23h_0,\quad d=1.24a.
\]
The improved current-state bound \(x\) uses the old .02 mesh slope through spatial degree 269. The discarded terms from degree 270 and the zero-mesh degrees 61 through 269 cost together at most
\[
 \frac{.207}{1-a/.007}(.024/.040)^{270}+(.024/.23)^{61}<10^{-40}.
\]
The delayed argument change costs at most \(h_0\), so the critical derivative bound 2.23 gives the delayed-state bound \(y_0\). This keeps the original independent spatial radius .024 for the chart comparisons.

Use \(Q,V\) for the current and delayed blocks, each averaged over the same segment. The common argument, frame and rate permit the cancellation of Section 626 under this averaging. With \(T=Q^{-1}V\), \(T_c=Q_c^{-1}V_c\), and \(L_\alpha\) from that section, the same estimates now give
\[
 \|Q_c^{-1}(Q-Q_c)\|\le1.1(20.9d+22.5x)<.0002,
\quad
 \|T-T_c\|
 \le\frac{.48d+1.1(L_\alpha+22.5\cdot1.002x+4.6y_0+1.4h_0)}{.99}
 <\delta=9.4\cdot10^{-6}.
\]
The coarser denominator .99 remains valid.

Let \(b_j=((j-32)(2-E((j+32)a/(1-a))))^{-1}\), \(E(t)=(e^t-1)/t\). By [Section 655](../paper/Lift122.tex), \(|s_j|^2\le b_j<.0205^2\). The stronger entrywise majorant at \(s=s_j\) is
\[
 |T_c(s)|\le
 \begin{pmatrix}1+1.526|s|^2 & .722|s|^2\\ .0035&.023\end{pmatrix}.
\]
Indeed [the critical calculation](../computations/infinity100.py) gives \(T_c=H/H_0\) and \(Q_c^{-1}=\operatorname{adj}(Q_c)/H_0\). Use the first 32 coefficients of each entry and add \(10^{16}(5\cdot.0205)^{32}/(1-5\cdot.0205)\). The bounds \(1.2,2.5\) for these two matrices on .2 from [the analytic comparison](Infinity100.md) are more than sufficient. In the first row subtract the constant \((1,0)\) and divide the remaining absolute sums, including the tail, by \(.0205^2\). The linear terms vanish exactly by construction of the moving frame. Interval containment of zero is only a consistency check. The same calculation, retaining the sign of the real quadratic coefficient, gives
\[
 (T_c(s))_{11}\ge 1+1.474s^2\qquad (s\ \text{real},\ |s|\le .0205).
\]

In units \(10^{-1130}\), start \(v_M=w_M=4\cdot10^{-20}\) and for \(j=M-1,\ldots,J\) use
\[
 \binom{v_j}{w_j}=
 \begin{pmatrix}
 1+1.526b_j+\delta&.722b_j+\delta\\
 .0035+\delta&.023+\delta
 \end{pmatrix}
 \binom{v_{j+1}}{w_{j+1}}+c\binom11 .
\]
Each entrywise error is at most the matrix norm error. The sign on the delayed block does not affect this upper bound. The terminal error is converted once at \(M\). The current inverse acts only on each new source. For \(c=1.11^2\) as in Section 687, the recursion gives \(v_J<334000,\ w_J<1200\). The constant-frame conversion costs below 1.362. Thus take \(d_J=1.362(334000)10^{-1130}\), \(d_O=43\cdot10^{-1130}\) from \(3+3000t<43\), \(d_F=10^{-1120}\). Their maximum is \(d_F\). Substitution in Section 692 gives
\[
 77000000d_O+60000d_J+4.008d_F+.08d_F+2\cdot10^{-1189}
 <7.15\cdot10^{-1120}.
\]
This is the first improved complex charge.

### A second refinement

* Put \(D_\alpha=\operatorname{diag}(1,\alpha^{-2})\), allowing either sign of its second column for norm calculations. The two row sums of \(|Q_c^{-1}|\operatorname{diag}(1,1.11)\) are below 1.086 and .551 by the same 32-coefficient calculation. Therefore the normalized raw source after the current inverse costs at most \(1.086/.9998<1.087\). With \(c=1.087\) the recursion gives \(v_J<294000,\ w_J<1100\). At .0205 the conversion costs below 1.359.
* The ordinary polynomial cost is at most \(2.86+.01t+3000t^2<3.38\). For the projected terminal row the coefficient sum includes its constant. Subtract the latter before pricing the positive orders, giving \(58733+t(88000-58732)<59120\). At zero the stripped projected fold row has norm in \((3.938,3.939)\). This follows from the first row of \(I_0\) in the verified constant pass, divided by two. Hence its cost is at most \(3.939+t(4.008-3.938)<3.94\).
* The true lower solution satisfies \(\|z_*\|<5\cdot10^{-69}\) by Section 656. The coarse \(1.5\cdot10^{10}d_F\) error already proved places the entire segment within \(6\cdot10^{-69}\) of the trial. Substitution for \(\tau\) in Section 641 now gives \(\|DB-I\|<2\cdot10^{-42}\). The projected-row tail and inverse correction together cost below \(10^{-30}\) per unit input. This also holds at mesh zero for the true derivative alone.
* Thus in units of \(10^{-1120}\) the overall charge is bounded by
\[
 (77000000\cdot3.38+59120\cdot1.359\cdot294000)10^{-10}
 +3.94+2\cdot10^{-30}<6.33.
\]
The second \(10^{-30}\) more than covers the optional printed-center error.

The independent transform of the recovered mathematical candidates gives the following outward intervals. Here \(Z_m=\phi_m d_m\) and \(u_m=Z_m-Z_{m-2}\).

| Quantity | Charge \(7.15\cdot10^{-1120}\) | Charge \(6.33\cdot10^{-1120}\) |
|---|---|---|
| \(X_{249}\) | \((29.10570,29.10579)\) | \((29.10571,29.10579)\) |
| \(X_{250}\) | \((28.3528,29.2960)\) | \((28.4069,29.2419)\) |
| \(d_{247}\) | \((.73536,.73543)\) | \((.73536,.73543)\) |
| \(d_{248}\) | \((.30388,1.09375)\) | \((.34917,1.04845)\) |
| \(Z_{247}\) | \((90.8171,90.8255)\) | \((90.8171,90.8255)\) |
| \(Z_{248}\) | \((39.2714,141.3464)\) | \((45.1246,135.4932)\) |
| \(u_{245},u_{246},u_{247}\) | each in \((-2,0)\) | each in \((-2,0)\) |
| \(u_{248}\) | \((-52.073,50.004)\) | \((-46.220,44.150)\) |

**Consequence for the open sign test.** Using just the first column at 247 and 248, repeat the two walks of Section 689 beginning with differences at 249. At the lower endpoints \(90.8171,39.2714\), the least supremum margins exceed \(454.7515,464.4254\), respectively. The least square-norm margins exceed \(1665.3768,1694.7995\). For each parity the minima for these conservative endpoints occur at 18 and 9 steps, respectively. The check compares all \(m<600\), then uses \(C_m>.99\) and the increasing \(.99\phi_m/m\) as in Section 689. Thus either a uniform bound \(u_m\ge-454.75\) or a negative-part square norm at most 1665 on the remaining range is sufficient. One may restrict the test to indices before an independently verified remote sign bound. These are sufficient targets. No physical intermediate bound is assumed proven here.

## A lower bound on what independent residuals allow

**Proposition.** Consider the finite equations of Sections 638 and 655. At the actual radius \(\rho\), allow arbitrary analytic additive perturbations of the two *raw* regular equations at each site \(J\le j<M\) of magnitude below \(10^{-1130}\) per component, and of the first raw fold equation of magnitude below \(10^{-1120}\). Keep the initialization at \(M\), the lower regular equations and the second fold equation unchanged. For either \(k=249\) or \(250\), there are two such perturbations with opposite displacements of the order-\(k\) Taylor coefficient of \(h_e(Y-y)/2\), each exceeding
\[
 5.50\cdot10^{-1120}\rho^{-k}
\]
in absolute value. Every lower coefficient agrees. They preserve reality and give holomorphic finite solutions on the small disk. In the fixed signed readout normalization for \(n=k+1\), keeping the other contributions fixed, the respective shifts exceed .362 and 4542. In the corresponding increments \(u_{248}\) and \(u_{249}\) they exceed 39 and 510000.

**Proof.** Multiply constant real signs at the selected rows by .99999 times the corresponding allowance times \((z/\rho)^k\), with \(z\) the mesh parameter. On \(|z|\le2^{-12}\) the multiplier before .99999 costs below \(10^{396}\). Each perturbed upper row in normalized coordinates therefore costs below \(10^{-733}\). For each fixed position the second continuation of Section 627 applies unchanged, now with zero terminal discrepancy. Its physical bound is \(3G(4+2(M-J))10^{-733}<6\cdot10^{-718}\). This applies jointly for all positions in the trial ball with radius .001, since their modulus remains below three. Thus the lower equations of Section 639 change by less than \(10^{-723}+3(6\cdot10^{-718})\) in maximum norm, including the direct fold forcing. On the inner half-ball the derivative change is bounded by \(2/.001\) times this amount by Cauchy. The contraction and existence bounds of Section 641 still hold with ample slack, for example with contraction factor \(10^{-8}\). Conjugation and uniqueness preserve real coefficients.

The existence argument is uniform, but the displacement formula needs only the constant Jacobian. By recursive uniqueness, all jets below \(k\) coincide and the difference at \(k\) is exactly the inverse at the unperturbed constant solution applied to the new degree-\(k\) data. This step has no nonlinear remainder. Freeze the position when transporting the upper forces. Position dependence is included afterwards in the lower inverse, by the elimination of Section 656. At zero \(h_e=1\).

Let \(r_F\) be the stripped inverse response to the first fold equation alone and \(R_J\) its row on the two terminal components in the constant frame. Up to an irrelevant common sign the computed fold component is \(I_{0,11}/2\), with \(|I_{0,11}|>7.8764\). The projected terminal row has first magnitude between 58167 and 58168 and second below 566. The constant calculation uses the full degree-229 time solve of [larger119](../computations/larger119.py), projecting to degree zero **after** constructing the frame and terminal derivative. By the preceding inverse defect estimate these rows differ from their true counterparts by less than \(10^{-30}\) in 1-norm. In particular \(|r_F|>3.938\).

Change the terminal row to moving coordinates, \(R_J P^{-1}P(s_J)=(a_J,b_J')\). The certificate gives
\[
 \begin{split}
 P^{-1}P_0&=\begin{pmatrix}g_{11}&g_{12}\\g_{21}&g_{22}\end{pmatrix},
 \qquad 1.3456<g_{11}<1.347,\quad |g_{22}|<1.001,
 \quad |g_{12}|,|g_{21}|<10^{-90},\\
 |P^{-1}P_1|&\le
 \begin{pmatrix}.148&.502\\10^{-90}&10^{-90}\end{pmatrix}.
 \end{split}
\]
Hence \(|a_J|\ge78000,\ |b_J'|/|a_J|\le.016\). The sign and the precise \(s_J\) are immaterial.

At zero mesh \(s_j\) is real with \(1/(j+32)\le s_j^2\le1/(j-32)\). The delayed shift is exactly the critical shift. The physical differences from the two critical polynomials are each bounded by \(4\cdot10^{-11}\). No varying-rate or shift term remains. Consequently \(\|Q_c^{-1}\Delta Q\|<10^{-9}\), and
\[
 \|T-T_c\|<3\cdot10^{-9},\qquad
 \|Q^{-1}D_\alpha-Q_c^{-1}D_\alpha\|<3\cdot10^{-9}.
\]
For the first use \(1.1(4.6+22.5\cdot1.002)(4\cdot10^{-11})/(1-10^{-9})\), for the second use \(1.086\cdot10^{-9}/(1-10^{-9})\). The 1-norm of the first row of \(Q^{-1}D_\alpha\) exceeds 1.02 and that of the second is below .56. For the lower bound subtract the positive-degree absolute sums of each entry of \(Q_c^{-1}\) from its constant magnitude, using \(1/\alpha_c^2>1/.958^2\) in the second column. This gives more than 1.021 before perturbation.

For exact row \((a_j,b_j')\) the delayed propagation is multiplication on the right by \(-T_j\), and the local raw response is \((a_j,b_j')Q_j^{-1}D_\alpha\), with signs of residual conventions harmless. Maintain a lower bound \(A_j\le|a_j|\) and upper bound \(\beta_j\ge|b_j'|/|a_j|\). Start at \(A_J=78000,\ \beta_J=.016\) and set
\[
 g_j=1+\frac{1.474}{j+32}-3\cdot10^{-9}-.003501\beta_j,\quad
 A_{j+1}=A_jg_j,\quad
 \beta_{j+1}=
 \frac{.722/(j-32)+3\cdot10^{-9}+.02301\beta_j}{g_j}.
\]
The reverse triangle inequality on the first coordinate and the direct triangle inequality on the second give precisely these bounds. All \(g_j>1\) and every subsequent \(\beta_j<.001\). Hence the sum of 1-norms of the upper response rows is at least
\[
 L=\sum_{j=J}^{M-1} A_j(1.02-.56\beta_j)>1.56261\cdot10^{10}.
\]
The rows are real. Choose each forcing sign to give the same sign of output, then reverse every forcing to reverse the shift. The total lower bound in units \(10^{-1120}\rho^{-k}\) is \(.99999(3.938+10^{-10}L)>5.50\).

For \(n=k+1\), multiply by \((2\pi^2)^k/((n-4)!\,226\cdot227\,b)\) with the established enclosure of the normalizing \(b\). To pass to \(u_m\), \(m=n-2\), multiply further by \(\phi_m226\cdot227/(m(m-1))\). The previous term of the difference is unchanged. This proves the bounds. In fact the first fold term alone already supplies over \(3.93\cdot10^{-1120}\rho^{-k}\).

**Scope.** The two perturbations are witnesses for sensitivity under independent residual allowances. They yield a lower bound on the radius of any interval covering this comparison class. They are not two executions producing the archived proposals, and the perturbed equations are not the physical equations. Thus no failure of the physical signs follows. The obstruction survives exact lower jets and smooth perturbations. Further progress by this numerical route needs more accurate residual information or a proved restriction on the possible errors of the particular algorithm. In particular, dividing a worst-case error by the square root of the number of nodes has no such justification.

## Recheck

Run from the [computations directory](../computations/README.md) with assertions enabled, using Python 3.12, python-flint 0.9.0 and FLINT 3.6.0.

    python -B native125.py

The checker uses direct powers and conjugate sample pairs, and obtains the common analytic coefficients and critical chart from existing verified inputs. It also reuses the constant recursion of the older full transfer calculation after preparing its terminal data. It does not rerun the 215 original paths, certify the historical binary, or formalize this proof in Lean.
