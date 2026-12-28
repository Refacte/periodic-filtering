# Line review of the four norm and contour results

The references below are to the unchanged line numbers of [Further115.tex](Further115.tex). Statements 145–147 pass this review. Theorem 148 passes with one important clarification about the two points where the cuts reach the outer circle. A weak reading that requires only separate boundary traces admits a counterexample. The inherited small collar in Sections 541 and 548–549 has the stronger regularity needed here. A larger proposed collar needs its own proof.

For Theorems 145 and 146 I take the leading endpoint data in [endpoint111.log](../computations/endpoint111.log) and the leading expansion of Section 540 as inputs. For 147 and 148 the relevant exact Taylor data and bounds from Theorem 144 are additional inputs. This review audits their use. The proof of the physical jet computation is separate.

## 145. Sharp closed ball

**Lines 93–102.** Use \(m=n-2,\ k=n-1,\ w_n=A^k/m!,\ x_n=(-1)^n B_n,\ b=L-K>0\). The double sign in the derivative of \(-B_\epsilon(-Az)\) gives \(-(-1)^k=(-1)^n\). Differentiation changes the factorial \(k!\) to \(m!\). Thus \(d_m=w_n x_n-c_n\) for each retained mode. The projection away from degrees at most 226 first retains \(m=227\), hence \(n=229\). The coefficient \(c_n\) includes the *exact* leading correction \(\Delta_n\) of Section 558. An arbitrarily small constant mismatch on one parity would destroy the \(H^2\) premise. With the correction the error is \(O(1/m)\), hence square summable. The quotient norm is precisely the square sum over retained coefficients with the normalized angular measure. The positive diagonal is bounded because \(W\ge1\) and \(S_k\) is bounded.

**Lines 105–115 and [norm115.py](../computations/norm115.py), lines 14–108.** The two arctangent counts give lower and upper bounds in the correct order. For \(j\ge1\) the exponent of \(\pi\) is \(2j-1>0\). Each decimal is read as a rational constant, with consecutive indices verified. The leading normalized value equals 1 on odd \(n\) and \(1+2K/b\) on even \(n\). The floor definition uses the upper endpoint of \(b\) and both parities for each \(j\). The upper bound \(c_{n,j}<1.001a_j\) and constant bound \(1+2K/b<1.001\) give
\[
 W(m)\le v_n+H_n<1.001W(m),\quad
 H_n=w_nG_n/b,\qquad a_1=577.
\]
The product \(k(k-1)\) is the falling power used by the second derivative in the last radial dilation. The powers of .01 and the shifted index \(k=m-227\) in this paragraph are exactly the ones in the checker. The letter \(k\) in Section 564 returns to \(n-1\).

**Line 116 and norm115.py, lines 111–173.** The floor at scale \(10^{14}\) encloses signed rational data by flooring toward negative infinity. The square-root enclosure follows from \(i^2\le 10^{28}x<(i+1)^2\) with \(i=\lfloor\sqrt{\lfloor10^{28}x\rfloor}\rfloor\). The checked lower and upper values of \(v_n\) use opposite geometric enclosures. At 229 negate and interchange the endpoints before multiplying by the positive filter. The loop includes order 243. Moving the last one-term geometric estimate back to 243 would be incorrect, as the reversed inequality at that order in line 150 confirms.

For \(n\ge244\), the ratio of consecutive reciprocal falling powers is \((m+1-j)/(m+1)\ge(n-34)/(n-1)\). Consequently
\[
 (H_{n+1}/W(m+1))/(H_n/W(m))<
                  A/(R(n-34))<1/2.
\]
With \(y=H_n/W(m)\), the same strict ratio bound applies to \(y/(1-y)\) after establishing \(y<1\) at the initial index. At 244 the shifted index is 15. The test there gives \(y/(1-y)<.1\,2^{-15}\). Thus the lower bound \(t_m v_n\ge (1+S_k)(1-y)>1\) holds on the whole tail. The upper product is at most \(1.001(1+S_{15})<1.003\), since the polynomial times \(100^{-k}\) and the two other terms decrease from 15. For the identity filter, \(mH_n<1\) from 240 by the initial test and the ratio \(H_{n+1}/H_n<.43\). Already \(1+577/m-H_n>1\). The supplementary sensitivity table uses separate positive square sums and the geometric tail factor \(4/3\), with all retained weights at most one. Those bounds apply to the specified geometric direction.

**Line 118.** The closed budget implies \(t_m|d_m|\le b<t_m|c_n|\) in each mode. This gives \(x_{229}<0\) and \(x_n>0\) thereafter. The strict coordinate gap is essential for using a closed ball. The sequence of one-mode counterexamples in the sharpness proof uses odd \(n\) going to infinity, where \(c_n/b\to1\) and \(t_m\to1\). A vanishing coefficient at a large index defeats permanent strict positivity. At 229 alone a zero would still permit onset at 230. The sharpness statement allows arbitrary residuals in the norm space, without assuming the nonlinear recurrence.

## 146. Complete nonlinear test

**Lines 123–136.** Since \(c_n>b\) for \(n\ge230\), \(y_n-1=d_{n-2}/c_n\) is square summable. The identity \(q(y)=1-2y/(1+y^2)\) gives \(0\le q\le2\), with \(q<1\) precisely for \(y>0\). For fixed \(p\ge1\) one has \(q^{2p}\le 2^{2p-1}(y-1)^2\) for arbitrary real \(y\). The power sum is therefore finite even on the failing side. When every \(y_n>0\), the summable majorant \((y_n-1)^2\) works simultaneously for all \(p\). The reverse implication follows by testing individual summands against 1. A zero at \(n\ge230\) contributes exactly one, while a negative term contributes more. The separate condition \(x_{229}\le0\) excludes every earlier permanent index, including in the zero case.

The [Lean implementation](../lean/Onset115.lean), lines 10–64, uses \(2(p+1)\) with \(p\) starting from zero. Requiring summability in the existential statement avoids treating a divergent Lean tsum as zero. Lines 66–100 formalize the exact cutoff including a possible zero at 229. The weighted positivity and square-summability assumptions remain physical inputs.

**Lines 138–144 and [collar115.py](../computations/collar115.py), lines 8–15.** The weighted bound of Section 541 controls the undifferentiated coefficient with a denominator \(k^2\). Multiplying by \(k\) gives the displayed \(1/k\). With \(\delta=2^{-235}\), \(64/\delta^2=2^{476}\), and \(T=Y\), the error is below \(33Y/k\) at the inherited scale. For \(j\ge1\), the successive ratio of \((m+1)/(m)_j\) is
\[
                     (m+2)(m+1-j)/(m+1)^2<1.
\]
On each parity use this twice, keeping its numerator fixed. The geometric correction after multiplying by \(m+1\) decreases by line 14 of the checker. The two starting orders 236 and 237 suffice. Dividing the combined bound by \(c_n>b\) gives \(|y_n-1|\le34Y/(bk)\). The tail estimate follows from \(q^{2p}\le|y-1|^{4p}\) and the decreasing integral test starting at \(M-1\). This proves a finite truncation statement for strict success, with no claim that the cutoff is feasible or that equality at 229 can be decided numerically.

## 147. Differentiation and the moving amplitude

**Lines 149–164.** The exact numerators are used through \(j=2\) inclusive. With this convention the unscaled residual is \(O(m^{-3})\), and multiplication by \(s_n\) produces \(O(m^{-1})\), sufficient for the square sum. A nonzero fixed error in the \(j=2\) numerator would instead leave a nonzero limiting error on its parity. On differentiating twice the retained degrees start at 225. The geometric normalization is \(g_n=w_nR^{-n}n^{-3/2}/b\) with no factor .0485. Since \(Y_n=s_n(w_nx_n/b-U_n)\), the residual is \(Y+CZ\) with a plus sign. At 229 and 230 the factors are \(1,228/226\).

**Lines 167–172 and [second115.py](../computations/second115.py), lines 12–58.** The numerical bounds on the first two normalized numerators cover both parities. Lines 21–24 use fixed decimal data for every \(j\ge3\). The code uses \(J=34\) for the stated result. Its \(J=11\) sensitivity case still uses the fixed terms for \(3\le j\le10\), so the separate checks in collar115.py are needed for the exact eleven-term version in Section 568. All \(g_n\) are positive, and the endpoint tests of the interval \(I\) therefore control the signs at the two active orders and the minimum of every later positive affine margin.

From 240, \(mCg_n<1\) at the maximal amplitude and then by the ratio. Multiply by \(m(m-1)\), retain the constant and the next four positive terms and charge the subtraction against the linear term. The resulting two pairs have products strictly larger than \(13\cdot10^9\) and \(576\cdot56\cdot10^6\), since their extra ratios are \(m(m-1)/((m-2)(m-3))\) and \((m-1)/(m-2)\). The independent second term contributes \(206000\). This gives a bound above \(790000>15.3\cdot227\cdot226\). The orders 231–239 are covered explicitly. The two affine margins intersect inside the interval, their common value is below 14.42, and both are above 14.40 at .055361. The upper interval formula in line 55 uses a positive numerator at the intersection, guaranteed by the positive overlapping margins and the interval containing the intersection.

**Lines 172–174 and second115.py, lines 60–72.** On either half the squared norm minus the squared active affine margin has positive quadratic coefficient, since one coordinate has been removed from the strictly positive sum \(\|Z\|^2\). A vertex at or outside an endpoint is handled by projection onto the closed half-interval, retaining the intersection in both. Equality at zero does not pass the strict test. The last ratio bound is \(Z_{n+1}/Z_n<A/(R(n-3))<1/2\), with the tail sum starting at 243. The two scalar minimizations still require \(\|Y\|^2\) and \(\langle Y,Z\rangle\). A large comparison radius alone cannot decide the sign.

## 148. Jump estimate, contour deformation and a boundary qualification

**Lines 179–187.** For the exact \(j=0,\ldots,10\) terms, Section 540 and differentiation give the coefficient \(w_n x_n-c_n^*\) at \(m=n-2\). The added geometric series is entire by the factorial denominator. All low polynomial changes are harmless both for the jumps and for the outer distance. Near a branch point, in the coordinate \(v=1\mp z\), the logarithmic remainder before differentiation is \(v^{11}A(v)\log v\) for analytic \(A\), plus an analytic part. Differentiation gives a log multiplier vanishing to order ten and an analytic contribution. It follows that the jump is \(O(u^{10})\) and the little connector integral vanishes at each inner endpoint.

**Required interpretation of line 182.** Require holomorphy on the open slit region, continuous extension from the respective sides to compact regular arcs of the contour, and boundedness on the *interior* of each side near the outer junctions \(\pm\rho\). The latter can be replaced by vanishing integrals on the short connecting arcs for each fixed retained mode. Analytic data on open neighborhoods of the two full closed cuts as in Section 541, with the specified lip branches, are more than sufficient. These stronger assumptions already hold on the inherited small collar by Sections 548–549. If the word “continuation” in the statement includes this regularity, the proof is valid as written. Reading it as only separate continuous boundary traces away from the ends would leave a gap.

**An explicit test of the weak reading.** Take \(\rho=11/10\), \(W=(\rho+z)/(\rho-z)\), and
\[
             D_*(z)=z^{227}\exp(30W-W^4).
\]
The restriction to the slit domain is holomorphic, with zero jump through both open cuts. The local log remainders can be zero. On the outer circle \(W\) is purely imaginary and \(|D_*|\le\rho^{227}\), so \(E\le\rho^{227}<5\cdot10^{19}\). The separate traces even tend to zero at the positive outer tip along the circle and along the slit. Take \(Q=0\). The displayed budget in Theorem 148 would pass. Yet
\[
              [z^{227}]D_*=\exp(29)>46.050\cdot10^9.
\]
This reverses the required sign at 229, since \(-46.050\cdot10^9<c_{229}^*<0\). The failure is unbounded growth along interior approaches to \(\rho\), for example \(W=t e^{i\pi/4}\) as \(t\to\infty\). The map \(z=\rho(W-1)/(W+1)\) puts this path inside the disk. The missing connector cannot be dropped. The elementary numerical inequalities are checked by [critical116.py](../computations/critical116.py) using the positive exponential series.

The example defines an unrestricted analytic comparison sequence by \(w_nx_n=c_n^*+[z^{n-2}]D_*\) for \(n\ge229\). Its perturbation is exponentially small in the coefficient index by Cauchy on any smaller radius greater than one. One may integrate the residual and restore the eleven known logarithmic terms, with an arbitrary polynomial fixing the low prefix. The construction does not impose the physical recurrence. It refutes the weak contour inference based on traces alone.

**Lines 187–198 and 206–216.** The first comparison uses the two parity intervals and the exact leading constant. In collar115.py lines 18–31 the lower estimate uses \(b_0\) for both parities, while the upper uses \(b_1+2K_1\), both conservative. The factor \(1\pm10^{-7}\) applies only to the positive terms \(j=1,\ldots,10\). From 230 the factorial part of \((m)_{11}c_n^*\) increases on each parity by the individual factors \((m-j)_{11-j}\). The consecutive upper ratio for the geometric subtraction after scaling is \(A/(R(m-10))\), below one even at \(m=227\). Its decrease makes the difference increase. This gives \((m)_{11}|c_n^*|/(227)_{11}>46\cdot10^9\), including 229 by direct comparison. Independently, \(11|c_n^*|>46\cdot10^9\) follows from the positive lower floor for \(n\ge230\) and the 229 interval. Both bounds are needed for the minimum. The estimates of collar115.py lines 30–43 give these facts and the two numerical pairs.

**Lines 217–221.** For \(m\ge227\) the polynomial \(P\) contributes zero to the retained coefficient. With the full contour hypotheses, the connected bank and arc integrals converge by continuity on compact regular subarcs, the local logarithmic expansion at \(\pm1\) and the outer junction bound. The long outer contribution has modulus at most \(\rho^{-m}\|D_*-P\|_2\) on the circle by the length element and normalized measure. Taking the infimum is legitimate after estimation. The two cuts together have absolute contribution bounded by the integral with \(u^{10}Q(u)\), since \(Q\) already accounts for the *sum* of jumps divided by \(2\pi\).

Extend \(Q\) by the terminal limit to retain monotonicity. The normalized density proportional to \(u^{10}(1+u)^{-m-1}\) has integral before normalization \(10!(m-11)!/m!\). Relative to the density at 227, the tilt \((1+u)^{227-m}\) is nonincreasing. For independent points under the base density, the product of the differences of the tilt and \(Q\) is nonpositive. Integration gives twice their covariance, hence the normalized mean of \(Q\) cannot increase. This proves the contribution bound \((227)_{11}J/(m)_{11}\). Multiplying the two errors by the common minimum of line 214 now proves the test. A zero extension of \(Q\) would break this particular monotonicity argument.

The ratio of consecutive *uncapped* outer weights equals \((m+1)/(\rho(m-10))\). Its maximum occurs at 227, giving the slightly sharper \(\kappa_\rho=1\) if and only if \(\rho\ge228/217\). Necessity follows already at the second mode where the cap 11 is inactive. The original sufficient \(227/216\) is valid. [Critical116](Critical116.md) gives a substantially smaller sharp radius for the direct comparison by estimating each coefficient against its own margin.

**Lines 223–226.** For \(j\ge11\) the factor \((m)_{11}/(m)_j\) is nonincreasing, and the geometric ratio bound applies again. Taking absolute values before summing gives the omitted-decimal envelope at 227. The stated combined allowance costs at most \((9.761+.17\cdot203+1.7)10^9=45.971\cdot10^9\), below the margin. This is a conditional coefficient comparison. It neither estimates the unknown analytic remainder nor grants a physical geometric decomposition.

For an application of the same scaling ideas directly to the derivative norm, see [Derivative116](Derivative116.md).

