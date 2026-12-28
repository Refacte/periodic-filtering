# Prescribed position, the fold and signed first residuals

This audit refers to [Station130](../paper/Station130.tex), lines of that source unchanged in edition 131. It uses the physical and analytic identifications, algebraic input bounds, and the interval execution hypotheses cited there. The additional arithmetic is in [slope132.py](../computations/slope132.py).

## 311, exact price at a fixed order

**Lines 4–20.** The debit at index \(i\) in [Section 820](../paper/Lens129.tex) is \((r_i z_{i-1}-z_i)_+^2/(1-r_i^2)\). The initial negative-part charge in the previous angular test is separate. Here \(z_0\) itself is retained, with either sign in the first inequality. The displayed equivalence imposes \(a,A\ge0\), which guarantees \(A+P_n a\ge0\). For signed data the exact answer uses \((A+P_n a)_+^2\). If \(n=0\) the first inequality gives zero on both sides. The quotient in the second assertion requires \(n\ge1\).

**Lines 22–30.** With \(p_i=P_n/P_i\) also for \(i=0\), \(p_0=P_n,\ p_n=1,\ p_i r_i=p_{i-1}\). The sum of the signed differences telescopes before truncating their negative terms. The right hand side after truncation is nonnegative, so it majorizes the positive part of the original sum. The squared norm is \(\sum(p_i^2-p_{i-1}^2)=1-P_n^2\). Substituting the proposed drops gives exactly \(z_n=-A\), each drop is nonnegative, and the cost is \((A+P_n a)^2/(1-P_n^2)\). The double-zero case works with every drop zero.

**Lines 32–39.** The physical test concerns \(R_m+x_i=R_m+w_i+u_i\). Thus the endpoint threshold for \(w_i\) has the **plus** sign in \(R_m+u_i\). For the sufficient strict-deficit test starting at a signed initial value use the positive part as above, or assume the stated nonnegative start. Restoration beyond the endpoint is an extra constraint in the infinite comparison.

## 312, which equation is actually solved

**Lines 42–64.** In [Section 420](../paper/Regular105.tex) substitute \(Z=-\epsilon\), \(h=-\log(1+Z)\). Then \(-h\Omega_*/2=Z\Omega_*/a\). Removing the zero-constant gauge and putting it back divided by \(Z\) gives \([Z^k]U=(-1)^{k+1}B_{k+1}\). With \(n=k+1=m+2\), [Section 659](../paper/Window122.tex) uses \((k-3)!\) in its denominator. The two extra factors \((k-1)(k-2)\) give exactly the displayed normalization in line 58. Reusing \(K\) for a degree cutoff and for an endpoint constant can be confusing. In this review \(b\) is the fixed positive endpoint normalization independent of all cutoffs. The reference has the true prefix below degree 250. In particular \(v=O(Z^{250})\) means formal divisibility, without a positive radius of convergence.

**Lines 66–82.** The backward equations in [prefix114.py](../computations/prefix114.py) have residuals \(g+G,f_--F\). Solving \(g+G=0\) gives \(w=(2+\chi-G)/(2+\chi-t)\), with \(G,F\) taken at the next site. Put \(D=2+\chi-t\), and write \(\mathcal F=(R,S)\) for the exact two residuals. At fixed position and fixed mesh the delayed data are independent of \(t\), and \(w_t=w/D,\ w_G=-1/D\). Thus \(S=D R_t\). The partial derivatives of the uncomposed function \(f_-\) precede the substitution. Confusing its partial derivative with the total derivative would count the width change twice. The local unit \(D\) has positive constant term by the fold-center and rate checks.

**Lines 85–102.** In the affine column \(Hp_1\) the transported terminal slope uses the regular solves with delayed signs \((-G,F)\). The other column is the full derivative with respect to the fold center. [FiniteOther118](FiniteOther118.md), Parts 2–3, and [transwide118](../computations/transwide118.py) give the same order of variables and equations. The scale change sends \(\xi=\epsilon/r\) to \(-Z/r\). Use the inverse in the quotient through order 229 and take its polynomial representative. Freezing its higher coefficients to zero is allowed because the constant inverse still exists. The power series inverse of the polynomial matrix before reduction could have different higher coefficients. The equation for \(t\) here is \((I_0\mathcal F)_2=0\), generally a mixture of the two residuals. It cannot be replaced by \(S=0\) if one wants the identical \(\Psi\) and all its nonlinear coefficients.

**Lines 104–122.** Each finite order of the upper solution exists as a holomorphic germ of the prescribed position. Indeed [Section 423](../paper/Regular105.tex) gives an exponentially small difference of successive delayed data on shrinking mesh disks, locally uniformly on a smaller fixed seed disk. Cauchy's estimate in the mesh gives a summable majorant \(C e^{-cm}((m+1)/c_1)^j\) for each fixed \(j\), with the same conclusion for any fixed position derivative after decreasing the position disk. Composing the compatible coefficients with a position jet uses only finitely many derivatives at any given order. At each fixed regular descent step, the invertible constant current derivative selects compatible jets. The physical fold identification and the branch used by the numerical enclosure are required. Bounds on scalar coefficients of the final solved fold alone would not establish this dependence on the prescribed position.

**Lines 123–131.** Let \(g=.00033\). At the true constant solution, [FiniteWide118](FiniteWide118.md) gives the contraction in the maximum norm. The exact solution displacement lies inside the half-ball. The constant solution is fixed under the quotient map, and projection onto constants gives the same derivative estimate on scalar directions. Thus \(1-\mathcal M_{2,t}\) is a unit. Implicit differentiation gives \(|t_Y|\le g/(1-g)\). Furthermore \(\partial_\lambda\Psi=\mathcal M_{1,Y}+\mathcal M_{1,t}t_Y\), because the factors \(a\) cancel. Its modulus at the origin is bounded by \(g(1+g/(1-g))=g/(1-g)\). This proves that \(Q\) is a unit. The true pair satisfies both fixed point equations, so \(v=\Psi(Z,v)\). Rearranging yields the displayed identity. When \(v\) vanishes through degree \(K-1\), the first possible nonlinear term has degree \(2K\). The examples in [station130.py](../computations/station130.py) test equality through \(2K-1\) and show that improving the order by one is not automatic. In particular, inserting an inexact midpoint for the prefix without a separate error calculation is unsafe.

## 313, enlargement of the quotient ball and nonlinear charge

**Lines 134–153.** In the algebra through degree 229 the reserve reference gives exactly the physical position. The weighted sum norm is invariant under the signed replacement of \(\epsilon\) by \(-Z\). Both inverse frame factors are included in the terminal allowance \(9\cdot10^{-58}\) as in [FiniteWide118](FiniteWide118.md). The remaining contribution is \(3(4\cdot10^{-93}+10^{-76}+5d^2)\). At \(d=10^{-30}\) the total is below \(9.16\cdot10^{-58}<E\), and \(3V+d=1.3\cdot10^{-30}\) is within the stated radius. The terminal error is evaluated at the displaced position. Differentiating its pointwise bound as though it were a formula would be invalid.

**Lines 154–164.** \(A_1=10^{-53}+10^{-88}\) and \(A_0=1.69\cdot10^{-40}+10^{-88}\). The two state charges sum to less than \(1.301\cdot10^{-45}\), leaving room in \(\rho=2\cdot10^{-45}\). The state norm remains below \(10^{-31}\) because its affine slope contribution is at most \(.09d\). The full state gain is below \(2.61\cdot10^{-14}\). Hence regular elimination gives a holomorphic function on the **whole** enlarged position disk. The fold displacement map there costs less than \(1.354\cdot10^{-39}\). The original and enlarged constructions agree near the true solution. The small ball lies in the enlarged one and the triangular inverse is unique on the selected branch.

**Lines 165–173.** If \(r=2^{-12}\), the logarithmic quotient differs from one by at most \(r/(2(1-r))\). Consequently \(a\) has sum norm below 2.001 and its reciprocal below .501. For \(|\lambda|\le4.9\cdot10^{-31}\), the prescribed position may exceed the half-ball. Keeping it **fixed** and using Cauchy only in the fold coordinate bounds the gain by \(2(1.354\cdot10^{-39})/d<3\cdot10^{-9}\). The map sends the half-ball strictly into itself. Uniform contraction in \(t\) therefore gives holomorphy in \(\lambda\). The center displacement \(1.61\cdot10^{-50}\) must be added before multiplying by .501. The resulting bound \(p=6.79\cdot10^{-40}\) gives \(\|1-Q\|\le p/R\) and \(\|c_2\|\le p/(R^2(1-p/R))<3\cdot10^{21}\) with \(R=4.9\cdot10^{-31}\). No combination of these arguments requires evaluating the entire infinite formal series at a nonzero mesh. Reduction commutes with selecting the implicit branch by uniqueness of the germ at the physical constant solution.

**Lines 176–200.** The multiplier kernel is \(W_k/(W_iW_{k-i})=b/((k-1)\binom{k-2}{i-1})\). There are \(k-499\) terms, with the minimum denominator at either end. For the binomial quotient, cross multiplication of \((498-i)/(k-2-i)\le500/k\) leaves \((2+i)(k-500)\ge0\). When \(500\le k\le521\) the other factor's minimum degree 250 forces each index to be at most 271. The interval at 271 in the older computation could cross zero. Only the absolute bound is used. For the multiplier index \(j\), \(k-j\ge500\), so each of the \(j\) denominator factors in \(W_k/W_{k-j}\) is at least 500. The additional price \(4096^j\) comes from the quotient norm. Since \(20\cdot4096/500<164\), the displayed geometric estimate follows. The normalized nonlinear charge applies to \(\nu_k\), whose signed linear part remains to be evaluated.

**Strengthened range.** The more recent intervals in [read131](../computations/read131.log) imply \(|y_{i-1}|<2/3\) for \(250\le i\le277\), and bounds 563 and 6270000 for \(i=278,279\), even though the last two intervals do not decide the signs of \(X\). Put \(V_m=2/3\) up to \(m=527\), \(V_{528}=563\), \(V_{529}=6270000\), \(D_*=4510000000/\binom{498}{249}\). For the same reserve reference the feedback is bounded by
\[
3\cdot10^{21}D_*
\sum_{m=500}^k V_m^2\frac{m-499}{m-1}
       (500/m)^{249}\frac{81920^{k-m}(m-1)!}{(k-1)!}.
\]
Indeed in the pair with total \(m\), neither index exceeds \(m-250\). The check in [slope132.py](../computations/slope132.py) uses rational summation. The maximum through \(k=521\) is below \(9\cdot10^{-75}\), through 527 below \(1.3\cdot10^{-61}\), and through 529 below \(3.1\cdot10^{-57}\). These are bounds for \(|y_{k-1}-\nu_k|\) from \(k=500\) onward. They do not estimate the separate stationary residual.

## 314, conditional all-order estimate

**Lines 202–215.** The upper bounds on the linear term and on the infinitely many possible multipliers within the stated range are new hypotheses. They do not follow from the quotient in 313. Use \(N\) here for the integer cutoff in [Section 835](../paper/Information129.tex), distinct from the series \(N=\Psi(Z,0)/Q\). With \(k=n-1\), the final finite comparison is for \(k=N-1\).

**Lines 221–236.** Products of \(l\) factors can be formed successively. At every convolution each factor starts in degree at least 250 and the physical indices needed are strictly below the target order. Retain the decay on the last multiplication, discarding it at all earlier ones. For \(u=m/500-1\ge0\), \((1+u)^{237}\ge1+237u\) gives the displayed factor. The potentially limiting inequality is \(500/(499\cdot237)<1/236\). Multiplying by a multiplier of degree \(j\) costs the reciprocal binomial because \(W_{m+j}/W_m=A^j(m-1)!/(m+j-1)!\). The twelve factors removed are \(1+j/s\), \(488\le s\le499\), each at least \(1+j/500\ge (m+j)/m\).

**Lines 237–246.** For the reciprocal binomial integrate \(487\,t^j(1-t)^{486}\) on the unit interval. The expansion \((j+1)^{12}=\sum_{i=0}^{12}S(13,i+1)(j)_i\) uses falling factorials. Summing first gives \(i!t^i/(1-t)^{i+1}\), whose integral after weighting is \(487(i!)^2/(486)_{i+1}\). Everything is nonnegative. The rational sum is \(218533526708142685480677/14745386518521886817590<15\). With \(B=2\cdot10^6\), the geometric ratio \(BD10^{40}\) is below \(3.1\cdot10^{-93}\), and the bound on the nonlinear contribution plus \(10^6\) closes the induction.

**Lines 248–261.** Reindexing the shifted square gives \(4\sum_{k\ge500}(k+1)E_k^2\), bounded by the first term and the two decreasing integrals in the text. This includes the two boundary contributions. The negative part is 1-Lipschitz and subadditive. Young's inequality gives \((1+10^{-42})(1-10^{-40})+(1+10^{42})8\cdot10^{-91}<1\). At 250 and 251 the measured residuals are positive, so neither parity owes an incoming charge. The cutoff argument handles the first index beyond \(H\). The three stationary-data estimates in 314 remain assumptions.

## A uniform estimate from the first fold equation

Keep the exact physical hypotheses of Sections 839–840. The following argument uses only values of the **first** residual on short successive strips of four indices. It gives a bounded transformation of stationary residuals into adverse energy. The size of the remaining physical residuals is a separate question.

### 1. Stationarity eliminates the center error to first order

Let \(J=D_{(Y,t)}\mathcal F\) at the physical solution, with the upper sites already eliminated. Its constant matrix is invertible because \(\|I-I_0J\|<1\) at the solution in the earlier quotient. Since \(R_t=S/D=0\) there, \(J\) is lower triangular. Hence \(R_Y\) and \(S_t\) are units. In particular solving \(S=0\) defines a stationary center locally and the derivative of the first residual there is
\[
 R_Y=-f_{-,w}G_Y/D-F_Y.
\]
The critical value has no center derivative contribution. Define the formal multiplier
\[
 H(Z)=-\frac1{a R_Y}=-\frac{h_e}2(J^{-1})_{11},
 \qquad h_e=\frac{\log(1+Z)}Z .
\]
The \(H\) in this section differs from the affine delayed matrix used earlier.

Let a reference \(U^0\) agree with \(U\) below order \(K\). Let \(t^0\) agree with the exact physical center through order \(\lfloor (K+L-1)/2\rfloor\), with \(1\le L\le K\). Write \(Y^0=a(U^0-\mathcal G/Z)\) and \(R^0=R(Y^0,t^0)\). Taylor expansion at the physical pair gives
\[
 U-U^0=H R^0\bmod Z^{K+L}.
\]
Indeed \(Y^0-Y=a(U^0-U)\), the linear term in \(t^0-t\) vanishes identically, and both displacement squares and the mixed product start at or above \(K+L\). Thus \(R^0\) is divisible by \(Z^K\) and only the first \(L\) coefficients of \(H\) enter. For \(L=K\) this gives a second way to compute a doubling block, with no implicit center solve in that block if the exact lower center is already available. Agreement below \(K\) needs proof for the reference actually used. Recovering a later center prefix can still require solving a stationary equation.

### 2. Physical inverse multiplier, including signs

Use the [FiniteWide118](FiniteWide118.md) argument in the quotient through degree 229, or its reduction modulo \(Z^4\). Set
\[
 d=3\cdot10^{-36},\quad V=3\cdot10^{-37},\quad
 \rho=2\cdot10^{-52},\quad E=10^{-57}.
\]
The bounds in lines 150–159 of [Station130](../paper/Station130.tex) apply with these constants. The regular gain is below \(8\cdot10^{-20}\), the fold map norm about its trial pair below \(2.82\cdot10^{-50}\). The physical displacement is at most \(1.61\cdot10^{-50}<d/2\) by the original argument. Cauchy on every complex line of radius \(d/2\) now gives
\[
 \|I-I_0J\|<1.88\cdot10^{-14}=g,\qquad
 \left\|H+\frac{h_e}2(I_0)_{11}\right\|_r
       \le .501\frac{8g}{1-g}<8\cdot10^{-14}.
\]
For the second estimate use \(J^{-1}=(I_0J)^{-1}I_0\). Cauchy bounds the operator on all jet directions, which contains the constant coordinate directions needed for the displayed entry. In particular the row norm bound 8 on \(I_0\) suffices whether using the operator estimate or testing only the first coordinate. Replaying the affine calculation modulo \(Z^4\) keeps the same proposal positions, exact rate and chart coefficients within their enclosures, and checks the new time proposal independently by its residual. Even if the time proposals were rounded differently, the local argument applies to this reduced inverse. The physical branch and the true quotient are unchanged.

After multiplying the affine slot \(j\) by \((-4096)^j\), charge \(8\cdot10^{-14}4096^j\) for the norm estimate. The [four-entry computation](../computations/slope132.py) gives

| \(j\) | strict lower bound on \(H_j\) | strict upper bound |
|---:|---:|---:|
|0|3.93820138182|3.938201381821|
|1|2.47799378|2.47799379|
|2|16.04880|16.04882|
|3|38.43|38.45|

### 3. Positive coefficients and a signed bound on each strip

Split a doubling block into consecutive strips \(K,\ldots,K+3\). Use the two incoming physical values at each strip. The reference agrees below \(K\) and predicts
\[
 G_i^0=c_i(1+z_i^0),\quad
 z_i^0=r_i z_{i-2}^0,\quad
 [Z^i]U^0=G_i^0/W_i
 \qquad (K\le i<K+4)
\]
from \(z^0_{K-2}=z_{K-2}\), \(z^0_{K-1}=z_{K-1}\). The constants \(c_i\ge1\) depend only on parity. For the first residual define
\[
 x_i=W_i[Z^i]R^0,\qquad
 \gamma_i=\frac{r_{K+3}(K+2)(K+1)}{(i-1)(i-2)},\qquad
 \beta_i=\frac{(\gamma_i(x_{i-2})_+-x_i)_+}{\sqrt{1-r_i^2}},
\]
setting \(x,\beta\) to zero outside their own strip. The two references used by successive strips can differ even at lower indices. Each new strip restarts from the **physical** incoming data. For \(i=K+2,K+3\) one has \(\gamma_i<1\).

For \(K\le k<K+4\) subtract the predictions before differencing. With \(i=k-j\) this gives
\[
 c_k(z_k-r_k z_{k-2})
 =\sum_{j=0}^{k-K} H_j\frac{W_k}{W_i}
 \left(x_i-\frac{r_k(k-1)(k-2)}{(i-1)(i-2)}x_{i-2}\right).
\]
Here \(W_{k-2}W_i/(W_k W_{i-2})=(k-1)(k-2)/((i-1)(i-2))\), and the terms crossing the strip boundary vanish. Since \(r_k(k-1)(k-2)\) is positive increasing, the subtracted term inside the parentheses is at most \(\gamma_i(x_{i-2})_+\) even for signed \(x\). The \(H_j\) used here are all positive. Also
\[
 W_k/W_i\le(20/K)^j,\qquad
 \sqrt{\frac{1-r_i^2}{1-r_k^2}}
 =\frac{k+3}{i+3}\sqrt{\frac{i-9}{k-9}}
 \le 1+\frac{j}{K+3}.
\]
Consequently
\[
 \sqrt{e_k}\le
 \sum_{j=0}^{k-K} H_j(20/K)^j(1+j/(K+3))\beta_{k-j}.
\]
For \(K\ge272\) the sum of the four coefficient majorants is below 4.24. Each fixed shift with entries discarded at the strip boundaries is an injection from the retained input indices to output indices, and takes each input parity to a single output parity. The triangle inequality in the Euclidean norm therefore gives, for any full or truncated doubling block,
\[
 \max_a\left(\sum_{k\equiv a(2)}e_k\right)^{1/2}
 \le4.24\max_a\left(\sum_{i\equiv a(2)}\beta_i^2\right)^{1/2}.
\]
Thus a squared first-residual budget of \(1/36\) per parity per doubling block is sufficient since \(4.24^2/36<4095/8192\). None of the constants require estimates on higher inverse derivatives. This holds for exact physical prefixes, and it is an upper estimate without a sharpness assertion.

On strips beginning at 252 and increasing by four, [slope132.py](../computations/slope132.py) solves for \(x_i\) from the measured intervals by triangular inversion. It verifies \(x_i>0,\ x_i-\gamma_i x_{i-2}>.15\) through 277, including the partial last strip. This gives \(\beta_i=0\) in the measured range. The test uses the physical intervals of 323 and the four multiplier entries. It is a consequence of the same measured data. The uniform bound on the unmeasured first residuals and the permanent onset remain open.

## Remote extension check for the stationary input

The use of [Section 678](../paper/Reach123.tex) on the full initial construction, including all \(j\ge J\), needs an inhomogeneous argument. A product estimate between two pre-existing solutions alone would be circular. Here is the check for \(k\le304\) independent of the remaining derivative, sampling and residual computations.

Keep [Orbit118](Orbit118.md)'s moving norm \(a_j=rJ/j\), \(r=1/4096,\ J=2450\). At the same prescribed position the critical comparison uses the same current spatial input \(s_j\). The unshifted current state change costs at most \(.02a_j+.001/j\) because no shift is needed there. The delayed state change costs \(.052a_j+.001/j\), allowing the shifted spatial charge \(.013a_j+.0001/j\). Both estimates include the frame tube. Indeed the high spatial tails are below \(10^{-40}/j\) before errors and the derivative bound 2.23 times the shift fits the delayed allowance. The current and delayed corrections on the homotopy stay negligible up to first exit. The reembedded delayed tube has growth at most \((1+1/j)^k\) before applying its \(j^{-320}\) decay.

The absolute series estimates on the critical derivative and its signed rate difference in [TailReview120](TailReview120.md) remain valid in this commutative normed algebra on \(\|s_j\|<.024\). Keep the linear term \(Q_c^{-1}(\dot V_c-\dot Q_c T_c)\) intact. In the charges \(L_\alpha,L_s\) of [Section 626](../paper/Descent120.tex), replace \(r,J\) by \(a_j,j\) and use \(d_j=1.24a_j\). Multiplication by \(j\) leaves the state charges constant and the quadratic rate charge decreasing. The inverse surcharge is at most \(1.1(28r+.04/J)<.007538\). At \(J\) the product of \(j\) with \((.48d_j+1.1(L_\alpha+L_s))/.99\) is below .975837, whereas \(1.75rJ+.05>1.09675\). Thus
\[
 \|Q^{-1}V\|\le 1+2.4(1.187)^2/j+1.75 a_j+.05/j<1+5/j.
\]
This derivative estimate holds pointwise on the homotopy from the approximate state, with the above common argument and the indicated state tubes. The additive residual still uses \(\|Q^{-1}\|<2\) separately. Integrate the two terms along the segment of delayed and residual data up to first exit. The homogeneous factor relative to the \(j^{-320}\) barrier is bounded by
\[
 (1+5/j)(1+1/j)^{k-320}\le(1+11/j)^{-1}\le 1-10/j
\]
since \(11(J-10)>10J\). Hence the original residual contribution below \(.0006W_j/j\) is absorbed, excluding exit and establishing the construction. The difference between two cutoffs tends to zero as \(O_j(m^{-11})\) or faster. The separate dyadic identification in [InfinityCheck114](InfinityCheck114.md) requires \(k+1<312\), satisfied at 304. The remote \(j^{-1000}\) barrier similarly has spare exponent \(1000-304-5=691\) with \(691(M-600)>600M\), \(M=21000\). The whole-jet multiplier there is at most \(2(305)1.5\cdot10^{10}/.81<1.13\cdot10^{13}\). The spatial residual and the numerical impact of the final normalization must be checked separately. Even \(k=310\) would leave exponent 5 for the first barrier, sufficient for a \(4/j\) gap with the same free charge, though all downstream constants would need the corresponding adjustments.
