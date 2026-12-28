# A lower bound on the first permanent sign

This is a computer-assisted argument for the regular physical coefficients defined by exact subtraction in Section 420. It uses [prefix113.py](../computations/prefix113.py), with [the transcript](../computations/prefix113.log). The saved decimals in trial108 are merely candidate numbers. The proof allows them to be wrong and tests a residual. Their observed agreement at different shifts plays no role.

The key sign convention is important. The eventual phase is \( (-1)^n B_n>0\). At **every** order \(3\le n\le15\) the calculation gives \( (-1)^n B_n<0\). This is a lower bound on the last failure. It does not assert that the phase first turns at 16.

## 1. The finite algebra

Take \(K=14,\ N=2450,\ L=129,\ r=2^{-24}\). In \(\mathcal A=\mathbb C[\varepsilon]/(\varepsilon^{K+1})\) use
\[
 |v|_a=\sum_{i=0}^K |v_i|a^i,\qquad
 a_j=rN/j\quad(j\ge N).
\]
For vectors and matrices use maximum and maximum absolute row sum in this algebra. Products are submultiplicative. Every coefficient computation at radius \(r\) in the program uses the variable \(\varepsilon/r\), so the norm there is the ordinary sum. The code uses real balls for the proposed points and the bounds on their residuals. The perturbations in the proof can be complex.

For a bounded argument \(y\) let \(u_j\) be the large solution of
\[
 \log(1+hu_j)/h+\sigma\log((1+hu_j)/u_j)=j+y,\qquad
 s_j=(-1)^j u_j^{-1/2},\qquad h=-\log(1-\varepsilon).
\]
A reversed character is handled by the same bounds. If \(|y|_{a_j}\le3\), then \(|u_j-j|_{a_j}\le .02j\). Indeed on that ball iterate
\[
 u\longmapsto j+y+\sigma\log u-\sigma\log(1+hu)+u-\log(1+hu)/h .
\]
Use \(|h|_{a_j}\le .00015/j,\ |\sigma|_{a_j}<2\), and the series of the removable last difference. The norm of the deviation from \(j\) is at most \(3+2(\log j+.022)+.001j\) and the derivative is below .002. Both tests hold starting at 2450. Consequently \(|s_j|\le1.02/\sqrt j\). To use \(s_{j+1}=X_h(s_j)\) at radius \(a_j\) simply apply this step to \(s_j\) there. It gives the shifted solution by its log identity and uniqueness at the constant term.

In the physical chart \(f_L(s,\varepsilon)\) the first component is width excess and the second center. Compute it exactly to finite orders by the raw recurrence in [rawlog103](../computations/rawlog103.py) and the multiplier calculation in [cycle104](../computations/cycle104.py). The script uses the original bodies of the two recurrences, changing only the rate bracket, precision, return values and substitution \(Z=t^2\), where \(Z=-\varepsilon\). In the raw recurrence the pole removed at degree \(i\) is \(\varepsilon^{-\lfloor(i-1)/2\rfloor}\). On substituting \(\ell_*s(1+s^2/h)^{-b}\), the coefficient at degree \(i+2k\) acquires the factor
\[
 \ell_*^i\binom{-ib}{k}(h/\varepsilon)^{-k}
\]
after extracting the common pole. The exact cancellation of negative powers follows from Part IV of [Identity-review105](Identity-review105.md). The code checks zeros for consistency, without inferring exact cancellation from interval overlap. The raw computation uses 155 coefficients before degree-dependent divisions. The cycle computation supplies \(b\) through degree 82. Power series precision is checked before use. The only input midpoint operations before certification are for proposals. In particular the bracket for \(\alpha_0\) is retained.

The program verifies for each component, writing \(f_i=[s^i]f_L\),
\[
 \sum_{i\le L}|f_i|_r(.23)^i<1,\qquad
 \sum_{i\le L}|f_i-f_i(0)|_r(.04)^i<.02r.
\]
Here \(f_i(0)\) means its constant coefficient in the mesh. Thus the latter estimate at radius \(a_j\) is at most \(.02a_j\).

## 2. Infinite tail in the critical moving frame

Use the normalized blocks \(\mathcal C,\mathcal B\) and the linear polynomial frame \(P(s)\) of [Infinity100](Infinity100.md). This is the only part using the row division by \(\alpha^2\). The critical polynomial there is precisely the degree-60 prefix at zero mesh by [Horn109](Horn109.md), Part 1. On the circle \(|s|=.2\) in an independent complex variable one has \(|X_h(s)|_{a_j}<.22\). To see it, write \(X_h=-s w^{-1/2}\) and use the flow equation in [Local112](Local112.md) with time one. On \(|w-1|\le.1\) the right side differs from one by less than .05 and has derivative below .1 by the exponential quotient series. Hence the analytic residual after substituting \(f_L\) into the two blocks is bounded by \(10^5\) there. The blocks can be evaluated without a width singularity via \(\sinh(\alpha w)/w=\alpha\int_0^1\cosh(\alpha w t)\,dt\). The two jets satisfy their functional equation through degree 129 in \(s\). Cauchy and the geometric sum at \(s=s_j\) bound the residual by \(2\cdot10^5 b_j\), where
\[
            b_j=\left(\frac{1.02}{.2\sqrt j}\right)^{130}.
\]

Here is the linear propagation estimate needed for the infinite sum. At zero mesh but with the same algebra argument \(s=s_j\), use \(Q=\mathcal C'_0(f_{60}(s))P(s)\), \(V=\mathcal B'_0(f_{60}(X_0(s)))P(X_0(s))\). The absolute coefficient estimates of Infinity100 apply directly. Indeed \(|q(0)|-L_1(q)|s|>4\) bounds the inverse of the determinant by the geometric series. Split \(H_{11}-q\) before estimating the adjugate product. Thus
\[
 \|Q^{-1}\|\le2.5,\quad \|Q^{-1}V\|\le1+5|s|^2,\quad
 \|P\|\le3,\quad \|P'\|\le12.
\]
A scalar pointwise bound alone would not suffice in this algebra.

At \(|s|\le1.02/\sqrt j\) the ratio equation has \(|w-1|\le1.05/j\) for both meshes. Indeed the multiplicative factor after \(h+s^2\) has norm below 1.002, with derivative in \(w\) below 2.01. Even using \(|\sigma-\sigma(0)|\le4\), the change in \(w\) is below \(.0023/j\). The direct \(h\) term costs \(.000151/j\), the \(\sigma\log w\) term at most \(4(1.041)(1.051)/j^2\), the remaining quotient and denominator changes less than \(.001/j^2\), and the contraction factor is below \(2.1/j\). Hence \(|X_h-X_0|<.00003/j\). Both arguments have norm less than \(1.1/\sqrt j<.04\). The tail beyond degree 60 at zero mesh costs at most \((1.1/(.23\sqrt j))^{61}<10^{-12}/j\). The critical derivative costs at most 5 there by its absolute sums. Thus the current and delayed state changes cost at most \(.0002/j\), and \(|\alpha-\alpha_0|\le2a_j<.0003/j\).

For clarity, on the straight interpolation between these states the width excess and center norms are below .1, using the degree-60 coefficient bound .6 at .27. The block Jacobian norms are below 100 and their Lipschitz constants in the max norm in both states and rate are below 3000. One direct bound uses \(g=e^{\alpha T}\cosh(\alpha w)\), \(b=\alpha\int_0^1 e^{\alpha T}\cosh(t\alpha w)\,dt\), \(w=1+A\). For state derivatives through order two the common exponential bound is \(e^{1.2}<4\), since \(|\alpha|<1\). A rate derivative on a term of state degree one in differentiation costs at most \(4(2+1.2)\) before the prefactors \(\alpha^{-2},e^{-4\alpha},\chi\pm2-T\). The prefactors and their derivatives obey \(|\alpha^{-1}|<1.06,\ |e^{-4\alpha}|<.03,\ |\chi|<.8,\ |\chi'|<2\). Substitution and row sums give the indicated loose bounds.

The perturbed framed blocks therefore differ from \(Q,V\) by at most \(2.7/j,2.74/j\), respectively, including the delayed frame change. Their transfer norm is bounded by
\[
 \frac{1+5.21/j+2.5(2.74)/j}{1-2.5(2.7)/j}<1+40/j,
\]
and the current inverse costs less than 3. The same bound \(1+40/j\) still holds on the error balls below by the strict margin (one may add \(.01/j\) to both perturbations).

Take framed radius \(W_j=10^9 j b_j\). Moving the delayed jet to radius \(a_j\) costs \((1+1/j)^{14}\). In particular
\[
 (1+40/j)(1+1/j)^{14}W_{j+1}\le(1-8/j)W_j,
\]
since \((1+1/j)^{50}\ge1+50/j\) and \(j\ge2450\). Multiplying the residual by the inverse costs \(6\cdot10^5 b_j\). There is room for the nonlinear remainder. For example precondition by the current inverse at the polynomial center. On the indicated balls both physical state perturbations are below \(4W_j\), the nonlinear residual costs less than \(10^6 W_j^2\) after preconditioning and the derivative in the unknown has norm below \(10^6 W_j\). This gives unique backward continuation. Starting at arbitrarily late cutoffs gives a common limit since for fixed starting site the propagated last radius is \(O(j^{40+14-64})\).

## 3. Why this is the physical jet

In the signed tree construction of Sections 520–527 one may choose a fixed prefix of degree 150 by Chart110. This changes no physical coefficients, since the resulting solution is identified by positive real meshes in the same exact gauge. At a moving right seed \(j+y\) the time and fast tree corrections vanish to order at least 150 in \(s\) at fixed mesh. Indeed the source with zero fast input has the extra factor \(s^{149}V\) from the double contact. The primitive removes \(V\) and integrates the remaining power. Delayed signed shifts preserve zero order. Terms containing fast children preserve the asserted order by induction, including the local fast term.

For uniformity group costs in unit intervals \(m\le l<m+1\). For large \(j\) and \(|\varepsilon|\le c/(j+m+C)\) with sufficiently small fixed \(c>0\), the weighted estimates bound a group by \(C'e^{-\lambda m}\). For \(m\) below a small fixed multiple of \(j\), use the disk \(|s|\le1/(3\sqrt{m+C})\), increasing \(C\) for the base radius. At the seed \(|s|\le2/\sqrt j\) so the zero gives an extra factor \((6\sqrt{(m+C)/j})^{150}\) when the ratio is below one. Above that cutoff use the seed preimage directly. Its real part is \(j+O(\log j)\) outside the negative obstacle, and the small \(c\) ensures \(|h(w-w_0)|<2\pi\) for every obstacle point \(w_0\). In taking the first 15 coefficients at radius \(a_j\) Cauchy costs at most \(15\max(1,a_j(j+m+C)/c)^{14}\). The two sums therefore cost \(O(j^{-75})\) and exponentially little respectively. These arguments use the seed uniformly near the real \(y\) under consideration. Substitution of the bounded \(y\) jets is permitted on those disks, since their nonconstant part tends to zero there for large \(j\).

The retained chart through 150 differs from \(f_L\) by \(O(j^{-65})\) at these radii. This and the bounded inverse of \(P(s)\) put the actual jets within \(W_j\) for arbitrarily large \(j\). For a rigorous identification moving back to \(N\), the degree-zero selected branch is the real critical solution for real base \(y\) by right uniqueness. The small centered solutions at the later sites give the same degree-zero branch by the backward uniqueness on the regular real corridor (equivalently the uniqueness test of InspectHorn110). Higher jet equations over a given regular constant root have unique solutions recursively by the invertible current derivative. Holomorphic dependence on the base point extends this equality locally. Thus no rate or numerically chosen threshold for entry from infinity is needed.

## 4. Two scales in the finite certificate

The initial algebra argument \(y_0\) is obtained by solving the exact gauge for the spatial coordinate with a proposed polynomial of regular coefficients through order 15. The center is defined by these operations on the exact constants and candidate decimals. All used intervals enclose that center. The terminal factory in the script solves the log equation by Newton proposals, then checks its **actual** residual below \(10^{-130}\). The contraction of Part 1 bounds the error by twice this. It differentiates in the input position with \(ds/dy=-s(1+hu)/(2(u-\sigma))\). The derivatives and second derivatives of the terminal polynomial cost less than \(10^4\) by Cauchy on a position ball of radius \(1/2\) (the same estimates hold there). The variation of the infinite-tail error need not be differentiated. It is bounded uniformly by the same tail for every perturbed \(y\).

Below the terminal use unscaled second rows. With \(w=1+A,\ p=\chi-T\) define
\[
 C=((2+\chi)A-wT,\,g+(p-2)b),\quad
 D=((2-\chi)A+wT,\,e^{-4\alpha}(g+(p+2)b)).
\]
The equations are \(C_1+D_1=0,\ C_2-D_2=0\). The constants cancel by \(\tanh(2\alpha)=2\chi/(1+\chi^2)\). Here \(b=e^{\alpha T}\sinh(\alpha w)/w\). Use the constant frame \(P_f=[(1,\chi_0)^t,(1,\chi_0-2\alpha_0)^t]\). The script checks the norms of this frame and inverse are below 3.

Write the state as \(x_i+\dot x_i z+P_f e_i\), \(|z|\le d\), \(z\in\mathcal A\). Run the estimates at \(d=0\) and \(d=10^{-50}\). At \(N\) take
\[
 |e_N|\le 10 W_N+10^{-120}+10^6 d^2.
\]
The factor ten covers both frame norms. The program checks the lost radii on replacing terminal values and slopes by midpoints. At each current site set
\[
 U_i=P_f^{-1} C_i'^{-1}\operatorname{diag}(-1,1)D'_{i+1}P_f.
\]
The code tests the original equation residual below \(10^{-125}\), both slopes below 2 in norm, the recentering error of the predicted slope below \(10^{-125}\), the current inverse, delayed derivative and transfer norms below 1000. For an incoming error bound \(v\), let
\[
 E_i=10^{-119}+10^{19}(v+d)^2,\qquad v_i^{(1)}=\|U_i\|v+2E_i.
\]
All these one-step radii must be below \(10^{-30}\). The preconditioned equation has a unique solution with
\[
                     e_i=U_i e_{i+1}+\eta_i,\qquad |\eta_i|\le2E_i.
\]
Indeed the physical perturbations are at most \(4000(v+d)\) by the one-step formula and \(2E_i\le v+d\) on these inputs (or include the constant \(2\cdot10^{-119}\) separately). On the state disks \(|w|\le3.1, |T|\le2.1\) use the integral for \(b\) again. State derivatives through order two before the linear prefactors are bounded by \(e^{5.2}<190\), and the block Hessian row sums by \(10^4\). The preconditioner costs at most 3000. Thus the quadratic coefficient is less than \(10^{19}\) even with both blocks and the factor \(4000^2\). The derivative of the preconditioned iteration is below \(1/2\). At every second step also use
\[
 \|U_i U_{i+1}\|v_{i+2}+2\|U_i\|E_{i+1}+2E_i.
\]
This retains signed cancellations which a product of separate norms can lose. The program takes the better of two valid bounds. The final framed errors are below \(10^{-101}\) and \(10^{-63}\). At every real constant root the verified strict negative current determinant and center bound select the physical branch by [InspectHorn110](InspectHorn110.md). The margins exceed the sizes of all corrections.

## 5. From residual to coefficients

At site zero let \(G,F\) be the two delayed quantities, \(v=2+\chi-T,\ w=(2+\chi-G)/v\). Solve simultaneously for \((y,T)\) using
\[
 Z=g+(\chi-2-T)b-F,\qquad
 D_0=v Z_T|_w+w Z_w=2p(\alpha g-b)+\alpha b(p^2+w^2-4),
\]
where partials on the right hold the delayed data fixed. The first row of the proposed linearization is \((-Z_w\dot G/v-\dot F,D_0/v)\). The second row uses \(-(\partial_wD_0)\dot G/v\) and the derivative along \(dw/dT=w/v\). The script evaluates both. It checks the central residual below \(10^{-104}\), the inverse norm below 10 and the direct derivative norm of the eliminated pair in the delayed state below 1000. The checked bound on \(w\) here is **2.1**. A tighter bound of 2 would fail at this site.

Let \(M\) be that proposed linearization. On the input ball of radius \(10^{-50}\) about the proposed pair, the actual residual minus its proposed affine approximation costs less than \(10^{-58}\). Indeed the site-one remainder contributes at most \(3000\cdot10^{-63}\), and even a Hessian bound \(10^{20}\) costs less than \(10^{-77}\) on the remaining changes. For the latter, on a delayed-state and current-center ball of radius \(10^{-7}\), \(v^{-1}\) stays below 2 by geometric inversion, the delayed first row changes by less than \(10^{-5}\), \(w\) stays below 2.2, and the displayed formulas cost less than \(10^4\). Cauchy on complex lines, or polarization of the degree-two part, yields the stated Hessian bound. At the center the sharper site-one remainder gives an actual residual below \(4\cdot10^{-98}\). By Cauchy on lines the affine error derivative costs at most \(2\cdot10^{-8}\) on the half ball. Thus the iteration subtracting the actual residual multiplied by \(M^{-1}\) maps the half ball into itself and has Lipschitz constant below \(1/2\). The root is within \(10^{-96}\) of the proposed pair. Its real constant terms lie in the unique stationary collar of Contour100. Higher orders agree with the physical expansion by the simple stationary inverse.

Finally, \(h/\varepsilon\) has norm below 1.001. The full analytic gauge used to construct \(y_0\) gives
\[
 |B_n-B_n^{\rm trial}|\le10^{-96} r^{1-n}\qquad(1\le n\le15).
\]
This bound includes the factor \(1/2\) in the gauge. The program adds these error radii to the proposals and tests strict inequalities. No observed relative spread of finite coefficients is used as an error enclosure.
