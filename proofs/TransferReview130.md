# The finite return and the 215-point evidence

[Statements under review](../paper/Return129.tex) · [Numerical check](../computations/transfer130.py) · [Two-sided comparison](../paper/Data130.tex) · [Earlier proof](TransferReview129.md)

I found no false conclusion of 289–291 under the stated premises. The word “physical” still requires the branch, chart, identification at infinity and analytic-term hypotheses retained in Sections 659 and 761. In addition, the recorded solves must have used the stated code and successful outward arithmetic. This review checks the solver logic and rereads the 215 original proofs, without regenerating their trajectories. The data bound below concerns a larger class of functions than the physical stationary solution. There is a separate limitation on uniform bounds derived from the raw stationary residuals themselves.

## 1. Theorem 289, lines 4–81

**4–21.** The replacement error is in the normalized mesh variable \(z/r\), \(r=1/4096\). The subsequent Fourier circle has physical radius \(\rho\), so its normalized radius is \(a=4096\rho\). If the replacement error were expressed in the variable \(z/\rho\), multiplying by \(4096^k\) at the end would be incorrect. The replacement affects only the position-dependent part.

**24–38.** [The new disk check](../computations/spatial129.py) uses the signed low terms of [wide118](../computations/wide118.py), the same regularization and a new spatial majorant at .0268. The mesh cost at distance \(j\ge M\) uses \(a_j=rJ/j\) and is bounded by \(.139/(1-a_M/.003)<.15\). On the .001 shift ball at \(s=.02678\), use \(D=(1-2\log(.999))/(1-2h_0)\), \(h_0=a_M/(1-a_M)\). Displacement costs \((s^2+h_0)D e^{h_0D}\), gain costs \((s^2+h_0)2e^{h_0D}/(.999(1-2h_0))\). These are strictly below the quoted thresholds. This also covers the shifted spatial input. The two normalized equations lie within the earlier absolute integral bounds. Their first possible spatial power is 2002 in the independent variable. Cauchy must precede evaluation at the mesh jet. Applying the old derivative comparison to **all** arguments up to .02678 would exceed its .024 region. Only the residual uses that larger disk.

**44–58.** Since \(W_j\) is proportional to \(j^{-1000}\), the reweighting factor is exactly \((1+1/j)^{k-1000}\). For \(k=272\), the denominator exponent 728 exceeds 33 by 695. Bernoulli gives \((1+1/j)^{728}\ge(1+33/j)(1+695/j)\). The remaining inequality follows from \(695(j-600)>600j\) for \(j\ge21000\). The moving-frame forcing is below \(200q_j/.70\), and the freed barrier is \(600W_j/j=1200q_j\). For the boundary condition at infinity first fix \(M\). The positive part of the difference from the barrier travels with at most the product of \((1+1/j)^{33+k}\). At the boundary the earlier \(O_M(j^{-320})\) datum therefore vanishes even in the last slot. The weaker inequalities used separately for the continuation tube and the real-branch identification are \(15(J-10)>10J\) and \(k+1<312\). On the common part one integrates the averaged transfer at the same prescribed position. The \(1+5/j\) homogeneous estimate of Section 678 plus the mesh-radius change gives \((M/J)^{k+5}\), followed by the factor nine for the two frame conversions. The smaller homogeneous expense on this segment cannot replace the exponent 33 in a proof that only checked the remote tube.

**60–68.** The strict \(10^{13}\) bound fails by equality at 269. For the whole position jet the replacement \(1.02\cdot10^{13}\) holds even through 273. The \(k+1\) possible mesh coefficients are still counted here. At zero forcing the maximum sum is bounded by \(1.83+(k+1)10^{-36}\), and forcing adds at most \(1.02\cdot10^{13}10^{-56}\). Thus the image stays below two. Position lines of radius \(1/2\) stay in the analytic region of radius three, which gives \(18\eta_k\) for the derivative of the replacement map. This closes the same fixed point and triangular uniqueness argument as [Sections 660–661](../paper/Window122.tex).

**70–81.** Write the derivative of the stripped displacement in column \(i\) as \(\sum D_{pab}w^p v_1^a v_2^b\). For fixed \(a,b\), Cauchy gives \(\sup_p|D_{pab}|\le88008(10^{55})^{a+b}\). For two jets \(T_1,T_2\) and the column displacement \(Z_i\), the requested coefficient is bounded by this supremum times \(\|T_1\|_1^a\|T_2\|_1^b\|Z_i\|_1\). Indeed each product index selects at most one value of \(p\). Summing both geometric series, the two columns and using \(\|Z_i\|_1\le9\eta_k\) gives \(18\cdot88008\eta_k/.81\). This argument is valid for a single output coefficient, even with nonzero constant terms of both forcing jets. It does not bound the sum of all resulting coefficients by the same number.

## 2. Theorem 290, lines 86–198

**86–105.** Both maps use the same held position and the same lower equations. The difference is in the terminal return at fixed position. The \(P_N\) radius is supported by the shorter trajectory. A claimed radius 1.17 for the longer trajectory would require new estimates. The two facts to establish are a bound for \(P_N\) and a bound for the **difference** on the smaller disk. Using two individual bounds on the smaller disk misses the smallness needed in the alias term.

**108–123.** The positive mesh series and six derivative boxes are re-evaluated in [bridge129](../computations/bridge129.py). Its substitution in the source of [reachcheck124](../computations/reachcheck124.py) affects both the actual derivative input and the text printed by that test. The logarithm in the time equation is the analytic determination at zero mesh. On the radius-32 ball the displacement bound is below 30.36, and on the early sites below 19.04. Restricting to 21 there is justified by the first bound on the larger ball. In the two-arc test use \(t=(j+l)x/(1-x)\), then \(t/(j-l)\) and \(1/(1-e^{-t})\) are decreasing for fixed \(l\). Check both pieces at their left endpoints and the last site separately. For \(\pi<|\Im(hv)|<2\pi\) the modulus lower bound uses \(-\sin t_N\) by completing the square. For the other arc it uses \(1-e^{-t}\) by the derivative in [Section 676](../paper/Reach123.tex). The time gain on the original large ball must be bounded before shrinking it. The overlap gives the same analytic branch and the radius-21 test gives the sharper early-site spatial bound.

**129–145.** The .02398 shift input leaves positive room above .02396. The shifted input is less than .024. At these radii \(1+2.4(.02398)^2<1.002\), as required in the signed rate comparison. The critical subtraction acts at the same argument on both sides of the difference. All partial products are bounded by the full product since the majorizing factors exceed one. At \(N\) there is no chart switch. The first factor three in \(H\) converts the physical state and the three in \(c_J\) converts to the constant terminal frame. The powers 270 and 63 use different analytic estimates, respectively spatial degree and mesh degree. The strict homotopy bound covers every intermediate segment.

**146–156.** Hölder interpolates absolute coefficient sums of the identical degree-229 reference polynomials. In particular the held coefficients are the same 340-bit midpoints from the same file, scaled by powers of two. The tail estimates for the ordinary, reference terminal and fold rows use \(2r,3r,4r\) respectively, subject to the product split of [Part 3.2](ReachReview124.md). These disks are for held data and reference equations only. The derivative correction uses \(DB-I\) and the right inverse \(B(I+(DB-I))^{-1}\), so that the previously projected bound on \(B\) is applicable. With \(d\) the largest residual, the resulting bound
\[
 77000000d_O+88000d_J+4.008d_F+8d
 <2.017972\cdot10^{-55}<2.02\cdot10^{-55}
\]
uses all unrounded intermediate values. The new check repeats the strong thresholds directly, since some assertions in the original script verify only the looser theorem constants.

**158–198.** Above \(N\) the degree-641 comparison uses the smaller spatial argument at the actual prescribed position. The .0177 radius is uniform there at 1.033. At \(M\) the degree-642 through 951 terms use .032, and those from 952 use .026. The coefficient sums already include the higher mesh orders. The .7 and .6 are \(4(.175)\) and \(4(.15)\). The homotopy below \(N\) transports only the difference of the two solutions of the same equations. The original system evaluated at the auxiliary root has no ordinary or fold residual. Projecting the terminal discrepancy with 88008 gives less than \(1.82\cdot10^{-139}\). The stated \(10^{-112}\) cap is much looser. At normalized grid radius \(a\), the alias sum is \(\sum_{\ell\ge1} B g^{-k}(a/g)^{429\ell}\), with no lower-slot aliases for this range. The unknown error of replacing infinity by the shorter trajectory never enters.

## 3. Theorem 291, lines 203–245

**203–214.** These are the 215 representatives of the 429-point circle with exactly one real node. In [evidence129](../computations/evidence129.py) the file list is closed, the old and new positions are exact dyadics, and the completed entries are sorted by index. The function parsing a printed upper bound takes its printed center **plus** the radius as an exact rational. The mean used in the Fourier functional weights zero once and each other node twice. The evidence requires the stated execution premise. For example, a fabricated proposal line with the right prefix would not by itself invalidate the parser. Hash and consistency tests detect many transcription errors but cannot replace a proof of execution.

**217–220.** [refine129](../computations/refine129.py) reproduces the old proposal, makes a new one at 1220 digits and checks it afresh at 1250. The proposals need not be Newton steps of any specified accuracy. The test is the residual of the independent sweep, including all 20999 ordinary equations and the fold. The modified [start](../computations/station121.py) uses degree 2001 with weight .00724. The time center after twelve proposals is within 30 of the terminal index. For \(|hv|<.135\), \(U=(e^{hv}-1)/h\) stays in the right half-plane near \(M\) and \(|\sigma/U|<.001\). Thus the branch in the residual \(\log U-hv\) is the one continued from zero. A scalar residual below \(10^{-1210}\) gives a complex displacement at most \(10^{-1210}/.999\) by contraction on the doubled disk. This disk fits the square used in the calculation, and at index zero uniqueness allows a real interval. The entire state is evaluated on that set. Only then is it recentered. There is no omitted spatial polynomial tail in the finite problem at degree 2001. The coarse library tolerance on the chart alone would be insufficient. The explicit bound on each terminal evaluation matters.

**221–227.** In [fast122](../computations/fast122.py) the proof pass replaces the terminal entry before using any ordinary row. The second delayed component multiplies \(f+4b\) by the exponential, changing the current \(-2\) to \(+2\). The first delayed component enters by addition, the second by subtraction. The guard reduces precision only after both the residual and the delayed values have been formed. Precision is restored at the start of the next row and again before the fold. Both guards apply at the common site. The installed collector replaces the norm in the sweep module only. Calls by the guard and the terminal routine use their own module globals. The required length counts exactly the ordinary evaluations followed by one fold evaluation on successful runs. Every candidate is exact where used as a point.

For the raw-to-stripped conversion use [Section 762](../paper/Verified128.tex). First-column dominance and row-sum dominance preserve the order for nonnegative column vectors with first entry larger. Thus the first row applied to the simultaneous incoming bounds controls both components. With \(U_i=294000R_i+143T_i\), the direct charges are \(77000000(3.38)R_i+59120(1.359)U_i+3.94F_i\). The margin in all three constants absorbs the right-defect charge there. In particular, treating a terminal error as one more regular error without its separate factor would need a different calculation. The mean charge \(\bar E<1.098\cdot10^{-1208}\) plays no role until all pointwise tubes have been checked.

**228–245.** The phase in [readout129](../computations/readout129.py) must be negative. The position is multiplied by \(h/(2z)\), the coefficient sign is \((-1)^k\), and the analytic contribution is added outside this sign. The normalizing factor \(f_k=A^k/((k-3)!\,226\cdot227 b)\) is positive. A charge in the variable \(4096z\) costs \(W_k=f_k4096^k\) and a node error costs \(W_k/a^k=f_k/\rho^k\). The low held polynomial of degree 62 has absolute sum at radius \(1/4096\) below two. Its product with \(h/(2z)\) has high coefficients bounded by \(4096^{62}\), so alias contamination in the original variable costs at most \(4096^{62}\rho^{429}/(1-\rho^{429})<10^{-2004}\).

The new independent calculation reads the 340-bit midpoints again, subtracts the **whole** held contribution at the nodes and restores its exact Taylor convolution in each requested slot. This removes the preceding allowance. With the published caps it gives \(X_{229}<-4.30\), \(X_{230}>16.88\), \(X_{231},\ldots,X_{261}>24.52\), \(X_{262},\ldots,X_{271}>20\) and \(X_{272}>19.9663\). The onset dichotomy uses strict positivity. A failure at 273 would force onset at least 274. If a later failure occurs the same lower bound remains valid.

## 4. An improved price without a trajectory run

Use the original radius 1.17 and the tighter cap in Section 791 first. At order 273 the center is 24.096909748 to the shown precision. The finite replacement costs .00598212, the auxiliary alias at most 4.54304 and the second alias below \(2\cdot10^{-19}\). The **measured** price is 47323.7588, of which 1686.96943 comes from ordinary residuals, 45636.7894 from the terminal and less than .000001 from the fold. Each of the two large charges separately prevents a proof by this estimate.

There is a more economical auxiliary radius. In Section 790 take \(N=18500\), \(g=1.19\), \(x=g/4096\), \(h_0=x/(1-x)\). In the first arc use \(t=|hv|\) before bounding it. The majorant \(|h|/(1-e^{-|h||v|})\) increases in \(|h|\) and decreases in \(|v|\). Consequently
\[
 |s_j|^2\le\max\{h_0/(1-e^{-h_0(j-l)}),h_0/.74\}.
\]
The restriction of \(l=32\) to \(21\) at early sites again follows from the displacement estimate. For either auxiliary radius the broad disk already gives \(|s_j|<.0242\), so \(2|s_j|^2<.0012\) before restriction. This gives .02396 throughout after restriction, with .01982 enough at the new terminal. Use .023965 in the shift test with \(2.126/J\) and \(4.29/J\) for the displacement and gain. The delayed argument stays below .024. The rate-change and critical tests still hold.

The new product is below \(1.92\cdot10^{13}\), the state comparison below \(2.76\cdot10^{-105}\), and the converted comparison below \(5.31\cdot10^{-61}\). The three residuals are below \(5.36\cdot10^{-63},6.58\cdot10^{-61},5\cdot10^{-80}\) and the projected cap is \(4.70\cdot10^{-55}\). The smaller disk comparison still gives \(10^{-112}\). The calculation in [transfer130](../computations/transfer130.py) checks both parameter sets by reusing the pinned scalar inequalities. The new alias price at order 273 is below .000074. Even at order 274 it is below .020, though replacement there already costs 15.355 in round numbers. The single-slot proof extends to \(k=273\) with 694 and 14 in place of 695 and 15. Both barrier comparisons and the jet price still pass.

At the recorded center a certified mean charge below \(5.58\cdot10^{-1212}\) would suffice for \(X_{273}>.03\). A different center requires a new transform or a charge for the movement, at most .501 times mean absolute position change. No such tighter charge follows from the current data alone. Sections 844–845 give a near equality result for the class defined by the two original caps and the recorded disks. It allows all other Taylor coefficients to vary and imposes no stationary equations.

## 5. Limitations of uniform residual prices

Two tests explain why a much tighter observation certificate should retain residual direction or other extra information. In this section an exact solution always refers to the **finite** stationary problem on the specified branch. Neither test changes any stored evidence. Neither asserts that an extremizer is the solution selected by the physical equations.

### 5.1. Uncertainty in a clock square

If one retains only the terminal square and allows an additive perturbation to the clock, the following exact test applies. The prescribed position \(Y\) enters the upper return via
\[
 v=M+Y+\sigma(\log U-hv),\qquad U=(e^{hv}-1)/h.
\]
Add \(\eta(z)=\pm5\cdot10^{-1211}(z/\rho)^{272}\) on the right. The exact root moves by \(-\eta\) in \(Y\), since retaining the old \(v\) leaves the rest of the system unchanged. The change is below \(10^{-750}\) on \(|4096z|\le1.17\). Its normalized coefficient at order 273 has modulus
\[
 (W_{272}/a^{272})(5\cdot10^{-1211}/2)\in(107.78,107.79),
\]
since \(h/z\) has constant term one.

At the recorded proposals keep the *nominal* time midpoint \(v_0\). Its new residual is below \(1.5\cdot10^{-1210}\) on the observation circle. Dividing by .999 still fits the same \(2\cdot10^{-1210}\) square. Hence the old terminal evaluation encloses the translated terminal too, using the same proposed midpoint for the state. No ordinary or fold equation has changed. This ambiguity belongs to a model that admits clock error. The unchanged program computes \(v_0\) for the nominal clock only and checks the stronger \(10^{-1210}\) residual. It does not certify this altered equation. The argument would be invalid as a pair of executions of that program or a pair of exact solutions of the specified clock.

### 5.2. A lower bound even with exact terminal and fold

There is another test with the exact clock. It concerns **uniform error estimates for approximate solutions** using the sizes of the raw residuals. The candidate positions in this test are allowed to vary. It does not constrain what can be proved for the particular recorded dyadics by using their values and the full equations.

For each \(|z|=\rho\) let \(Y\) be the exact finite stationary position, and \(H_j(y)\) the upper trajectory obtained from the exact terminal state at prescribed position \(y\). Set
\[
 S=\sum_{j=8001}^{21000} j^{3/2}>2.3273\cdot10^{10},\qquad
 \theta_j=S^{-1}\sum_{8000<l\le j}l^{3/2}.
\]
The lower bound follows by integration. Put
\(\eta=\pm4\cdot10^{-1211}(z/\rho)^{272}\).
Prescribe \(Y+\eta\), take \(H_j(Y+\theta_j\eta)\) at the upper sites, and keep every state at or below 8000, including the other fold variable, unchanged. The terminal equation is exact since \(\theta_M=1\). The fold and all ordinary equations below 8000 are exact too. At each other ordinary site \(j\) the entire residual comes from the difference between the delayed states at \(Y+\theta_{j+1}\eta\) and \(Y+\theta_j\eta\).

Here are the estimates needed for that difference. For \(8000\le j\le M\), on the prescribed-position segment,
\[
 |s_j|^2\le1.10/(j-32)<1.11/j,\qquad
 |\partial_y s_j|=\left|\frac{s_j(1+hU)}{2(U-\sigma)}\right|
 <.68j^{-3/2}.
\]
Indeed \(|hv|<.135\), \(t/(1-e^{-t})<1.10\) at .135, and \(|1+hU|\le e^{.135}\). The same derivative bound holds when varying the time directly from \(j\) to \(v\), since the smaller denominator correction can then be omitted in the estimate. The spatial derivative of the degree-641 chart has component sum bounded by \(.207/.04\) by [the chart estimate](../computations/wide118.py) and \(l(.0118/.04)^{l-1}\le1\) for \(l\ge1\). The difference from the exact finite state is below \(3\cdot10^{-12}\) per component by the homotopy in [Section 627](../paper/Descent120.tex), using constant prescribed positions. The segment lies inside \(|y|<2\), leaving room for a Cauchy circle of radius \(1/2\). Hence
\[
 \|H_j'(y)\|_1
 <(.207/.04)(.68)j^{-3/2}+12\cdot10^{-12}
 <3.53j^{-3/2}.
\]

For completeness the changed states satisfy the large-site linear guard. The critical pair at first order is \((\ell/\tanh\alpha_0,\ell)\), of absolute sum greater than three and individual magnitudes below 2.23. The chart majorant leaves at most
\((.207-3(.04))(.0118/.04)^2\)
for higher spatial orders. Cauchy bounds the variation of the first coefficients after multiplication by the argument by
\((.207/.04)\rho(.0118)/(.007-\rho)\).
The critical linear motion due to time costs at most
\(2.23(32)(.68)8000^{-3/2}\).
Together with the homotopy error these cost less than .009, and each state component is below .054. The unchanged states are on the original analytic branch.

To bound the delayed Jacobian in the raw equations write \(w=1+d,\ c=\tanh\alpha\). Its two functions up to sign are
\[
 (2-c)d+wT,\qquad e^{-4\alpha+\alpha T}
 \left(\cosh(\alpha w)+(2+c-T)\frac{\sinh(\alpha w)}w\right).
\]
Their entries on the segments are below 1.4 in modulus. Indeed \(|\alpha-.9575|<.001\) gives \(|c-\tanh(.9575)|<.002\) by the derivative on this disk, and \(|e^{-4\alpha}|<.03\). The hyperbolic terms multiplied by \(e^{\alpha T}\) and their first derivatives are bounded by \(e^{1.108}<3.1\) using \(\sinh(\alpha w)/w=\alpha\int_0^1\cosh(u\alpha w)\,du\). Also \(|2+c-T|<3\). Thus the maximum raw incoming residual is below
\[
 (1.4)(3.53)|\eta|/S<8.63\cdot10^{-1221}.
\]
This is smaller than every recorded \(R_i\), whose minimum exceeds \(9.38\cdot10^{-1221}\). The position changes coherently across the circle. Its exact normalized order-273 effect has modulus between 86.22 and 86.24 by the same half-factor as above, with no earlier change. This rules out a uniform bound below 86 for this residual model even with zero terminal and fold errors. The candidates are inexact solutions and the construction gives no second stationary root. It does not say where the true unknown coefficient lies relative to zero.


### 5.3. Consequences for one angular difference

One can preserve a common head in the simpler disk class even when the measured radii are used point by point. Take
\[
 C(w)\pm 2.2\cdot10^{-1210}(w/a)^{272}
\]
as the first summand and zero as the second. At each node the perturbation fits since \(2.39\cdot10^{10}R_i>2.2\cdot10^{-1210}\). Both sums meet even the revised cap at 1.19. For \(C\) multiply its bound at 1.17 by \((1.19/1.17)^{428}<2000\). The perturbation costs below \(10^{-740}\) there. Every earlier coefficient is the same for both examples, namely the recorded interpolant coefficient. No assertion is made about equality to the unknown exact physical head. The effect in \(X_{273}\) exceeds 948 in each direction with no aliases. This option avoids assigning a different phase to the errors of different magnitudes.

The angular consequence of the **distributed** example is independent of any assumed head values. With the reserve fixed, the identity for \(d_m\) in [Prices128](../paper/Prices128.tex) and \(y_m=d_m-g_m\) in [RelativeAngle128](../paper/RelativeAngle128.tex) give an absolute change in \(y_{271}-\frac{251}{275}y_{269}\) exceeding
\[
 86.22\cdot226\cdot227/(271\cdot270)>60 .
\]
This already holds for the approximate paths in Section 5.2 with the exact earlier head. It holds also after subtracting a fixed cut term. Thus an error estimate based on uniform magnitude tolerances alone cannot make this signed difference accurate to one unit for arbitrary admissible approximate paths. A bound on the actual adverse part needs its direction or additional structure. The construction only measures sensitivity of the difference and supplies no lower bound on the physical adverse energy.

## Reproduction and scope

Run `python -B transfer130.py` in the working edition with assertions enabled and the same python-flint environment as the original checks. This reads the old evidence and checks scalar inequalities, Fourier data, interpolation costs and the arithmetic of both perturbation tests. It performs no new site sweeps. Analytic continuation, the majorant hypotheses and the inverse bounds remain mathematical inputs.
