# The real orbit, terminal estimates and fold constant

This review checks Theorem 94 line by line against [Expansion103.tex](../paper/Expansion103.tex) (T), [Constant103.md](Constant103.md) (C), [constant103.py](../computations/constant103.py) (V) and [psecond103.py](../computations/psecond103.py) (S). Line numbers include blank lines. The extra test [tail104.py](../computations/tail104.py) (A) has a [12-line transcript](../computations/tail104.log).

**Verdict.** The stated intervals survive. The terminal recurrence actually gives a smaller derivative allowance, proved in Part 2 below. One sentence in T82 and C128 needs a qualification about what was tested. V checks the expanded coefficients only on its final forward result and uses overlap for the adjoint slope. Its displayed theorem follows from those computations. A checks every stated interval separately at both lengths in both orders, then uses a third calculation at odd length 1001.

The hypotheses are the previously established physical curve and critical compatibility equations, the right solution and frame in [Infinity100](Infinity100.md), the finite analytic deformation of [Chart102](Chart102.md), the existence and decay of the first variation in [Shift102](Shift102.md), the selected compact continuation of [Contour100](Contour100.md) and interval inclusion for Arb. In particular the critical approximate solution must be the polynomial of the **same** degree and normalization. This audit does not replace those results with numerical existence assumptions.

## 1. Scale and normalization

**T3–21, C5–23.** The physical center has linear coefficient 1. The cubic relation of Shift102, lines 48–58, gives \(H=(1+h\rho_h)/(2l_h^2)\) with \(H=h[w^3]t\) and \(H(0)=1/(2l^2)\). The logarithm is real near the origin on the physical germ. Write
\(H/H(0)=1+v h+w h^2+O(h^3)\).
Then
\[
  2p=(\rho-v)h+(\rho'_0-\rho^2/2-w+v^2/2)h^2+O(h^3).
\]
The coefficient of \(h^2\) here is exactly \(p''(0)\). In particular neither the \(v^2\) term nor the \(-\rho^2\) term gets an extra factor of two.

**T23–37, C136–148.** Independently expanding
\[
 p(h)+\tfrac12\log(h/\epsilon)+\tfrac12 h\rho_h\log h
       -\tfrac12 h\Omega_h
\]
gives \(5/48\) from the second term and \(\rho/4\) from the analytic part of the third. The last term contributes \(-\omega/4-\Omega'_0/2\) at order two, with \(h=\epsilon+\epsilon^2/2+O(\epsilon^3)\). Thus
\[
 K=(p'(0)+p''(0))/2+5/48+\rho/4-\omega/4-\Omega'_0/2.
\]
The second-order single logarithm in the log radius is \(-(\rho'_0+\rho/2)L/2\). Exponentiating adds \((\rho L+b+\omega)^2/8\), hence the expanded constant is about \(0.59187734136\) whereas \(K\) is about \(0.30149550884\). The conversion uses \(b=\gamma_0-\gamma/2\), not \(\gamma_0\) alone.

**S14–33.** The source substitutions are guarded by occurrence counts. The code raises the mesh cap of [singlelog102.py](../computations/singlelog102.py) to 5, extends the critical scalar equation through degree 4 and the physical recurrence through 7, and retains four terms after division by the simple odd factor. A binary product in the scaled coordinates requires an extra \(h\) if the output degree is odd or the first input degree is even. At odd degrees the first factor is stripped analytically before summation. This is essential when taking the quintic ratio. In particular the computation does not divide a numerical ball around zero by another such ball.

**S36–93.** The uneliminated check uses \(k e_k=\sum_{i=1}^k i\alpha(t_i\pm a_i)e_{k-i}\) and series division by \(1+a\). The coefficient matrix is affine in the current pair because products using a positive index twice exceed the current degree. If its rows are \((u,w),(v,r)\) and the independent terms are \(f,g\), the center numerator is \(vf-ug\). At degree one the kernel gives \(a_1=-w/u\). At degree two the determinant has nonzero constant. At degree three the exact zero follows from the critical odd kernel, while the code checks a strictly nonzero linear term. Dividing the determinant by \(h\) leaves the coefficient of the scaled cubic known through order two. The rate recursion uses \(d=\partial_\alpha\det M(-1)\), where the substitution \(-1\) stays fixed for this partial. Its comparison uses the separate physical scalar equation.

**S96–149.** In addition to the cap checks, the code tests the physical rate through order three, the scaled cubic through order two, the derivative from the quintic identity against the full finite inverse, and the two logarithmic scale derivatives. The last seventh-order test does not enter \(K\). Restoring the shared precision and series cap in the final block matters when the module is imported partway through V. These computations share the critical scalar root and some jet data.

## 2. Terminal inequalities on the entire ray

Let \(b_x=(25/x)^{30}\). Throughout this part \(x\ge100\), the norm is maximum norm and the frame is applied after taking physical derivatives. The \(x\) here includes the trial fold location. Neither stationary width nor stationary center is being differentiated across a fold.

**T41–45, T55–61, C25–42.** The map \(u\mapsto x+\rho\log u\) preserves \([x,2x]\), since \(2\log(2x)\le x\), and has derivative at most .02 there. Differentiating the inverse coordinate in Shift102 (2) gives
\[
 (1-\rho/u)u_x=1,\qquad
 (1-\rho/u)\dot u=u^2/2-\rho u+\rho'_0\log u,\qquad
 \partial\xi=-\xi\,\partial u/(2u).
\]
The sign on \(-\rho u\) uses the last logarithm in that coordinate. For \(u\ge100\), \(|\dot u|\le(u^2/2+4u)/.98\) using \(|\rho'_0|<2\). This gives \(|\dot\xi|<.4\sqrt{x}\). The spatial bound is even smaller. The jet derivative at fixed argument costs at most \(1.55(1+|a_0|)<5\) in the .25 weighted norm. A Cauchy derivative on the proposal costs at most 15. Both proposal derivatives therefore fit the \(20\sqrt{x}\) allowance at \(x\), and \(20\sqrt{x+1}\) at the next input.

**T48–49, C44.** The second row in the present estimates is divided by \(\alpha^2\). On the proposal and both short segments the input norms are below .7 by the .27 polynomial bound and the old error estimate. In the notation of Chart102, lines 64–65, each derivative through order two in inputs of \(e,b\) costs at most 12 by the exponential and integral formulas. For the current row the multiplier of \(b\) has modulus below 2, for the delayed row below 4 with prefactor \(r<.03\). Thus each Hessian entry for the current second row costs at most \(12(1+2+2)/.95^2\), leaving room for all four entries in the maximum-norm Lipschitz estimate 1000. For one rate and one input derivative, each of \(e,b\) costs at most \(12(2+2.4)\). Even allowing one derivative on \(\chi\), one on the linear multiplier, and \(|(\alpha^{-2})'|<2.34\), the current row sum is below \(2[(4\cdot12\cdot4.4+12)/.95^2+2.34\cdot4\cdot12]<1000\). The delayed row is smaller after including \(|r'|<.12\). The first rows are elementary. This also bounds the variation of the direct rate derivative with respect to the inputs by equality of mixed partials.

Put \(e_x=3\cdot10^{-17}(36/(x+20))^{20}\). Infinity100 bounds the change of either input from its polynomial by \(e_x\) or less. The Jacobian change costs \(1000e_x\) before framing, \(3000e_x\) after framing. These bounds survive averaging over a real joining segment. The proposal inverse costs \(5/2\) and its transfer norm is at most \(1+5/x\). Since \((5/2)3000e_x<.01\), the new framed inverse costs at most 3. Subtracting the two transfer equations costs at most \(3(3000e_x)(2+5/x)<1/x\), so the new gain is at most \(1+6/x\). Both tests reduce to \(x=100\) by monotonicity of \(e_x,xe_x\). The old frame and its inverse are bounded along the ray by the explicit frame \(P_0(I+\xi S_0)\) and \(\|S_0\|<.49\).

**T49–53, C46–55.** In frame units the residual contributes at most \(3\cdot4\cdot10^{-25}(5|\xi|)^{61}\le1.2\cdot10^{-24} b_x\). The sixth-power gain bounds the product by \(((x+j)/x)^6\). The initial \(O(x^{-20})\) estimate kills the remote endpoint. Summing \((1+j/x)^{-24}\) costs at most \(1+x/23\), enough for the stated value bound.

There is also a direct comparison proof. Write \(D(x)=1+6/x\). For \(p>6\),
\[
 x\{1-D(x)(1+1/x)^{-p}\}
 \ \ge\ \frac{p-6}{1+(p-6)/x}
\]
whenever \(p-6\ge1\), by the two Bernoulli bounds for powers 6 and \(p-6\). For \(p=29\) the right hand side exceeds 12, so \(10^{-25}x b_x\) dominates its next value times \(D(x)\) plus the framed source. Iterating the excess over this comparison function to infinity proves the same bound. Returning from the frame costs at most 3.

**T61–65, C57–62.** The physical defect variation at fixed \(\xi\) vanishes in orders 1 through 60 by the analytic equations. In particular the omitted degree-one second row cancels along the physical curve. The absolute sum in orders 61 and above at .2 is at most \(3(6\cdot10^{-23}+10^{-32})\) by [jet102.py](../computations/jet102.py), lines 50–82, and the parameter Cauchy bound of Chart102. The factor 3 allows the two direct directions with weights \(1,|a_0|<2\). For the critical defect derivative in \(\xi\), each order \(k\ge61\) costs an extra \(5k(5|\xi|)^{k-1}\) relative to its .2-weighted coefficient. Factoring \((5|\xi|)^{60}\le b_x\) leaves at most \(5k\,2^{61-k}\le305\). This explains exactly which power is lost on differentiation. Evaluating the critical defect at a moving argument therefore costs at most
\[
 d_x b_x,\qquad
 d_x=1.81\cdot10^{-22}+305\cdot4\cdot10^{-25}\sqrt{x}.
\]

**T65, C64–68.** Subtract the differentiated equations in physical coordinates. The homogeneous part uses true Jacobians. Each source block contains the Jacobian change times the proposal derivative and the variation of the direct rate derivative times \(a_0\) (zero for the spatial derivative). Since \(x b_x\) decreases, the bound after preconditioning, for both blocks combined with the moving residual, is
\[
 3\{d_x+2\cdot1000\cdot3\cdot10^{-25}x(20\sqrt{x+1}+2)\}b_x
 <4\cdot10^{-21}x^2 b_x .
\]
Divide by \(x^2\). Every term decreases, including \(\sqrt{x+1}/x\), so the exact test at 100 in A16–27 suffices. With the old \(10^{-19}\) source the exponent in the integral comparison is 22, yielding \(1+x/21\), as claimed.

For a stronger estimate apply the preceding pointwise comparison with \(p=27\). Now \(21/(1+21/100)>120/7\). The framed derivative error is bounded by \((7/3)10^{-22}x^3 b_x\) since multiplication by \(120/7\) supplies the needed \(4\cdot10^{-21}\). The remote term is again zero in the limit. For the spatial derivative apply Cauchy on unit disks to the critical error. For the mesh derivative use Shift102, lines 100–118, at a fixed point first, then let that point tend to infinity. The correction derivative is \(O(x^{-16})\) and differentiating the frame against the undifferentiated correction costs \(O(x^{1/2-18})\). Both survive the sixth-power product. Thus
\[
 \boxed{\|\partial Z-\partial s\|\le7\cdot10^{-22}x^3 b_x,\qquad x\ge100.}
\]
This strengthening needs no assumption about a uniform Taylor remainder in the mesh. The calculations below deliberately retain the original larger derivative allowance.

## 3. The finite transport and collision

**T68–73, C70–84, V1–95.** V10–27 uses the two rate columns with the physical sign \(-L^{-1}K\). The logarithmic parameter has zero-based index 118. Undoing the column weights multiplies by \(4^j\). The frozen center degrees 3 and 59 remain zero in the variation. V28–51 gives ordinary two-by-two operations, maximum row sums and Horner's differentiated recursion with the old value used before updating it. V52–74 turns Newton proposals into enclosures with a residual doubled on \(u\ge25\), where the contraction factor is below \(2/25\). The argument is \(y+j\) with opposite sign at odd shifts. At fixed \(h\) the argument derivative includes \(u_x\), and the additional mesh term includes both the polynomial variation and \(\dot u\).

In V76–95 the second row is unscaled. For \(w=1+A,\ v=\chi+2s-T\) and \(f=e+vb\),
\[
 f_A=\alpha w b+v(\alpha e-b)/w,\qquad f_T=\alpha f-b,
 \qquad f_\alpha=Te+w^2b+v(Tb+e)+(1-\chi^2)b .
\]
The delayed rate derivative of \(-rf\) is \(r(4f-f_\alpha)\). The variation of the discarded scale factor multiplies the total residual, zero on the solution. Before subtraction the sum of the two constants vanishes identically along the parameter curve, hence so does its derivative.

**C86–93, V96–105 and V121–162.** The Newton proposals can be arbitrary. At \(j\ge19\), \(x=y+j>20\), so the coarse true box follows from Infinity100. For smaller positive \(j\), the tile lookup using a floating proposal is followed by checks of the sign, real edge, full interval containment and normalized disk. The real solutions there are on the regular side of the cut. The value enclosure uses the hull of the current trial and the coarse box, and the delayed interval containing both the trial and the solution by induction. Averaging the Jacobian separately on each line segment keeps all entries in the interval matrix. The inverse checks exclude zero determinant. Thus with \(L=(D_jP_j)^{-1}\) and next frame \(P_{j+1}\) the new radius
\[
 \|L\,\mathrm{defect}\|+\|L E_jP_{j+1}\| e_{j+1}
\]
controls the selected solution in frame units. The starting radii charge midpoint error and the frame inverse, and the conversion back multiplies by the correct frame norm. Merely checking a small defect would not select a branch.

**C95–106, V163–186.** The derivative matrices now enclose the true pointwise matrices. The derivative center is a proposal and its residual is charged. The actual chain in framed coordinates is \(w_j=M_jw_{j+1}+v_j\), with \(M_j=-L_jE_jP_{j+1}\) and \(v_j=-L_jc_j\). The loop records decreasing \(j\), so reversing that list visits increasing \(j\). For two steps the source is \(v_1+M_1v_2\) and the product is \(M_1M_2\). V181 precedes V182, in precisely that order. The final frame is the identity and the initial transformed derivative encloses its terminal error. Freezing the frames here is correct because the physical derivatives have already been taken.

**T75–80, C108–124, V106–119 and V187–218.** The first equation gives \(A=(T-G)/(2+\chi-T)\). V computes \(F_{TT}\) by multiplying the quadratic coefficient by 2 in the \(T\) coordinate. The earlier stationary enclosure in \(\zeta\) converts to \(.05\cdot.04=.002\) in \(T\), so the entire segment to the trial point lies in the .0021 test interval. The lower bound 2 on curvature gives a displacement at most \(|F_T|/2\). In fact integrating the strong convexity bound gives a value drop at most \(F_T^2/4\). Thus the manuscript's \(F_T^2/2\) and V198's full square are both safe. The endpoint signs enclose the unique collision. The second pass is over that whole argument interval. Eliminating the width sends a variation \(q\) at fixed inputs to \(q_2-D_{21}q_1/D_{11}\), which includes the direct rate contributions. Stationarity removes the remaining center term, giving \(-F_h/F_y\) with a strictly negative denominator.

**T82–88, C126–155, V209–244.** Both lengths check the location, forward slope and both evaluations of \(K\). V213 checks overlap of slopes, and V233–243 checks the expanded coefficients for length 850 in the forward order. A30–57 checks all six targets individually for each of the four combinations, including containment of both trial endpoints in the full argument ball. Overlap of two balls alone could not imply a radius bound for either one.

## 4. Additional attack on the implementation

A60–114 uses elementary exponential factors and power series in each input or in the rate to recompute all derivatives of the **scaled** system. In particular the derivative acts on \(\alpha^{-2}\) even off the exact solution. The terminal argument has negative character at odd length 1001 and its two derivatives are obtained by substituting a degree-one series in the physical proposal using the quintic expression for \(\rho'_0\).

A117–149 refines values with the new residuals and Jacobians. It composes affine maps in adjacent balanced pairs, using \((M,b)\circ(N,d)=(MN,Md+b)\). The spatial derivative uses only the linear part. A152–194 substitutes the perturbed delayed pair and rate **directly into the eliminated scalar residual** for its directional derivatives. The scaled curvature and scaled argument slope are checked afresh. The stationary location is tested by strict signs at both endpoints with half-width \(10^{-51}\). The final derivative pass covers the whole interval.

At 520-bit working precision the result at length 1001 lies within \(3.2\cdot10^{-41}\) of \(0.3014955088388839006382101497033363862694\) for \(K\), and within \(6\cdot10^{-41}\) of \(-0.2762384299754190273682812951260497235568\) for the slope, by the outward printout. All comparisons to the theorem targets use balls directly. This calculation reuses the critical polynomial, frames, scalar inputs, branch boxes and Newton proposals. It changes derivative evaluation, row scaling, terminal parity, multiplication order, length and working precision. These are redundant checks with common analytic dependencies.

As negative controls I also ran three in-memory changes, one at a time, at length 640 and half-width \(10^{-48}\) on the full argument interval. Replacing the terminal \(\dot u\) by zero in V67 gave an apparent \(K\) near \(-106314.13\). Deleting the multiplier derivative \(4rf\) in V95 gave about \(113769.83\). Reversing the matrix product at V182 failed the V185 overlap test. The first two errors affect both derivative orders at once. This illustrates why a separate directional-derivative check is valuable. None of the changes were made to the archived code.

To reproduce the positive checks from the package root use Python 3.12 and python-flint 0.9.0.

    python -B psecond103.py
    python -B constant103.py
    python -B tail104.py

The enclosure concerns the expansion coefficients. It supplies no numerical bound on the asymptotic remainder at a prescribed positive mesh.
