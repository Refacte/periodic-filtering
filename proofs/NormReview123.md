# Projected contours, boundary energy and a moment obstruction

[Section 669](../paper/Project122.tex) · [Section 671](../paper/Norm122.tex) · [New results](../paper/Euler123.tex) · [Alternative checker](../computations/normcheck123.py) · [Output](../computations/normcheck123.log)

Theorems 219 and 220 survive the following review. The continuation and physical norm bounds remain hypotheses. Sections 679–681 give a physical counterexample to one possible positive measure approach and a new conditional method of bounding the tail.

## 1. Theorem 219

Line numbers refer to [Project122.tex](../paper/Project122.tex). Retain the analytic assumptions of [Sections 560 and 566](../paper/FurtherReviewed116.tex) and the orientation of the physical sign from [Section 569](../paper/Energy116.tex).

**Lines 4–11.** Keep the coefficient index \(m=n-2\) fixed throughout. The putative sign is that of \(C_m+d_m=w_nx_n/b\) since \(b>0\) and \(w_n>0\). The Section 659 scale introduces the factor \(m(m-1)/(227\cdot226)\). Divide by this factor once to use the numerical values. The angular norm \(E\) and the cut norm \(Q\) have not yet been divided by \(b\).

**Lines 12–21.** On substituting \(t=(1+u)^{-1}\), the integral of the unnormalized density becomes
\[
 \int_0^1(1-t)^{10}t^{j-11}\,dt
 =\frac{10!(j-11)!}{j!}
 =\frac{1}{(j-10)\binom j{10}}.
\]
The endpoint of the upper cut occurs at \(t=1/\rho\). The density defining the norm still uses the entire interval \([0,1]\), because the jump vanishes by extension on the omitted part. Renormalizing the density after this truncation would change the Gram matrix. The factor \(2\pi i\) belongs in the jump. Parameterizing a negative cut by \(z=-(1+u)\), the product of \(z^{-m-1}\) and the differential gives relative factor \((-1)^m\) before any bank convention. A fixed choice of bank signs consequently gives the same jump density throughout one parity.

**Lines 23–35.** These are three sufficient budget pairs. Testing the coefficient hypothesis alone cannot invoke the theorem. For \(\delta=1.12\), the numerical comparisons in [signs122.log](../computations/signs122.log) use \(n=241,\ldots,246\), not the orders 239 through 244 of \(B\).

**Lines 37–47.** The logarithmic terms left after the subtraction allow the two inner circles to shrink. The bounded outer joins and bank hypotheses permit the limiting outer integral. The best low polynomial exists by finite-dimensional orthogonal projection in angular \(L^2\). Its angular modes are at most 226 and it has no jump. With the normalized outer measure \(d\theta/(2\pi)\), Bessel's inequality controls the **sum of squares** of the positive high modes. Taking an individual upper bound on each mode instead would not yield the displayed subtraction estimate. On the cuts the exponent \(j-m\) undoes the denominator of \(P_j\) precisely.

**Lines 52–64.** Subtract \(\sum_i\lambda_i d_i\) from \(d_m\). One real vector \(v\) acts on the two error sources, and the triangle inequality is applied after forming these differences. With \(f_s=(1+u)^{j-s}\), the identity
\[
 \langle f_s,f_t\rangle_{P_j}=\beta_{s+t-j}/\beta_j
\]
gives \(\beta_j\beta_{s+t-j}\) in the squared charge. This checks the square root and both powers of \(b\). Complex jumps are allowed by Cauchy–Schwarz. Changing the jump independently for each \(s\) would destroy the cancellation.

**Lines 66–80.** The positive diagonal term makes the three-by-three system invertible for every submitted budget pair. Its equation has right side \(K_{sm}\) since \(v_i=-\lambda_i\). The proposal minimizes a quadratic proxy. The final check separately prices the observed data, the outer norm and the jump norm. The original [project122.py](../computations/project122.py) uses an interval matrix inversion followed by midpoints. The new checker evaluates the determinants by the three-column formula, takes rational proposals on a grid of spacing \(10^{-8}\), and evaluates the full quadratic form with all sixteen products included. The proposal uses floating point for rounding only. Any of the possible rounded values must pass the final interval test. The two parities together give 655 target indices in every row. The maxima of the resulting relative charges are below .86, .963 and .982. With all weights zero, they exceed 3.55, 2.80 and 4.42 respectively.

**Lines 82–90.** The zero-weight jump charge involves \(\beta_{2m-j}\), which decreases with \(m\). Testing \(m=900\) covers the even tail and bounds the first odd tail from above as well. The outer charge decreases. All eleven signed amplitudes are positive. The zeroth term is one for odd \(m\) and \(1+2K/b\) for even \(m\). The geometric debit at \(m+1\) divided by the debit at \(m\) is
\[
 \frac{2\pi^2}{R_g(m+1)}
 \left(\frac{m+2}{m+3}\right)^{3/2}.
\]
This is below one throughout the range. Thus .1 versus .99 has strict slack.

## 2. Theorem 220

Line numbers refer to [Norm122.tex](../paper/Norm122.tex).

**Lines 4–11.** For a fixed tail the square terms are \(O(m^{2t-22})\), summable for \(t<10.5\). The endpoint cannot be added under the stated decay alone, as \(d_m=m^{-11}\) shows. Lower modes are projected out before taking this norm.

**Lines 13–32.** A failed sign requires \(d_m\le-C_m\), with \(C_m>0\) on the entire tail. The exact least cost at a specified mode is \((m/j)^t C_m\). A singleton supported there attains the cost and satisfies the decay. It also preserves earlier modes. Thus equality at \(t=t_j\) works for the open ball, and the closed ball fails at \(m=j\) whatever the exponent. These witnesses need not obey the nonlinear stationary equation. Restricting the comparison class to a fixed nonzero asymptotic constant, for example, would require a separate equality analysis.

**Lines 34–43.** In [endpointtest122.py](../computations/endpointtest122.py), interval logarithms check each quotient. The independent checker compares integer powers
\[
       (C_m/C_j)^{10000}(m/j)^e
\]
to one using \(e=42081,42084\) and \(41832,41836\). At the first competitor the lower exponents give less than one and the upper exponents give more. Everywhere else before 600, even the lower exponent minus 110 gives more than one. At 600 the previous ratio proves geometric decrease and \(C_m>.99\) thereafter. The fourth power alone suffices in this range. This establishes both thresholds and the stated .011 gap.

**Input audit.** The new script takes the enclosures for \(K,L\) in [endpoint111.log](../computations/endpoint111.log) and uses the two real parity formulas for the zeroth term. For degrees 1 through 10 it reads the [fixed decimals](../computations/diag114-34.txt), forms the oriented numerator separately for both parities, and charges the relative \(10^{-7}\) from Section 560. The [original endpoint check](../computations/multi115.py), lines 128–139, tests the relative error on the parity numerator after the signs are combined. This is stronger for the present purpose than separate estimates on its two summands. These inputs are shared with the manuscript. The present review does not independently rederive the analytic continuation or the endpoint trajectory.

## 3. An actual negative test for the residual moment hypothesis

The monotone decrease in the last six accurate data could suggest a positive moment law. A necessary condition on either parity would be the positive semidefiniteness of every Hankel matrix of its moments. We test this property on four adjacent starts, using only \(m=227,\ldots,242\). The [new proof](../paper/Euler123.tex) uses four-by-four matrices and square polynomials. The witness vectors are integers and the conclusion does not depend on their method of discovery.

The [stored physical values](../computations/allorders122.log) have already combined the gauge, trial, stationary solve and finite-replacement costs. The transformation back to the units of \(d_m\) is
\[
 d_m(c)=X_{m+2}\frac{227\cdot226}{m(m-1)}
 -\sum_{k=0}^{10}\frac{A^k h^*_{m+2,k}}{\pi b(m)_k}
 +c\,\frac{(A/R_g)^{m+1}}{R_g m!\, b (m+2)^{3/2}}.
\]
For the square coefficients \(u_l\) all orders \(j+2l\) have the same unknown amplitudes. Multiplying out each \(d_m\) as an unrelated interval can lose the sign of the smallest witness. Contract \(\sum_l u_l/(j+2l)_k\) first and apply the common amplitude once. This uses a mathematical identity on each parity, with no assumed sign of the individual summands.

For the witness \((14,-110,195,-100)\) the four slopes with respect to \(c\) lie below \(-1314,-557,-233,-96\). At \(c=.0485\) the corresponding values are strictly negative. Even allowing the geometric amplitude to move arbitrarily cannot repair the first odd-parity matrix. The two further witnesses at \(c=.04829\) have slopes of opposite sign, covering the whole real line. These tests rule out positive moment measures even on the full real axis for the stated starts. They do not exclude later representations, signed measures, a positive jump plus a separate analytic remainder, or physical positivity beyond these orders.

## 4. An Euler difference estimate and its limits

The second new argument uses the difference in Section 680. The homogeneous ratios for \(d_m\) are \((m-11)(m-12)/[m(m-1)]\). Multiplying by \((m)_5/(246)_5\) changes the denominator to \((m-5)(m-6)\). At the generating-function level the delayed term of
\[
 \theta(\theta-1)-z^2(\theta-9)(\theta-10)
\]
has coefficient \(-(m-11)(m-12)\) because the inner derivatives act at degree \(m-2\). Applying the outer factor \(m(m-2)(m-3)(m-4)\) then dividing by \(2(246)_5\) gives exactly \(r_m\) on the coefficients of \(D_*/b\). Moving \(z^2\) through the derivative factors would change this polynomial. The operator cancels the first omitted reciprocal falling factorial separately on each parity.

For \(y=\Xi-h\), summing \(y_mr_m\) from 245 through \(M\) incurs no lower boundary term because both \(y_{243}\) and \(y_{244}\) vanish. The next two upper boundary debits may be freely added in a lower estimate. Since \(m q_m<m-12\), the diagonal retained in the calculation is at least \((2m-(m-12)-(m+2-12))/4=11/2\). This bound is asymptotically attained. To check the taper in Section 681, write \(y_m=m^{-1/2}\chi_m\). Then
\[
 r_m=\frac{\sqrt m}{2}
       \{\chi_m-q_m(1-2/m)^{-1/2}\chi_{m-2}\}.
\]
On the interior the second multiplier equals \(1-11/m+O(m^{-2})\). On the taper the change of \(\chi\) is at most \(2/M\) and the multiplier is \(1+O(1/M)\), giving bounded total squared contribution there. Each individual witness coincides with the homogeneous solution eventually. Its implied asymptotic constant in the big-O bound is allowed to depend on \(M\). The sharpness refers only to the linear norm inequality for the prescribed class.

The upper bound for \(h\) uses the seed itself only as initial data. The norm starts two indices later on each parity. Summing from \(l=0\) would repeat the seeds and invalidate the quoted estimate. Since \((m-i)/(246-i)\ge m/246\) for \(m\ge246\) and \(0\le i<5\), the fifth falling multiplier controls the weight \(4.21\) starting precisely where needed. The sufficient radius 110 is rounded down. It is not claimed optimal.

**What remains.** The infinite physical norm of this differential expression is unknown. Qualitative endpoint decay guarantees its finiteness. For a quantitative countertest, adding a single arbitrary multiple of \(z^{246}\) to \(D_*/b\) preserves every datum through 245, the endpoint logarithmic multipliers and the residual decay. It changes \(r_{246}\) by 123 times that multiple and can force a sign failure at order 248. A proof using the physical recurrence or some independent global analytic estimate is therefore necessary to extract a bound from the present information.

Run `python -B normcheck123.py` from the [computations directory](../computations/README.md) using Python 3.12 with python-flint 0.9.0. The checker accepts the physical observations and the earlier endpoint enclosures. It records no independent full traversal of the stationary circle.
