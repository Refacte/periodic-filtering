# Four additional physical coefficients

[Computation](../computations/jump125.py) · [Transfer and coefficient checks](../computations/coeff125.py) · [Check results](../computations/coeff125.log) · [Baseline proof](MultiAudit115.md)

These are proofs using the same critical solution, orientation, and normalization inputs as Section 560. The complete numerical return calculation uses twelve tracks and 120000 implicit steps. Each successful trajectory requires all the residual, branch and join inequalities in the generator. The short replay reads the saved projection and chart. A full regeneration is available with `python -B jump125.py --all` in the [computations directory](../computations/README.md).

## 1. Changes in the proof through order ten

Use \(r=2^{-24},\ \eta_m=5000r/m\) for \(m\ge5000\), order 14 and spatial degree 221. The norm is the sum of coefficient moduli weighted by \(\eta_m^j\) for \(0\le j\le14\). The new [chart](../computations/chart125.json) supplies the same bounds as MultiAudit115 Parts 1–2 on the sums at .23 and .15 and their differences from the critical degree-60 chart. Consequently the time, current inverse, fast gain and nonlinear constants there apply in the new algebra. Products use the quotient by degree 15. In particular the chart change is measured at the same argument.

The residual has spatial order at least 222. In the strip the bound becomes \(2\cdot10^5(5.025/\sqrt{R_j})^{222}\) at \(R_j=\max(56,|Y+j|/2)\). Its sum after multiplication by \(R_j^{3/2}\) is below \(10^{-27}\) by the 250-site comparison. The denominator in the tail integral increases with the power. The norm of the forced response in time is bounded by \(10^4\) times the weighted forcing on the same ball as before. At the negative end use \(W=(5.5/\sqrt m)^{222}\). The comparison \(4^{-m/10+4}<W\) holds at 5000 and persists since \(111/m<(\log4)/10\). The longer translated interval has the same new bound \(10^{26}m^{5/2}W\) on the difference of the two return times, before projection and coefficient extraction.

Identification with the high-line projections uses the analytic degree-221 chart first. The spatial tail in the comparison on the shrinking common mesh disks is \(O(m^{-111})\) by the ratio majorant. After weighting, inlet forcing and the outgoing time inversion cost at most \(O(m^{3/2})\) each, before removing the order-14 weight. Hence the discrepancy tends to zero. The periodic limit and character interchange hold as in MultiAudit115. Project the limit at height 68. The dyadic tail on removing the weight has exponent \(-111+5/2+14=-94.5\). At order 14 the cost is at most
\[
 e^{68\pi}10^{26}5000^{5/2}W_{5000}(2/r)^{14}/(1-2^{-94.5})
 <1.45\cdot10^{-13}.
\]
For the twelve samples the first two unwanted frequencies are 13 and \(-11\). The distance to the lower and upper height bounds is 12 and 19. Applying the periodic integral estimate to the limiting coefficients, the price is below
\[
 e^{68\pi}r^{-14}\left(
 \frac{e^{-156\pi}}{1-e^{-144\pi}}+
 \frac{e^{-209\pi}}{1-e^{-228\pi}}\right)
 <1.21\cdot10^{-19}.
\]

## 2. Implementation

The program runs the actual coefficient recurrences of prefix114, not an extrapolation from the model file. The raw chart uses \(N=109\), hence degrees through \(2N+3=221\), with cap \(221+15+12=248\). The multiplier index is \(110+15+4=129\). There are 130 slots at that stage and after division by the largest power 110 at least 20 remain. The position uses trial data through \(B_{16}\). For the retained position through 14 use only \(B_1,\ldots,B_{15}\). Section 559 and prefix114 give the same \(10^{-95}\) allowance per scaled coefficient as in MultiAudit115, by the stationary residual \(10^{-104}\), inverse norm ten, the \(3\cdot10^{-164}\) omitted correction and the small reciprocal of \(h/\epsilon\).

The input and output time roots use the \(10^{-247}\) residual test and the \(10^{-240}\) inflation. For the constant term of the return the distance to the critical degree-60 chart at each site is checked below \(10^{-11}\). The critical inverse criterion of MultiAudit115 then identifies the constants. At positive degrees the same constant Jacobian identifies the solution of the forced triangular system uniquely. Each raw step and input recentering error is below \(10^{-229}\) in scaled norm. Include the second row normalization and the delayed input at the first step. Since \(R_j<2600\), the weighted forcing is below \(4\cdot10^{-220}\). The join error is below \(10^{-225}\). Its time conversion costs at most \(10^6 2600^{3/2}\) by the frame inverse and time derivative there. Even after \(e^{68\pi}r^{-14}\) the two charges together cost below \(1.15\cdot10^{-20}\). With the preceding two bounds the inflation of \(10^{-11}\) per unscaled projected coordinate is sufficient.

The [observations](../computations/proj125.json) are balls enclosing the displacement coefficients. They are decoded at 950 bits. Their actual weights in the Fourier projection use the positive phase at the twelve horizontal offsets and the factor \(e^{68\pi}/12\). The conjugate reflection acts on coefficients. Keep the extra reciprocal coefficient before computing \(1/\epsilon-1/h\). The two oriented terms combine as \(-(-1)^j l^*_j-(-1)^n r^*_j\). The signs of the combinations at the highest four orders are tested on both parities, keeping the whole interval for the smaller positive-end contribution. Its individual sign at order 14 is not resolved. The decimal model is used only for a secondary comparison.
