# The refined grid and the first undecided sign

[Paper](../periodic-filtering.pdf) · [Transfer proof](../paper/Return129.tex) · [Logical review](TransferReview129.md) · [Raw ledger](../computations/circle129/runs.jsonl) · [Evidence report](../computations/evidence129.log) · [Direct transform and signs](../computations/readout129.log) · [Why a small angular bound is still needed](../paper/Information129.tex)

## What changed

The outstanding 188 positions are the complement of the original 27 in [more128](../computations/more128.py). Each case was solved at higher precision. The latter 27 were also run again at this higher precision to allow a common transform of all the new ordinates. A conjugate pair gives two entries in the 429-term Fourier sum. Position zero is real and contributes once. There are 215 distinct proof sweeps and 215 independent positions. Only 188 were required for completing the old refinement plan.

The solver in [refine129](../computations/refine129.py) first reconstructs the old exact dyadic. It makes another correction at 1,220 digits. It then evaluates the residuals, time equation and terminal chart at 1,250 digits, including the full terminal ball. A proof sweep at each index checks 20,999 regular pairs and one fold pair, a total of 4,515,000 pairs. The proposal passes are not counted as proofs. Each job uses a fresh process. The chronology, reported exit, digest and coordinates are all checked. Each successful row is subjected to five adverse changes, 1,075 in all.

Let \(R_i,T_i,F_i\) denote regular, terminal and fold bounds. The stripped linear charge is
\[
 E_i=23900000000R_i+11500000T_i+4F_i,\qquad
 \overline E=(E_0+2\sum_{i=1}^{214}E_i)/429 .
\]
The [rational reader](../computations/evidence129.py) prices the upper endpoint of each printed ball. The units in the following output multiply the printed integers. The peak and mean rows refer to the recorded upper estimates.

~~~text
successful rows 215 required 188
regular peak index 158 peak <= 30 mean <= 17 units 1e-1221
terminal peak index 46 peak <= 1164 mean <= 921 units 1e-1218
fold peak index 75 peak <= 11 mean <= 4 units 1e-1220
shift squared peak index 205 peak <= 84 mean <= 65 units 1e-2336
stripped peak index 41 peak <= 13869 mean <= 10977 units 1e-1212
PASS old positions, new positions, five corruptions per node and both upper prices
~~~

The [integer proof](../lean/arithmetic129/Measured129.lean) checks a deliberately looser mean cap \(4\cdot10^{-1208}\), as well as the number and order of indices, individual allowances and the shifts. [The generator](../computations/witness129.py) compares direct decimal scaling with rational parsing. For the old positions also pay .501 times the shift, before summing. Even the worst allowed shift fits the old target of \(3.429\cdot10^{-1167}\). The program separately checks order 262 with these old centers. [The proof report](../lean/arithmetic129/Checks.log) covers the integer arithmetic. Data production remains external.

## Reading the transform

The direct transform takes the new exact dyadics with the negative Fourier phase, evaluating the logarithmic factor at each site. The second calculation transforms the raw ordinates on the whole grid and then convolves with the first 260 Taylor coefficients of \(-\log(1-z)/(2z)\), enclosing the rest by a geometric sum. These formulas agree at all 45 tested orders to within \(10^{-1325}\) in the unscaled Fourier readings. They share the grid and FLINT. Agreement tests the implementation of the transform, including the phase, exponent and factor of two. It gives no independent physical enclosure.

The fixed charges use a spatial disk only on the residual and a single output coefficient only at the last step. A common bound \(10^{13}\) for the full jet would be an equality at slot 269. The proof pays \(1.02\cdot10^{13}\) through 272 before switching to the single coefficient. [The remote check](../computations/spatial129.py) tests the disk and majorant. For aliases, the shorter auxiliary trajectory ends at 19,000 and the physical finite problem ends at 21,000. They are compared at the same position on the smaller disk. [The finite return check](../computations/bridge129.py) uses the larger disk for the shorter solution only.

The following are selected rows of [the full outward report](../computations/readout129.log). The center already has a radius. The four prices are additional estimated errors, not measured changes in the coefficient. The last two fields of each numbered row are the final lower and upper endpoints.

~~~text
mean bound [1.097639899e-1208 +/- 1.51e-1218]
229 center, remote, auxiliary alias, difference alias, measured, lower, upper [+/- 8.61] [1.191970e-154 +/- 8.33e-162] [5.080715e-107 +/- 1.01e-114] [1.738300e-129 +/- 1.66e-136] [2.450760e-176 +/- 3.57e-183] [-8.60940267619 +/- 9.47e-13] [-4.30523881044 +/- 3.99e-12]
230 center, remote, auxiliary alias, difference alias, measured, lower, upper [2e+1 +/- 3.12] [3.655105e-151 +/- 3.53e-158] [1.553532e-104 +/- 9.82e-112] [6.020128e-127 +/- 3.53e-134] [3.354274e-172 +/- 2.49e-179] [16.8819536319 +/- 1.91e-11] [18.7241520634 +/- 1.09e-11]
231 center, remote, auxiliary alias, difference alias, measured, lower, upper [2.8e+1 +/- 0.450] [1.115878e-147 +/- 3.66e-154] [4.729315e-102 +/- 4.43e-109] [2.075722e-124 +/- 1.05e-131] [4.570661e-168 +/- 1.45e-175] [27.5500158740 +/- 3.02e-11] [28.3350321276 +/- 2.08e-11]
261 center, remote, auxiliary alias, difference alias, measured, lower, upper [26.1755819987 +/- 9.10e-12] [5.455822e-44 +/- 3.99e-51] [2.122606e-28 +/- 2.30e-35] [3.906668e-49 +/- 4.64e-56] [6.904368e-45 +/- 6.39e-53] [26.1755819987 +/- 8.24e-12] [26.1755819987 +/- 9.10e-12]
262 center, remote, auxiliary alias, difference alias, measured, lower, upper [25.9699407949 +/- 2.57e-11] [1.465492e-40 +/- 3.30e-47] [5.685301e-26 +/- 1.06e-34] [1.185158e-46 +/- 9.33e-54] [8.277716e-41 +/- 2.70e-48] [25.9699407949 +/- 2.54e-11] [25.9699407949 +/- 2.57e-11]
269 center, remote, auxiliary alias, difference alias, measured, lower, upper [24.6645243081 +/- 3.95e-11] [1.327893e-16 +/- 3.33e-23] [5.049633e-9 +/- 2.63e-16] [2.516989e-29 +/- 7.65e-37] [2.646879e-12 +/- 1.95e-19] [24.6645243030 +/- 8.27e-12] [24.6645243131 +/- 1.29e-11]
270 center, remote, auxiliary alias, difference alias, measured, lower, upper [24.4955324062 +/- 3.28e-11] [3.459589e-13 +/- 4.36e-20] [1.311843e-6 +/- 3.67e-13] [7.406091e-27 +/- 3.01e-34] [3.077930e-8 +/- 2.26e-15] [24.4955310635 +/- 4.43e-11] [24.4955337488 +/- 9.75e-12]
271 center, remote, auxiliary alias, difference alias, measured, lower, upper [24.3305378028 +/- 4.95e-11] [8.979581e-10 +/- 3.84e-17] [0.0003395272 +/- 1.77e-11] [2.171037e-24 +/- 2.87e-31] [0.0003565773 +/- 3.30e-11] [24.3298416974 +/- 3.35e-11] [24.3312339083 +/- 3.47e-11]
272 center, remote, auxiliary alias, difference alias, measured, lower, upper [24.1694272302 +/- 1.99e-11] [2.322011e-6 +/- 4.10e-13] [0.08754747 +/- 3.53e-9] [6.340474e-22 +/- 2.23e-29] [4.115525 +/- 1.80e-7] [19.9663526036 +/- 4.70e-12] [28.3725018568 +/- 4.45e-11]
273 center, remote, auxiliary alias, difference alias, measured, lower, upper [24.0969097478 +/- 3.77e-11] [0.005982116 +/- 2.01e-10] [22.49029 +/- 3.86e-6] [1.844841e-19 +/- 4.81e-26] [47323.76 +/- 1.21e-3] [-47322.1583393 +/- 2.45e-8] [47370.3521588 +/- 2.88e-8]
old centers order 262, movement mean, return price, lower [8.00056267e-1168 +/- 4.78e-1177] [3.02279629 +/- 1.50e-10] [22.94512632 +/- 3.03e-9]
~~~

**First open sign.** At 273 the factor on the average measured error is approximately \(4.3114\cdot10^{1212}\). The two fixed prices of practical relevance are about .00598 for replacing infinity and 22.49 for the auxiliary alias. The measured term is much larger. The enclosing interval crosses zero. This is not evidence of a wrong sign and it does not indicate a second onset. The sign at 272 excludes permanent onset at 273. This is the reason for the gap in the alternative “230 or at least 274.”

### A specific local target at 273

Keeping the present Fourier centers and the stated fixed charges, a new weighted mean stripped error below \(3.5\cdot10^{-1213}\) would suffice for the next sign. Include .501 times each complex position shift if the new proofs are obtained at different dyadics. With the same analytic assumptions, the lower endpoint would exceed
\[
 24.0969-.005983-22.4903-2\cdot10^{-19}
 -4.312\cdot10^{1212}(3.5\cdot10^{-1213})>.091.
\]
Using the stronger \(2.02\cdot10^{-55}\) projected bound proved within Section 791 for the auxiliary trajectory reduces the 22.4903 term by the factor .202. This would permit a mean below \(4.4\cdot10^{-1212}\) and give a lower endpoint above .575. The actual mean \(1.09764\cdot10^{-1208}\) is about 2,495 times this latter target. A tighter time ball alone would still leave an incoming charge. This is a test for a future local calculation, and would move the unresolved interval by only one order. It does not change the angular obstruction.

## What is known about the physical differences

For the opposite parities beginning at 249 and 250 the calculation uses \(m=n-2\), \(k=m+1\), and
\[
 y_m=\frac{226\cdot227}{m(m-1)}X_{m+2}-R_m,\qquad
 w_i=y_m-kJ_k.
\]
Here \(R_m\) is the reserve of Section 776, distinct from the regular residual above. The jump price is less than \(10^{-545}\) throughout these readings. The first calculation checks a negative part squared with weight \(1/(1-r_i^2)\) where \(r_i=(m-20)/(m+4)\). The second pays the entire squared difference with that weight.

~~~text
parity starting 249 adverse upper [2.24713247e-5 +/- 7.17e-15] square upper [2.24713248e-5 +/- 1.48e-14]
parity starting 250 adverse upper [1.63166017e-5 +/- 3.68e-14] square upper [1.63166017e-5 +/- 3.44e-15]
~~~

The certified upper bounds on adverse cost are \(2.248\cdot10^{-5}\) and \(1.632\cdot10^{-5}\), respectively. The odd sequence is tested through \(m=269\), the even through \(268\). A positive sign for \(X_{272}\) is weaker than a precise reading of \(y_{270}\). We omit this latter index from the small-energy claim. A sufficient remaining estimate is a total adverse cost at most one per parity including the computed head and the infinite tail. Alternatively, restart on either parity from the last measured nonnegative \(y_m\). A restart uses the full unit budget. Theorem 304 applies with a new initial index. The effective tail in Section 834 is already negligible. Controlling the intervening orders with the actual stationary equations is the missing step.

## Reproduction

Use the existing pinned Python environment with assertions, python-flint 0.9.0 and FLINT 3.6.0. From the [computations directory](../computations/README.md) run

    python -B evidence129.py
    python -B readout129.py
    python -B witness129.py
    python -B check_all.py

The full suite also uses the existing numerical dependencies, including SciPy and mpmath. The last command compares stored calculation transcripts and does not regenerate the expensive sweeps. For Lean see [the separate instructions](../lean/README.md) and [verification program](../lean/verifyMeasured129.py). To repeat the sweeps independently, use an empty sibling directory and choose the process count to fit local memory. For example

    python -B paths129.py ../repeat129 4
    python -B evidence129.py ../repeat129
    python -B readout129.py ../repeat129

The coordinator resumes only verified successes. Use a single writer. Preserve interrupted files for diagnosis. Only compare independent replays by index, exact position and numerical evidence, since file names, timing and completion order can differ. A clean execution of the site code is one premise of the analytic interpretation, together with the inherited continuation, inverse, chart and physical inputs in Sections 761–763 and 788–793. None of these checks assumes the conjectured permanent onset.
