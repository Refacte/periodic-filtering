# Finite bounds on the sign transition

This review records the estimates available at stage 114. See the [proof guide](README.md) and [latest finite comparison](Progress132.md) for subsequent results.

The current rigorous interval, subject to the paper's analytic constructions and computer-assisted proofs, is
\[
 \boxed{26\le N_{\rm alt}\le1+2^{245}(2^{S^2})^{45}}.
\]
The upper bound is impractical. The actual first permanent index is open. The early sign convention is \(x_n=(-1)^n B_n\), and a negative \(x_n\) is a failure of the eventual phase.

## Prior proofs

* **Theorem 139.** [ScaleCheck114](ScaleCheck114.md), Part 1 checks the substitution in Bounds113.tex, including both analytic and physical cutoff orders, inherited collar and low-height qualifications, the mean and phase, directional clearance and the final margins. The earliest local graph uses the smaller budget. The estimate survives the audit. Part 2 gives an additional hand argument for \(1+2^{245} S^{45000}\). Its unscaled comparison, translated coordinates, and common endpoint cuts warrant separate scrutiny. The stated interval uses none of that further reduction.
* **Theorem 140, infinite end.** [InfinityCheck114](InfinityCheck114.md) checks the chart, singular divisions, coefficient norms, framed transfer and embedding of delayed jets in the larger-radius norm. It strengthens \(1+40/j\) to \(1+8/j\). The original tree argument remains available for degree 129. The new cutoff comparison separates analytic identification from the small quantitative error at the terminal site. The auxiliary degree 150 in the original tree proof is too small to use unchanged for the new degree 199.
* **Theorem 140, finite descent.** [FiniteCheck114](FiniteCheck114.md) checks the shifted terminal equation, matrix signs, two-step products, rounding floor, branch and stationary inverse. The corrected affine gauge estimate there is used at the actual parameters specified in Section 555. An independent instrumented check of the old degree-14 loop also found both the transfer identity and the slope identity to within \(10^{-125}\) at every regular site. The historical script and the reviewed test remain unchanged. No counterexample to Theorem 140 was found.

## New research claims

**Theorem 141** is a computer-assisted extension through \(B_{25}\) using [prefix114.py](../computations/prefix114.py) and [its log](../computations/prefix114.log), with Sections 553–555 and the two infinite and finite notes above. The proposed decimals only define the initial position. The uncertainty added to the corrected coefficient comes from the actual residual and transfer estimates. An earlier attempt at the extended calculation used a zero-radius target \(10^{-173}\), which failed at about \(7.21\cdot10^{-172}\). Its second input radius \(10^{-100}\) also gave too coarse a direct uniform estimate for the last coefficient. The final calculation uses \(10^{-102}\) and verifies \(10^{-168}\) at both inputs, sufficient for the derived stripped bound \(3\cdot10^{-164}\). The half-ball for the stationary inverse still contains the corrected solution. Both numerical passes used the final parameters. The radius of the regular mesh jets is unchanged.

**Theorem 142** depends on [Slope114](Slope114.md), [slope114.py](../computations/slope114.py) and [the transcript](../computations/slope114.log). The first correction to the negative asymptotic contribution is over 2.48 times its leading term at the two proposed boundary orders. Six projections each use 10,000 checked equations in first jets and an outgoing join. The analytic tail estimate and the matching to the two-ended amplitude are essential. A second check prompted the use of the Gevrey estimate for matching and the unscaled inverse for identifying the finite constants. The code inflates both Fourier components and the physical time. Only the first slope has this justification.

**Theorem 143** gives two sufficient tests on the derivative of a normalized residual in the Hardy space \(H^2\). Its proof uses the exact leading coefficients and the fixed-decimal inequalities in [compare114.py](../computations/compare114.py). Nothing requires the 34 fitted amplitudes to be exact physical asymptotic coefficients. The distances to the specified polynomial spaces have not been bounded. The [higher-order experiments](Crossing114.md) give a different prediction from edition 113, with a transition around 230. No numerical value of a physical coefficient near either proposed transition is claimed.
