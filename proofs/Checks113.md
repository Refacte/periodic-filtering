# An extra hypothesis for Theorem 137

This review records the estimates available at stage 113. See the [proof guide](README.md) and [latest finite comparison](Progress132.md) for subsequent results.

## What changed

The weaker standalone reading of Theorem 137 is false. An additional pole can lie on a removed segment. The hypothesis now requires a common analytic remainder and analytic log multiplier through the full closed segment at each end, representing both lips. Page 552 gives a pole at 1.001 that defeats both old tests. The physical argument of Theorem 138 supplies the missing neighborhoods since the normalized radius is \(2d\) and the slit length is \(d^2/8\). Its conclusion survives. Page 547 now specifies the escape collar. Both predecessor sources and their original PDF are retained.

Theorem 139 shortens the upper bound. Theorem 140 proves a lower bound by a computer-assisted argument. For \(S=(\mathcal P^{10000})^3,\ \mathcal P=2^{2^{10^8}}\) the present interval for the **least** permanent index is
\[
             16 \le N_{\rm alt}\le 1+2^{245}(2^{S^2})^{45}.
\]
The upper bound is a formal integer expression and impractically large. The lower bound comes from a verified run of opposite-phase signs. A zero or same-sign pair must intervene at or after order 15. The permanent sign transition has not been located. In particular 16 is a lower bound only. Any earlier suggestion that order three starts the final phase was wrong.

## Proof audit

* [RimCheck113](RimCheck113.md) gives the counterexample, divided residual, common domain and collar tests, moving-end comparison, two Fourier scales, transported stationary equations and reduced constants. [TransferCheck113](TransferCheck113.md) independently checks the coefficient transfer, local size estimates, seed selection, directional contour, moment sums and late initial term. Read both alongside [the predecessor proof](Effective112.tex). The numerical test in [margin113](../computations/margin113.py) uses the stronger low-cost disk condition and the revised collar. It checks both integer scale choices.
* In Section 543 the smaller collar fixes a genuine deficiency of the earlier crude diameter argument. Only large caps admit the direct kernel estimate. Use the defining integrals below unit height. Use the full exponent one on the short-arc increments for the half-rate claim. Multiplying a first-mode error by the other harmonic and independently controlling the mean remain necessary for normalization.
* For the constants in 139, the fixed-chain loss grows like a fixed power of \((2\mathcal P)^{10S+100}\), and the harmonic weights like an exponential of the clearance \(R_s\). Both fit \(2^{S^2}\). The physical and analytic cutoffs are separate. Use the smaller power 39 for absorbing fixed losses at the earliest analytic comparison, and the unchanged \(S^{12}\) split only on the directional contour. For \(d=2^{-116}\) the strict test \(6(2Ad)<2^{-108}\) has slack since \(A<20\). For \(\delta=2^{-235}\) the outer budget is \(256Y>201Y\).
* The more ambitious polynomial substitution of TransferCheck113 Part 4 is retained as a **proposed refinement**. For its continuation use \(29<|\Im w|<H+1\) to include the high line in the interior, and use \(\log u=\operatorname{Log}Y+\log(u/Y)\) continued at negative sites. The enlarged disk \(|h|\le S^{-5}\) is used only at the two matching sites. On the high line unscaled backward uniqueness follows on the state ball \(\mathcal P^{-2}\) by the current inverse and derivative bounds of Local112. This calculation exhibits no rate obstruction, including at the earliest analytic index, where \(x\ge (S^{1000})^{39}\) absorbs the large height factor. The proposal still requires checks of the coordinate switches, the shifted-grid choice and the common-cut comparison for the two extra steps. Theorems 139 and 140 do not require it.

## Physical computation and verification

[Prefix113](Prefix113.md) is part of the proof of Theorem 140. It gives the decreasing mesh radii, critical mixing estimates and identification of the infinite seed. It then details the finite interval calculation, retaining signed two-step products and bounding the error twice, at the center and on a small ball. The actual fold width is about 2.07. The terminal elimination therefore uses the checked bound 2.1, separately from the bound on the earlier state vector. The interval computation uses the old saved coefficients only to propose a candidate. No tail estimate rests on numerical agreement of truncations. See [prefix113.py](../computations/prefix113.py) and [the physical enclosures](../computations/prefix113.log).

The prefix argument still uses prior analytic results, particularly [the critical right frame](Infinity100.md), [the real root selection](InspectHorn110.md), [the chart](Chart110.md) and [the signed trees](Trees110.md). Its numerical assertions were replayed, but the paper proof is not mechanically verified. The earlier high-order diagnostics include unstable cancellations. Do not treat them as certified counterexamples.
