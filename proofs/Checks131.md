# A tighter comparison through order 278

This review records the estimates available at stage 131. See the [proof guide](README.md) and [latest finite comparison](Progress132.md) for subsequent results.

## Answer

The first undecided sign moved from 273 to **279**. Under the stated physical identifications, analytic hypotheses and correctness of the validated site calculations,
\[
 X_{229}<0,\qquad X_n>0\quad(230\le n\le278).
\]
The centered adverse sum of Theorem 320 vanishes from frequency 252 through 277. In particular the first six frequencies of the block \([272,544)\) consume no budget on either parity. The remaining 266 frequencies in that block and all subsequent blocks before the effective cutoff still require a proof. Permanent onset at 230 remains open. If it fails, onset is at least 280.

## Guide to the review

[The checks for Theorems 289–310](Checks130.md) cover the inputs to this calculation. I found no surviving contradiction on the stated hypotheses. The details and limitations are in the four line reviews.

| Statements | Review |
| --- | --- |
| 289–291 | [Transfer, stationary residuals and the measured grid](TransferReview130.md) |
| 292–295, 301, 303, 306 and 310 | [Contour, price, arc and information bounds](CollarReview130.md) |
| 296–300, 302 and 307–309 | [Moments, translation and support](MomentReview130.md) |
| 304–305 | [Cut comparison, adverse differences and exact cost](AdverseReview130.md) |

Three distinctions drive the new work. In Theorem 291 a small error from the sampling formula cannot repair an inadequate terminal or regular residual bound. In Theorem 304 the cut is favorable for a negative part, with no general absolute-value comparison. Theorem 310 applies to deterministic linear queries and a class of germs preserving specified bounds and jumps. It does not constrain all arguments using the stationary equations. Counterexamples in the larger class do not refute physical alternation.

## New proofs and their dependencies

* Pages 842–847 develop Theorems 311–314. The prescribed-position formula gives a double block exactly if the reference has an exact prefix. A separate nonlinear bound uses the existing finite algebra. The large-order hypotheses in Theorem 314 have not been established.
* Pages 848–858 give Theorems 315–318, including the sharp scale of angular uncertainty at a fixed radius and an independent result on the number of signed entries whose sum is determined by the remaining powers.
* Pages 859–861 give Theorems 319–320. The favorable part of the reserve makes the centered adverse contribution identically zero beyond the cutoff. The sharp sufficient price per parity on each doubling block is \(4095/8192\). Sharpness concerns finite perturbations preserving jumps in the infinite sequence comparison. It imposes no stationary equation.
* Pages 862–866 give Theorems 321–323. A larger independent spatial disk and a sharper frame estimate reduce remote replacement errors. A third auxiliary problem bypasses the transfer restriction at the largest alias radius. Read [the detailed alias proof](Alias130.md) with [the independent arithmetic](../computations/alias130.py). Its estimate through slot 302 concerns aliases alone. The proof of the new signs uses the measured full trajectories. Neither the unknown high-order bounds in Theorem 314 nor a numerical use of an exact reference is required.

The new calculations extend the prefix by direct validation of the stationary system. They do not show that the prescribed-position algorithm computes a whole block efficiently. The theoretical cutoff is far too large for a straightforward enumeration.
