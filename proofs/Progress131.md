# What the new grid measures

[Base analysis](Progress130.md) · [New proof](../paper/Refined131.tex) · [Three terminal problems](Alias130.md) · [Grid ledger](../computations/circle131/runs.jsonl) · [Signed intervals](../computations/read131.log) · [Arithmetic](../lean/arithmetic131/Measured131.lean) · [Endpoint table](../lean/endpoints131/Readings131.lean)

## Controlled changes

The two changes to the analytic bounds have separate scopes. [The chart calculation](../computations/disk131.py) only enlarges the independent spatial disk used for the remote residual. It uses the original critical frame on the original actual arguments. [The three-term estimate](../computations/alias130.py) only prices aliases. It extends the largest disk by terminating the shortest problem at the interface. Consequently the derivative tests at the upper regular sites are never applied at the large-disk spatial argument. Neither change allows the infinite replacement or the node residuals to be omitted.

[The driver](../computations/paths130.py) runs each position in an independent process. [The site program](../computations/refine130.py) uses 1246 digits for the last proposal and 1290 digits for the residual sweep. The proof uses the full terminal square, with component radius twice the time residual allowance \(10^{-1240}\). The full terminal chart is evaluated before recentering. All 20,999 regular pairs and the fold are included. The guard precision is restored at the next site and before the fold. No price is based on the apparent accuracy of a Newton proposal.

The pilot at the real point and the earlier peak sites 46 and 158 had a postprocessing error. The comparison selected the first stored dyadic after the proposal, which was the old positions124 value. The corrected reading compared against the second dyadic in circle129. Even the corrected movement was too large for the intended pointwise target. We therefore repeated **all** 215 positions from scratch, including those three, and took a new transform. The seven lines preceding the experimental movement calculation were reproduced exactly at those three points. Neither pilot estimates nor previous transform centers enter this proof.

## Verification chain

1. [The ledger reader](../computations/evidence131.py) checks the solver source delta, all hashes, the point indices, the chronological order within each entry, exact matching dyadics, the residual strings, the full set of files and five deliberately corrupted records per node. It reuses [the preceding parser](../computations/evidence129.py). The individual charges are positive upper bounds obtained by adding the printed radii. This checks evidence integrity. The validity of the recorded computation and underlying numerical libraries is an explicit premise.
2. [The independent generator](../computations/witness131.py) reads the same values using exact scaled decimal arithmetic and binary integers. It compares both with rational parsing and checks the source of the Lean integer witness. The historical subset count is retained to catch indexing errors.
3. [The signed comparison](../computations/read131.py) uses the new positions in the negative-phase transform. A second evaluation takes the transform of the raw ordinates and convolves cyclically with 260 logarithmic coefficients, charging the remaining powers absolutely. A third subtracts the held polynomial at each node and restores its exact product coefficient with the alias allowance. The three calculations overlap in all 52 slots. They share data and arithmetic libraries.
4. The raw integer and real interval results are replayed separately. [Lean scope](../lean/README.md) states precisely which mathematical implications this covers.

## Results and next order

All 215 final records passed. This is 4,515,000 site pairs including the folds. The [ledger check](../computations/evidence131.log) also rejected 1,075 corruptions. The largest regular, terminal and fold charges before multiplication by their respective weights occurred at 11, 161 and 181. The new mean upper price is below \(9.10\cdot10^{-1235}\). There was no reliance on a pilot peak remaining worst.

| Order \(n\) | Lower bound on \(X_n\) | Upper bound on \(X_n\) | Lower bound on the centered difference at \(k=n-1\) |
| --- | ---: | ---: | ---: |
| 273 | 24.012090 | 24.012091 | .9454 |
| 274 | 23.858421 | 23.858422 | .9305 |
| 275 | 23.708317 | 23.708318 | .9159 |
| 276 | 23.561681 | 23.561682 | .9017 |
| 277 | 23.418411 | 23.418425 | .8877 |
| 278 | 23.203890 | 23.352979 | .8237 |

The first step passes the old target 22.665. The difference is still favorable at 278 even after paying the full uncertainty. On the original uncentered residual the conservative upper price through \(k=276\) on the even frequency parity is below .00002045. On the other parity through \(k=277\) it is below .01549. Centering as in Theorem 319 gives zero on both. The remaining part of the first block has 266 entries.

At \(X_{279}\), the center is near 23.14 and the measured allowance is approximately 838.47. The [full interval](../computations/read131.log) is inside \((-815.33,861.62)\) and straddles zero. The replacement costs below \(3\cdot10^{-11}\) and the alias below \(3\cdot10^{-57}\). Repeating the disk argument alone will not settle the next order. With \(c=1\) at \(k=278\), a free next step would follow from
\[
 X_{279}>\frac{277\cdot276}{226\cdot227}
 \left(1+\frac{257}{281}z_{276}\right).
\]
The right side is below 21.859 by the same interval calculation.

[The allocation check](../computations/allocation131.py) sorts the existing upper prices with multiplicity. A target of \(2\cdot10^{-1236}\) for the mean requires changing at least 111 of them, even granting perfect accuracy at every changed point. A target of \(10^{-1237}\) requires 209. The proof is that a fixed number of deletions removes the greatest total when one takes the largest weighted prices. These are lower counts in this additive model for specified mean targets. They do not imply impossibility for other estimates and do not account for changes to the observed center. The more important open problem is to estimate a whole signed stationary block with its cancellations.

## Reproduction

Use the same dependencies as in [the base record](Progress130.md). From the computations directory run

    python -B check_all.py disk131 alias130 evidence131 read131 witness131 sample131 allocation131
    python -B check_all.py

For the separate proof assistant checks see [Lean scope](../lean/README.md). To regenerate expensive trajectories, start in the [computations directory](../computations/README.md) with a new, empty sibling directory. Run one coordinator. The final number is a configurable worker count.

    python -B paths130.py ../repetition131 4
    python -B evidence131.py ../repetition131
    python -B read131.py ../repetition131

The coordinator writes its own local ledger and resumes validated files. The original run used 18 workers. Compare numerical outputs by index rather than by process completion order or timestamp. The main suite reads the final ledger and recomputes the analytic bounds and transform without launching those 215 jobs.
