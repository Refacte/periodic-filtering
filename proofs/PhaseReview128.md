# Can the independent terminal replay premise be dropped?

[Transfer estimates](TransferReview128.md) · [Arithmetic, observer and comparison test](../computations/phase128.py) · [Small test transcript](../computations/phase128.log)

The fresh residual proof and the old terminal allowance are enough through 256, including the older readings at 229 through 250. The position shift below gives a second route beyond 256 that can be checked in a single execution using enclosure arithmetic. It needs two extra measurements during each proof sweep. The five historical lines of a residual127 log do not contain them. Retain the scalar replay hypothesis of TransferReview128 for the current extension where such data are absent.

The [completed refinement](Mixed128.md) replaces the 27 most costly estimates with direct terminal enclosures at new positions and pays for the return to the original grid. The other 188 inputs retain the additional scalar assumptions for the longer prefix. All 215 ordinary tests remain available.

## Removing the factor for terminal propagation

Keep the same selected branch and the path guards. The regular equations and [the fold](../computations/prefix114.py) have no explicit dependence on the proposed position \(Y\). The position enters at \(M\). Let \(W=.00724\), and choose any exact dyadic \(q\) with positive real part and \(|q|<1\). Write

\[
 U=(Wq)^{-2},\qquad V=\log(1+hU)/h,\qquad
 Y^\sharp=V-M-\sigma(\log U-hV).
\]

Verify \(\Re U>19000,\ |hU|<.16,\ |V-M|<31\). The branch then agrees with the terminal return at \(Y^\sharp\), by the old local uniqueness and the sign of the inverse square root. In particular the normalized spatial argument for the return at \(Y^\sharp\) is precisely \(q\).

Let \(H_i\) bound \(|Y^\sharp-Y|\). Evaluate both complete degree-2001 chart rows at \(q\) with certified enclosure arithmetic and compare with the exact terminal proposal of the proof sweep. Call the maximum error \(T'_i\). If \(H_i\le10^{-1158}\) the position is still in the required tube. The recovered \(Y\) itself differs from the held position by less than \(3\cdot10^{-79}\) in the previous reconstruction. Even independently of that reconstruction the final guard gives an error below \(2\cdot10^{-37}\) and the shift is negligible for the \(10^{-36}\) tube. The remaining guards on the states are unchanged. Apply the fixed-position proof with \(Y^\sharp\) as proposal. All regular and fold residuals are the original ones. In unscaled stripped output, the direct change between positions costs at most \(.501H_i\), since \(|h/(2z)|\le1/(2(1-\rho))\) on the small circle. Hence the new price is

\[
 2.39\cdot10^{10}R_i+4F_i+1.15\cdot10^7 T'_i+.501H_i.
\]

In this calculation no derivative bound for the transfer of a time displacement along the trajectory is needed.

1. With \(R_i,F_i<10^{-1171}\) and \(T'_i<10^{-1173}\), even \(H_i\le6.4\cdot10^{-1159}\) suffices through 260. The stripped price is below \(3.24\cdot10^{-1159}\). The fixed and nodal costs at 260 are together below 17 against a center above 26.38, and all earlier costs are smaller.
2. With the same three pointwise bounds and the mean test \(\bar R<1.68\cdot10^{-1173}\), \(H_i\le6.4\cdot10^{-1165}\) gives a mean price below \(4.05\cdot10^{-1163}\). This recovers the lower bound .50 at 261. The observer asks for \(5\cdot10^{-1165}\).
3. To interpret these tolerances in argument units, the small-circle estimates give \(19400<|U|<22600\) and \(.91<|q_{\rm true}|<.993\) using \(|V-M|\le32\) and \(E(t)-1<.071\) for \(t=.135\). Along any segment of length \(10^{-1163}\) from the true argument,
\[
 \left|\frac{dY^\sharp}{dq}\right|
 =\left|\frac{-2(U-\sigma)}{q(1+hU)}\right|<64000.
\]
Thus an argument discrepancy below \(10^{-1163}\) suffices for the first position test and \(10^{-1169}\) for the second. The latter is more than fourteen times the maximum in the scalar replay. This is a tolerance to disagreement. It does not prove that two executions matched.

## How to collect the stronger evidence

The optional command below is as expensive as a full path. Replace the node number as needed.

~~~text
python -B phase128.py 107
~~~

The observer wraps the setup of residual127 and reads the live local argument at the return of each proof-pass Horner evaluation. It records the actual two states handed to the path. It restores the profiler before resuming the sweep. The observer subsequently uses the common exact argument midpoint, recomputes \(Y^\sharp\) by enclosure, and compares the observed terminal state with a fresh direct sum of the actual chart balls at that exact dyadic. It requires equality of the two observed argument midpoints and passing enclosures. No equality of runs, rounding law for the Newton updates, chart midpoint comparison, or new chart beyond the old degree-2001 input is needed. Using the two observed states as proposals is enough. Require a successful process exit, the five original lines and the additional phase line. The early PASS from residual127 alone does not establish this test.

The default command without a node checks the constants and the observer on four **synthetic** polynomial pairs at the actual parameter values, with true degrees through 2001. These are small tests of the observation mechanism, separate from the 215 residual paths. They supply no new physical terminal readings. If the older five-line paths are used, [arg128.py](../computations/arg128.py) and its additional arithmetic model remain the available way here to check the stronger estimate.

## Why merely improving the fixed costs cannot suffice

This is a limitation in a comparison problem with an uncertain terminal position. It leaves the original stationary equation outside the perturbation argument. Let \(X_M(z,Y)\) be the old terminal chart at position \(Y\), \(Y_*(z)\) its stationary solution and \(z\) the unscaled mesh. Replace just the terminal dependence by \(X_M(z,Y+\psi(z))\). The new position is \(Y_*-\psi\), with the identical entire path and fold states. Test the old exact solution as proposal. Then both ordinary and fold residuals are zero. At the old position the terminal discrepancy is bounded by
\[
 .04(3.1\cdot10^{-5})|\psi| .
\]
Indeed the chart derivative in the normalized argument is below .04 as in the transfer review, and
\[
 \frac{dq}{dY}=-\frac{q(1+hU)}{2(U-\sigma)}
\]
on the selected branch. The estimates above apply along the tiny position segment. The time for the old position also has residual exactly \(-\psi\) in the modified equation.

Choose a real-coefficient polynomial
\[
 \psi(z)=c(z/\rho)^k\prod_{j=1}^4(1-z/z_j)
\]
where the four larger sample positions of modulus .00015 are taken in a conjugation-closed set. The product may be omitted if those samples are not being retained. On the small circle \(|\psi|<1.2c\) for the positive \(c\) below. This preserves all lower coefficients of the stripped output. Its change at degree \(k\) is \(-c/(2\rho^k)\). Hence the change in the signed normalized reading at \(n=k+1\), for the two even \(k\) used here, is exactly \(-a_k c/(2\rho^k)\) with the normalization of TransferReview128. The analytic addition is held fixed.

| \(k\) | \(c\) | Effect on the reading |
|---|---|---|
| 256 | \(3\cdot10^{-1146}\) | Decrease exceeding 43 at order 257 |
| 260 | \(5\cdot10^{-1161}\) | Decrease exceeding 1500 at order 261 |

The first is allowed by the original terminal tolerance, since both rows have discrepancy below \(5\cdot10^{-1152}\). The second respects even the original scalar residual threshold \(10^{-1160}\). Both vanish at the four larger samples and have modulus below \(10^{-715}\) throughout \(|z|\le1.102/4096\), leaving ample room within the rounded scalar output cap. The calculations preserve this information even with ideal arithmetic. They illustrate the importance of controlling the terminal argument itself. They do not provide counterexamples to the physical signs or to the deterministic solver. In particular the altered terminal equation and the old exact stationary samples in this comparison are not the prescribed terminal equation and the observed dyadic proposals.
