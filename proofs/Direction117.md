# What would actually distinguish the two sides at order 229

[The scalar and rational tests](../computations/bounds117.py) · [Transcript](../computations/bounds117.log) · [Position estimate](Bridge117.md) · [Section 588](Stationary117.tex)

## Exact sensitivity

The variable for the position \(Y=\Omega_*(h)\) is \(\epsilon\). The variable for the signed coefficients is \(Z=-\epsilon\). At \(n=229\), \(s_n=1\). Using \(h=-\log(1-\epsilon)\) and the physical coefficient \(-hY/2\) gives
\[
 S_{225}=-U_{229}^*/b+\frac{w_{229}}{2b}\sum_{j=0}^{228}\frac{Y_j}{229-j}.
\]
Hence \(L_j=w_{229}/(2b(229-j))\) is the exact sensitivity row. For \(n=230\) the multiplier changes sign and becomes \(-s_{230}w_{230}/(2b)\), and the denominators change to \(230-j\). These are consecutive scalar sums and they have different comparisons.

With an error in the first position polynomial of weighted sum norm at most \(d\) at \(r\le1\), the maximal readout error is exactly \(dL_{228}r^{-228}\). The pure last monomial attains it after any fixed prefix of length at most 228. The norm needed for one unit is verified as follows.

| Mesh radius | \(2b r^{228}/w_{229}\) |
|---|---|
| \(2^{-24}\) | \((1.56136,1.56138)\,10^{-1495}\) |
| \(2^{-18}\) | \((1.00586,1.00587)\,10^{-1083}\) |
| 1 as a polynomial evaluation scale | \((2.68931,2.68932)\,10^{152}\) |

The last row involves no assertion of convergence on a disk. The comparison shows that a high-degree residual with huge unweighted coefficients can still be harmless. Paying for low-order inaccuracies with the same inverse radius as a degree-228 error is expensive. This obstruction applies to the norm certificate. The physical equations impose additional constraints.

## A finite test retaining signs

The following is an ordinary preconditioned contraction and a transposed sensitivity calculation. Let \(F\colon\mathbb R^m\to\mathbb R^m\) be continuously differentiable on a neighborhood of the proposed box. Use a nonsingular preconditioner \(P\) and write \(f=F(X_c)\). Suppose the actual equation is \(F(X)+\eta=0\), where \(\eta\) is fixed and \(|\eta|\le d\). If a forcing varies with position, its derivative must enter the derivative bound, or a separate existence proof must be available. Suppose the componentwise bounds
\[
 |I-PF'(X_c+u)|\le R\quad (|u|\le v),\qquad
 |Pf|+|P|d+Rv\le v,\quad Rv<v,\quad v>0
\]
hold. The maximum of \((Rv)_i/v_i\) is strictly below one since the system is finite. Integration on the box verifies invariance and the contraction. Writing \(u_*\) for the unique displacement, the same integral gives
\[
 |L u_*+(LP) f|\le |LP|d+|L|Rv .
\]
If an enclosure of \(|L(I-PF')|\) is available its product with \(v\) may replace \(|L|Rv\) in this last inequality. For exact \(P=F'(X_c)^{-1}\) the row is obtained by solving \(F'(X_c)^T p=L^T\). For an approximate \(P\) use the actual action of its transpose. Any solve error needs its own enclosure. The linear contribution is sharp for independent intervals by choosing endpoint signs after forming the row.

One can use this reading bound even with existence and branch membership proved separately. In that case insert the already known solution in the integral, retaining the input-error term, and the size conditions on \(Rv\) need not be tested again. In particular the coarse enclosure from [the bridge](Bridge117.md) is a possible preliminary box. Refining the center high terms and validating the transposed residual remain necessary for useful accuracy.

## Exact tests and the next calculation

The direction function in bounds117 takes exact rationals. Its inputs include a supplied nonnegative derivative bound and a nonsingular inverse. It does not derive the derivative enclosure or validate a physical orbit. The test uses two adjacent entries of the physical functional after dropping the common scale, \(L=(1/2,1)\). Take \(H=10^{200}\) and
\[
 P=\begin{pmatrix}2H&0\\1-H&1\end{pmatrix}.
\]
For unit component errors and \(F'=P^{-1}\), \(|LP|d=2\) while \(|L||P|d=2H\). All four error corners are checked. This is an example of possible cancellation, with no claim of such a gain on the physical recurrence. A scalar quadratic checks the boundary case of the self-map inequality and rejection when its hypotheses fail.

For the physical system order variables by the terminal state, regular sites, then stationary position and fold. Eliminate the two terminal-parameter columns by the same two-by-two stationary system as in the forward chain. Products in the jet algebra are lower triangular convolution matrices. Their transposes are correlations implemented by reversing degree, multiplying and reversing back. A row of length 229 for each of two physical outputs is enough to start. Bound the unknown terminal tail coefficientwise before applying the two rows. A single norm on the much smaller radius still suffers the loss computed above. No confirmed sign at 229 or 230 follows from the synthetic tests.

## An actual terminal response at the checked centers

The trajectory in [chain117](../computations/chain117.py) also computes one signed sensitivity row. Use the finite frame \(P_f\), the site-one Jacobian \(H\) of the eliminated pair, and the stationary matrix \(M\) assembled from the computed slopes, exactly as in the finite certificate. With the mesh coordinate \(\xi=\epsilon/a_0\) the row is
\[
 \Lambda=\frac{h}{2\epsilon}\,(1,0)M^{-1}HP_f U_1 U_2\cdots U_{2449}
          \pmod{\xi^{63}} .
\]
This linearization uses the stored polynomial centers and recentered slopes. The two minus signs from the stationary inverse and the position dependence of the coefficient cancel. It describes the response of the stripped series to a perturbation in the terminal finite frame, before multiplying back by \(\epsilon\). It is a diagnostic of the finite calculation. An estimate on the true nonlinear solution additionally requires bounds on variation and on the terminal defect.

The product is accumulated from the right. At the paired update \(Q=U_iU_{i+1}\), store the midpoint of \(QZ\) and propagate the old norm loss by \(\|Q\|\) plus the new midpoint loss, with one final unpaired update. The resulting matrix error is below \(1.52\cdot10^{-344}\). Including this error in every entry of every degree gives the following enclosing values for \(\sum_{k=1}^2 |[\xi^j]\Lambda_k|\).

| Degree \(j\) | Enclosure |
|---:|---:|
|0|58,732 to 58,734|
|16|\((1.633,1.635)\,10^{-43}\)|
|32|\((4.754,4.757)\,10^{-91}\)|
|47|\((4.600,4.602)\,10^{-133}\)|

For the constant row, separating the absolute values of all transfer factors gives between 78,744 and 78,746. The actual cancellation there is modest. The stronger message comes from the degree dependence. At order 48 a constant perturbation is multiplied in scaled coordinates by the degree-47 row, whereas a perturbation in degree 47 uses the constant row. Their row sums differ by more than \(10^{137}\). This is why the distribution of the defect by degree matters. It would be invalid to apply the small sensitivity to a perturbation of unknown degree. The response for the disputed coefficient needs degree 228 and has not been computed here.
