# Local certificates without an intervening grid solve

Here we give verification rules and account for the operations needed once a trial box is available. The incoming sign contribution can be bounded without any cap on the fastest pole. A second method gives tighter intervals when the rate condition in the previous section holds.

## Screening and independent decisions

Merge equal rates. At each split of the ordered rates the locator search gives a positive cut \(c\) or an empty set. Intersect the window \(\{c-1,c,c+1,c+2\}\) with the positive even integers. Only two candidates remain. Thus at most \(2(N-1)\) sites ever require attention, and the count is sharp because there are examples with this many actual depressions. The original code can still return odd positions as part of its initial superset. Equivalently each split offers at most one adjacent pair on the even grid.

Apply the local exclusions from that search. One more safe exclusion, with \(T_i=R_{\max(1,i-2)}\) for even \(i\), is
\[
                T_i(5q_i)^4\le1.75 .
\]
Indeed at a depression the local inequalities give \(HT_i>1.75\), \(H\le b^4/1.95^2\) and \(b<5q_i\). Write \(C\) for the remaining superset of all positive depths, without reference to the requested width.

There is a completely local certificate for some of these sites. For \(i\in C\) with \(q_{i-2}\le1/2400\), combine the parity bound with the earlier local inequality for \(Z_i\) to get
\[
 \boxed{\quad
 \left(\frac{p(i+2)}{256p(i-1/16)}\right)^4-16q_{i-2}
 \ \le d_i\le\min\{.000685,(6q_i)^4\} .\quad}
\]
This takes only a constant number of density and moment evaluations at specified locations. It can prove positivity or give a width decision without any height variables. A nonpositive lower endpoint need not give a decision.

## A window with incoming data

Consider cells \(b,\ldots,n-1\). First suppose \(b=h+1\), with \(h\ge0\) even and \(q_h\le1/2400\). Then \(d_b=0\) by parity. Choose \(n>b\) with \(d_n=0\), for instance \(n\notin C\). Keep the true right height as an unknown parameter in a proven interval. At the left, allow the height to vary. Write
\[
                      X_h=\kappa x_b+\xi .
\]
One may use \(\kappa=0\) and \(0\le\xi\le16q_h\). For the affine refinement above, \(\kappa=2/m_h\) and \(\xi\) lies in the indicated error interval. Freeze the true value of \(\xi\). On this window minimize
\[
       J(y)=\int_b^n |K_y|+\tfrac12\kappa y_b^2+(\xi-1/2)y_b
\]
subject to \(\beta_i(y)\ge0\) only for \(i\in C\cap(b,n)\). This uses \(\kappa\ge0\). There is no constraint involving a height to the left of \(b\).

At the left boundary the derivative is
\[
                 F_b(y)=A_b(y)+\kappa y_b+\xi-1/2 .
\]
For the true prefix of this window it equals \(-d_{b+1}\) by the contact equation. In particular the incoming datum includes \(d_h\), since \(X_h=\gamma_h+d_h\). Dropping it without first proving that it vanishes can invalidate a window. Interior derivatives are unchanged. The supporting inequality for this convex objective now gives
\[
          J(y)-J(x)\ge
          \sum_{b<i<n}d_i(\beta_i(y)-\beta_i(x))\ge0 .
\]
There is no uncanceled term at the right since the right height is fixed. If there were two minima, their kernels could not have strictly opposite signs on an open interval. Start at the common right endpoint. On the last cell any interior crossing of the true kernel must also be a zero of the other kernel by continuity. Their difference is affine and hence zero on the cell. Proceed backwards to obtain uniqueness through the free left height.

Enforce proposed isolated zero taps by \(y_i=(y_{i-1}+y_{i+1}-M_i)/2\) at the proposed positive depths \(i\in I\). Check the same four corners as in the preceding locator proof, now including the left knot as the first free unknown. For its low test take the largest admissible \(\xi\), and for its high test the smallest. The affine correction is nondecreasing in the left height and changes no neighbor coefficients. On a free interval of length two every endpoint coefficient in the interpolated kernel is nonnegative. Each reduced derivative depends only on that knot and its two free neighbors, or just one neighbor at the free end. Thus the alternating tests verify the outward signs on every face simultaneously. The rectangular intermediate value theorem yields a reduced zero for the true parameters. The all-low and all-high tests verify feasibility on \(C\), positivity of the proposed multipliers and their enclosures. Stationarity and the supporting inequality identify the true minimizer as above. The interior multiplier differences have zero second differences and vanish at the endpoints, hence are zero.

If starting at zero with the known height zero, use the original fixed-left test. More generally, with two endpoint heights bracketed and both endpoint depths zero, only interior variables need be tested. Either orientation of the uniqueness induction is then valid. Non-strict outward signs and nonnegative inactive slacks suffice mathematically. The implemented checks use strict margins. The required-lag decision always uses \(d_i>D\).

## Implementation and costs

The verifier gap.py uses outward ball arithmetic. It normalizes a window by the slowest component evaluated at its first knot. Heights, moments and hats use this common unit, while the depths and signs are unchanged. The affine check uses \(1+\lambda_{\max}\) as a convenient valid cap. A proposal states the absolute starting knot, the window length, the proposed active offsets and rational brackets keyed by local offsets. The optional script gapfit.py supplies proposals for the example. Its Newton iteration and its initial values are outside the trusted calculation.

Multiple windows can be checked separately. Each must contain all candidates in its open interval in its feasibility tests, and no candidate may be counted twice. The current verifier requires a positive direct lower bound for any remaining candidate outside the windows. On success it reports uncertain width tests separately. Missing coverage, an invalid bracket or a failed sign test is a failed certificate.

With \(B\) the last split crossing as in the locator supplement, \(M\) the sum of the retained window lengths, \(W\) the number of windows and \(s\) the bisection budget per cell, verification takes
\[
        O\big(N^2\log(2+B)+NW+N s M\big)
\]
real arithmetic operations, counting exponentials at specified indices at unit cost. There is an additional candidate bookkeeping cost \(O(NW+N\log(2+N))\), included above for the direct implementation. Indices have their own bit cost. The estimate assumes fixed precision and a successful pass, and excludes finding the window boxes. A gap contributes no term proportional to its length if the stated boundary or direct tests succeed. No general guarantee of uniformly short successful windows at a prescribed tolerance is asserted.

## Two widely separated decisions

With the two rates and amplitudes of the preceding remote example, a 42-cell window starting at \(999444759\) confirms the active set independently of the final positivity argument there. A 54-cell window with the affine boundary gives
\[
       .00068311811370103184 < d_{999444760}
                         < .00068311811370103186.
\]
The smaller window leaves \(D=.000683118113701\) unresolved. The affine calculation certifies inclusion at this same width. Both computations use a rigorous bracket for the omitted tail.

Add a third pole \(2^{62000659971}e^{-500t}\). The initial eight positions from two splits reduce to two. Direct estimates at these two sites give
\[
 \begin{aligned}
  2\cdot10^{-164}&< d_{1002}<2.60\cdot10^{-72},\\
  2.30\cdot10^{-10}&<d_{999444760}\le.000685 .
 \end{aligned}
\]
In particular \(S_0=\{1002,999444760\}\) with no solved cells. The first interval is intentionally coarse. A single 42-cell window for the second position and the direct estimate for the first certify \(S_{.0006}=\{999444760\}\) and \(S_{.0007}=\varnothing\). The four records and all required input numbers are in remote.json.
