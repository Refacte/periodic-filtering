# Fixed chart trials for the physical stationary response

[Regular chart and selection](../paper/Regular105.tex) · [Full disks and tangent frame](Regular-review106.md) · [Position convention](../paper/Station130.tex) · [First stationary residual](StationReview132.md) · [Critical row](TangentReview132.md)

This is a coefficientwise assertion on the selected branch. The constants may depend on the last requested order. The position at which the upper orbit is evaluated matters at the very first omitted order.

## 1. What can be approximated

Use \(Z=-\epsilon\), \(h=-\log(1+Z)\), the exact spatial coordinate of Section 421 with character \((-1)^j\) and argument \(j+Y\), and the regular polynomials \(F_L(h,\xi)\) from that section. Write \(x_j(Z,Y)\) for the physical upper pair **at prescribed position**, before solving the fold. The notation for this pair as a series refers to its asymptotic jet. No convergence in \(Z\) is asserted. The selected constant solution is denoted by \(Y_c\).

Fix \(q\ge0\), \(L=2q+40\), and a bounded closed position disk about \(Y_c\) contained in a slightly larger admissible disk. Put
\[
 f_{j,L}(Z,Y)=F_L\big(h(Z),\xi_j(h(Z),Y)\big),\qquad p=(L+1)/2=q+20.5 .
\]
For each \(0\le a\le q\), uniformly on the smaller position disk,
\[
 \left\|[Z^a](x_j-f_{j,L})\right\|
     =O_q\big(j^{a+1-p}\big).                                      \tag{1}
\]
In particular the last error is \(O_q(j^{-19.5})\). Any fixed number of position derivatives obeys the same estimates on an interior disk, by Cauchy. The estimates also hold after substituting a fixed polynomial \(Y^0(Z)\) with constant \(Y_c\), since at order \(a\) only finitely many derivatives and coefficients through \(a\) enter. A formal position may first be truncated at \(q\).

### Proof by consecutive cutoffs

For integers \(n\ge j\) start at \(n\) with \(f_{n,L}\) and carry out the exact regular descent back to \(j\). Call the result \(B_{j,n}\), so \(B_{j,j}=f_{j,L}\). For \(j\) sufficiently large, both cutoffs \(n,n+1\) are holomorphic on \(|Z|\le \delta/(n+1)\), uniformly on the position disk. Here and below \(\delta>0\) can decrease by a fixed factor. Indeed \(|h|\le2|Z|\), the large time coordinate of Section 423 exists up to \(n+1\), and, with \(x=\Re(i+Y)\) at site \(i\), \(|\xi_i|^2\le1.02/x\). For a fixed chart degree the local residual is \(O_L(x^{-p})\) by the vanishing jet and boundedness on a small fixed product disk.

One must justify the tube at this specific \(L\). It need not be the larger degree used in the sector construction of Section 422. On the small full disks the derivative in the Section 423 moving frame is bounded by \(1+7/x\). The constant and quadratic terms are the same for our fixed degree, since the low chart coefficients agree. The critical linear term vanishes, \(x|h|\) is small, and the fixed-degree higher terms are absorbed by enlarging the starting site. The tube of radius \(x^{-18}\) is invariant, since
\[
 (1+7/x)(1+1/x)^{-18}=1-11/x+O(x^{-2}),\qquad x^{-p}=o(x^{-19}).
\]
The current inverse and both frame changes are bounded near the regular equilibrium. Thus a free residual costs at most a fixed multiple in this tube. Equivalently one can use the degree-ten tangent comparison in Part II of the review, which gives a smaller product. No global sector estimate at the specific degree \(L\) is needed.

At site \(n\) the single extra step is \(O_q(n^{-p})\) away from the shorter proposal. The product along the common part costs at most \(C(n/j)^7\), by \(1+7/x\le(1+1/x)^7\) and the bounded shifts in \(x\). Both steps use the same prescribed position and the same mesh. Cauchy on the indicated full disk gives
\[
 \|[Z^a](B_{j,n+1}-B_{j,n})\|
 \le C_q j^{-7} n^{7+a-p}.
\]
The exponent is at most \(-13.5\). Summing over all \(n\ge j\) yields \(C'_q j^{a+1-p}\). This proves the estimate for the coefficient limit. The factor \(j^{-7}\) must be retained for this exponent.

### Identification with the physical solution

For each fixed sufficiently large \(j\), compare the subsequence \(n=j+A_0m\) to the moving-degree terminal construction of Sections 421–423 starting from the same shifted disk. Choose \(A_0\) a sufficiently large even integer. On \(|Z|\le\delta/(n+1)\) the hypotheses \(|h|\le\kappa/m\) and \(\sqrt m|\xi_n|/a_*<1/2\) hold after shrinking \(\delta\) and increasing \(A_0\). For \(m\ge L\) the difference of the two terminal polynomials at their **common argument** is \(O_q(|\xi_n|^{L+1})=O_q(n^{-p})\). In fact the positive majorant ratio after its first omitted term is at most \(D_0\sqrt m |\xi_n|<1/2\). This puts the moving-degree terminal data inside the same tube. Its returned order-\(a\) difference costs \(O_q(j^{-7}n^{7+a-p})\), tending to zero. The moving construction gives the physical coefficients on the seed disk by Section 423 before imposing stationarity. For each fixed \(j\) it is enough to take \(m\) sufficiently large compared with \(j\). No bound uniform in \(j\) on the convergence speed of that moving construction is required. The estimate for the full coefficient limit already has a uniform constant from the consecutive-cutoff argument. This proves (1).

### The distinction between the physical position and a prescribed trial

If \(Y^0\) agrees with \(Y\) only below order \(q\ge1\), then, with \(\Delta_q=[Z^q](Y-Y^0)\),
\[
 [Z^q]\big(x_j(Z,Y)-f_{j,L}(Z,Y^0)\big)
       =\partial_Y x_j(0,Y_c)\Delta_q+O_q(j^{-19.5}).               \tag{2}
\]
The tangent vector has leading size proportional to \(j^{-3/2}\) by the critical time derivative in [the tangent calculation](TangentReview132.md). Thus an unqualified \(o(j^{-3/2})\) claim is false for a reference missing a nonzero position coefficient. Use the same prescribed position on both sides of (1), or keep the tangent explicitly. For \(A_j=H_0R_{x_j}\), the exact identity \(A_j\partial_Y x_j=-1/2\) leaves the terminal contribution \(-\Delta_q/2\). If \(Y^0\) agrees through \(q\), the stronger error in (1) applies directly.

## 2. An exact signed adjoint formula on a block

Take \(K\ge1\), \(1\le d\le K\), \(q=K+d-1\), and work modulo \(Z^{q+1}\). Let \(U^0,t^0\) agree with the physical transformed position and fold center below \(K\). Use the corresponding \(Y^0=a(U^0-\mathcal G/Z)\) through \(q\), represented by a polynomial. In particular the prescribed orbit \(x_j^0=x_j(Z,Y^0)\) agrees with the physical one below \(K\). This is the prefix used throughout. Let \(u_j\) be a trial pair with that exact prefix at every regular site and, beyond a fixed starting site, with coefficients \(K,\ldots,q\) taken from \(f_{j,L}(Z,Y^0)\). Its new coefficients at any fixed number of earlier sites can be chosen freely.

Use the two-component maps
\[
 c_j(x_j)=((2+\chi)d_j-w_jT_j,f_{-,j}),\quad
 b_j(x_j)=((2-\chi)d_j+w_jT_j,e^{-4\alpha}f_{+,j}),\qquad
 S=\operatorname{diag}(-1,1).
\]
Here \(d_j\) is width excess and is unrelated to block length \(d\). Define \(E_j=c_j(u_j)-S b_{j+1}(u_{j+1})\) and \(C_j=c_j'(u_j),\ D_j=b_j'(u_j)\). Let \(\widetilde R\) be the first raw fold residual with trial state \(u_1\) and center \(t^0\), using the eliminated width. Write \(H=-1/(aR_Y)\) at the physical stationary pair, with \(R_Y\) the derivative after eliminating the regular sites. The physical center derivative of that residual vanishes. Define the rows
\[
 A_1=H R_{x_1},\qquad A_{j+1}=A_j C_j^{-1}S D_{j+1}.
\]
Only their coefficients below \(d\) are required. On those slots the trial and physical Jacobians agree exactly, by the common prefix. All current inverses exist by the selected regular branch.

Then
\[
 U-U^0
 = H\widetilde R-\sum_{j\ge1} A_j C_j^{-1} E_j
       \pmod {Z^{q+1}} .                                            \tag{3}
\]
Each coefficient of the sum is absolutely convergent, and the **signed remainder** after including rows \(1,\ldots,N-1\) costs \(O_q(N^{-18})\) through the requested order. These estimates assume exact lower jets, and their constants are not asserted uniform in the block order.

Indeed put \(v_j=x_j^0-u_j\). The error and the residual are divisible by \(Z^K\). Their quadratic terms vanish modulo \(Z^{q+1}\). Consequently
\[
 C_j v_j-SD_{j+1}v_{j+1}=-E_j,\qquad
 A_1v_1=A_Nv_N-\sum_{j<N}A_j C_j^{-1}E_j .
\]
Likewise the true first residual at prescribed position is \(\widetilde R+R_{x_1}v_1\) at the required precision. Expansion about the exact physical pair gives \(U-U^0=H R(Y^0,t^0)\) modulo \(Z^{q+1}\) since \(R_t=0\) and \(Y^0-Y=a(U^0-U)\). It remains to justify passage to infinity.

### Growth of the row jets

For \(0\le t<d\) one has
\[
 [Z^t]A_N=O_q(N^{t+3/2}),\qquad [Z^t]C_N^{-1}=O_q(N^t).             \tag{4}
\]
The full physical power series need not converge. For each large \(N\), on \(|Z|\le\delta/N\) use analytic representatives, at all sufficiently distant sites \(i\le N\), given by
\[
 f_{i,L}(Z,Y^0)+
   \sum_{a<d} Z^a[Z^a](x_i^0-f_{i,L}(Z,Y^0)).
\]
By (1) the correction costs \(O_q(i^{1-p})\) uniformly, since \(i/N\le1\). The representatives have the exact required jets. At the remaining finitely many earlier sites use fixed Taylor representatives. Their current inverses and the starting row are uniformly bounded on a sufficiently small disk.

For the distant product, each analytic representative differs from the degree-ten chart at the same argument by \(O_q(i^{-11/2})\). The current and delayed derivatives are smooth analytic matrix functions there with bounded inverses for the current blocks. Thus even though the representatives need not solve the exact equations off the retained jet, the resulting transfer in the degree-ten tangent frame differs from the reference transfer there by \(O_q(i^{-11/2})\). In the notation of [Part II of the regular review](Regular-review106.md), multiply the transfer by \(X'_h(\xi_i)\). Its norm is at most \(1+C_q i^{-3/2}\) by the two shear cancellations and the strict fast-row gap. The extra \(O_q(i^{-11/2})\) does not affect summability. The product of these bounds is bounded uniformly in \(N\). Undoing the multipliers telescopes the ratio \(\dot\xi_i/\dot\xi_N\), of size \(O(N^{3/2})\) on these full disks. Both endpoint frame changes are bounded. Cauchy on \(\delta/N\) proves (4). As a fallback the coarser Section 423 frame gives exponent 7 in place of \(3/2\), still sufficient for passage to infinity with weaker error exponents.

By (1), \([Z^a]v_N=O_q(N^{a+1-p})\) for \(K\le a\le q\). Multiplication by (4) gives \([Z^a]A_Nv_N=O_q(N^{a+5/2-p})\), at most \(O_q(N^{-18})\). Each individual summand is a difference of two consecutive terminal terms, so is absolutely summable with tail \(O_q(N^{-17})\). The signed remainder retains the stronger \(O_q(N^{-18})\) estimate by telescoping. This proves (3) without a fixed positive radius for the infinite stationary series.

The exact expression uses all the compatible lower site jets. It gives neither a uniform estimate in \(K\) of the size of the signed residuals nor a numerical replacement for those jets by midpoints. Those issues remain separate from the vanishing terminal term.
