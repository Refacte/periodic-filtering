# From a weighted Hankel singular value to a causal filter

Independent review of [Realize96.tex](../paper/Realize96.tex), [Rotation96.tex](../paper/Rotation96.tex) and [rotations96.py](../computations/rotations96.py). Lines include blank lines. I found no blocking error in Theorems 62 or 66 with the hypotheses and interpretation below. I first give the line audit and then derive stronger bounds. The last two sections strengthen the comparison using the determinant hypotheses of Theorem 65, so they cannot settle the missing-coefficient problem on their own.

## Theorem 62

* **1–10.** Use the convention of §§240 and 250 with \(B\ge0,\ d\ge1,\ N=B+d,\ Y_i=\lambda^{-2}-X_{B+i},\ s=\sqrt r\). The matrix has finite Hilbert–Schmidt norm for each finite d, because the true normalized sequence is bounded. The minimum is attained on the real coefficient sphere. Complex vectors cannot improve it by splitting a vector into real and imaginary parts. The least singular value always means the infimum on that sphere, including zero if a short row truncation has a nontrivial kernel.
* **12–20.** The rate stays strictly positive and subcritical and is fixed in the large-budget limit. The result compares logarithms. It does not by itself give an upper bound by a constant times \(p_N\delta^2\). Only the upper construction needs to pay attention to the noise width, since positive taps eliminate the additional charge. The noise surcharge of a general competitor is nonnegative.
* **22–26.** A hypothetical kernel vector gives \(q(S)Y=0\). At a sufficiently late offset J expand by §241. The nonzero linearizing coordinate there follows from strict monotonicity of the boundary map and its fixed point, as in §292. A nonzero polynomial cannot kill all the infinitely many supported nodes of §242. Divide the equation by the exponential of the first surviving node, with its sign, and take the limit. The later terms tend to zero by absolute summability at J. The test polynomial \(P_d\) has coefficient two-norm at least one because it is monic. The late estimate of §251 costs \(\exp(O_\lambda(d))\) when restoring the factor \(\mu^{Bd}\) from \(B-J\). If \(B<J\) that same loss covers the early terms. This yields \(H\ge |\log\mu|d(B+(d-1)/2)-O_\lambda(d)\) and \(H\gtrsim_\lambda dN\) for large N.
* **27–30.** Any feasible tap recurrence induces the normalized suffix recurrence by §246, including repeated roots and the case of a polynomial padded with zero roots. Normalize its vector to unit two-norm. Put \(u=\widetilde Y-Y\). The residual \(w=q(S)Y=-q(S)u\) divided by \(\sqrt{d+1}\) lies in a fixed bounded interval because \(Y\) is bounded. The convex test of §252 is comparable to a square there. Jensen uses coefficients \(|q_j|/\sqrt{d+1}\), with unused mass at zero. Multiplying by \(r^{i+d}\) gives \(r^{i+j}r^{d-j}\) in column j and \(r^{d-j}\le1\). This proves the stated lower bound even for trials with very large normalized entries. Part III below removes the factor \(d+1\).
* **32–42.** For the power series bound one can first apply \(P_m(S)\) and then \(q(S)\). Dropping the shifted initial terms costs nothing in the absolute sum. The latter polynomial has absolute coefficient sum at most \(\sqrt{d+1}\). After site J, each surviving node has modulus at most \(\mu^m\). The extra decay is independent of d. The constant in \(E_m\) can be taken independent of B.
* **44–52.** The coefficient of \(x^{i+m}\) in \(V_m W\) is precisely \(P_m(S)w_i\), including the leading unit coefficient. At radius s both \(V_m\) and \(1/V_m\) have bounded absolute coefficient sums by the two products with factors \(1+s\mu^j\) and \((1-s\mu^j)^{-1}\). Apply the first bound to the low-degree truncation in weighted square norm and the second to the entire right hand side. Taking the vector minimizing the finite system gives the difficult inequality for \(\delta_m\). For \(m=\lceil K\sqrt H\rceil\) the quadratic decay dominates \(2H\) and both \(C_\lambda m\) and \(\log(d+1)\). Hence \(\delta_m\ge \delta/C-\delta^2\). The stopping criterion uses a valid explicit forcing bound. Merely observing that finite least singular values have stopped changing would not certify the answer.
* **54–58.** At radius \(1/R_0\) the low polynomial costs at most \(C\delta\sum_{i<m}(sR_0)^{-i}\). The tail costs at most \(C E_m R_0^{-m-J}/(1-\mu^m/R_0)\). These are estimates of the numerator. One cannot invert \(1-x\) at that radius. Retain \(1-x\) on the left, and use \(\prod_{j\ge1}(1-\mu^j/R_0)^{-1}<\infty\) for the remaining inverse.
* **58–66.** The coefficients of \((1-x)W\) are the successive first differences starting with \(w_0\). Their sum is \(Aq(1)\) by the true asymptotic limit. The weighted tail gives the pointwise remainder, and subtracting \(q(1)Y_i\) from \(w_i\) costs \(O_\lambda(|q(1)|\mu^i)\) after the constant term cancels. Since \(A>0\), the coefficient change is \(o(1)\). The resulting polynomial Q has norm at least \(1/2\), and has degree at least one because \(Q(1)=0\).
* **68–73.** The factor \(|b|\prod(1+|\alpha_j|)\) majorizes the coefficient one-norm and so also the two-norm. For \(0\le a\le2\) the positive part of \(-\log|R-a|\) has integral at most 2 on the fixed interval. For \(a\ge2\), \((1+a)/|R-a|\le3\). The averaged bound therefore includes all multiplicities without any separation assumption. The chosen R avoids every root modulus. Bounding each factor separately by a minimum gap of order \(1/d\) would incur an unnecessary \(d\log d\) loss.
* **75–78.** With the bilateral forward shift S use the two geometric expansions in \(RS/\alpha\) or \(\alpha S^{-1}/R\) according to the larger modulus. Zero roots use \(S^{-1}/R\). Complex conjugation preserves the real inverse by uniqueness. If \(v=Q(RS)^{-1}f\) with \(f_i=-R^{-i}Q(S)Y_i\) for \(i\ge0\) and zero otherwise, then \(u_i=R^iv_i\) satisfies \(Q(S)u_i=R^iQ(RS)v_i\) on the nonnegative half. No negative index appears in this last identity. The operation is for offline synthesis.
* **79.** For \(B=0\) the adjustment is a normalized constant, so the recurrence remains exact. After adjustment the error is uniformly small but need no longer tend to zero. The trial itself tends to a constant with a decaying remainder. At \(B>0\) change only the suffix. In both cases every positive site is inside the true uniform box margin for large N. §§70 and 248 give positivity and bound the extra cost including the seam cell of weight \(p_B/r\) when \(B>0\). At the origin only the second entry varies. Decay in physical units and the fixed origin give both moments. The factor \(p_B/p_N=r^{-d}\) costs \(\exp(O_\lambda(d))\).
* **81–86.** The rational power series of the corrected normalized suffix has a simple constant mode if its limit is nonzero. The remaining function is holomorphic in \(|x|<1/R\). All potential poles strictly inside that disk apart from the constant mode are removable. Cancel those factors before synthesis. The shift from a polynomial numerator corresponds to zero roots when counting the order. The physical roots have modulus at most r. If the prefix ends at B and the normalized suffix recurrence has degree k, the physical polygon series times the reversed physical denominator has degree below \(B+k\). Subtracting the fixed initial moment times the denominator and dividing by x has degree below \(B+k\) even at \(B=0\). Cancellations only decrease the possible degrees. Physical coefficient bounds at \(1<\rho<1/r\) follow from uniform boundedness of the normalized trial on the entire half line.
* **88–102.** The transfer and its denominator and inverse have the §270 bounds with \(M=\exp(O_\lambda(d))\). The estimates in §271 require \(M2^{-p}\le1/2\), ensured by sufficiently large allowances in the displayed choice of p. At fixed noise width the necessary grid scale follows by the indistinguishable-pair argument. For varying D the factor \(3+2D\) in the sufficient precision has no corresponding lower bound proved here. The arithmetic term alone can be made \(O(p_N\delta^2)\) whether or not the design cost can. Coefficient synthesis and the variable-range affine interface remain separate requirements.

## Theorem 66

* **1–15.** Use a positive integer N, integer \(p\ge0\), and the bounded transfer on prepared differences. Zero prehistory is used. Exact supplied coefficients for an unstable nonminimal denominator are unnecessary here since the construction uses the actual impulse subspace. The bound assumes accurate realization factors. The operation count treats fixed-point scalar arithmetic as a unit operation.
* **17–23.** The coefficient recurrence for a denominator of degree \(k\le N\) gives \(S^Nw+\sum_{j=1}^k D_j S^{N-j}w=0\), since the numerator vanishes from degree N on. This proves dimension at most N including finite impulse responses. The weighted norm is exactly the square of evaluation at zero plus \(\rho^2\) times the squared norm of the forward shift. Orthogonal Hessenberg reduction acts by similarity and also changes b and c. Stacking the output above the Hessenberg matrix adds one lower diagonal. At column j annihilate from the bottom upwards in the consecutive rows \(j,j+1,j+2\) that exist. Earlier columns are multiples of coordinate vectors above these rows. Previous eliminations have touched rows only through \(j+1\), so they cannot create entries below \(j+2\). The triangular isometry is a signed identity over a final zero row by column orthogonality. Reversing the rotations implements the map with at most \(2n-1\) rotations.
* **25–27.** Induction gives \(x_j=\sum_{i=0}^j A^ibg_{j-i}\). Since \(\|A\|\le\alpha=1/\rho\), the exact state norm bound is \(MG/(1-\alpha)\) and \(c^Tx_j\) is the desired current output.
* **29–32.** Rounding two coordinates costs at most \(2\delta\) in Euclidean norm. Component perturbations in a rotation cost at most \(2\delta\) in operator norm. A partial product error obeys \(e_{j+1}\le(1+2\delta)e_j+2\delta(\|x\|+1)\). Since \(4N\delta\le1/20\), the exponential bound \(e^t-1\le2t\) applies. This proves the factor 8 with room to spare.
* **33–38.** Use \(\|v\|\le\|x\|\) for the exact scaled shift. The updated b-vector errors and final rounding errors cost at most \(\sqrt N\delta(G+1)\). The remaining terms are bounded as printed since \(\alpha+\delta\le1\) and \(G\ge1\). Put \(L=2(M+1)G/(1-\alpha)\). The rounded state has norm at most \((\alpha+20N\delta)L+(M+20N\delta)G\le L\) when its predecessor has norm at most L. The bound holds initially. Comparing the rounded update to the exact update on the same state and using exact contraction on the remaining difference gives the uniform state error \(20N\delta(L+G)/(1-\alpha)\). Add \(8N\delta(L+1)\) for the internal output error. A final grid rounding costs at most \(h/2\) separately. With \(2P\) fractional bits the two products and their sum are exact in every accumulator given sufficient integer range. The same state and partial product bounds provide this range.
* **40–43.** Cauchy–Schwarz against \(\rho^{-i}\) bounds the impulse tail. The uniform physical polygon bound of §287 implies the weighted square bound for fixed \(\rho<1/r\). A reset must zero the unavailable differences and the state. Arbitrarily large affine inputs still require the §271 interface.

### Implementation audit

* **rotations96.py 1–23.** The n-state coordinates are consecutive impulse values and the bottom row of C uses the reversed denominator coefficients divided by B. The numerator recurrence converts its first term to multiprecision before division and checks the initial impulse. Eleven doublings sum the weighted observability Gramian through \(2^{11}-1\) and leave the scaled transition raised to \(2^{11}\). A small computed power is a diagnostic. It supplies no certified rounding analysis of Cholesky factorization.
* **24–48.** The rotation matrix annihilates the lower entry, including when the upper entry is zero. A zero lower entry returns the identity. Similarity updates both b and c. The code verifies numerical isometry and the final reduced matrix to tolerance \(10^{-85}\), then reverses the rotation order.
* **50–72.** For \(\rho=5/4\) the guard factor is \(400n\), so the bit length of \(400n-1\) is the intended ceiling. The shift factor \(4/5\) is rounded by the nearest-integer function of round95.py. The state between iterations stores the transformed shift v. The next update first forms \(\alpha v+bg\), then applies signs and inverse rotations. The extracted first coordinate is the bounded output at the internal precision.
* **73–83.** The independent direct reference uses \(P+48\) fractional bits. The rounded denominator has nonconstant absolute sum below \(3/4\), so the maximum propagated reference error in those units is below \(1/(2(1-3/4))=2\). The strict inequality with a two-unit allowance therefore tests against the exact rounded transfer. It compares the internal bounded output before affine readout and final grid rounding. Eight runs of 2,048 steps test 16,384 outputs.

## III. A sharper all-rate estimate and row bound

At every fixed positive subcritical rate, put \(H=\log(1/\delta)\) and
\[
 L=1+\min\{\sqrt H,H/(B+1)\}.
\]
For all sufficiently large \(B+d\), uniformly in the split and noise width,
\[
 c_\lambda p_N\delta^2
 \le\mathcal F_{B,d}
 \le p_N\delta^2\exp(C_\lambda L).
\]
Only \(O_\lambda(L)\) initial rows are needed to estimate the smallest singular value within constant factors. Wherever \(H=O_\lambda(dN)\), the estimate uses \(O_\lambda(d)\) rows and the error in the logarithm is \(O_\lambda(d)\). In particular one can omit the term \(\sqrt{dN}\) in the error in Theorem 63. The fixed-order cases in that theorem already follow from §§245 and 250 with all those modes nonzero.

### Dimension-free lower bound

It suffices to consider competitors with excess at most \(p_N\), since \(\delta=o(1)\). The global §252 bound gives
\[
 \sum_{i\ge0} r^i\psi(u_i)\le C r^d .
\]
Thus \(\psi(u_i)\le C\) on \(0\le i\le d\), and \(\sum_{i\le d}|u_i|^2\le C'\) there by local comparison on that bounded set. If q is the unit coefficient annihilator, \(|w_0|\le C\) by Cauchy–Schwarz. Write \(Y_i=A+t_i\), where \(|t_i|\le C\mu^{B+i}\) by §241, enlarging the constant for finitely many early sites. The transient contribution satisfies \(\sup_i|q(S)t_i|\le C/\sqrt{1-\mu^2}\) by Cauchy–Schwarz. Hence \(|Aq(1)|\le C'\) and \(\sup_i|w_i|\le M_\lambda\) with no factor depending on d.

Split \(|w_i|\le a_i+b_i\), where \(a_i\) and \(b_i\) are sums of \(|q_j u_{i+j}|\) over \(|u_{i+j}|\le1\) and its complement. If \(a_i\ge |w_i|/2\), use \(|w_i|^2\le4a_i^2\). Otherwise use \(|w_i|^2\le2M_\lambda b_i\). In either case
\[
 |w_i|^2\le C_\lambda\sum_{j=0}^d \psi(u_{i+j}),
\]
by unit two-norm for the small errors and \(|q_j|\le1\) for large errors. Now multiply by \(r^{i+d}\), sum and use \(\sum_{j\le d}r^{d-j}\le(1-r)^{-1}\). The §252 curvature bound gives the claimed result.

### Exploiting a long prefix

The bound in §285 can use
\[
 E'_m=\sqrt{d+1}\exp(C_\lambda m)\mu^{mB+\binom m2}
\]
in both places. Indeed §251 gives that extra factor directly at late sites with the cost \(\mu^{-mJ}\) absorbed into the exponential. For \(B<J\), the entire extra factor is paid for by that same exponential allowance. For \(i\ge J\), retain \(\mu^{m(i-J)}\) as well.

Take \(m=\lceil K_\lambda L\rceil\). We have \(L\gtrsim_\lambda d\) by \(H\gtrsim_\lambda dN\). When \(B+1\le\sqrt H\), \(m^2\ge K_\lambda^2H\). Otherwise \(B\ge1\) and \(mB\ge K_\lambda H/2\). Thus for fixed sufficiently large K, \(E'_m\le\delta^2\) and the required large-m conditions hold, even for bounded d. The identical proof of §§285–286 gives both the row bound and the asserted cost. If \(H=O_\lambda(dN)\), use \(B\le d\) or \(B>d\) to see \(L=O_\lambda(d)\). For a finite-row computation one can also stop at \(E'_m\le\delta_m\) with m large enough for the extrapolation bounds. The minimizing vector for those rows then has infinite weighted residual bounded by \(C\delta_m\), which suffices throughout the upper argument.

## IV. An exact calibration of the singular value under the signed ratio hypothesis

Use the assumptions and notation of §§296–299 and distinguish the coefficient Euclidean norm \(|P|_2\) from the absolute weighted norm \(\|P\|_\sigma=\sum_j|P_j|\sigma^j\). Uniformly for \(B\ge J\), as d grows,
\[
 \delta_{B,d}=\frac{s^d |h_d|}{|V_d|_2}(1+O_\lambda(\mu^d))
             =\frac{s^d |h_d|}{|V|_2}(1+O_\lambda(\mu^d)).
\]
We retain the exact determinant ratio \(h_d\). Its replacement by \(b_d\mu^{2\binom d2}D_\infty^2\) alone may have only a little-oh relative error.

### Modified determinant with an exponential error

Write \(R_d(x)=\Delta_{d+1}[\mathcal L/(1-xt)]/\Delta_{d+1}\). For every fixed \(\sigma<1\),
\[
 \|R_d-1/V\|_\sigma=O_\sigma(\mu^d).
\]
Indeed in the subset expansion, subtract the full inverse product inside each summand. A subset retaining the first \(d+1-\ell\) indices incurs an error at most \(C_\sigma\sum_{j\ge d+1-\ell}\mu^j\) by telescoping the inverse products. The absolute majorant in §297 absorbs \(\mu^{-\ell}\), and the normalized determinant is bounded away from zero. The identical comparison gives the §298 estimate for \(V_d\). All comparisons permit signed masses and the limit ratio zero.

### Residual minimization

For any polynomial p of degree at most d set \(p^\flat(x)=x^dp(1/x)\), \(w_i=\mathcal L(t^i p)\), and
\[
 g_i=s^iw_{d+i}/h_d\quad(i\ge-d),\qquad g_i=0\quad(i<-d).
\]
Then \(\|(s^iw_i)_{i\ge0}\|_2=s^d|h_d|\|g\|_2\). By §298 and linearity in p,
\[
 P_+ V_d(sL)g=[p^\flat(x)R_d(x)]_{x\mapsto sx}
\]
where series are identified with their coefficient sequences. Here L is the bilateral delay. The convolution \(A_d=V_d(sL)\) and its causal inverse have uniformly bounded absolute coefficient sums, by convergence to the invertible product \(V(sL)\). This applies equally at each radius \(1<\rho<1/s\).

Testing with \(p=Q_d\) gives \(g_i=0\) for \(i<0\) and \(\|g\|_2=O(1)\) by inversion. Thus for the unit coefficient minimizer p we have \(\|g\|_2=O(1)\). Write \(\alpha=[t^d]p\). The first d rows give
\[
 \|p-\alpha Q_d\|_1
 \le \left(\sum_{ij}|(H_d^{-1})_{ij}|\right)
       \max_{j<d}|w_j|
 =O(|h_d/h_{d-1}|)=O(\mu^{2d-2}).
\]
The norm on the left is the absolute coefficient sum. It follows that \(|\alpha|=1/|V_d|_2+O(\mu^{2d-2})\), and the projected equation is \(P_+A_dg=\alpha e_0+O_{\ell^2}(\mu^d)\) where \(e_0\) denotes the unit impulse.

The vector \(g_*=A_d^{-1}A_d^* e_0\) has norm one and support on indices at least \(-d\). Indeed \(A_d\) is an invertible normal bilateral convolution. Also \(P_+A_d g_*=e_0\) and \(\langle g_*,v\rangle=0\) whenever \(P_+A_dv=0\), by anticausal support of \((A_d^*)^{-1}A_d v\). Subtract the causal lift via \(A_d^{-1}\) of the residual \(O_{\ell^2}(\mu^d)\) to obtain \(\|g\|_2\ge|\alpha|-O(\mu^d)\).

Conversely prescribe \(g_i=g_{*,i}\) on \(-d\le i<0\) and seek a monic p. The first d rows solve exactly through \(H_d\) with right hand side \(w_j=h_ds^{d-j}g_{*,j-d}\). The same inverse estimate gives \(p=Q_d+O_{\ell^1}(\mu^{2d-2})\). Thus the projected equation differs from that of \(g_*\) by \(O_{\ell^2}(\mu^d)\). Since the negative data agree, causal inversion gives \(\|g-g_*\|_2=O(\mu^d)\). Dividing by \(|p|_2\) gives the matching upper bound. This proves the formula.

### Diagnostic with signed geometric masses

As a separate finite numerical check, take \(Y_i=(1-qz^i)^{-1}\), so \(b_n=q^n\). Compute the singular value from the first \(6d\) rows, with 480 decimal digits, and form \(\delta_{6d}|V_d|_2/(s^d|h_d|)\) using the exact-data Hankel linear system in multiprecision arithmetic. The following values provide a check of the normalization. No interval or infinite-row claim relies on them.

| \((q,z,s)\) | d=4 | d=8 | d=12 | d=16 |
|---|---:|---:|---:|---:|
| \((.81,-.65,.31)\) | .9988181791 | .9995947187 | .9999201077 | .9999854961 |
| \((-.89,-.72,.57)\) | 1.1349819202 | 1.0313992651 | 1.0082551146 | 1.0022071623 |

## V. From the sharp determinant cost to a quantitative singular-value price

Still under the hypotheses of §296, uniformly in \(B\ge J\) and all noise widths,
\[
 \mathcal F_{B,d}
 =U p_{B+2d} h_d^2(1+O_\lambda(\mu^d))
 =U p_N |V|_2^2\delta_{B,d}^2(1+O_\lambda(\mu^d)).
\]
The second equality follows from Part IV and \(p_{B+2d}=p_Ns^{2d}\). The first strengthens §299, using the exact determinant ratio. The following argument also makes the order-d recovery explicit.

### Uniform estimates for competitors

Let \(M=B+2d\). In the coordinates of §299 extend \(g_i=s^i u_{2d+i}/h_d\) leftwards to all physical indices \(M+i\ge0\), taking the corresponding prior normalized polygon errors for negative suffix indices. Set g zero at and before the origin. For the product recurrence, only the entries with \(i\ge-2d\) occur. It suffices to consider excess at most \(C p_M h_d^2\) for sufficiently large C by the recovery below. Positive curvature as in §252, now applied from the origin, gives \(\sum_{i\le0}|g_i|^2\le C_\lambda\) since all unweighted errors up to M are \(O(|h_d|)\).

Put \(A=V_d(sL)^2,\ \widetilde A=V_d(sL)\widetilde V_d(sL)\), \(T=1+\xi L,\ C_d=A/T\). Here \(\widetilde Q_d\) is the padded monic trial polynomial and \(\widetilde V_d\) its reversal. The inverse perturbation estimate of §298 gives \(\|\widetilde Q_d-Q_d\|_1=O(\mu^{2d-2})\). For each fixed \(1<\rho<1/s\), these causal products and their inverses have uniformly bounded coefficient norms at \(\rho\), since \(\rho s<1\). Thus
\[
 P_+\widetilde A g=-[\widetilde V_d(x)R_d(x)]_{x\mapsto sx}
                =-e_0+O_{\ell^1_\rho}(\mu^d),
 \qquad \|A-\widetilde A\|_\rho=O(\mu^{2d-2}).
\]
The first identity is the product constraint of §299 and the second estimate uses Part IV. In particular \(\|(\rho^i g_i)_{i\ge0}\|_2\le C\). Indeed the negative part already has this weighted bound and the positive part follows by causal inversion. This argument works coefficient by coefficient even if the right-hand sequence was initially unknown to be summable. We conclude
\[
 \|g\|_2\le C,\qquad
 P_+ A g=-e_0+O_{\ell^2}(\mu^d).
\]

### Moving projection and curvature

Define \(g_*=-A^{-1}C_d^*e_0\). As in §282, \(P_+Ag_*=-e_0,\ \|Tg_*\|_2=1\), and \(Tg_*\) is orthogonal to \(Tv\) for homogeneous variations \(P_+Av=0\). Moreover \(\|C_d\|_{1/\mu}\le C\) since \(\|V_d\|_{s/\mu}\) is bounded by §298 at fixed radius \(\max(1,s/\mu)\) and \(\xi/\mu=s<1\). The causal inverse of A preserves a uniform bound on \(\|(\mu^i g_{*,i})_{i<0}\|_2\). Therefore the truncation \(g_c=\mathbf1_{i\ge-d}g_*\) satisfies \(\|g_c-g_*\|_2=O(\mu^d)\), vanishes at the origin and has bounded right weighted norm at \(\rho\).

Let \(\mathcal Q_M\) denote the full actual scaled quadratic form of §283. Truncate the right at \(L_0=\lceil C_\lambda d\rceil\) such that \(\rho^{-L_0}\le\mu^d\). On all sites through \(M+L_0+1\), unweighted normalized errors are bounded by \(C|h_d|s^{-L_0-1}=O(\mu^d)\), since \(|h_d|=O(\mu^{d(d-1)})\). Taylor expansion there has total scaled error \(O(\mu^d)\) in units \(p_M h_d^2\). On the right beyond that cutoff the quadratic terms have sum \(O(\mu^{2d})\) by the weighted estimate. The tangent remainders are nonnegative and bounded above by a constant times those local squared coordinates by §248, even outside the local smooth region. Hence the tangent cost in these scaled units is \(\mathcal Q_M(g)+O(\mu^d)\). The extra noise term can be dropped for a lower bound.

In any pairing with \(g_c\), the actual and limiting stationary forms differ by at most \(C\mu^{M-d-1}\|v\|_2=O(\mu^d)\|v\|_2\), by support and §283. Write \(v=g-g_c\). Then \(P_+Av=O_{\ell^2}(\mu^d)\). Subtracting its lift by \(A^{-1}\) leaves a homogeneous variation, so \(|\langle Tg_c,Tv\rangle|=O(\mu^d)\). Expanding the actual form around \(g_c\) and dropping only the nonnegative \(\mathcal Q_M(v)\) proves the lower bound \(U-O(\mu^d)\).

### Matching upper construction

Keep the first d suffix values unchanged and use \(u_j=h_d s^{2d-j}g_{c,j-2d}\) for \(d\le j<2d\). Fit the monic polynomial to the first d perturbed rows as in §299. Invertibility follows from §298 since the maximum data change is \(O(|h_d|)\), and the coefficients differ from \(Q_d\) by \(O_{\ell^1}(\mu^{2d-2})\). Propagation from the first d seeds with this single polynomial matches the given next d samples exactly. Positivity and physical decay follow from the same numerator and contour argument as §299, which uses the unchanged first d seeds and the reversal estimate. The negative data are exactly \(g_c\). The product constraint gives the weighted bound above, and \(P_+A(g-g_c)=O_{\ell^2}(\mu^d)\). Causal inversion gives \(\|g-g_c\|_2=O(\mu^d)\). The same Taylor bounds give cost \(U+O(\mu^d)\), and positive taps remove any excess noise charge. This proves both claimed formulas without requiring a quantitative rate of convergence of the mass ratios.

