# Row bounds, the first correction and extraction from short moment data

Review of [Rows97](../paper/Rows97.tex) and [Calibration97](../paper/Calibration97.tex). Line numbers include blank lines. I found no invalidating gap in Theorem 67 or Theorem 71 under their respective hypotheses. The estimates in the second theorem use the exact determinant ratio, and an absolute error bound at a fixed data scale is insufficient to preserve the correction. Part III gives a shorter finite-section check. Parts IV–VI give new working proofs on how many input moments suffice for exponential accuracy and how errors in those moments propagate. The new claims require independent review.

## I. Theorem 67

* **Lines 1–11.** The rate is fixed strictly inside onset, \(B\) is the nonnegative integer prefix length, \(d\ge1\) and \(N=B+d\). The two-norm is on the polynomial coefficients in the definition of the least singular value. The rows have weight \(s^i\), with \(s^2=r\). Theorem 62 gives \(H\gtrsim_\lambda dN\), in particular \(H\to\infty\). No uniformity in the rate is used. The row count assumes exact moments, and \(m\) rows of a \(d+1\) column Hankel array use \(m+d\) consecutive moments. Width enters the lower bound only through a nonnegative term.
* **13–16.** Competitors outside the price restriction already satisfy the lower estimate as \(\delta=o(1)\). With the restriction, multiply §252 by \(r^{-d}\) and retain the indices \(0\le i\le d\) to obtain \(\sum_{i\le d}\psi(u_i)\le C\). Boundedness of all those \(u_i\) follows from growth of \(\psi\), then \(\sum_{i\le d}|u_i|^2=O(1)\) follows from \(\psi(x)=x^2/(1+\sqrt{1+x^2})\). The annihilator of the trial, including padding with zero roots if necessary, gives \(w_0=-\sum q_j u_j=O(1)\). If \(v_i=Y_i-A\), then \(\left|\sum q_jv_{i+j}\right|\le C\mu^{B+i}/\sqrt{1-\mu^2}\). Subtract the transient at row zero just once. This controls the constant response \(Aq(1)\) even though the coefficient one-norm could grow with \(d\).
* **18.** For the small entries use Cauchy–Schwarz and \(\sum q_j^2=1\), for the large entries \(|q_j|\le1\). If \(2a<|w_i|\), then \(b>|w_i|/2\), so \(|w_i|^2\le2Mb\). The exact reindexing is
\[
 \sum_{i\ge0} r^{i+d}\sum_{j=0}^d\psi(u_{i+j})
 =\sum_{k\ge0}r^k\psi(u_k)\sum_{j=0}^{\min(k,d)}r^{d-j}.
\]
The inner sum is at most \(1/(1-r)\). The factor \(p_B r^d\) is precisely \(p_N\). The proof does not require an unweighted square bound on the full sequence of normalized errors.
* **20, forcing.** The gain \(\mu^{mB}\) with an allowed exponential loss follows from §251 directly for \(B\ge J\). If \(B<J\), then \(\mu^{-mJ}\mu^{mB}\ge1\), so the fixed early rows are covered after increasing the exponential constant. For the late rows retain \(\mu^{m(i-J)}\) as well. Forward shifts in \(q(S)\) preserve these bounds up to \(\sqrt{d+1}\).
* **20, count.** With \(m=\lceil K L\rceil\), §284 gives \(m\gtrsim Kd\) since \(N\ge d\) and \(N\ge B+1\). For \(B+1\le\sqrt H\), \(m^2\ge K^2H\). In the other case \(B\ge1\) eventually and \(mB\ge KH/2\). Thus \(\kappa(mB+T_m)-Cm-\frac12\log(d+1)\ge2H\) for sufficiently large fixed \(K\), where \(\kappa=-\log\mu\). If \(m\) stays bounded as \(B\) grows, choose \(K\) large enough for every fixed lower cutoff in §285. Also \(m=O(\sqrt H)\), so \(\delta e^{Cm}\) tends to zero.
* **20, inversion and stopping.** The estimate \(\delta_m\le\delta\le C(\delta_m+E'_m)\) implies \(\delta_m\gtrsim\delta\) and \(E'_m\le\delta_m\) at the stated count. The same weighted-numerator estimate at \(1/R_0\) as in §285 costs \(e^{O(m)}\). It remains valid at an earlier successful stop if one keeps the fixed lower cutoffs and a valid forcing constant. The bilateral inversion in §286 costs another \(e^{O(d)}\), absorbed since \(d=O(L)\). The resulting physical price is \(p_B\delta^2 e^{O(L)}\), and \(p_B/p_N=r^{-d}\) is absorbed too. For \(H=O(dN)\), use \(\sqrt H\) when \(B\le d\) and \(H/(B+1)\) when \(B>d\). This proves the claimed row count. It does not by itself justify a floating-point threshold test.

## II. Theorem 71

* **Lines 1–18.** The assumptions include fixed \(J\), nonzero, possibly signed masses and their limiting ratio of modulus below one, including zero. The prefix satisfies \(B\ge J\). The sign of \(h_d\) is retained in scaled coordinates before squaring. The three comparisons use \(|V_d|_2\) in the unweighted coefficient norm. The relation \(p_{B+2d}=p_Ns^{2d}\) ensures the third quotient is the second divided by the first. The reciprocal expansion is legitimate since \(\alpha_d=O(\mu^d)\). Using only the leading equivalent of \(h_d\) in the displayed correction could overwhelm the correction.
* **20–27.** Let \(p\) have degree at most \(k\). The quotient \((p(t)-p(1/x))/(1-xt)\) has degree below \(k\) in \(t\), hence gives zero after pairing with \(Q_k\). The remaining factor is \(x^kh_kR_{k+1}(x)\) by the modified determinant calculation of §298. Any negative Laurent powers cancel in \(x^kp(1/x)\). For the specified \(Q_j\), this reversal has bounded coefficient sum by the signed partition estimate. For a general polynomial the corresponding bound must carry its reversal norm. The inverse-product majorant \(\prod_{\ell\ge0}(1-\sigma\mu^\ell)^{-1}\) and the absolute normalized subset sum bound \(R_{k+1}\) at every \(\sigma<1\).
* **29–36.** The coefficient of \(t^d\) in \(tQ_d-Q_{d+1}\) is exactly \(V_d'(0)-V_{d+1}'(0)\). Orthogonality against \(Q_{d-1}\) determines \(\beta_d\) since \(tQ_{d-1}\) is monic of degree \(d\). Pair against all lower powers to eliminate the remaining terms by invertibility of \(H_{d-1}\). No positivity of the form or nonsingularity of the small sections is needed. Section 298 controls the first derivatives by the coefficient norm. The estimate \(O(\mu^{2d-2})=O_\lambda(\mu^{2d})\) is valid at fixed rate.
* **38–43.** The square of \(tQ_d\) has generating function with each mixed product bounded by the norm for the higher-degree orthogonal polynomial. The \(Q_{d-1}^2\) term after normalization costs \(|\beta_d|^2|h_{d-1}/h_d|=|\beta_d|\), still of the required order. Extract degrees zero and one separately and multiply the remaining generating function by \(x^2\). Substitution \(x\mapsto sx\) converts the radius \(\sigma=s\rho<1\) into the stated weighted sum bound. This step allows a coefficient of either sign in the first correction.
* **45–54.** On the bilateral line the convolution \(C_j^{-1}C_j^*\) is unitary by normality. The adjoint of a causal inverse preserves strictly negative support, so the projected equation and orthogonality are exactly those in §282. The coefficient of the unit delay in \(C_j^{-1}\) is \((j-1)\xi-jsV_d'(0)\). Its adjoint sends \(e_1\) to a vector with projected entries this coefficient and 1 at positions zero and one. Therefore the norm squared begins with \(1+2s\alpha_d((j-1)\xi-jsV_d'(0))\). Substituting \(\xi=s\mu\) and \(V'(0)=-\sum z^\ell=-1/(1-z)\) recovers the signs and both factors of \(r=s^2\) in the statement.

* **56–62.** The output of \(A_1\) at time \(i\ge0\) is \(s^i\mathcal L(t^iQ_dp)/h_d\), since the \(s\)-powers in the delay cancel. The past of the monic test polynomial vanishes by its orthogonality. Its future is \(A_1^{-1} f\) and has bounded norm, uniformly in the split. Translating the true minimizer's rows by \(d\) gives \(\|g\|_2=\delta/(s^d|h_d|)\). A minimizing vector exists by compactness in finite dimension.
* **64–69.** The inverse maps first-row errors in maximum norm into coefficient one-norm. Indeed \(w_j=h_ds^{d-j}g_{j-d}\) for \(0\le j<d\), so no exponentially growing weight occurs. Apply the inverse to the coefficients of \(p-aQ_d\), then use the unit Euclidean norm of \(p\). Multiplication by the reversed error and \(R_{d+1}\) at \(s\) preserves order \(O(\mu^{2d})\). The causal lift of this residual has the same order and gives a feasible point of the exact projected problem with forcing \(af\). The norm before correction is bounded, so the difference of squares has the same error order.
* **71.** For the reverse estimate \(A_1^{-1}\) is causal and \(C_1^*\) has at most \(d\) advances. Every negative entry needed can therefore be prescribed by the first \(d\) rows. The resulting monic polynomial has coefficient error \(O(\mu^{2d})\). Subtract the two projected equations with identical past and use the bounded causal inverse. The final norm comparison divides by \(|p|_2^2=|V_d|_2^2+O(\mu^{2d})\) in the squared estimate. This gives the first displayed quotient with the claimed precision.
* **73–74.** There are two distinct left boundaries. Only delays through \(2d\) enter the projected product. The physical quadratic includes every prefix entry back to the origin. Discarding that prefix before comparing the quadratic forms could change a boundary cross term. The convention here retains it.
* **76–82.** The bound on price gives the weighted past estimate from §252. If a past entry has large normalized error, its single cost would exceed the budget since every past weight is at least the weight at \(M\). Thus the small-error quadratic estimate applies there. A trial of order at most \(d\) has a monic degree-\(d\) annihilator by padding. The first perturbed Hankel system is invertible by §298, so it recovers that annihilator. All forward rows then satisfy the product identity. The coefficient estimates at \(s\rho<1\) and Neumann inversion control the perturbed product. Its action on the past has bounded right weighted norm by the convolution inequality, since \(\rho^i\le1\) for \(i<0\). Invert the resulting one-sided equation to obtain the stated future bound. This sequential argument also applies before knowing the full sequence is square summable.
* **83.** The stationary solution for forcing \(-f\) has left weight \(\mu^i\). Indeed \(C_2\) is bounded at \(1/\mu\), by §298 for the numerator and \(\xi/\mu=s<1\) for the denominator. Its adjoint on the nonnegative vector has this left weight, and the outer causal inverse preserves it. The left truncation has error \(O(\mu^M)\) including the value discarded at the origin. The comparison of §283 then has cost \(O(\mu^M)\) in cross terms with bounded vectors. For the stationary quadratic, subtract the causal lift of \(P_+A_2(g-g_*)\) before taking the cross term with \(g_*\). The homogeneous part vanishes by orthogonality and the lift costs \(O(\mu^{2d})\). Expanding the physical quadratic at the truncated vector leaves a nonnegative square. This proves the lower estimate, even with \(B\) unbounded.
* **85.** The chosen range \(-d<i<0\) changes only suffix entries \(d+1,\ldots,2d-1\). All data through \(d\) are preserved and every changed entry is \(O(|h_d|)\). The fitted monic polynomial reproduces the first \(2d\) data by forward substitution. For physical feasibility choose \(1<R<1/\mu\). The reversal converges to \(V\) at \(R\), and the numerator from initial data is uniformly bounded there by §299. The simple root near 1 is real and positive, with the remaining contribution to the normalized taps \(O(R^{-j})\). The positive leading amplitude follows also by matching the unchanged datum at \(d-1\), since the dominant root differs from 1 by \(O(\mu^d)\). The physical multiplier is strictly below one for large order, so the two required moments exist. After fitting, the changed past has square norm \(O(\mu^{2d})\). The future has the same bound for the difference by inversion. The cross term still has the smaller order \(O(\mu^{2d})\) by the residual argument of line 83. Merely bounding the norm of the difference would lose a factor \(\mu^d\).
* **87.** First choose the delay radius, then a fixed \(K\) with \(\rho^{-K}<\mu\). The full normalized error through \(M+Kd\) is bounded by \(C|h_d|s^{-Kd}=O(\mu^{2d})\), since \(|h_d|\le C\mu^{d(d-1)}\). The cubic Taylor error there is bounded by this supremum times the scaled square sum. Farther right use global tangent control and the weighted future norm, starting one index earlier if required for adjacent entries. This costs \(O(\rho^{-2Kd})\). The noise excess is nonnegative for the lower estimate and vanishes for the trial preserving the initial data. The second and third formulas follow. These arguments are fixed-rate estimates.

## III. A finite square comparison

Here and below assume the hypotheses of Theorem 71. Let \(\delta_0\) denote the least singular value of \(\operatorname{diag}(s^i)_{i=0}^d H_{d+1}\), and put \(K=|V_d(s\,\cdot)|_2^2\). Then
\[
 \frac{\delta_0^2 |V_d|_2^2 K}{s^{2d}h_d^2}=1+O(\mu^{2d}).
\]
In particular the finite square array has a different leading normalization from the infinite row operator.

For a unit minimizing \(p\), testing first with \(Q_d/|Q_d|_2\) gives \(\|(g_{-d},\ldots,g_0)\|_2\le1\). Lines 64–69 give \(|[t^d]p|=1/|V_d|_2+O(\mu^{2d})\). The single equation \((A_1g)_0=[t^d]p\) is exact. Cauchy–Schwarz gives the lower bound. Conversely prescribe \(g_{-i}=[L^i]A_1/K\) for \(1\le i\le d\). Solve the first \(d\) rows for monic \(p\). The same equation forces \(g_0=1/K\), so the squared norm through zero is \(1/K\). Use the same inverse estimate for the polynomial and normalize to obtain the upper bound. Thus the price equals
\[
 U p_N |V_d|_2^2 K\delta_0^2
 \left[1+2r\left(\mu+\frac{2}{1-z}\right)\alpha_d+O(\mu^{2d})\right].
\]
One additional moment beyond the square suffices to estimate \(\alpha_d\) to absolute error \(O(\mu^{2d})\). Rescale the minimizing polynomial to be monic, \(q=Q_d+e\). Its first \(d+1\) rows imply \(\mathcal L(t^j e)=O(|h_d|)\) for \(0\le j\le d\), and \(\|e\|_1=O(\mu^{2d})\). Orthogonality and \(\mathcal L(tQ_de)=h_d[t^{d-1}]e\) now give \(\mathcal L(tq^2)/\mathcal L(q^2)=\alpha_d+O(\mu^{2d})\). Norms in the price formula can likewise use the reversal of \(q\).
## IV. Shorter data by continuation on a prescribed grid

There is a different construction that uses only \(d+\lceil\sqrt{2d}\rceil\) consecutive normalized suffix moments. It assumes that \(z\) is known exactly. Keep the signed moment hypotheses of §296. Put \(m=d+k\), where \(k\to\infty\) and \(k\le d-1\). Fix \(|q|<u<1\). From the first \(m\) moments form the functional \(\widehat{\mathcal L}\) supported on \(a_0,\ldots,a_{m-1}\) matching the given moments of degrees \(0,\ldots,m-1\). Equivalently extend the moments by the recurrence
\[
 P_m(S),\qquad P_m(t)=\prod_{i<m}(t-a_i).
\]
Use hats for monic polynomials and their parameters from this extension. I obtain
\[
 \frac{\widehat h_d}{h_d}=1+O(u^k\mu^{k^2}),\qquad
 \widehat\alpha_d-\alpha_d=O(u^k\mu^{k^2}).
\]
These estimates use the special node geometry. Neither small absolute errors in each continued moment alone nor a tail bound on the discarded masses gives the estimate at the tiny scale \(|h_d|\).

Let \(I_m\) be polynomial interpolation of degree below \(m\) at the prescribed nodes. By the matching conditions \(\widehat{\mathcal L}p=\mathcal L(I_m p)\). Put \(E=\widehat{\mathcal L}-\mathcal L\), and use a superscript \(\tau\) for the functional \(\mathcal L+\tau E\) and its associated data, \(0\le\tau\le1\). The cardinal polynomial \(L_{j,m}\) obeys
\[
 |L_{j,m}(a_n)|\le C\mu^{T_{m-j}},\qquad 0\le j<m,\quad n\ge m.
\]
Indeed each earlier factor costs a bounded product of ratios, and each later index \(i>j\) gives a factor \(\mu^{i-j}\). The remaining products are bounded by the infinite products with factors \(1\pm\mu^\ell\) for \(\ell\ge1\), allowing two denominator copies. Therefore
\[
 \frac{b_j^\tau}{b_j}=1+O(u^{m-j}\mu^{T_{m-j}})\quad(j<m),\qquad
 b_j^\tau=(1-\tau)b_j\quad(j\ge m).
\]
Only the original indices \(i\le d+1\) need lower bounds on masses. For those indices \(|b_i^\tau|\asymp|b_i|\) and \(|b_{i+h}^\tau/b_i^\tau|\le C u^h\) uniformly for \(h\ge0\).

Apply §297 to sections of sizes \(d-1,\ldots,d+2\). The partition majorant uses only those lower bounds. For every fixed partition the affected indices are within a bounded distance of \(d\), so the changed mass ratios differ by \(o(1)\) from \(q_B^h\) uniformly in \(\tau,B\), even if \(q=0\). The signed determinant normalized by its first-subset weight thus differs from \(\prod_{i,j\ge0}(1-q_Bz^{i+j})^{-1}\) by \(o(1)\). This proves uniform nonsingularity for those sections along the entire segment, despite possible zero tail masses. It also proves \(|h_\ell^\tau|\asymp |b_\ell|\mu^{2T_\ell}\) for \(\ell=d-1,d,d+1\) and the inverse and absolute subset sum bounds of §§297–298.

For these same \(\ell\), the subset formula gives
\[
 |Q_\ell^\tau(t)|\le C\prod_{i<\ell}(\mu^i+|t|).
\]
In fact the \(i\)-th selected index, counted from zero, is at least \(i\). At \(a_n\) for \(n\ge\ell\) this gives \(C\mu^{T_\ell}\). At all earlier nodes the same estimate follows by testing orthogonality against \(L_{j,\ell}\), since
\[
 b_j^\tau Q_\ell^\tau(a_j)=
 -\sum_{n\ge\ell}b_n^\tau Q_\ell^\tau(a_n)L_{j,\ell}(a_n).
\]
The proof uses the absolute ratio bound and works for signed data.

## V. The interior circle and variation of the determinants

Take \(c=d-k\) and the circle \(|t|=\mu^{c-1/2}\). Exactly the last \(2k\) interpolation nodes are inside. For \(n\ge m\),
\[
 |P_m(a_n)|\le C\mu^{T_m},\qquad
 |P_m(t)|\ge C^{-1}\mu^{T_m-2k^2},\qquad
 |Q_\ell^\tau(t)|\le C\mu^{T_\ell-(\ell-c)^2/2}.
\]
The exponent follows from \(\sum_{i<\ell}\min(i,c-1/2)=T_\ell-(\ell-c)^2/2\). The two remaining product factors are controlled by \(\prod_{i\ge0}(1\pm\mu^{i+1/2})^2\).

For \(j=-1,0,1\), put \(R=Q_d^\tau Q_{d+j}^\tau\). The integral of
\[
 \frac{1}{2\pi i}\frac{R(t)P_m(a_n)}{P_m(t)(t-a_n)}
\]
around this circle equals \(R(a_n)-\sum_{v=c}^{m-1}R(a_v)L_{v,m}(a_n)\) by residues. The ratio of the radius to the distance from \(a_n\) is bounded. The omitted earlier summands have total modulus at most \(C\mu^{T_d+T_{d+j}+T_{2k+1}}\) by the preceding all-node bound and the summable cardinal bounds. Hence
\[
 \left|R(a_n)-I_mR(a_n)\right|
 \le C\mu^{T_d+T_{d+j}+k^2-jk-j^2/2},\qquad
 |E(R)|\le C |b_d|u^k\mu^{T_d+T_{d+j}+k^2-jk-j^2/2}.
\]
Here \(2k^2-(k^2+(k+j)^2)/2=k^2-jk-j^2/2\). A contour enclosing all nodes would lose the gain.

Differentiating the monic identities in \(\tau\) gives
\[
 \partial_\tau h_d^\tau=E((Q_d^\tau)^2),\qquad
 \partial_\tau (V_\ell^\tau)'(0)
 =-\frac{E(Q_\ell^\tau Q_{\ell-1}^\tau)}{h_{\ell-1}^\tau}.
\]
Indeed the derivative of a monic polynomial has lower degree when taken in \(\tau\), and the coefficient of \(t^{\ell-1}\) in that derivative is the derivative of the reversed slope. The second identity follows by differentiating the orthogonality against \(Q_{\ell-1}^\tau\). The first derivative divided by \(|h_d|\) costs \(O(u^k\mu^{k^2})\). The slope bounds at \(d,d+1\) have exponents \(k^2+d+k-3/2\) and \(k^2+d-k-1/2\) respectively, using \(|b_d/b_{d-1}|\le C\). Integrate to get Part IV. For \(k=\lceil\sqrt{2d}\rceil\) the estimate in Theorem 71 can therefore use
\[
 U p_{B+2d}\widehat h_d^2
 \left[1+2r\left(\mu+\frac{2}{1-z}\right)\widehat\alpha_d\right]
\]
with relative error \(O(\mu^{2d})\).

For the infinite singular value one can use \(\widehat V_d\) as well. In coefficient one-norm, uniformly along the segment,
\[
 V_d^\tau(x)=V(x)\left(1+\big((V_d^\tau)'(0)-V'(0)\big)x\right)+O(\mu^{2d}).
\]
To see it, a subset with \(l\) moved entries retains the initial \(d-l\) factors of \(V\). After that common product, both tails differ from their constant and linear terms by at most \(C\mu^{2(d-l)}\) in norm by the elementary symmetric sum bound. Multiplying the difference of slopes by \(xV\) in place of \(x\) times the common product incurs the same error. Sum the estimates using the partition majorant times \(\mu^{-2l}\). The slope comparison above then gives \(\|\widehat V_d-V_d\|_1=O(\mu^{2d})\) at the proposed count.

## VI. Absolute precision of the input

Suppose the first \(m\) moments have maximum absolute error at most \(\eta|h_d|\) for sufficiently small \(\eta\). Keep the nodes and the subsequent arithmetic exact. The recurrence continuation has bounded maximum-norm gain uniformly in \(m\). Write
\[
 x^mP_m(1/x)=(1-x)W_m(x),\quad
 W_m(x)=\prod_{1\le j<m}(1-a_jx).
\]
Both \(W_m\) and \(W_m^{-1}\) have bounded coefficient one-norm. If \(E_0\) is the polynomial of initial errors and \(b=[W_m E_0]_{<m}\), then the generating series of continued errors is
\[
 W_m^{-1}\left(b+\frac{x^m[x^{m-1}]b}{1-x}\right).
\]
This follows by multiplying by the reversed recurrence and truncating at degree \(m-1\). It proves the stated gain without a factor \(m\).

Use bars for the perturbed continuation. Solve only the monic system of size \(d\), then compute
\[
 \bar h=\bar{\mathcal L}(\bar Q_d^2),\qquad
 \bar\alpha=\bar{\mathcal L}(t\bar Q_d^2)/\bar h .
\]
This uses continued moments through \(2d+1\) and avoids a monic system of size \(d+1\). The matrix perturbation from the exact continuation maps coefficient one-norm to maximum norm with cost \(O(\eta|h_d|)\). The inverse estimate and absorption imply \(\|e\|_1=O(\eta\mu^{2d})\) for \(e=\bar Q_d-\widehat Q_d\). By perturbed orthogonality \(\widehat{\mathcal L}(t^j e)=O(\eta|h_d|)\) for \(j<d\). The same bound at \(j=d\) follows by writing \(t^d=\widehat Q_d+(t^d-\widehat Q_d)\) and using exact orthogonality and bounded coefficients. Consequently both \(\widehat{\mathcal L}(e^2)\) and \(\widehat{\mathcal L}(te^2)\) cost \(O(\eta^2\mu^{2d}|h_d|)\), and \(\widehat{\mathcal L}(t\widehat Q_de)=\widehat h_d[t^{d-1}]e\). Direct perturbation of the functional on \(\bar Q_d^2,t\bar Q_d^2\) costs \(O(\eta|h_d|)\). Thus \(\bar h/\widehat h_d=1+O(\eta)\) and \(\bar\alpha-\widehat\alpha_d=O(\eta)\). With \(k=\lceil\sqrt{2d}\rceil\) the final relative error for either squared singular value or price is \(O(\eta+\mu^{2d})\). This estimates input conditioning at a specified absolute scale. Roundoff in the monic solve, uncertainties in \(z\) and the selection of a practical precision without knowing \(|h_d|\) require separate analysis.
