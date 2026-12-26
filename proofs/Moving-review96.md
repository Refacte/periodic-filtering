# Theorems 59 and 60. Independent review and sharper moving-site limits

Mathematical working note. The line numbers count blanks in [Split95.tex](../paper/Split95.tex) and [Optimum95.tex](../paper/Optimum95.tex). The unaltered proofs survived this review at their stated fixed rates. I give two further proofs below. The prescribed residual equivalent in Part II holds at **every fixed positive subcritical rate**, with an exponentially small relative remainder even when the first residual is zero. Part III obtains the **sharp free leading constant**, unconditionally on the interval of Theorem 56, and under weaker quantitative moment hypotheses elsewhere. The new deductions are proposed proofs, awaiting a separate audit.

## I. Adversarial reading of the original proofs

### Theorem 59

* **Split95 lines 1–18.** The free polynomial may have degree below d. It can be padded with additional zero roots. The case B zero follows from Theorem 57 after absorbing the fixed physical normalization into the constants. For each fixed d the powers of the first displacement follow from Theorem 52 applied at order d and the absence of skipped coefficients from Theorem 56. The constants here may depend on d. Only finitely many bounded d remain once a uniform threshold for large d is proved. The quantifiers are valid in this order.
* **18–26.** With \(b_n=c_nz^{Bn}\), the ratio bound for \(n\ge j\) follows from a fixed comparison of \(c_n\) with \(\theta^n(1+n)^{-3/2}\), including the first terms. At consecutive nodes \(P_d(a_{n+1})/P_d(a_n)=(1-z^{n+1})/(1-z^{n+1-d})\). For the positive even-power denominator use \(1-\mu^2\) and for the odd one use one. Thus the limiting upper bound is at most \(.55/(1-.55^2)<.79\). In the alternating case the first term minus the second bounds the sum below in modulus. Absolute summation bounds every other row. The first factor \(z^{Bd}\) is essential.
* **28–46.** In the numerator of the basis polynomial the sum of node exponents is \(k(k+1)/2-j\). The denominator exponent is \(j(j-1)/2+j(k-j)\). Their difference is \(a(a+1)/2\) for \(a=k-j\). Cancel the missing factor \(1-z^{l+a}\) only in the numerator product for the evaluation. The resulting quotient is the printed one. The exponent in the squared weighted term is \(a(a+1)+a+l\). At fixed k the absolute mass ratio is largest at B one, so the supremum does commute with this dominated limit. All individual products are positive for the real negative z.
* **48–53 and signed95.py lines 1–20.** The lower-product replacement uses .54 for odd exponents and .55 for even ones, which are the appropriate opposite endpoints. The finite sum is just below .87 (approximately .869959609). The omitted terms with \(l\ge21\) cost a geometric sum beginning at exponent 21, and \(a\ge7\) costs one beginning at \(7(7+2)+1=64\). The factor p discards all odd factors before applying the bound on a product of \(1-\mu^{2i}\). This gives an omitted bound below .00035. I replayed the rational script successfully. A coarse triangle bound replacing every factor by \(1-\mu^t\) would lose the margin.
* **55–66.** With the scaling on the left of the Vandermonde inverse as printed, the first d+1 terms give a diagonal sign operator, with smallest singular value one. The remaining rank-one terms have total spectral norm bounded by the absolute trace sum \(\mathcal E_d\). The lower bound on the sum of coefficient norms uses the summability of \(\mu^{a(a-1)/2}\), which gives a bound independent of matrix size. The singular trial yields an entrywise error using the full absolute sum of W, without an extra dimension factor. Squaring the lower bound and using the site weights yields \(p_B r^{2d}|b_d|^2\mu^{4T_d}\). A site already outside the local range costs at least a constant times \(p_{B+2d}\), sufficient on its own. The sign matrix prevents a direct positive-definite Rayleigh argument, but the singular value proof works.
* **68–80.** The moment equations and the Lagrange equations are equivalent by triangular degree span. Dividing the jth equation by \(\sqrt{|b_j|}\) and using \(\sqrt{|b_l|}u_l\) as variables gives exactly the previous transformed matrix with d nodes instead of d+1. One application of Cauchy–Schwarz in the omitted atom index gives the printed right-side bound. The solution is real. Uniform control of every \(Q(a_n)\) for \(n\ge d\) needs the absolute sum of basis evaluations in line 80, which follows by summing the decay in a.
* **82–99.** Reversal of a degree at most d−1 basis function with the d convention gives the additional factor x in the numerator, as stated. The exponent gain is \(T_d-T_{d-1}=d-1\). On clearing denominators, the interpolation generating-function numerator has degree at most d and its only possible nonzero coefficient is prescribed by the degree-d interpolation error. The reciprocal product has one unit node and all other nodes have distinct moduli less than one. Thus its coefficients have bounded supremum even though their absolute sum need not be finite.
* **101–106.** The first d true seeds match and the first d residuals vanish. Thus there are exactly 2d guaranteed matches beginning at the suffix index zero. The shift in the error series and the shift of the forcing each contribute \(s^d\) in weighted square norm before squaring. The cost includes the changing cell to the left of the first varied site, already covered by the uniform quadratic upper bound.
* **108–131.** Rouché applies on one fixed circle with \(1<\rho<1/\mu\). No assumption that the other roots are simple is needed. The perturbation of the pole part in the truncated numerator is \(O(\rho^d\mu^{d-1})\), uniformly bounded. The sole interior root gives a real coefficient in the contour displacement. Matching at d−1 forces that coefficient to approach A, excluding a removable pole. As \(\rho t_*\) is bounded above one the error in the physical second differences is negligible even at the first tested index d. Earlier differences use only matched values. This step is necessary because weighted square convergence by itself gives no sign at arbitrarily distant indices.
* **133.** Direct subtraction of exponents gives \(-B(B-1)\) and \(-2B(N-1)\), respectively. The mass ratio bound has the correct direction since \((N+1)/(d+1)\ge1\). Hence a positive prefix incurs a uniform diverging factor for the free class and an unbounded prefix cannot minimize in the prescribed class.

### Theorem 60

* **Optimum95 lines 1–28.** Dividing by the first omitted power leaves \(D_{d+l}/D_l\), a positive quotient bounded independently of both indices. The sum is dominated by \(C\theta^l\) at fixed B, also uniformly for all \(B\ge0\). The identity \((1-x)f(x)=f(zx)\) follows from \(D_l=(1-z^l)D_{l-1}\). Its product is positive and bounded away from zero for \(|x|\le\theta<1\). In particular the normalization by \(e_0\) is legitimate here. Infinite support alone would give no such fact.
* **30–41.** The forward constraint starts at physical polygon index B and uses sites through \(B+d\). Multiplying by \(s^i\) and centering at \(N=B+d\) changes a backward shift of size k to \(s^k L^k\). This gives the printed product with no extra \(s^d\). The origin corresponds to index \(-N\). With B zero the first row actually sees that fixed index. The origin must stay exactly zero in the reconstruction.
* **43–47.** The global site bound of §252 can be used starting at zero, including the prefix, since its proof is a bound on all admissible trial sequences independent of the annihilator. Smallness through N follows by \(p_j\ge p_N\), using the nonquadratic bound before its quadratic specialization. For fixed i the contributions from arbitrarily far negative sites go to zero by an absolute tail bound on the product coefficients and Cauchy–Schwarz. Increasing the finite windows after taking limits is justified by nonnegative tangent remainders. The energy of §107 equals \(U\|(1+\xi L)g\|_2^2\) since \(U(1+\xi^2)=b/2\) and \(2U\xi=sa\).
* **49–54.** All operators are bilateral in this calculation. The adjoint of the causal inverse preserves negative support. The proposed optimizer is feasible, and the product \(C^{-1}C^*\) is unitary by normality and invertibility. For a homogeneous variation \(v\), the inner product with the optimizer is the negative zeroth entry of \((C^*)^{-1}Cv\), hence zero. Replacing this argument by one-sided commutation would be unjustified.
* **56–65.** The prescribed negative coordinates are strictly later than the origin because \(K<d\le N\). The correction on the right uses a causal inverse, so the negative entries stay as prescribed. The two limits are in the stated order. An unweighted coefficient sum of the inverse at the unit root would be infinite. The claimed boundedness instead uses the coefficient supremum against summable forcing. At each fixed K the reconstruction stays uniformly interior away from the origin and leaves the initial cell unchanged for large d. Strong convergence supplies uniformly small weighted energy tails by first fixing a window and then taking d large.
* **67–70.** In the ratio of consecutive residuals, \(T_{d-1}+(B+1)(d-1)-T_d-Bd=-B\). The product ratio is \(1-\theta z^B\), the mass ratio tends to \(1/\theta\), and \(p_N\) cancels. At .455 the omitted absolute sum is below \(.3\sum_{n\ge48}.51^n<.01\) by §263. Thus \(\theta>1/2\). Every later ratio is greater than one since odd B reverses sign and \(\theta\mu^2<1/2\). The bounded-prefix conclusion from Theorem 59 is essential to take a single eventual cutoff over the remaining finite set. The last rational inequalities in Sheet95.py use the decreasing function \(((1-\theta)/\theta)^2\), with the upper endpoint testing the lower bound and conversely.

## II. A quantitative prescribed theorem on the entire subcritical regime

Fix \(0<\lambda<2h_c\) and the definitions of §§240, 250. All constants below may depend on this rate. Use the bilateral shift \(L\) with \((Lg)_i=g_{i-1}\), \(P_+\) for indices at least zero, and \(*\) for the bilateral Hilbert space adjoint. Write
\[
 N=B+d,\quad e_i=P_d(S)Y_i,\quad f_i=s^i e_i\ (i\ge0),\quad f_i=0\ (i<0),
\]
\[
 A_d=\prod_{j<d}(1-s z^jL),\quad T=1+\xi L,\quad C_d=A_dT^{-1},\qquad
 \Psi_d=P_+(C_d^*)^{-1}f.
\]

**Claim.** For all splits \(B\ge0,d\ge1\) and all \(D\ge0\) uniformly as N tends to infinity,
\[
 \boxed{\displaystyle
 \mathcal P_{B,d}= U p_N\|\Psi_d\|_2^2(1+O_\lambda(\mu^N)).}
\]
This is a sharp equivalent for the actual residual, including a zero or arbitrarily small \(e_0\). It imposes no hypothesis on Taylor signs, missing powers, ratios, or concentration of the normalized residual at any fixed set of rows. It does not assert a universal explicit quadratic log exponent. The forward operation defining \(\Psi_d\) is interpreted at the given finite d. In particular \(T\) cancels the \(j=1\) factor in \(A_d\) when \(d\ge2\).

**Proof.** Put \(\varepsilon=\|f\|_2>0\) and \(\eta=\sum_{i\ge0}|e_i|\). By §§251–252, \(\varepsilon\le\eta=O_\lambda(\mu^N)\). To check the last bound, in the late range subtract \(N=B+d\) from \(T_d+d\max(B-J,0)\). The difference is bounded below by \(T_d-d-J\) when \(B\ge J\) and by the same bound otherwise. Early indices require \(B<J\) and \(d>N-J\), when the quadratic exponent absorbs the linear loss. Nonvanishing follows by isolating the first surviving Taylor index on a late suffix. Products \(A_d,C_d\) and their causal inverses have uniformly bounded absolute sums. In addition
\[
 \sum_{k\ge0}\mu^{-k}|[L^k]C_d|
 \le \frac{\prod_{j\ge0}(1+s\mu^{j-1})}{1-\xi/\mu}<\infty .
\]
Here the denominator is \(1-s>0\), which explains why this estimate is for a fixed positive rate. Since the adjoints preserve strictly negative support, \(f=P_+ C_d^*\Psi_d\), and \(\|\Psi_d\|_2\asymp\varepsilon\).

Represent errors by \(g_i=s^i(\widetilde Y_{d+i}-Y_{d+i})\) at physical site \(N+i\), setting them to zero at and before the origin. Then \(P_+ A_d g=-f\). First ignore the fixed origin. The full-line minimum of \(U\|Tg\|_2^2\) with this constraint is \(U\|\Psi_d\|_2^2\), attained by
\[
 g_*=-A_d^{-1}C_d^*\Psi_d .
\]
Indeed \(Tg_*=-C_d^{-1}C_d^*\Psi_d\), a unitary image up to sign. For every homogeneous variation h the inner product of \(Tg_*\) with \(Th\) equals \(-\langle\Psi_d,(C_d^*)^{-1} A_dh\rangle=0\). This is an exact identity for arbitrary f. The extra weighted sum bound above and causality of \(A_d^{-1}\) give
\[
 \|g_*\|_2+\Big(\sum_{i<0}\mu^{2i}|g_{*,i}|^2\Big)^{1/2}\le C\varepsilon.
\]
For example, on \(i<0\), the factor \(\mu^i\) in \(C_d^*\Psi_d\) is at most \(\mu^{-k}\) for every contributing shift k. After the causal inverse a further factor \(\mu^k\) appears for past shift k.

To restore the origin let \(w=P_{\{i\le-N\}}g_*\) and
\[
 g_\#=g_*-w + A_d^{-1}P_+ A_dw.
\]
Then \(P_+ A_dg_\#=-f\), \(g_{\#,i}=0\) for \(i\le-N\), and \(\|g_\#-g_*\|_2\le C\mu^N\varepsilon\). This handles B zero as well as positive prefixes. The weighted negative part of \(g_\#\) is bounded by the preceding estimate.

**Unweighted control without concentration.** For a feasible competitor with excess at most \(C p_N\varepsilon^2\), §252 gives \(\sum_{-N\le i\le0}|g_i|^2\le C'\varepsilon^2\) by first proving smallness through N. We may restrict to this cost range by Theorem 53 with a sufficiently large constant. The remaining entries have square norm \(O(\varepsilon^2)\) by solving the causal constraint on \(i\ge0\). The trial \(g_\#\) already has both bounds. For either sequence write \(u_i=s^{-i}g_i\). On \(i<0\) its absolute sum is \(O(\varepsilon)\) by Cauchy–Schwarz against \(s^{-i}\). On \(i\ge0\), undo the shift weights in the constraint. The negative entries add at most \(C\varepsilon\) to the absolute sum of the forcing, because the unweighted polynomial has bounded absolute sum. The inverse coefficients of \(\prod_{j<d}(1-z^jL)\) are bounded uniformly by \(\prod_{j\ge1}(1-\mu^j)^{-1}\). Thus \(\sup|u_i|\le C\eta\). No estimate of \(\eta/\varepsilon\) is needed. In particular \(g_\#\) gives a valid trial with positive taps by §70 and the two affine moments by physical decay.

**Controlling the early nonstationary Hessians.** Let \(\mathcal Q_N(g)\) denote the exact quadratic term of the tangent remainders divided by \(p_N\), evaluated at the true sites and expressed in g. Restrict to vectors zero on \(i\le-N\). This is positive semidefinite. On physical cell \(j=N+i\) its local form is half the Hessian of the cell loss tested on \((g_i,s^{-1}g_{i+1})\). The stationary form is \(\mathcal Q_\infty=U\|Tg\|^2\) by §107. The local coefficient differences are \(O_\lambda(\mu^j)\) by §197 and analyticity of the mixed cell about the stationary pair. This estimate extends across the finitely many early cells after changing the constant. Each cell at positive sites has positive endpoints and two simple interior roots, since an entirely nonnegative cell would contribute a half hat mass that its neighbor with a shared positive endpoint cannot cancel. At the first cell only the right endpoint varies, with fixed zero on the left. Its simple left zero stays fixed and the other root is simple. Thus the Taylor remainder through second order for the whole sum is \(O_\lambda(\eta\varepsilon^2)\) by the uniform smallness above, the fixed rate and \(\|g\|_2=O(\varepsilon)\). This also justifies cancellation of the tangent terms by physical summability. Noise adds a nonnegative amount and adds zero for the constructed trial.

Although the Hessians need not converge uniformly on all physical sites, the weighted negative bound for \(g_\#\) gives, for the corresponding polarized forms,
\[
 |(\mathcal Q_N-\mathcal Q_\infty)(g_\#,h)|
 \le C\mu^N\varepsilon\|h\|_2
\]
for every h with fixed origin. Indeed, on the left half use \(\mu^{N+i}=\mu^N\mu^i\) and for the neighboring component pay at most another \(\mu^{-1}\). On the right half the differences are \(O(\mu^N)\). Taking \(h=g_\#\) proves the desired upper estimate. For the lower estimate set \(h=g-g_\#\). Then \(\|h\|_2=O(\varepsilon)\) and \(P_+ A_d h=0\), hence \(\mathcal Q_\infty(g_*,h)=0\). Consequently \(\mathcal Q_N(g_\#,h)=O(\mu^N\varepsilon^2)\). Expand at \(g_\#\), discard \(\mathcal Q_N(h)\ge0\), and include the Taylor remainder. This proves the claim by \(\|\Psi_d\|\asymp\varepsilon\).

**Consequences.** Any unit-scale forcing profile tending to the impulse recovers the original constant U. More generally the scalar factor \(\|\Psi_d\|^2/\|f\|^2\) remains positive and bounded uniformly, even through exact first-row cancellations. At fixed d, a first omitted mode whose normalized weighted profile is \(h^i\) contributes the factor \(1/((1-h^2) C_d(h)^2)\), since the future shift acts on that profile by h. This reproduces the fixed-order kernel projection. The proof also covers arbitrary prescribed forcing in the linearized minimization exactly. For the nonlinear calculation one needs the forcing to be the recurrence residual of the true orbit and to have vanishing absolute sum. The error bound before inserting §251 is \(O_\lambda(\mu^N+\eta)\).

## III. A sharp constant for free feedback by fitting the moving window of moments

**Statement.** In the interval of Theorem 56, as \(d\to\infty\) uniformly in \(B\ge0,D\ge0\),
\[
 \boxed{\displaystyle
 \mathcal F_{B,d}\sim U p_{B+2d}\, c_d^2\mu^{2Bd+4T_d}D_\infty^4,\qquad
 T_d=d(d-1)/2,\quad D_\infty=\prod_{j\ge1}(1-z^j).}
\]
More generally the proof works at **any** fixed positive subcritical rate for which the true normalized polygon has a moment representation from the origin
\[
 Y_i^{(0)}=\sum_{n\ge0} c_n a_n^i,\qquad a_n=z^n,\quad c_0=A>0,\quad
 c_n\ne0,\quad c_{n+1}/c_n\longrightarrow \alpha,\qquad |\alpha|<1 .
\]
Coefficients may have either sign. The upper positivity proof uses the actual polygon of the original problem, including the positive stationary constant and interior true heights. Theorem 56 supplies these hypotheses near the tie. The extra numerical margin of §274 is unnecessary for this argument. Extensions to a later analytic start and to finite gaps are described below.

The proof has four main steps. The signed Hankel determinants have an explicit normalized limit. The fitted polynomial has an asymptotic signed norm whose mass is concentrated close to the node accumulation point zero. Competitors with small excess satisfy a nearly common recurrence of order \(2d\) after multiplying their denominator by the fitted one. Finally any bounded window of corrections preceding \(B+2d\) can be realized by refitting the denominator to those perturbed moments.

### 1. Normalized determinants at a signed shift

Fix \(b_n=c_n z^{Bn}\) and \(\nu_B=\sum b_n\delta_{a_n}\). Write \(Y_i=Y_{B+i}^{(0)}\). Set
\[
 H_d=(Y_{i+j})_{0\le i,j<d},\quad
 R_d=\frac{\det H_d}{\prod_{j<d}b_j\,\prod_{i<j<d}(a_i-a_j)^2}.
\]
For \(x=\alpha z^B\), uniformly over B,
\[
 R_d=\prod_{i,j\ge0}(1-xz^{i+j})^{-1}+o(1).
\]
Every factor is real positive, and the products are bounded above and away from zero uniformly in \(|x|\le|\alpha|<1\).

To prove the formula expand the determinant by Cauchy–Binet on finite supports, then pass to the limit. A term indexed by \(0\le n_0<\dots<n_{d-1}\) contributes
\[
 \prod_{j<d}\frac{b_{n_j}}{b_j}
 \prod_{i<j<d}\left(\frac{a_{n_i}-a_{n_j}}{a_i-a_j}\right)^2.
\]
Put \(k_j=n_j-j\), so \(0\le k_0\le\cdots\le k_{d-1}\). Factoring powers in the product yields \(\mu^{2\sum_{j<d}(d-1-j)k_j}\). The remaining product in each column j is one if \(k_j=0\). Otherwise it is bounded by the constant \(\prod_{m\ge1}((1+\mu^m)/(1-\mu^m))^2\) since the positive differences \(n_j-n_i\), for \(i<j\), are distinct. Fix \(|\alpha|<\chi<1\). For \(n>j\) one has \(|c_n/c_j|\le C\chi^{n-j}\) by the ratio hypothesis, including the finite initial segment. Reverse the increments to \(u_a=k_{d-1-a}\), padded by zeros. A summable majorant on all finite nonnegative increment lists is
\[
 \prod_{a:u_a>0} C'(\chi\mu^{2a})^{u_a},\qquad
 \sum_{\text{lists}}\prod_{a:u_a>0} C'(\chi\mu^{2a})^{u_a}
 \le\prod_{a\ge0}\left(1+\frac{C'\chi\mu^{2a}}{1-\chi\mu^{2a}}\right)<\infty .
\]
For every fixed list the difference between the actual summand and that with mass ratios \(x^{k_j}\) tends to zero uniformly over B, since all shifted indices approach infinity. Dominated convergence thus reduces the determinant to the geometric mass model. In this model the entries are \(1/(1-xz^{i+j})\), whose Cauchy determinant after normalization is exactly \(\prod_{i,j<d}(1-xz^{i+j})^{-1}\). The identity extends to \(x=0\) by taking the constant term of the normalized expansion. This proves the formula.

In particular for all sufficiently large d the monic degree-d polynomial q orthogonal to \(1,t,\ldots,t^{d-1}\) against \(\nu_B\) exists uniquely. By the block Schur complement,
\[
 h_d=\int q^2\,d\nu_B
   =\frac{\det H_{d+1}}{\det H_d}
   =b_d\mu^{2T_d}D_d^2 R_{d+1}/R_d
   \sim b_d\mu^{2T_d}D_\infty^2,\qquad
 D_d=\prod_{j=1}^d(1-z^j).
\]
Here \(\sim\) means ratio tending to one including when \(b_d\) is negative. This handles the possible cancellation between the two signs of the measure.

### 2. Inverse control and concentration of the fitted polynomial

Use \(\ell_j=L_{j,d-1}\) on the first d nodes and let \(V\) have columns \(((s a_j)^i)_{0\le i<d}\). Define
\[
 G=\operatorname{diag}(\sqrt{|b_j|})V^T,\quad
 H_d^s=(s^{i+j}Y_{i+j})_{i,j<d},\quad M_d=G^{-T}H_d^s G^{-1}.
\]
Then \(M_d=J+E\), where \(J=\operatorname{diag}(\operatorname{sign}b_j)\) and \(E=\sum_{n\ge d} b_n v_n v_n^T\) with \(v_{n,j}=\ell_j(a_n)/\sqrt{|b_j|}\). Section 274's exact product formula and \(|b_n/b_j|\le C\chi^{n-j}\) give a uniform bound
\[
 \|E\|_{\rm tr}\le\sum_{n\ge d}|b_n|\|v_n\|_2^2\le C.
\]
For example, at \(n=d-1+l\), \(j=d-1-a\) the summand is bounded by \(C\chi^{a+l}\mu^{a(a+1)}\). The same transform for \(|\nu_B|\) has bounded norm by the same estimate. To obtain the inverse bound use \(|\det M_d|=|R_d|\gtrsim1\). In decreasing singular-value order \(\sigma_i(J+E)\le1+\sigma_i(E)\) by minimizing the operator norm on subspaces of codimension \(i-1\). Hence \(\prod_{i<d}\sigma_i(M_d)\le\exp(\|E\|_{\rm tr})\) when numbering singular values from one. The last singular value is bounded away from zero. Thus \(\|M_d^{-1}\|\le C\).

Write \(P_d=\prod_{j<d}(t-a_j)\), \(q=P_d+\sum_{j<d}u_j\ell_j\) and set
\[
 m_d=|b_d|\mu^{2T_d},\qquad g_d=s^{2d}m_d.
\]
Exactly the Lagrange system of §275, now with bounded trace sum and bounded inverse, shows
\[
 \sum_{j<d}|b_j||u_j|^2\le C m_d,\quad
 \max_{j<d}|u_j|\le C\mu^{T_d},\quad
 \sup_{n\ge d}|q(a_n)|\le C\mu^{T_d},\quad
 \int q^2\,d|\nu_B|\le C m_d .
\]
The right side of the normalized system has square norm at most the trace-sum bound times \(\sum_{n\ge d}|b_n|P_d(a_n)^2=O(m_d)\). The maximum bound uses \(|b_d/b_j|\le C\) for \(j\le d\), and the values on excluded nodes use \(\sum_{j<d}|\ell_j(a_n)|\le C\). For a fixed j the individual Lagrange equation supplies
\[
 |b_j q(a_j)|\le C|b_d|\mu^{T_d}\mu^{(d-1-j)(d-j)/2}.
\]
Consequently \(|b_j|q(a_j)^2/m_d\to0\) at every fixed j uniformly in B. The remaining nodes after any fixed finite cutoff have uniformly small modulus. Therefore
\[
 \int |t|q(t)^2\,d|\nu_B|(t)=o(m_d).
\]
Finally, writing \(q^\flat(x)=x^d q(1/x)\) for reversal to distinguish it from the operator adjoint, §276 gives \(\|q^\flat-P_d^\flat\|_\rho\le C_\rho\mu^{d-1}\) in weighted coefficient one-norm for every fixed \(1<\rho<1/\mu\).

### 3. Stability of interpolation through the first 2d sites

Allow arbitrary perturbed data \(\widetilde Y_i\) through \(2d-1\) such that
\[
 \max_{0\le i<2d}s^i|\widetilde Y_i-Y_i|\le C g_d .
\]
Every competitive trial with excess \(O(p_{B+2d}h_d^2)\) satisfies this bound by §252 and \(|h_d|\asymp m_d\). Indeed all unweighted errors on these sites tend uniformly to zero first, and the quadratic bound then applies. The same perturbation allowance will serve for the upper construction below.

Use the first d rows of the recurrence to solve for the new monic denominator Q. In scaled variables write \(\widehat q(t)=s^d q(t/s)\), \(\widehat Q(t)=s^d Q(t/s)\) and let \(\delta\) be the d coefficients of their difference. The d by d+1 matrix of scaled moment perturbations \(\mathcal D_{ij}=s^{i+j}(\widetilde Y_{i+j}-Y_{i+j})\) has maximum entry \(O(g_d)\). Write \(\mathcal D_0\) for its first d columns. Interpolation as in §266 gives
\[
 \sum_{i,j}|(G^{-1})_{ij}|\le C g_{d-1}^{-1/2},\qquad
 \frac{g_d}{g_{d-1}}
 =s^2|b_d/b_{d-1}|\mu^{2(d-1)}\longrightarrow0
\]
uniformly. The transformed coefficient matrix \(M_d+G^{-T}\mathcal D_0 G^{-1}\) is invertible with bounded inverse because the perturbation is \(O(g_d/g_{d-1})\). The equation for \(G\delta\) has right side \(-G^{-T}\mathcal D\widehat q\), where the coefficient vector includes the leading one. Its norm is \(O(g_d/\sqrt{g_{d-1}})\) since the reversal estimate gives \(\|\widehat q\|_1\le C\). Thus
\[
 \|G\delta\|_2\le C g_d/\sqrt{g_{d-1}},
 \quad
 \int |Q-q|^2\,d|\nu_B|\le C s^{-2d}g_d^2/g_{d-1}=o(m_d).
\]
The second inequality uses the bounded transformed matrix for the absolute measure, since the scaled evaluation is \(s^d(Q-q)(a_j)\). Likewise
\[
 \max_{j<d}|Q(a_j)-q(a_j)|
 \le C s^{-d} g_d /\sqrt{g_{d-1}|b_{d-1}|}
 =O(\mu^{T_d}\sqrt{g_d/g_{d-1}}).
\]
Here \(\min_{j<d}|b_j|\gtrsim |b_{d-1}|\), and the final bound uses \(|b_d/b_{d-1}|\le C\). Reversing the interpolation basis gives \(\|Q^\flat-P_d^\flat\|_\rho=O_\rho(\mu^{d-1})\). This argument proves existence and uniqueness for the perturbed fit. It applies also to an arbitrary competitive trial after padding its annihilator. It makes no a priori assumptions about its poles.

The multiplication of denominators is decisive. Continue the perturbed sequence by Q. For every \(i\ge0\),
\[
 (qQ)(S)(\widetilde Y-Y)_i=-\int t^i q(t)Q(t)\,d\nu_B(t).
\]
At zero the integral equals \(h_d\) **exactly**, because \(Q-q\) has degree below d. At every \(i\ge1\) its modulus is \(o(m_d)\) uniformly. Indeed the \(q^2\) contribution is bounded by the first absolute moment in step 2, and the cross term by the two absolute quadratic bounds and Cauchy–Schwarz. Consequently the weighted right side after division by \(-h_d\) converges strongly to the unit impulse. No claim of an absolutely summable unweighted right side is needed.

### 4. The moving lag is \(B+2d\)

Center at \(N'=B+2d\), put \(v_i=s^i(\widetilde Y_{2d+i}-Y_{2d+i})/h_d\) with zero extension before the physical origin, and use the physical prefix for earlier entries. Write \(F_i=s^i\int t^i qQ\,d\nu_B/h_d\) for \(i\ge0\), zero otherwise. Then \(P_+ A' v=-F\) where \(A'=q^\flat(sL)Q^\flat(sL)\). Both \(A'\) and its causal inverse converge in absolute coefficient sum to the respective operators of
\[
 A_\infty^2=\prod_{j\ge0}(1-s z^jL)^2
\]
by the reversal estimates and invertibility of the limiting product. This convergence is uniform over B and all perturbations obeying the step 3 bound with any fixed constant.

For the lower bound take competitive trials in units \(p_{N'}h_d^2\). The left square norms of v are bounded by §252 and the right norms by the constraint and inverse bound. Every weak limit along a subsequence satisfies \(P_+ A_\infty^2 v=-\delta_0\). The limiting lower bound from finite windows of nonnegative cell remainders is \(U\|Tv\|_2^2\). Part II's bilateral minimization with C replaced by \(A_\infty^2/T\) gives minimum U, since the forcing is exactly the impulse in the limit.

For the upper bound take the bilateral optimizer for that last problem, fix K, and prescribe its entries \(-K\le i<0\) as the scaled v values, zero farther left. Choose \(d>K\). Equivalently perturb only the last K entries among the first 2d true suffix values by \(h_d s^{-i}v_i\). These real data satisfy step 3's bound because \(s^{2d}|h_d|\asymp g_d\). Compute Q and continue. The first d recurrence rows hold on the given data by construction, so the generated sequence agrees with all 2d assigned entries. At fixed K the full weighted errors converge strongly by the same causal inverse formula as §280 with \(A'\) and F. As K increases their limits converge to the optimizer in square norm.

For feasibility the first d true suffix values were left unchanged. Hence the generating series still has numerator \([Q^\flat Y]_{<d}\). The argument of §277 applies verbatim with the uniform reversal estimate. Its only interior pole on radius \(\rho\) approaches one, its coefficient approaches A, and all physical taps from suffix index d are positive. For indices before d the tap at d−1 uses site d. To guarantee it is unchanged take \(d>K\), so the first changed site \(2d-K\) exceeds d. The initial polygon is preserved and geometric physical decay ensures the moments. Thus the trial is feasible with zero excess noise charge. Strong convergence of the weighted errors and the global upper quadratic estimate on changed cells justify passage to the limiting energy, even if distant unweighted errors eventually leave the local neighborhood. Sending K to infinity supplies the upper constant U. The argument along arbitrary sequences proves uniformity over the indicated shifts and widths.

Combining this with the determinant equivalent proves the claimed formula. In particular at B zero and under Theorem 56,
\[
 \mathcal F_{0,N}\sim
 U\lambda K_\lambda^2 D_\infty^4\,
 \theta^{2N}N^{-3}r^{2N}\mu^{2N(N-1)} .
\]
An interpolating Gaussian rule gives the right order, but need not give this constant. The proof of the sharp upper bound refits its moments in a moving window.

### 5. Scope beyond the tie and how to compare other prefixes

For a later start J suppose \(Y_{J+i}^{(0)}=\sum c_n z^{ni}\) with the above coefficient conditions. All of Part III applies to shifts \(B\ge J\) by replacing \(b_n\) with \(c_n z^{(B-J)n}\), centering the physical costs at the original \(B+2d\), and leaving the initial J sites unchanged in the upper construction. The lower bound still permits changes on all physical sites except the fixed origin. In particular this theorem applies to a sufficiently late suffix at any rate where the nonzero Taylor coefficients eventually occupy every degree and their successive ratio has a finite limit. Indeed the multiplier argument of §241 makes the late coefficient ratio arbitrarily small in modulus.

Finitely many missing modes in Part III are harmless after indexing the nonzero atoms by exponents \(n_j\) with \(n_0=0\) and \(n_j=j+g\) for all large j and a fixed gap count g. Use \(a_j=z^{n_j}\), \(b_j=c_j a_j^B\) with \(c_j\) indexed by surviving modes, and \(T'_d=\sum_{j<d}n_j\) in place of \(T_d\). To verify the determinant comparison, every exponent increment is at least the corresponding index increment. For any fixed reversed increment list the changed indices eventually lie in the consecutive region. The factors involving a changed and one of the finitely many exceptional initial indices tend to one both for the actual product and the geometric reference. The summable majorant is unchanged. In the Schur complement the ratio of leading Vandermonde products is now \(\mu^{2T'_d}\prod_{j<d}(1-z^{n_d-n_j})^2\), whose product factor again tends to \(D_\infty^2\). The Lagrange denominator estimate uses
\[
 T'_{d-1}-\sum_{i<j}n_i-(d-1-j)n_j
 =\sum_{i=j}^{d-2}(n_i-n_j)\ge (d-1-j)(d-2-j)/2.
\]
At an omitted node the corresponding numerator gains \(n_{d-1}-n_j\ge d-1-j\), giving the same basis evaluation bound as before. The remaining inverse, concentration and contour arguments carry over, with the limiting product over the supported nodes only. This extension concerns **free** feedback and a prescribed polynomial on the supported nodes. The consecutive-root residual equivalent of Part II needs no adjustment at skipped modes.

Under the no-gap moment hypothesis starting at zero with \(0<|\alpha|<1\), Part II and the product in §278 give the prescribed equivalent uniformly in B as d tends to infinity,
\[
 \mathcal P_{B,d}\sim U p_N b_d^2\mu^{2T_d}D_\infty^2
     \prod_{j\ge0}(1-\alpha z^{B+j})^{-2}.
\]
Indeed the limiting product is uniformly separated from zero, and the weighted higher residuals are \(O(\mu^d)\) relative to the first. Meanwhile \((C_d^*)^{-1}\) is anticausal with constant one. At every fixed B the successive price ratio therefore tends to \(((1-\alpha z^B)/(\alpha z^B))^2\). A positive prefix is asymptotically suboptimal in the free class by the uniform equivalent and the finite exceptional orders handled separately via §245. In the prescribed class the minimizing prefix stays bounded by the same comparison as §277, now using \(|c_N/c_d|\le C\chi^{N-d}\). Thus the limiting candidates minimize
\[
 \prod_{j=0}^{B-1}\left(\frac{1-\alpha z^j}{\alpha z^j}\right)^2,\qquad B=0,1,\ldots.
\]
A strict minimum gives the eventual answer, while a tie requires further terms. One cannot infer that B one always wins merely from \(\alpha>1/2\) once \(\mu\) leaves the tie band. For example the ratio of prices at 3 and 1 in this formula is below one when \(1+(1-\mu)y-2\mu y^2<0\) with \(y=\alpha\mu>0\). This is a possibility in the abstract moment model and is not asserted for any unverified physical rate.

### Verification boundaries

The quantitative result in Part II uses only previously established subcritical orbit regularity and the global true-site curvature bounds. The sharp free formula in Part III requires additional moment information, available at present at least on the interval of Theorem 56. Even a transcendental germ can have highly irregular coefficient ratios. The determinant comparison is the step that uses asymptotic geometric regularity. The proof does not assert that this hypothesis holds at every subcritical rate. All equivalents concern physical excess. No assertion here prices the additional precision or solving cost for the refitted free denominator.

## IV. A wider route to both leading exponents without any ratio hypothesis

One may still obtain the full quadratic exponents when several singularities contribute, or a ratio fails to converge. This argument uses extra zeros of a filtering polynomial before solving the signed moment equations. They cost a vanishing fraction of the order.

**Hypotheses.** At some fixed late suffix J write \(Y_{J+i}=\sum_{j\ge0} c_j a_j^i\) with \(a_j=z^{n_j}\), \(0=n_0<n_1<\cdots\), recording just nonzero coefficients. Assume
\[
 n_j/j\longrightarrow1,\qquad
 M_d=\max_{j\le d}\log^+(1/|c_j|)=o(d^2),\qquad \sum |c_j|<\infty.
\]
The last property at a late suffix already follows from §241. A sufficient version of the first two properties is eventual nonvanishing with a fixed exponential lower bound. Signs and ratios may be arbitrary. Under these assumptions, as \(d\to\infty\) uniformly over all shifts and widths,
\[
 \boxed{\displaystyle
 \log(\mathcal P_{B,d}/p_N)=\big(d^2+2Bd\big)\log\mu+o(dN),
 \qquad
 \log(\mathcal F_{B,d}/p_N)=2dN\log\mu+o(dN),\quad N=B+d.}
\]
These are conditional sufficient criteria, not a consequence of transcendence alone.

**The filtering polynomial.** First take \(B\ge J\) and \(b_j=c_j z^{(B-J)n_j}\). Choose integers \(h\to\infty\) with \(h=o(d)\) and \(e^{M_{2d}}\mu^{h(h+1)/2}\to0\), possible since \(M_{2d}=o(d^2)\). For k near d put
\[
 W(t)=\prod_{j=k}^{k+h-1}(t-a_j),\qquad T_k=\sum_{j<k}n_j,\qquad m=T_{k+h}-T_k.
\]
For \(j<k\) one has \(|W(a_j)|\asymp\mu^{hn_j}\). For \(j\ge k+h\) one has \(|W(a_j)|\asymp\mu^m\). All comparison constants follow from the two convergent geometric products, since exponent differences are distinct. Write \(w_j=b_jW(a_j)\). The head minimum satisfies
\[
 m_*=\min_{j<k}|w_j|\ \gtrsim\
 e^{-M_{2d}}\mu^{(B-J+h)n_{k-1}},\qquad
 \sum_{j\ge k+h}|w_j|\le C\mu^{(B-J)n_{k+h}+m}=o(m_*).
\]
Indeed \(m-hn_{k-1}\ge h(h+1)/2\). The intervening h masses are zero. Thus an arbitrarily signed tail has become small for the interpolation test. This step uses no cancellation.

**Free lower bound.** Take \(k=d+1\). The filtered sequence \(W(S)Y\) has masses \(w_j\). Its scaled k by k Hankel matrix, after the transformation in Part III with \(\sqrt{|w_j|}\), is a sign matrix plus a perturbation of norm \(O(\sum_{j\ge k+h}|w_j|/m_*)=o(1)\) by the uniform Lagrange basis estimates with skipped powers. The similarly filtered trial is still killed by its original degree-d polynomial. Hence it gives a singular matrix. By the entrywise obstruction in §275 some weighted error of the filtered sequence through index 2d is at least \(c\, m_* s^{2d}\mu^{2T_d}\). Since \(\|W\|_1\le\prod_{j\ge0}(1+\mu^j)\), the original maximum weighted error through \(2d+h\) is at least \(c' m_* s^{2d+h}\mu^{2T_d}\). The curvature test gives
\[
 \mathcal F_{B,d}\gtrsim p_{B+2d+h}m_*^2\mu^{4T_d}.
\]
An unweighted departure larger than one already costs a constant times \(p_{B+2d+h}\), which suffices. Since \(T_d=d^2/2+o(d^2)\), \(n_d=d+o(d)\), \(h=o(d)\), the logarithm of this bound has the asserted leading exponent.

**Free upper bound.** Now take \(k=d-h\). Fit a monic degree-k polynomial Q to the filtered data as in §275. Write \(P_k^{\rm supp}=\prod_{j<k}(t-a_j)\). The same head transformation gives a uniformly bounded inverse and the Cauchy–Schwarz estimate gives
\[
 \max_{j<k}|Q(a_j)|=o(\mu^{T_k}),\quad
 \sup_{j\ge d}|Q(a_j)|\le C\mu^{T_k},\quad
 \|Q^\flat-(P_k^{\rm supp})^\flat\|_\rho\le C_\rho\mu^{n_{k-1}}
\]
for any fixed \(1<\rho<1/\mu\). Indeed the squared norm of the transformed right side is bounded by the perturbation trace sum times \(C\mu^{2T_k}\sum_{j\ge d}|w_j|\). The coefficient bound follows by reversal as in Part III. Use the degree-d polynomial \(WQ\) on the original data. Its first k residuals vanish. The interpolation generating identity of §276 on the first k supported nodes now gives for every i
\[
 |(WQ)(S)Y_i|\le
 C\mu^{2T_k}\sum_{j\ge d}|w_j|
 \le C'\mu^{T_k+T_d+(B-J)n_d}.
\]
Its reversed polynomial differs from \(\prod_{j<d}(1-a_jx)\) by \(O_\rho(\mu^{n_{k-1}})\) in coefficient norm at radius \(\rho\), because \(W^\flat\) is bounded there. The Parseval argument of §276 now has shifts d and k, giving
\[
 \mathcal F_{B,d}\lesssim
 p_{B+d+k}\mu^{2(T_k+T_d+(B-J)n_d)}.
\]
In this display the exponent is twice the full sum \(T_k+T_d+(B-J)n_d\). For feasibility keep the first d true suffix values and propagate. The proof of §277 is valid since \(\rho^d\mu^{n_{k-1}}\to0\) by \(n_{k-1}\ge d-h-1=d-o(d)\). This gives the claimed logarithmic upper bound.

**Prescribed bounds.** For the polynomial with consecutive powers \(P_d\), the first surviving atom is at index \(j_0=\min\{j:n_j\ge d\}\), so \(n_{j_0}=d+o(d)\) and \(j_0=d+o(d)\). Use the filtering polynomial above with \(k=j_0+1\). At all nodes of index at least \(j_0\) the modulus of \(P_d\) is comparable to \(\mu^{d(d-1)/2}\). In \(W(S)e_0\) only one head term survives. The omitted terms have total modulus little-oh of this one by the tail estimate for the filtered masses. Hence
\[
 \max_{0\le i\le h}s^i |e_i|\gtrsim
 s^h m_* \mu^{d(d-1)/2}.
\]
The corresponding upper estimate is \(\sup_i|e_i|\le C\mu^{d(d-1)/2+(B-J)n_{j_0}}\). Theorem 53 proves the two assertions for prescribed feedback.

For \(B<J\), lower bounds follow by imposing the recurrence only at the later start J with the same d, a relaxation. Free upper bounds follow by a degree \(d-(J-B)\) construction at J and multiplication of its annihilator by \(t^{J-B}\), keeping the same lag. For the prescribed upper estimate use §251 directly. The finite shift of indices changes the logarithmic scales only by \(O_\lambda(d)\) in this case. This completes the proof.

When \(n_j=j+O(1)\) and \(M_d=O(d)\) one can use \(h=O(\sqrt d)\), large enough for the filtering margin. The preceding estimates then have logarithmic errors \(O_\lambda(d^{3/2}+B)\). The determinant method in Part III gives far more precise information when its ratio hypothesis is available.
