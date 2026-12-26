# Short continuation, sharp bias, information and input precision

Research supplement. The line review follows [Short98.tex](../paper/Short98.tex) and [continue98.py](../computations/continue98.py), counting blank lines. The estimates below are for a fixed subcritical rate. I found no invalidating gap in Theorem 78 under its stated hypotheses. Parts II–IV are new working proofs and warrant independent review.

## I. Theorem 78, line by line

* **Lines 1–11.** The data are the suffix moments \(y_j=\mathcal L(t^j)\), starting at \(j=0\). The count assumes the exact prescribed grid, an exact linear solve and exact subsequent computation, with \(B\ge J\), a fixed rate and the assumptions of §296. The theorem supplies a sufficient count. Neither a floating-point error bound nor optimality of the count for the actual one-parameter physical orbit follows from these lines.
* **13–18.** Distinctness of the \(a_i=z^i\) follows from \(0<|z|<1\). A sequence of masses on the first \(m\) nodes satisfies the proposed recurrence and matches exactly the first \(m\) values by Vandermonde inversion. Thus it realizes the continued functional even if some fitted masses vanish. At any later node the cardinal evaluation for index \(j\) gains \(\prod_{i=j+1}^{m-1}\mu^{i-j}=\mu^{T_{m-j}}\). The other factors are uniformly bounded by the convergent products of \(1\pm\mu^r\), \(r\ge1\). Consequently
  \[
  b_j^\tau=b_j+\tau\sum_{n\ge m}b_nL_{j,m}(a_n)
  \]
  on the first block. Use \(|b_{j+h}/b_j|\le C u^h\) to obtain the claimed relative bound. At \(j=m-1\) the error need not tend to zero.
* **19–23.** The crucial separation is \(m-(d+1)=k-1\to\infty\). Only denominators through index \(d+1\) occur in the four normalized section comparisons. Their relative errors do tend to zero. The numerator bound is uniform since all fitted masses are at most \(C|b_i|\). Each fixed partition moves finitely many indices in a bounded neighborhood of the end of the corresponding first subset. The comparison with \(q_B^h\) is additive, so \(q=0\) is allowed. The majorant in §297 is summable uniformly in \(\tau,B\). The comparison product is bounded away from zero by \(\prod_{r\ge0}(1+|q|\mu^r)^{-(r+1)}>0\). This step establishes nonsingularity even for signed data, including \(\tau=1\).
* **25–32.** Dividing consecutive determinants gives the scale \(|b_\ell|\mu^{2T_\ell}\), with the two factors of \(D_\ell\) bounded away from zero. The absolute subset sum bounds the adjugate and the monic numerator as claimed. Each selected index at position \(i\) is at least \(i\). At later nodes the product of \(\mu^i+|t|\) is bounded by \(\mu^{T_\ell}\prod_{r\ge1}(1+\mu^r)\). At earlier nodes test with \(L_{j,\ell}\), of degree \(\ell-1\). The resulting signed sum is bounded in absolute value after division by the nonzero \(b_j^\tau\) by the ratio estimate and the cardinal gain. No assumption of positive definiteness is hidden here.
* **34–42.** Count \(m-c=2k\) nodes strictly inside. The equality of exponents is
  \[
  T_c+(\ell-c)(c-1/2)=T_\ell-(\ell-c)^2/2 .
  \]
  All \(\ell\) in question are at least \(c\). The half-step separation keeps every residual inverse factor below a summable product. Negative \(z\) changes no modulus bound.
* **44–48.** The contour is positively oriented. At \(t=a_v\) the residue is \(R(a_v)P_m(a_n)/(P_m'(a_v)(a_v-a_n))=-R(a_v)L_{v,m}(a_n)\). The pole at \(a_n\) contributes \(R(a_n)\). There are no repeated poles.
* **50–55.** At each omitted index \(v<c\) the cardinal gain is at least the triangular exponent \(T_{2k+1}\), and the sum of these bounds costs only a uniform constant times the first one. The exponent of the integral is obtained by subtracting the exponent for the denominator, with gain \(k^2-jk-j^2/2\). The exact sign in the variation is \(E(R)=-\sum_{n\ge m} b_n(R-I_mR)(a_n)\). The proof here uses only absolute values. The geometric tail costs \(O(|b_d|u^k)\).
* **56–63.** Differentiability on the whole segment follows from nonsingularity. A derivative of a monic polynomial in the segment parameter has lower degree, so differentiating the squared norm kills both mixed terms. Differentiating the adjacent orthogonality identity leaves precisely the leading coefficient of the lower-degree derivative times \(h_{\ell-1}^\tau\). The reversed derivative at zero is that leading coefficient, including its sign.
* **65–70.** Divide by \(h_d\) for the squared-norm variation. For the slope variations, \(T_d-T_{d-1}=d-1\) yields \(k^2+d+k-3/2\) and \(T_{d+1}-T_d=d\) gives \(k^2+d-k-1/2\). The second extra exponent is at least \(1/2\) since \(k\le d-1\). In the first variation \(|b_d/b_{d-1}|\le C\) suffices, including when it tends to zero. Rounding up \(\sqrt{2d}\) ensures \(k^2\ge2d\).
* **72–76.** After retaining the common first \(d-l\) factors, both tails have coefficient sum beyond linear at most \(C\mu^{2(d-l)}\) by the product expansion. Replacing the common factor in the slope difference by the full product costs the same order. The normalized signed weights sum to one, and their absolute majorant is summable against \(\mu^{-2l}\). The coefficient one-norm estimate gives the squared Euclidean norm estimate since both norms are bounded above and the Euclidean norm is at least one. The signed \(h_d\) is nonzero and the correction factors tend to one. Hence the relative errors asserted after substitution in §315.
* **78–88.** The error numerator after multiplication by the reversed recurrence is \([(1-x)W_m E_0]_{<m}=(1-x)b+x^m[x^{m-1}]b\). Division gives the displayed series. Each coefficient of the series in parentheses is bounded by \(\|W_m\|_1\max_i|e_i|\), including the constant tail. The inverse \(W_m^{-1}\) has one-norm at most \(\prod_{i\ge1}(1-\mu^i)^{-1}\). Removing the unit root before this estimate is essential.
* **90–95.** The identity for \(\alpha\) is developed in §316 immediately after the notation of §315. Its monic-system form is available without solving a size \(d+1\) system. The moment perturbation gives a matrix bound from coefficient one-norm to maximum norm without a dimension factor. Applying the inverse bound to the forced residual and absorbing the perturbation gives \(\|e\|_1\le C\eta |h_d/h_{d-1}|=O(\eta\mu^{2d})\). All moments through degree \(2d+1\) are determined by the continuation.
* **97–99.** For \(j=d\) the polynomial \(t^d-\widehat Q_d\) has bounded one-norm and degree below \(d\), while \(\widehat{\mathcal L}(\widehat Q_d e)=0\). This proves the missing extra row bound without a dimension loss. The highest degree needed among the shifted products with \(e\) is \(d\). In \(\widehat{\mathcal L}(t\widehat Q_de)\) the factor \(te\) has degree at most \(d\) and leading coefficient \([t^{d-1}]e\), which gives the stated identity even for signed data. Small \(\eta\) and the lower bound on \(|\widehat h_d/h_d|\) justify the final division. The absolute precision hypothesis is conservative, as shown in Part IV.

### Computational controls

* **continue98.py lines 1–15.** The code uses 540-digit numerical linear solves and the quadratic form evaluation. The moment matrix for signed inputs need not be positive definite. The solves are numerical diagnostics. They furnish no directed-rounding enclosures.
* **16–29.** The exact model is \(b_n=q^n-w(-q/2)^n\), with \(w=0\) or \(.7\) in the supplied trials. The recurrence coefficients are descending, initialized by a monic constant, so each leading unit coefficient is implicit in the final negated dot product. The last moment index is \(2d+1\). The computed quantities are \(h\), \(\alpha\) and \(\|V_d\|_2^2\).
* **30–42.** The expression \(1+\operatorname{isqrt}(2d-1)\) equals \(\lceil\sqrt{2d}\rceil\). The input errors have maximum \(|h_d|\mu^{2d}\), with one chosen alternating pattern. The negative control at \(k=1\) tests a specific tolerance and does not itself prove a sample lower bound. The power-of-\(q\) diagnostic in line 33 is consistent with the stronger estimate below.

## II. Sharp signed asymptotic for the continuation bias

Work under §296 and write \(D_j=\prod_{i=1}^j(1-z^i)\), \(D_0=1\), \(D_\infty=\lim D_j>0\), \(W_B=\prod_{i\ge0}(1-q_Bz^i)\), \(q_B=q z^{B-J}\). All these products are bounded above and bounded away from zero uniformly in the displayed indices. The parameter \(k\) tends to infinity with \(k\le d-1\), \(c=d-k\), \(m=d+k\). Uniformly in \(B\ge J\), retaining the signed factors even when \(q=0\), we have
\[
 \boxed{\displaystyle
 \frac{\widehat h_d}{h_d}-1
 \sim -\frac{b_m}{b_d}\frac{z^{k^2}}{D_cD_\infty W_B},
 \qquad
 \widehat\alpha_d-\alpha_d
 \sim \frac{b_m}{b_d}\frac{z^{k^2+c}}{D_{c+1}D_\infty W_B}.}
\]
The distinction between \(D_c\) and \(D_\infty\) matters if \(c\) stays bounded. The factor \(b_m/b_d\) must in general be kept exact. A limiting consecutive ratio alone need not give a uniform equivalent \(q_B^k\) on a growing block.

**Proof.** First on the circle of §334,
\[
 Q^\tau_\ell(t)/P_\ell(t)=1+O(\mu^k),\qquad \ell=d-1,d,d+1.
\]
Indeed in a subset moving \(l\) final indices, changing a factor \(t-a_i\) to \(t-a_{s_i}\) multiplies it by a ratio bounded by a fixed constant, since \(s_i\ge i\) and all nodes are at least a half-step from the circle in logarithmic modulus. Its difference from one is at most \(C\mu^{i-c+1/2}\) by the same separation. Telescoping gives \(C_1^l\mu^{\ell-l-c+1/2}\) for the product error. Sum against the signed partition majorant as in §297. This proves the comparison uniformly along the segment.

For \(j=-1,0,1\), on this circle the integrand in §334 after removing \(P_m(a_n)\,dt/(2\pi i t)\) is
\[
 \frac{Q_d^\tau(t)Q_{d+j}^\tau(t)}{P_m(t)}
 \frac{t}{t-a_n}
 = t^{-k}P_{d+j}(t)\big(1+O(\mu^k)\big),
 \qquad n\ge m.
\]
Indeed the last \(k\) factors of \(P_m\) after \(P_d\) give \(t^k(1+O(\mu^k))\). The leading Laurent constant is exactly
\[
 [t^k]P_{d+j}=(-1)^{c+j}z^{T_{c+j}}
       \frac{D_{d+j}}{D_k D_{c+j}}.
\]
This finite coefficient identity follows by induction from \(P_{\ell+1}=(t-z^\ell)P_\ell\). The leading integrand is bounded by \(C\mu^{T_{c+j}-j^2/2}\) using §334. Hence the integrated error divided by the displayed nonzero constant is \(O(\mu^k)\). Omitted earlier poles still cost a relative \(O(\mu^{k^2+(1+j)k})\) since \(T_m+T_{c+j}=T_d+T_{d+j}+k^2-jk\).

As \(P_m(a_n)=(-1)^m z^{T_m}D_n/D_{n-m}\), these formulas give
\[
 ((1-I_m)Q_d^\tau Q_{d+j}^\tau)(a_n)
 =(-1)^j z^{T_m+T_{c+j}}\frac{D_\infty}{D_{n-m}D_{c+j}}
 \big(1+O(\mu^k)\big).
\]
Here \(1-I_m\) acts on the entire product. The sign is \((-1)^{m+c+j}=(-1)^j\). At \(n=m+i\) the ratio \(b_{m+i}/b_m\) differs from \(q_B^i\) by \(o(1)\) for each fixed \(i\), with summable absolute majorant \(Cu^i\). Thus
\[
 \sum_{i\ge0}\frac{b_{m+i}/b_m}{D_i}=W_B^{-1}+o(1).
\]
To see the identity put \(F(x)=\sum_{i\ge0}x^i/D_i\). Then \((1-x)F(x)=F(zx)\) by subtraction, and iteration gives the reciprocal product. Uniform nonvanishing of the sum in the limit justifies using a relative equivalent with signed masses. We have proved
\[
 E(Q_d^\tau Q_{d+j}^\tau)
 \sim -(-1)^j b_m z^{T_m+T_{c+j}}\frac{D_\infty}{D_{c+j}W_B}.
\]
Now divide the \(j=0\) expression by \(h_d\sim b_d z^{2T_d}D_\infty^2\). In the variation of \(\alpha_d\), the \(j=1\) term divided by \(h_d^\tau\) has positive algebraic sign. The \(j=-1\) contribution divided by \(h_{d-1}^\tau\) has relative size \(O(|b_d/b_{d-1}|\mu^{2k-1})\) compared with it. Integrate in \(\tau\) to obtain both assertions.

**Known initial masses.** If the first \(p\) masses \(b_0,\ldots,b_{p-1}\) are supplied for fixed \(p\), remove their moments before interpolating on indices \(p,\ldots,M-1\), then add the supplied contributions back. Use \(M=m+p=d+K,\ K=k+p,\ C=d-K\). If \(K\to\infty\) and \(C\to\infty\), the same two equivalents hold with \(m,k,c\) replaced by \(M,K,C\). Indeed the cardinal gains are unchanged, the nodal product is \(P_M/P_p\), and the integrand acquires the factor \(P_p(t)/P_p(a_n)=1+O_p(\mu^{C-p})\) on the new contour. The omitted earlier residues are now a subset of the original range, still bounded by the same cardinal estimates. This refinement can account for a known leading mass such as \(A\) in §296. It is an exact-input statement.

## III. Necessity with short data on a positive moment class

Consider a separate information problem on prescribed nodes \(a_n=z^n\). Let \(0<q<1\) be known. The unknown mass sequence is any positive sequence with \(b_n/q^n\to1\). Supply the first \(p\) masses for a fixed \(p\ge0\), even restricting them to \(b_i=q^i\). The observations for order \(d\) consist of \(m=d+k(d)\) **exact** moments, for \(0\le k(d)=o(d)\). Constants in the desired accuracy may depend on the sequence. Write \(K=k+p\).

**Claim.** A deterministic rule using only these data can recover \(h_d\) to relative error \(O(\mu^{2d})\) on every sequence of the class if and only if
\[
 \boxed{\displaystyle \sup_d q^K\mu^{K^2-2d}<\infty.}
\]
The same equivalence holds for the squared least singular value of the infinite matrix \((s^i y_{i+j})_{i\ge0,0\le j\le d}\), \(0<s<1\) fixed. There is no assumption here that these arbitrary moments are an optimal polygon. The necessity claim does not apply to a known physical orbit whose moments one may generate using its defining equations.

In particular the sharp threshold to a bounded error in the exponent is \(K^2+\beta K\ge 2d-O(1)\), \(\beta=\log q/\log\mu>0\). Completing the square gives a boundary \(\sqrt{2d+\beta^2/4}-\beta/2\) before integer rounding. One can choose the ceiling of this boundary, with the supplied \(p\) masses counted in \(K\).

**Sufficiency.** The condition implies \(K\to\infty\). Apply Part II with known initial masses. The ratio \(b_M/b_d\) is asymptotic to \(q^K\). For the spectral assertion, §§315–317 for the squared singular value use only the moment assumptions, \(z=-\mu\) and \(s\), with \(r=s^2\). They need no physical energy bound. The slope comparison for \(V_d\) from Part II and the expansion in §335 also give the required \(O(\mu^{2d})\) Euclidean norm accuracy. Use the spectral formula of Theorem 71.

**Single invisible change.** Fix a sequence with a geometric tail, initially \(b_n=q^n\). At order \(d\) choose \(K\to\infty,\ K=o(d)\) as above and \(M=d+K\). Add \(\rho q^M\) to \(b_M\) and compensate by adding
\[
 -\rho q^M L_{j,[p,M)}(a_M),\qquad p\le j<M
\]
to the indicated masses. Here \(L_{j,[p,M)}\) is the cardinal polynomial on exactly those \(m=M-p\) nodes. By interpolation this leaves the first \(m\) moments unchanged. All relative perturbations compared with \(q^j\) are at most \(C\rho\), including the last index. Choose \(\rho>0\) small.

Along the segment to these new data the previous determinant estimates apply as \(d\to\infty\) for this fixed base sequence. In fact this is a single evaluation \(+\rho q^M(1-I_{[p,M)})\). Applying the single-node formula of Part II at \(n=M\) yields
\[
 \frac{h_d^{\rm new}}{h_d}-1
 \sim \rho q^K z^{K^2}/D_\infty^2,
 \qquad |\alpha_d^{\rm new}-\alpha_d|
 =O(\rho q^K\mu^{K^2+C}).
\]
The \(W_B\) factor disappears because only one new mass was introduced at the tail. The reversal change in coefficient norm is \(O(\rho q^K\mu^{K^2+d+K-1}+\mu^{2d})\) by the \(j=-1\) variation and the common-product estimate. Thus if \(\rho q^K\mu^{K^2-2d}\) tends to infinity, the two leading spectral estimates
\[
 S_d=\frac{s^{2d}h_d^2}{|V_d|_2^2}
       \left(1+\frac{2s^2}{1-z}\alpha_d\right)
\]
differ relatively by \(2\rho q^K z^{K^2}/D_\infty^2\,(1+o(1))\).

**One sequence against the rule.** If the criterion fails, choose a summable sequence \(\rho_j>0\) so small that the total relative mass changes are below \(1/2\). At stage \(j\) the base sequence agrees exactly with \(q^n\) past a finite index. Choose \(d_j\) large on a subsequence of unbounded \(q^K\mu^{K^2-2d}\), requiring \(\rho_j q^K\mu^{K^2-2d}\) arbitrarily large, and \(m_j>2d_{j-1}+1\). If \(K\) is sometimes bounded we can use the invisible change for a larger data count with \(K'=\max(K,\lfloor d^{1/4}\rfloor)\). On the subsequence in question the divergence persists, and matching more data also matches the observed prefix. The asymptotics in the preceding paragraph are available with the current base sequence fixed, so choose the order large enough to make the relative separation exceed \(10j\mu^{2d_j}\) and stay below \(1/2\).

The rule has the same output for the two choices. Retain a choice on which its relative error exceeds \(j\mu^{2d_j}\), for the target \(h_d\) or the proxy \(S_d\) under consideration. All later stages preserve the moments through \(2d_j+1\), hence these two quantities exactly. The final sequence is positive and still satisfies \(b_n/q^n\to1\) because each change is finitely supported and the relative majorants are summable. Moment convergence follows by domination. For the squared singular value, apply the spectral comparison of §317 once to this final sequence to replace the proxy by the actual target, with a fixed \(O(\mu^{2d})\) relative discrepancy. This proves the pointwise impossibility even though the accuracy constant may depend on the unknown sequence.

## IV. Improved input precision at the sample count of Theorem 78

Assume §296, \(m=d+k,\ k=\lceil\sqrt{2d}\rceil,\ c=d-k\), without subtracting known masses. The implementation of §336 admits the stronger absolute error allowance
\[
 \boxed{\displaystyle \max_{i<m}|\delta y_i|\le
    \eta |h_d|\mu^{-T_{c+1}},\qquad 0\le\eta\le\eta_0,}
\]
with a fixed sufficiently small \(\eta_0\). Under this assumption both target relative errors are still \(O_\lambda(\eta+\mu^{2d})\), in exact subsequent arithmetic. The gain in allowed absolute error is the factor \(\mu^{-T_{c+1}}\). The input scale for this particular continuation is sharp up to constants in the sense proved below. The scale can still be very small.

Write \(\widehat{\mathcal L}\) for the exact-data continuation and \(\bar{\mathcal L}=\widehat{\mathcal L}+E_0\) for the perturbed continuation. Now \(E_0\) denotes a functional. From matching on the first \(m\) nodes,
\[
 |E_0(f)|\le \max_{i<m}|\delta y_i|\;\|I_m f\|_1 ,
\]
with the coefficient one-norm on the right. Keeping this interpolant is essential.

### A uniformly normalized polynomial basis

Put \(\nu_j=|b_j|^{1/2}\mu^{T_j}\). Choose a sufficiently large fixed \(j_0\) and let \(R_j=\widehat Q_j\) for \(j_0\le j\le d\), \(R_j=P_j\) for \(0\le j<j_0\). Then in the basis \(R_j/\nu_j\) the matrix of \(\widehat{\mathcal L}(fg)\) is block diagonal with its norm and inverse norm bounded uniformly in \(d,B\). Indeed §§297 and 334 apply simultaneously to all \(j_0\le j\le d\). The distance of their last first-subset index from \(m\) is at least \(k-1\), and the convergence comparison for each fixed partition is uniform as \(j_0,k\to\infty\). Equivalently, failure of this assertion would produce sections with both \(j\) and \(m-j\) tending to infinity, contradicting the same partition proof. Thus the large entries are diagonal, bounded above and away from zero in modulus, and the early block determinant is bounded away from zero by the normalized determinant at \(j_0\). The early block entries are bounded since \(P_j(a_n)=0\) for \(n<j\) and \(|P_j(a_n)|\le C\mu^{T_j}\) otherwise. The tail sum after index \(\max(s,t)\) is at most \(C\sqrt{|b_s b_t|}\) by the mass ratio bound, including for large \(B\). Finite dimension gives the inverse bound for this block. This use of early nodal polynomials avoids a nonsingularity assumption on every smaller signed section.

For all these polynomials the arguments of §334 give
\[
 \|R_j\|_1\le C,\quad |R_j(a_n)|\le C\mu^{T_j}
 \quad(n\ge0),\qquad
 |R_j(x)|\le C\prod_{i<j}(\mu^i+|x|).
\]

### A bound on interpolated products

For \(0\le s,t\le d,\ L=s+t-m,\ r\in\{0,1\}\), we claim
\[
 \|I_m(x^r R_sR_t)\|_1\le C\mu^{T_{\max(0,L+1+r)}}. \tag{1}
\]
If \(L\le0\), polynomial division removes at most two leading terms of a polynomial of bounded one-norm, using the monic \(P_m\) of bounded one-norm. This gives (1), adjusting the constant by at most a fixed factor.

For \(L>0\) put \(F(x)=x^rR_s(x)R_t(x)/P_m(x)\) and use the circle of radius \(\varrho=\mu^{L-1/2}\). The bounds in §334 give
\[
 \max_{|x|=\varrho}|F(x)|\le C\mu^{T_L+r(L-1/2)}.
\]
In fact \(s,t\ge L\) and
\[
 T_s+T_t-T_m-\big((s-L)^2+(t-L)^2-(m-L)^2\big)/2=T_L .
\]
Let \(F_-\) be the strictly negative Laurent part on that circle. Its negative coefficients at \(-j,\ j\ge1\), have modulus at most \(\varrho^j\max|F|\) by the contour integral. Thus the nonnegative part of \(P_mF_-\) has one-norm at most \(C\varrho\max|F|\), which is \(O(\mu^{T_{L+1+r}})\). This is the interpolation sum over exactly the nodes with indices \(v\ge L\) below \(m\). Indeed in partial fractions only the poles strictly inside the circle contribute negative powers, and multiplying each by \(P_m\) gives its cardinal term.

The omitted poles with \(v<L\) must also be controlled. Their total one-norm is at most
\[
 C\sum_{v<L}\mu^{T_s+T_t+r v-T_m+T_{m-v}}
 \le C'\mu^{T_L+T_{m-s+1}+T_{m-t+1}+r(L-1)} .
\]
Here \(\|L_{v,m}\|_1\le C\mu^{-T_m+T_{m-v}}\) by the nodal product and derivative bounds. The last term dominates the sum geometrically since \(m-L\ge2k\). The exponent identity uses \(T_s+T_t-T_m=T_L-(m-s)(m-t)\). As \(m-s,m-t\ge k\) and \(k(k+1)>2d\), this is smaller in magnitude than the allowance in (1). This last estimate is why the present precision theorem is stated at the sample count of §333.

### Perturbing the solve

Write \(\theta=\mu^{(k-1)/2}\), \(s=d-i,\ t=d-j,\ l=i+j\). For \(r=0\) the exponent in the resulting entrywise bound on \(E_0(R_sR_t)/(\nu_s\nu_t)\) is
\[
 A(l,i,j)=2T_d-T_{c+1}-T_s-T_t+T_{\max(0,c+1-l)}
 \ \ge\ (k-1)l/2 .
\]
For \(l\le c\), the left side equals \((k-1)l+ij\). On \(c\le l\le d\) maximize \(T_s+T_t\) at \(s=d,t=d-l\) by convexity, and on \(d\le l\le2d\) at \(s=2d-l,t=0\). The resulting lower bounds are concave in \(l\) on each interval. At \(c,d,2d\) the respective values are \((k-1)c,\ T_d-T_{c+1},\ 2T_d-T_{c+1}\), each at least the asserted linear bound. For \(r=1\) we gain an additional \(\max(0,c+1-l)\). Since \(|b_d|/\sqrt{|b_s b_t|}\le C\), (1) implies
\[
 \left|\frac{E_0(R_sR_t)}{\nu_s\nu_t}\right|\le C\eta\theta^{i+j},
 \qquad
 \left|\frac{E_0(xR_sR_t)}{\nu_s\nu_t}\right|
 \le C\eta\mu^{c+1}(\theta/\mu)^{i+j}. \tag{2}
\]
Both right sides are summable in \(i,j\) for large \(d\). In particular the normalized system stays invertible by absorption. Write the new monic polynomial as
\[
 \bar Q_d=R_d+\nu_d\sum_{s<d} v_s R_s/\nu_s.
\]
Applying the inverse on the lower block to the perturbed orthogonality equations gives \(\|v\|_2\le C\eta\theta\). Moreover \(|v_{d-i}|\le C\eta\theta^i\) for \(1\le i\le d-j_0\) because the unperturbed matrix is diagonal there and the right side in that row is bounded by (2) and Cauchy–Schwarz. The fixed early block satisfies \(\max_{s<j_0}|v_s|\le C\eta\theta^{d-j_0+1}\). In coefficient one-norm,
\[
 \|\bar Q_d-\widehat Q_d\|_1
 \le C\eta\theta\mu^{d-1}
\]
since \(\nu_d/\nu_s\le C\mu^{d-1}\) for \(s<d\) and the preceding pointwise profile is summable. Orthogonality and (2) now give
\[
 \bar h-\widehat h_d=E_0(R_d^2)+O(\eta^2\theta^2\nu_d^2).
\]

For the shifted form \(\widehat{\mathcal L}(xR_s R_t)/(\nu_s\nu_t)\), all entries with one large index are zero beyond the first off-diagonal by orthogonality. At large \(s\) the diagonal is \(O(\mu^s)\) by §§298 and 316, uniformly by the same partition bounds, and the \((s,s+1)\) entry is \(O(\nu_{s+1}/\nu_s)=O(\mu^s)\) by monicity. The fixed early block is bounded by the same absolute mass comparison. Hence the change of the unperturbed shifted form in replacing \(R_d\) by \(\bar Q_d\), divided by \(\nu_d^2\), is \(O(\eta\mu^d)\). Indeed the linear term only uses \(s=d-1\), and the diagonal contributions to the quadratic term are bounded by \(C\eta^2\mu^d\sum_{i\ge1}(\theta^2/\mu)^i\). The adjacent terms obey the same bound up to constants, and the early block costs \(O(\eta^2\theta^{2(d-j_0+1)})\). The direct shifted perturbation is \(O(\eta\mu^{c+1})\) in these units by (2). After division, using \(\widehat\alpha_d=O(\mu^d)\),
\[
 \bar h/\widehat h_d=1+O(\eta),\quad
 \bar\alpha-\widehat\alpha_d=O(\eta\mu^{c+1}),\quad
 \|\bar V_d-\widehat V_d\|_1=O(\eta\mu^d).
\]
This proves the asserted improvement to §336 by substitution in §315.

### The last supplied moment gives a matching obstruction

Take only \(\delta y_{m-1}=\eta |h_d|\mu^{-T_{c+1}}\), with other inputs unchanged. Then
\[
 \frac{E_0(R_d^2)}{\delta y_{m-1}}
 =[x^{m-1}]I_m(R_d^2)
 \sim \frac{(-1)^{c+1}z^{T_{c+1}}}{D_\infty}.
\]
Indeed this coefficient is the sum of all residues of \(R_d^2/P_m\) at its finite poles. Use the circle of (1) with \(L=c\). The omitted earlier nodes cost \(O(\mu^{T_c+k(k+1)})=o(\mu^{T_{c+1}})\). Part II replaces \(R_d^2/P_m\) there by \(x^{-k}P_d(x)(1+O(\mu^k))\), giving integrated error \(O(\mu^{T_c+c-1/2+k})\). Its leading residue sum is \([x^{k-1}]P_d=(-1)^{c+1}z^{T_{c+1}}D_d/(D_{c+1}D_{k-1})\), as claimed.

Therefore for this input direction the relative change of \(h\) has absolute value \(\eta(D_\infty^{-1}+o(1))\), uniformly for \(0<\eta\le\eta_0\). In the two §315 leading estimates the changes due to \(\alpha,V_d\) are \(o(\eta)\). Squaring \(h\) leaves a relative change comparable to \(\eta\) for sufficiently small \(\eta_0\). This proves sharpness for this continuation and solve. It makes no claim about robustness of an arbitrary competing algorithm or about finite arithmetic.

## V. Numerical challenges to the stronger formulas

As an independent diagnostic I used 670-digit arithmetic on geometric moments \(y_i=1/(1-qz^i)\), \(z=-.6\). For each \(d\) I solved the monic system directly, continued the first \(d+k\) inputs using the prescribed recurrence and solved again. The first two columns of ratios divide the measured signed biases by their signed leading terms in Part II. The last column divides the measured changes in \(h\) for a perturbation of the last input by \(\delta y_{m-1}(-1)^{c+1}z^{T_{c+1}}/D_{c+1}\) with \(\eta=10^{-10}\).

| \(d\) | \(k\) | \(q\) | norm bias | slope bias | final input |
|---:|---:|---:|---:|---:|---:|
| 8 | 4 | .76 | .948126 | .984459 | .986053 |
| 8 | 4 | −.82 | 1.213766 | .894544 | .562908 |
| 19 | 7 | .76 | 1.004274 | .997291 | .987976 |
| 19 | 7 | −.82 | .949894 | 1.013859 | 1.080466 |
| 25 | 8 | .76 | .996164 | 1.000813 | 1.004628 |
| 25 | 8 | −.82 | 1.029641 | .989120 | .949504 |
| 24 | 23 | −.81 | .999986 | 1.000011 | 1.000015 |

The last row tests bounded \(c=1\) for Part II. The proof of Part IV uses \(k=\lceil\sqrt{2d}\rceil\). For an exact known mass \(b_0=1\), subtracting it and interpolating on nodes \(1,\ldots,m\) at \(d=25,k=8\) gave norm bias ratios \(1.002125\) and \(.982345\) for the positive and signed cases. The tests indicate consistency and show that the leading equivalent can have a substantial preasymptotic error. The proofs above do not use floating-point evidence.
