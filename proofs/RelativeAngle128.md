# An angular test for the entire sign sequence

See [the normalization](../paper/Project122.tex), [the physical obstruction](PriceReview128.md), [the radial calculations](../computations/radial128.py), [the moment check](../computations/angular128.py) and [the Lean scope](../lean/README.md). This is a route to estimating the positive-frequency remainder. A finite prefix and even exact jumps are insufficient by themselves.

For the finite head use the [corrected mean and return to the old centers](Mixed128.md). See [the nonexpansive test](Stable128.md) for an alternative to estimating the derivative of an arbitrary trial polynomial.

## 1. Separating the entire gauge

For \(m\ge249,\ n=m+2\), put \(g_m=w_nG_n/b\), \(R_m=C_m+g_m\), \(y_m=d_m-g_m\). Then
\[
 R_m=U_n^*/b,\qquad y_m+R_m=w_n x_n/b,\qquad
 a_m=y_m/R_m,\quad v_m=1+a_m .
\]
Adding the geometric term to the reserve requires subtracting it from the input. Forgetting this would change the sign at equality. We have \(y_m=O(m^{-11})\) under the original boundary hypotheses. The eleven-term rational part is
\[
 R_m=c+\sum_{j=1}^{10}c_j/(m)_j,\qquad
 c=1\quad\text{or}\quad 1+2K/b
\]
for odd or even \(m\). These are falling factorials. The exact coefficients satisfy the outward intervals of Section 560. All \(c_j>0\) and \(1<R_m<24\) by checking the first index on each parity and monotonicity. With the signs through 250 and the failure at 229, onset at 230 is equivalent to \(v_m>0\) at every remaining index.

## 2. Signed radial formula and conditioning

Fix \(p=249\) or 250 and let \(F(z)=\sum_{n\ge0}y_{p+2n}z^n\), with \(n\) now a local index. Put \(q(x)=(x)_{10}\), \(D(x)=cq(x)+\sum_{j=1}^{10}c_j(x-j)_{10-j}\). For both parities all ten roots \(\lambda\) of \(D\) are simple, and with \(A_\lambda=q(\lambda)/D'(\lambda)\),
\[
 \sum |A_\lambda|<650,\quad
 \sum\frac{|A_\lambda|}{p-\Re\lambda}<1.70,\quad
 \sum\frac{|A_\lambda|}{(p-\Re\lambda)\cos(.5)-|\Im\lambda|\sin(.5)}<4 .
\]
The first denominators exceed 110 and the second exceed 30. [The checker](../computations/radial128.py) constructs both polynomials by multiplying successively by \(x-i\), \(i=0,\ldots,9\), adding the next numerator each time. It tests the ten disks of radius .02 at the five centers
\[
 -232.66674+63.59029i,\quad -168.18502+171.05758i,\quad
 -60.03578+225.90519i,\quad 55.95185+212.15131i,\quad
 138.73607+135.06692i
\]
and their conjugates. For \(D(z+w)=\sum D_jw^j\) the test is \(|D_0|+\sum_{j\ge2}|D_j|r^j<r|D_1|\). Rouché counts one root with multiplicity on each disjoint disk. Taylor bounds on \(q\) from above and on \(|D'|\) from below give the stated residue sums uniformly over the input boxes.

Partial fractions and absolute convergence give
\[
 \mathcal T F(z)=\frac{F(z)}c+
  \int_0^\infty\sum_\lambda A_\lambda e^{-(p-\lambda)t}F(e^{-2t}z)\,dt
  =\sum_{n\ge0}a_{p+2n}z^n .
\]
Conjugate terms pair to real weights. The signed measure has variation below 2.70 including the boundary term, and the operator norm on \(H^2\) is at most one by its multipliers. Sum the squared norms of both parities, or interleave them into one analytic trace. The use of signed weights and a parity split puts this outside the common nonnegative attenuation problem of [PriceReview128, Part 7](PriceReview128.md).

**Uniform finite formula.** Substitute \(t=e^u\) and use nodes \(u=jh\) from \(-L\) through \(U\), retaining the boundary term and multiplying each integrand value by \(h e^{jh}\). For \(110 e^{Uh}\ge1\) the absolute multiplier error at every index is at most
\[
 E(h,L,U)=\frac{8}{\exp(\pi/h)-1}
       +650 e^{-Lh}+\frac{650}{110}\exp(-110 e^{Uh}) .
\]
Here \(U\) can be negative. For a given coefficient set \(f(u)=\sum A_\lambda e^u\exp(-(p+2n-\lambda)e^u)\). Both horizontal boundary integrals of \(|f|\) at imaginary parts \(\pm.5\) are below four by the third residue sum. The decay lower bound applies throughout the strip. Periodize with step \(h\). The sums converge locally uniformly by exponential decay on the left and double exponential decay on the right. Fourier coefficient \(k\ne0\) is \(h^{-1}\int_{\mathbb R}f(u)e^{-2\pi i k u/h}du\). Shift down by \(i/2\) for positive \(k\), up for negative \(k\). The vertical edges tend to zero and the result costs at most \(4e^{-\pi|k|/h}/h\). Absolute Fourier convergence and uniqueness give the first term by evaluating at zero and multiplying by \(h\). For the omitted left sum use \(h/(e^h-1)\le1\). On the right compare the decreasing positive envelope with its integral from \(Uh\). The discrete total variation including the atom is below \(2.70+8/(\exp(\pi/h)-1)\) by applying the infinite-sum estimate to each positive envelope with exponent \(p-\Re\lambda\).

For \(0<\epsilon\le10^{-6}\), use
\[
 h=\pi/\log(1+24/\epsilon),\quad
 L=\lceil\log(1950/\epsilon)/h\rceil,\quad
 U=\lceil\log(\log(18/\epsilon)/110)/h\rceil.
\]
This gives \(E<\epsilon\) with \(O(\log^2(1/\epsilon))\) interior evaluations per parity. Examples are 107, 335 and 686 at \(10^{-6},10^{-12},10^{-18}\). These are analytic quadrature errors with the true coefficients and exact weights. For rounded weights add the sum of their absolute errors. For a radius rounded from \(r\) to \(r'\) with \(r,r'\le r_*<1\), multiply its weight modulus by \(|r-r'|/(1-r_*)\), using \(n r_*^{n-1}\le\sum_{k=0}^{n-1}r_*^k\) for \(n\ge1\). Keep the unit radius exact. The printed input constants do not provide weights to arbitrary precision.

If the actual multiplier error is at most \(e<1/24\), the computed output \(\tilde a\) has
\[
 (1-24e)|a_i|\le|\tilde a_i|\le(1+24e)|a_i|,\qquad
 \|\tilde a-a\|_2\le\frac{24e}{1-24e}\|\tilde a\|_2 .
\]
A norm less than \(1-24e\) certifies all signs. For a general polynomial test below let \(B\) bound \(\|\tilde a\|_2/(1-24e)\) and put \(H(x)=xP(1+x)\). The error in the *norm* of the tested residual is at most \(24eB\sup_{[-B,B]}|H'|\) by the scalar mean value theorem. This allows verifying a polynomial chosen by an untrusted optimizer.

## 3. Why the change of gauge matters even for signed measures

For fixed \(p\), no finite real signed measure on \([0,1]\) has moments \(1/C_{p+2n}\) for all \(n\ge0\). Indeed, subtract the measure for \(1/R\). Its putative difference has strictly positive moments \(d_n'=g_{p+2n}/(C_{p+2n}R_{p+2n})\) satisfying \(\lim (d_n')^{1/n}=0\) by the factorial. For a finite real signed measure \(\nu\) with these moments the Cauchy transform would agree for \(|z|>1\) with \(\sum d_n' z^{-n-1}\), holomorphic on the punctured plane and real for real \(z>0\). By analytic continuation the equality holds in the upper half-plane. Hence the imaginary part tends uniformly to zero on compact subintervals of the positive axis as the height decreases to zero. On the other hand \(-\pi^{-1}\Im\int(z-x)^{-1}\,d\nu(x)\) at height \(\epsilon\) is the convolution with \(\epsilon/(\pi(t^2+\epsilon^2))\). Integrating against continuous compactly supported functions on the positive axis recovers the restriction of \(\nu\) there by the approximate identity (split the integral at any fixed small distance and use uniform continuity). This includes possible mass at 1. Thus \(\nu\) is supported at zero, impossible since \(d'_1>0\).

Arbitrarily accurate uniform approximation by finite signed atoms is still possible. Truncate the difference sequence, then approximate coordinate \(j\) by
\[
 \frac{1}{j!h^j}\sum_{l=0}^j(-1)^{j-l}\binom jl(lh)^n.
\]
This is exactly zero below \(j\) and one at \(j\), by taking finite differences of monomials. For \(j>0\), \(jh<1\) and \(n>j\) its absolute value is at most \(2^j j^{j+1} h/j!\). At \(j=0\) take the atom at zero. Combine with Part 2. The total variations must tend to infinity as the uniform errors tend to zero, since a bounded subsequence gives a weak-star convergent subsequence of measures on the compact interval and every moment passes to the limit. Equivalently, convergence on polynomials with a uniform variation bound would extend to continuous functions by uniform polynomial approximation and the representation theorem for continuous linear functionals. These assertions concern the sequence of **multipliers**. They do not require evaluating a large signed total variation to certify the original sign. Part 1 removes that obstruction exactly.

## 4. Two complete tests

Renumber any real square-summable residual as \(a_i,\ i\ge1\), with \(v_i=1+a_i\). In particular it can start after *any* proved prefix. For the physical problem the interleaved sequence from Part 2 applies. A simpler alternative divides the physical coefficients by the parity constant \(c\) alone, using \(a_m=(C_m+d_m)/c-1\). The latter residual is \(O(1/m)\), so the tests still apply but the approximation rate changes.

**Number of failures.** For finitely supported real \(b_i\),
\[
 \inf_b\ \sum_i\big(v_i(1+b_i)^2-1\big)^2
       =\#\{i:v_i\le0\}.
\]
Every bad coordinate contributes at least one. The bad set is finite. In a growing prefix use \(b_i=-1\) at bad entries and \(b_i=v_i^{-1/2}-1\) elsewhere. The omitted tail costs only its original sum of squares. These corrections can be implemented by trigonometric polynomials and convolution. The identity is a sharp comparison, not an algorithm for computing unknown signs. [Angular128](../lean/Angular128.lean) proves the infimum and the strict threshold, using the sum of the indicator for the count.

**An automatic polynomial test.** Define
\[
 \mathcal E(P)=\sum_i a_i^2 P(v_i)^2,\qquad
 M_j=\sum_i a_i^2 v_i^j .
\]
If \(P(0)=1\) and all roots are positive real, then \(P(v)\ge1\) for \(v\le0\). Hence \(\mathcal E(P)<1\) implies positivity. This includes the constant 1. Conversely fix \(M>0\) with \(M\ge\sup v_i\), for example \(2+M_0\). For all-positive \(v_i\), \(0<\delta=\inf_i v_i\) since \(v_i\to1\). Thus \(P_N(x)=(1-x/M)^N\) has
\[
 \mathcal E(P_N)\le M_0(1-\delta/M)^{2N}\longrightarrow0 .
\]
The implication from a successful test requires only \(M>0\), so rational guesses can be checked without proving an upper bound on the input. [Detector128](../lean/Detector128.lean) verifies the uniform gap, an upper bound for \(M\) in the sense that the stated choice suffices, the error rate and the equivalence. Summability of each tested sequence follows from bounded \(v\) and polynomial continuity.

**Angular implementation.** Let \(A(e^{i\theta})=\sum_j a_j e^{\mathrm i j\theta}\), using normalized angular measure and \(A^{*j}\) for \(j\)-fold circular convolution. For \(j\ge2\) its value at angle zero is \(\sum a_i^j\), by Parseval at \(j=2\) with reflection, and absolute summability of the products thereafter. Thus
\[
 M_j=\sum_{l=0}^j\binom jl A^{*(l+2)}(1).
\]
The notation \(1\) denotes the point at angle zero. Equivalently \(H(a_i)=a_iP(1+a_i)\) are the Fourier coefficients of a finite linear combination of convolution powers with no constant term. Their squared sum is its normalized \(L^2\) energy. This last form avoids alternating large moment sums. At \(P(x)=1-x\) only \(\|A*A\|_2^2\) is needed. For the physical sequence this equals the sum of fourth powers of the relative discrepancies. At a free linear factor \(P(x)=1-qx,\ q\ge0\), the minimum is \(M_0-(M_1^+)^2/M_2\) when \(M_2>0\), with \(M_0\) otherwise. The latter case includes a possible true zero. Testing just the unconstrained quadratic minimum can be unsound, as the next section explains.

## 5. Two matrix decisions using only moments

Let \(d\ge1\), \(B=(M_{i+j+1})_{0\le i,j<d}\), \(D=(M_{i+j+2})_{0\le i,j<d}\), \(b=(M_{i+1})_{0\le i<d}\), \(H_d=(M_{i+j})_{0\le i,j\le d}\), and \(u_d(t)=(1,t,\ldots,t^d)^{\mathsf T}\). The following pair of tests at **some** \(d\) is equivalent to \(v_i>0\) for every \(i\).
\[
 B\succeq0,\qquad H_d-u_d(0)u_d(0)^{\mathsf T}\not\succeq0.
\]

**Proof.** Use the finite positive measure \(\mu=\sum a_i^2\delta_{v_i}\). The second test says \(\min_{\deg P\le d,\ P(0)=1}\int P^2d\mu<1\). A negative direction has nonzero constant because \(H_d\succeq0\). A minimizer exists by finite-dimensional least squares in the span of \(x,\ldots,x^d\) in \(L^2(\mu)\). A zero \(v_i\) alone costs one. If \(D\) is singular, the nonzero support is contained in the roots of a nonzero polynomial of degree at most \(d-1\), since a zero direction integrates \(x^2 q(x)^2\) to zero. Lagrange isolation on these at most \(d-1\) nonzero support points contradicts \(B\succeq0\) at any negative one. Entries with \(a_i=0\) are already positive.

If \(D\) is positive definite, a minimizer \(P\) satisfies \(\int xP q\,d\mu=0\) for every polynomial of degree below \(d\), including complex polynomials by linearity. For any root \(\lambda\) take \(q=\overline{P(x)/(x-\lambda)}\) on the real line, with cancellation at the root. Then
\[
 0<\int x^2|q|^2d\mu=\lambda\int x|q|^2d\mu .
\]
The last integral is nonnegative by \(B\succeq0\), hence strictly positive and \(\lambda>0\). A constant minimizer also works. Part 4 proves sufficiency. Conversely for positive entries \(B\succeq0\) at every degree and the polynomial in Part 4 eventually gives the second test. If there is a negative entry, some \(B\) has a strictly negative direction. Indeed a continuous bump function supported on the negative half-axis with value one there at that entry gives a strictly negative integral against \(x\,d\mu\) after squaring. Uniformly approximate the bump on a bounded interval containing the support by polynomials. An exact zero with all other entries positive can defeat finite termination. Omitting \(B\) falsely certifies \(v_1=-1,\ v_{i>1}=1\) using \(P(x)=1+x\).

**Strict numerical use.** A Cholesky lower bound for \(B\) together with a single verified negative direction for the second form suffices. When \(D\) is invertible the latter test reduces to \(M_0-b^{\mathsf T}D^{-1}b<1\). It is usually easier to check a candidate polynomial directly using its positive factorization and a bound for its filtered trace. A negative test for the first form disproves positivity whether or not the second test succeeds.

## 6. Brackets that converge without a given gap

Set \(\lambda=\inf_i v_i\le1\). For \(d\ge0\) put
\[
 \begin{split}
 L_d&=\min\{z\le1:H_d-(1-z)^2u_d(z)u_d(z)^{\mathsf T}\succeq0\},\\
 U_d&=\min\left(1,\inf_{\deg P\le d,\ \int P^2d\mu>0}
                  \frac{\int xP^2d\mu}{\int P^2d\mu}\right).
 \end{split}
\]
Use 1 if the quotient set is empty. The lower feasible set is closed, contains 1 and is bounded below by \(1-\sqrt{M_0}\). Each point \(v_i\le1\) is feasible by subtracting its own atom. Therefore \(L_d\le\lambda\le U_d\). Nestedness makes the lower endpoints nondecreasing and the upper endpoints nonincreasing. Exact computation uses finitely many scalar polynomial inequalities in one variable for \(L_d\), and the compressed quotient for \(U_d\). Positive definiteness is unnecessary. Taking just the determinant without checking the form can give spurious feasible points.

Suppose \(|a_i|\le K i^{-p}\), \(p>1/2\), indexing from 1. Enlarge \(K\) to be positive. If \(\lambda<1\), it is attained with finite multiplicity and there is a \(\gamma>0\) separating it from all other values since \(v_i\to1\). For \(d\) large put
\[
 Q(x)=\prod_{1\le j<d,\ v_j>\lambda}(x-v_j),\quad
 T_d=\prod_{1\le j<d,\ v_j>\lambda}\frac{2K j^{-p}}{\gamma}.
\]
For \(i\ge d\), \(z\le\lambda\), we have \(|Q(v_i)/Q(z)|\le T_d\). The omitted indices are a fixed finite set. Thus \(T_d=O(D_0^d/(d!)^p)\) for some \(D_0\), since \(d^p\) is absorbed by enlarging the exponential constant. Use \(Q\) for \(U_d\). The denominator includes \((1-\lambda)^2Q(\lambda)^2\) and the excess numerator vanishes through \(d-1\). Consequently
\[
 0\le U_d-\lambda\le\frac{2K M_0}{(1-\lambda)^2}T_d^2 .
\]
For \(z=L_d<\lambda\) test the lower form with \(P(x)=(x-\lambda)Q(x)\). Its energy is at most \((2K)^2M_0 Q(z)^2 T_d^2\). Thus \(0\le\lambda-L_d\le2K\sqrt{M_0}T_d/(1-\lambda)\), also true at equality. The exponent \(p=11\) is available for Part 2.

When \(\lambda=1\), \(U_d=1\). Let \(l=\lfloor d/2\rfloor,\ k=d-l,\ R=K(l+1)^{-p}\), and \(z_0=1-\eta\), with \(\eta>0\). Form
\[
 P(x)=T_k(1-2(x-1)/R)
       \prod_{j=1}^l (x-\max(v_j,1+R)),
\]
now using \(T_k\) for the Chebyshev polynomial. For \(i>l\) the first factor has modulus at most one and every product factor has ratio at most one relative to its modulus at \(z\le z_0\). For \(i\le l\) either the term vanishes or \(v_i\in[1,1+R]\) and the same bound applies. Feasibility at \(z\le z_0\) would imply
\[
 \eta\cosh(k\,\operatorname{arcosh}(1+2\eta/R))\le\sqrt{M_0}.
\]
Take \(\eta=R(p+4)^2\log^2(d+1)/k^2\). For large \(d\), \(t=(p+4)\log(d+1)/k\) lies in \([0,1]\), where \(\cosh t\le1+t^2\). Hence the left side eventually exceeds \(\eta(d+1)^{p+4}/2\), which tends to infinity. This gives \(1-L_d=O(d^{-p-2}\log^2 d)\). This proof also covers identically zero residuals.

Thus positive signs at every order hold exactly when **some finite** \(L_d>0\). A negative sign occurs exactly when some \(U_d<0\). The bounds use sequence-dependent constants. Computing the needed angular moments of the stationary solution, or rigorously bounding an appropriate polynomial test, remains open. These are finite-dimensional uses of angular integrals. No finite number of Taylor observations by itself implies them.

## 7. Numerical scope and adversarial checks

[The exact check](../computations/angular128.py) takes all 792 multisets of up to five values drawn from \(-1,-1/4,0,1/4,1,3/2,3\), with every remaining value one. It checks the two matrices and feasibility at the true infimum at each of degrees 1 through 5, using rational Schur elimination including the case of an exactly zero pivot. All 3,960 decisions obeyed the implications. At degree five the sign and strict negativity decisions are exact in every case, as expected by finite interpolation. In this deliberately adversarial collection, omitting the shifted form would admit 1,236 false positives over the five degrees. The combined test certifies 484 positive cases whose original squared cost is at least one, counting degrees separately. This experiment checks the implementation on finite examples.

For the physical input, use the **conditional** two-sided bounds of [the transfer review](TransferReview128.md) with the mean test. At \(249\le m\le258\), \(1<v_m<1.031\). The respective upper bounds on energy **restricted to those ten entries** are
\[
\begin{array}{c|c}
 P(x)&\sum_{249}^{258}a_m^2P(v_m)^2\\ \hline
 1&.00625\\
 1-x&4.05\cdot10^{-6}\\
 1-x/1.026&3.8\cdot10^{-8}\\
 (1-x/1.023)(1-x/1.028)&6\cdot10^{-13}
\end{array}
\]
The two roots are just exact decimal choices. The last row needs the squared norm of a combination of three convolution powers, or equivalently moments through degree four. For that row a tail norm at most .9999999999996 from \(m=259\) suffices. This is a small cost on known modes. It is **not** a small upper bound on the tail. Every failing mode costs at least one, irrespective of the small head. The fixed polynomial might amplify large positive errors. One can also remove known positive modes completely and start anew at the first unverified index.

An independent route to the required first six angular powers would matter more than a further fit to the ten entries. For example, for any mean-square approximation \(B\) to the entire input trace \(A\) with certified \(\|A-B\|_2\le\epsilon\), every coefficient error is at most \(\epsilon\). For \(R=\|B\|_2+\epsilon\) the norm of the tested trace is at most \(\|H_*(B)\|_2+\epsilon\max_{|x|\le R}|H'(x)|\), where \(H_*\) interprets powers as circular convolutions and the derivative maximum uses the complex disk if the coefficients are complex. The physical inputs are real. Such an enclosure must account for the regular angular part of the stationary solution, not just the cut. These sufficient bounds have not been evaluated on the infinite physical remainder.
