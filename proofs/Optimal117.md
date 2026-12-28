# Adversarial review of Theorems 153–156 and the optimum with only a tail budget

[Original statements](../paper/Energy116.tex) · [Integer-interval verification](../computations/optimal117.py) · [Transcript](../computations/optimal117.log) · [Compatibility and recovery code](../computations/posterior117.py) · [Tests](../computations/posterior117.log)

The four mathematical statements survive. Theorem 153 concerns **compatible** data. A synthetic example below demonstrates a vacuous positive result in the original helper when the alleged energy bound is false. The revised code requires a proof of compatibility for the independent rectangular observation boxes. A separate argument gives an exact recovery theorem and a sharp optimum under the weaker tail hypothesis of Theorem 157.

The line numbers below refer to Energy116.tex in edition 116. The coefficient inputs assume the analytic identifications and interval enclosures of Theorem 144. None of the extremizers is asserted to satisfy the physical recurrence.

## 153. Exact recovery

**Lines 132–138.** Let \(a=n-4\), \(h_a=[z^a]H\), \(u_a=a h_a\), \(q=r^N\) and \(D=226\cdot227\). For a nonnegative real derivative budget \(B\), the weighted Cauchy–Schwarz bound gives
\[
 \sum_{a\ge225}|h_a|\le B\left(\sum_{a\ge225}a^{-2}\right)^{1/2}.
\]
The series thus converges absolutely even at the unit circle. A positive-angle sample grid with the negative DFT exponent gives
\(d_j=\sum_{\ell\ge0}r^{j+\ell N}h_{j+\ell N}\)
for \(225\le j<N\). There are \(N-225\) retained bins, exactly one at the minimal length \(N=226\). Low coefficients do not enter these equations. Multiplication by \(jr^{-j}\) gives a row with entries \(k_{j+\ell N}=j q^\ell/(j+\ell N)\) against \(u\). The full DFT is real for real Taylor coefficients because sample \(s_{N-i}\) is the conjugate of sample \(s_i\) with indices modulo \(N\). This does not impose equality between opposite DFT bins. A real vector of DFT bins always gives conjugate-symmetric point samples by inversion.

**Lines 140–144.** Denote each row vector by \(w_j\), with squared norm \(L_j=1+\eta_j^2>1\). Its entry at its own head is one, and all other rows vanish on its residue class. Hence \(p=\sum_j y_jw_j/L_j\) solves all equations. Every solution is \(p+z\) with \(z\) orthogonal to the row span. In particular its squared norm is \(P+\|z\|^2\) where \(P=\sum_j y_j^2/L_j\). This proves both necessity and sufficiency. To complete a full data vector choose each free coefficient at \(i<225\) as
\[
  r^{-i}\left(d_i-\sum_{\substack{a\ge225\\a\equiv i\bmod N}}r^a h_a\right).
\]
For fixed \(r>0\) this is finite, with no constraint on its size. A bound or prescription on the low polynomial could invalidate this step.

**Lines 145–152.** For \(a\bmod N=j\ge225\) the residual coordinate vector is \(e_a-k_a w_j/L_j\). Its squared norm is \(1-k_a^2/L_j\), not its square. In a discarded residue the residual vector is \(e_a\). In either case the coordinate perturbation ranges over the full interval of radius \(\sqrt{B^2-P}\) times that residual norm by taking multiples of the vector. When \(B^2=P\) only the central value survives. Distinct coordinates need not attain their marginal endpoints simultaneously. One failing coordinate on one compatible sequence suffices to refute a universal implication.

With \(s_n=(a+2)(a+1)/D\), \(v_n=c_n^*/b\), \(T_a=a s_n|v_n|\), one has \(u_a=a s_n(w_nx_n/b-v_n)\). At \(a=225\) the sign requirement is \(u_{225}\le T_{225}\), including zero of the physical coefficient. It is strict in the other direction, \(u_a>-T_a\), at all later indices. Swapping either endpoint convention changes the theorem. Since \(v_n>1\) from \(n=230\), the strict comparison \(T_a>a^3/D\) makes even \(a^3=DB\) safe at \(a\ge226\).

**Lines 155–158.** The analytic continuation statement applies to the extremizers in this information class. Each is a finite combination of rows and a coordinate vector, plus the low polynomial after dividing high coordinates by their index. The rows have exponential decay, so the Taylor series extends to at least \(|z|<1/r\). The proof gives no guarantee of continuation into a larger prescribed collar.

### A vacuous pass in the old interface

In [posterior116.py](../computations/posterior116.py), lines 18–25, the row norm tail has the correct geometric upper bound, but adding an interval symmetric around zero can greatly overestimate the uncertainty. Lines 27–28 only reject a **proved** incompatibility. Failure to prove incompatibility does not prove compatibility. In lines 41–48 the cubic exit can then yield True for data with no feasible coefficients.

Take \(N=226\), \(r^N=.999\), \(B=1\), \(y_{225}=27/20\), all other DFT bins zero. Generate samples from the polynomial \((27/20)z^{225}/225\). Then
\[
 L_{225}\le\sum_{\ell\ge0}\frac1{(\ell+1)^2}
 \le\sum_{i=1}^{5}i^{-2}+\frac15<\frac53,\qquad
 P>\left(\frac{27}{20}\right)^2\frac35=1.0935 .
\]
The old function returns True at 384 bits with the default 24 terms. There is no compatible full-budget input. The old result is logically vacuous and does not refute the formula on valid physical input. The very same polynomial has zero energy beyond degree 225, so a tail-only test with bound 1 legitimately succeeds.

The new code checks the real-symmetry condition with a witness in each pair of rectangular sample boxes. For \(t\) computed aliases, enclose the omitted sum by \([0,R]\) where
\[
 R=\min\left\{
 \frac{j^2q^{2t+2}}{(j+(t+1)N)^2(1-q^2)},\
 \frac{j^2q^{2t+2}}{N(j+tN)}
 \right\}.
\]
The second estimate follows by integrating \((j+xN)^{-2}\) from \(t\) to infinity. It remains available even if rounding obscures the strict inequality \(q<1\). The code uses an upper cost test before certifying compatibility and separates a proven contradiction from an unresolved comparison. Once compatibility passes, it rounds the remaining radius up using the lower cost bound. It uses \(\eta_j^2/(1+\eta_j^2)\) for the head variance factor to avoid cancellation. Every symmetric reading in the boxes meets the certified cost limit. This assertion treats the supplied boxes as independent except for symmetry. Any further dependencies of actual data are additional assumptions. A reported False gives no conclusion about the physical signs.

## 154. Sharp centered tolerance

**Lines 163–170.** For a failing index \(a\) the norm cost is at least \(T_a\), with strict excess at 225. The hypotheses ensure that the threatened set is finite, nonempty and contained entirely in the retained heads. The optimization is over the maximum of the absolute values of the **normalized DFT bins**, not the vector norm or the maximum of the raw point values.

**Lines 173–174.** With \(|u_a|=t\), all aliases in that row together have norm at most \(\sqrt{B^2-t^2}\). Their signed contribution to \(y_a\) ranges through \([-\eta_a,\eta_a]\sqrt{B^2-t^2}\) by the one-row projection. Minimizing the observed absolute value therefore gives
\[
 \frac{r^a}{a}\left[t-\eta_a\sqrt{B^2-t^2}\right]_+ .
\]
The expression inside brackets is strictly increasing up to \(B\), including at \(B\) by continuity and the strictly increasing first term. Putting every other row at zero exhibits the infimum. If \(a=225\), the condition \(B>T_{225}\) permits the required strict excess to approach zero. For a positive tolerance the closed box is safe exactly when 225 is the unique minimizer. A tie with a later bin permits a zero physical coefficient there and fails the strict sign test. If the infimum is zero one must check attainment. In particular equality of the two bracket terms at 225 alone can still make zero data safe. Finite truncation of the aliases preserves the adverse head and converges to the same infimum even if a larger analytic collar is demanded. Endpoint attainment can then change.

## 155. Independent verification of the optimal circle

**Lines 176–181.** For \(B=224381\), the independent integer-interval calculation proves \(T_a<B\) at all retained heads, \(224381.60385490<T_{2048}<224381.60396848\), and \(T_a>T_{2048}\) thereafter. The direct checks run through degree 2300. The strict cubic lower bound takes over at 2301. At budget 224382 an exact failure at order 2052 is obtained by choosing \(u_{2048}=-T_{2048}\) and adding \(T_{2048}r^{2048}/2048\) to the constant. All samples vanish. The additive adjustment is allowed only because the constant is free.

**Lines 183–184.** For \(x=a/N\) write \(F_a(q)=q^x(T_a-C_a(q))/a\), with \(C_a=\eta_a\sqrt{B^2-T_a^2}\). Differentiating gives the sign of \(xT_a-xC_a-qC_a'\). A sharper bound than the one used in the first proof is
\[
 1\le\frac{qC_a'}{C_a}
 =\frac{\sum_{\ell\ge1}\ell q^{2\ell}(a+\ell N)^{-2}}
 {\sum_{\ell\ge1}q^{2\ell}(a+\ell N)^{-2}}
 \le\frac1{1-q^2}.
\]
The last inequality follows from the negative covariance of the index with the decreasing weight \((a+\ell N)^{-2}\) under geometric probabilities \((1-q^2)q^{2(\ell-1)}\). Equivalently use two independent indices and integrate the product of their differences. The original weaker square-denominator bound also suffices. Cases \(C_a=0\) are read without division.

Check \(xT_{225}<(x+1)C_{225}\) at the left endpoint, using \(x=225/N\). Since \(C_{225}\) increases, the unclipped low row is decreasing thereafter. At the right endpoint check \(xT_{2047}>(x+1/(1-q^2))C_{2047}\) with \(x=2047/N\). This row is increasing throughout the interval to its left. The rows exchange order inside the bracket while positive. Every other retained row stays strictly above the crossing by using the left endpoint radial factor and the right endpoint alias penalty. To the left of the crossing the upper obstruction from 2047 is strictly smaller, and to the right that from 225 is strictly smaller even if clipping occurs. This proves **global** uniqueness. A closed box at the optimum itself fails because the later row binds.

### Integer replay

The replay [optimal117.py](../computations/optimal117.py) takes the printed intervals in [multi115.log](../computations/multi115.log) and [endpoint111.log](../computations/endpoint111.log) as analytic inputs. This is independent of the computational margin and radius arithmetic of [oracle116.py](../computations/oracle116.py), with the same underlying endpoint proof. The leading term uses \(1\) for odd \(a\) and \(1+2K/b\) for even \(a\). For \(j\ge1\) the positive normalized coefficient is enclosed as \(2^j\pi^{2j-1} h^*_{n,j}/b\). A rational alternating arctangent calculation brackets \(\pi\) by Machin's identity. For instance \(\tan(4\arctan(1/5))=120/119\), and subtracting \(\arctan(1/239)\) gives angle \(\pi/4\) by the tangent difference and the first-quadrant range. The geometric coefficient before division by \(n^{3/2}\) starts at \(.0485 A^{228}/(bR_g^{229}227!)\) and is propagated by \(A/(R_g(m+1))\).

All elementary interval operations use integers scaled by \(10^{35}\) and directed quotients. The radius \(q^{1/2048}\) is enclosed by eleven successive integer square roots with outward adjustment. We sum seven squared alias terms, then charge the geometric tail using the denominator at the eighth. Integer square roots give the debit. Both formula variants use the same derivative signs and two-row comparison. The resulting bounds are

| Energy budget 224381 | Unique optimum \(q=r^{2048}\) | Supremal tolerance | Other retained rows exceed |
|---|---|---|---|
| Full | \((.040155811,.040155813)\) | \((4.39824697,4.39824714)\) | 4.3996178 |
| Tail from degree 2048 | \((.040671218,.040671220)\) | \((4.36845400,4.36845418)\) | 4.3715649 |

The first row strengthens Theorem 155. The second uses the independent tail argument below. Neither optimum is the circle of the archived array at \(q=.041\).

## 156. Critical sampling law

**Lines 189–199.** The exact lower margin \(S_0=T_{225}/225\) lies in \((10.22615,10.22617)\). The partition into low and high rows uses \(x=a/N\) and \(q=C/N^2\), with \(C\) in a fixed compact positive interval. Here \(\tau\) is fixed and \(N\) eventually large enough for \(\gamma=1-\tau/\log N>0\). The estimates need not be uniform as \(\tau\) diverges.

**Lines 201–209.** The absolute debit is at most \(q^xBq/((N+a)\sqrt{1-q^2})\) by using the first possible denominator on all aliases. For a fixed index the first alias gives the matching estimate \(\gamma C/D+O(\log N/N)\), using \(q^x=1+O(\log N/N)\), \(\sqrt{1-(T_a/B)^2}=1+O(N^{-6})\) and \(N/(N+a)=1+O(N^{-1})\). For unbounded \(a\le N/2\), the cubic lower bound on \(T_a\) and
\(\log a-x\log N=(1-x)\log a+x\log x\)
give divergence of the radial leading term because \(x\log x\) is bounded below. Thus only bounded indices can minimize on this half, and the strict gap at 225 determines the low expression.

**Lines 211–212.** For \(x\ge1/2\), \(q^x=O(1/N)\). The strict cubic bound gives \(x\le X=\gamma^{1/3}\) for threatened rows. The leading minorant \(x^2 C^x N^{2(1-x)}/D\) is decreasing on \([1/2,X]\) since its logarithmic derivative is \(2/x+\log C-2\log N\). To approach \(X\), take the stated odd index, at distance in \([1000,1002)\) below \(NX\). Odd parity avoids the fixed even excess \(2K/b\). The first correction gives \(DT_a=a^3+(3+c_1)a^2+O(a)\), \(577<c_1<578\). This is eventually below \((a+200)^3\), proving admissibility, and is within relative \(O(1/N)\) of \(a^3\) there. The minorant is uniformly bounded at \(X\) for fixed \(\tau\). Moving by \(O(1/N)\) in \(x\) changes it by \(O(\log N/N)\). This verifies the claimed error before clipping, and taking a minimum and positive part preserves that order.

**Lines 214–216.** The limit of the second term is \(Ce^{2\tau/3}/D\). It crosses the strictly decreasing first term once at a positive value. If \(C_N\to0\), the chosen odd row bounds the tolerance by its radial leading term, which tends to zero by comparison with any fixed small \(C>0\). If \(C_N\to\infty\), the first alias at 225 alone drives the bracket negative. This excludes escaping maximizers. A fixed supercritical excess eventually makes the odd one of \(N,N+1\) fail at zero readings by a low adjustment in degree zero or one. The sampling law is sharp for centered tolerance in the comparison class. It does not count evaluations of the unknown stationary series.

## Exact recovery when only the tail is bounded

Assume \(N>225\) and \(\sum_{a\ge N}u_a^2\le B^2\), leaving \(225\le a<N\) unrestricted. Every real DFT vector is compatible. Choose any tail and set the heads to
\[
 u_j=y_j-\sum_{\ell\ge1}k_{j+\ell N}u_{j+\ell N}.
\]
The low polynomial fits the remaining bins as before. It follows by Cauchy–Schwarz with equality on the alias row that the exact head intervals are \(y_j\pm B\eta_j\). Every tail coordinate has exact interval \([-B,B]\): choose that coordinate alone in the tail and refit the heads. Thus the sharp data-dependent sign test checks the upper endpoint at 225, the later lower endpoints and \(T_a>B\) for every \(a\ge N\). A single unsafe tail index permits a failure for every data vector.

When the tail is safe, the sharp centered infimum over failing inputs is
\[
 \delta_N^{\rm tail}(r)
 =\min_{225\le a<N}\frac{r^a}{a}\big[T_a-B\eta_a\big]_+ .
\]
For one adverse head the tail can cancel up to \(B\eta_a\), independently of the head's magnitude. Put all other observations zero for sharpness. The same closed-boundary rule holds at positive tolerance. This proves the second row of the numerical table by using \(C_a=B\eta_a\). For example the exact tail-only calculation gives a strict tolerance above 4.36845 at \(q=.040671219\) by the two endpoint comparisons and the other-row bounds.

For \(B=\gamma N^3/D\) and fixed \(\gamma_0>0\), uniformly over \(\gamma_0\le\gamma\le1\) and \(C=N^2r^N\) in a positive compact interval, the argument of Theorem 156 now gives
\[
 \delta_N^{\rm tail}(r)=
 \left[\min\left\{S_0-\gamma C/D,\ C/D\right\}\right]_+
 +O(\log N/N).
\]
Every head is a candidate. The high-row endpoint is \(x=1\), reached to the stated order by the odd one of \(N-1,N-2\). The low-row proof is unchanged with the square-root factor replaced by one. Escape of \(C\) is excluded uniformly by the same arguments, using \(\gamma\ge\gamma_0\) on the low side. The limiting two affine functions have slopes bounded away from zero. Comparing the value at their intersection with any maximizer therefore proves
\[
 \max_r \delta_N^{\rm tail}(r)=\frac{S_0}{1+\gamma}+O(\log N/N),\qquad
 N^2r_{\rm opt}^N=\frac{DS_0}{1+\gamma}+O(\log N/N).
\]
This last estimate applies to every exact maximizer. For sufficiently large \(N\) a positive maximum exists in the interior by continuity, the approach to zero at the left boundary and the zero first-row bound near the right boundary.

To replay the checks run the following from the [computations directory](../computations/README.md) with assertions enabled.

    python -B optimal117.py
    python -B posterior117.py

The second program uses the same FLINT library as the original numerical experiments. Its tail mode applies directly to the combined \(H\) under a tail budget on \(H\). With a budget on the stationary series \(S\) alone, apply the intervals to \(S\) and translate by the known coefficients of \(V+\Gamma\), or pay for their aliases as in Theorem 157. A change in the sampling radius requires new samples.
