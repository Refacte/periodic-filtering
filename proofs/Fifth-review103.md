# The fifth cyclic inequality and two exceptional pairs

Audit of [Theorem 91](../paper/Lower102.tex) with a new [corollary](../paper/Lower103.tex). Source line numbers include blank lines. I found no invalidating step, conditional on the earlier identities for the physical branch, the certified interval through \(291/250\), and the standard inclusion guarantees for Arb. The proof of the extension below preserves the same five tests. Only the lag estimate, numerical parameters and rational multipliers change.

**Result.** The joint strict signs and the consequences of §337 hold throughout \(0<\lambda\le34/25=1.36\). In particular the remaining compact sign problem can start at \(34/25\). The [second verifier](../computations/fifth103.py) and its [transcript](../computations/fifth103.log) also give a new check of the entire increment in §391 using the original five rows and an independently derived base recursion. The two verifiers share the Taylor interval arithmetic, the physical equations and the five-row strategy.

## I. Audit of §391

In this section T denotes [Lower102.tex](../paper/Lower102.tex), G denotes [Global-review102.md](Global-review102.md) and V denotes [lower102.py](../computations/lower102.py). Use §308 for the switch variables \(a,t\), \(a_1=1\) by a positive rescaling, and \(b_i=t_i/a_i\) only at previously certified indices. Write \(A_i=[at]_i\), \(D_i=[a^2]_i\). For a target \(n\), put \(x=z^n\), \(\alpha=\lambda/4\), \(\chi=\tanh\alpha\), \(r=e^{-\lambda}\) and
\[
 Q=2+\chi+4x/(1-x),\quad k=4/(1-rx)-2-\chi,\quad
 g=S(\alpha)-k S'(\alpha),\quad
 \eta=(k S(\alpha)-S'(\alpha))/g
\]
with \(S(y)=\sinh(y)/y\). These scalars vary with the target degree. In the definition of the nonlinear forcing \(G_n\) they stay fixed throughout extraction in that degree.

### 1. Scope, initialization and division

**T 1–11, G 56–62, V 1–45.** The left seam is §363 together with the earlier result through \(29/25\). The incremental check uses 68 closed cells \([p,p+2]/1000\) starting at \(p=1164\) and ending at \(p=1298\). Each includes both endpoints. The previous assertions at the shared points are strict. The hypotheses needed for §337 are the joint signs of \(t,J\), and these imply the indicated single square root, price and calibration conclusions by that theorem. The open-set argument in §337 is not used to justify the new interval.

V imports [extend98.py](../computations/extend98.py) as a module. Its bounds for a previous rate range are not presumed to apply on these cells. Lines 17–23 replace only the three globals \(N,L,U\) used by its initialization, restoring them in a finally block. The call uses the two-coefficient rate polynomial mapping the whole unit interval to the cell. The imported [jets97.py](../computations/jets97.py) lines 6–47 use degree 52 and precision 284 bits. The discarded product is its shifted high polynomial times a power of the unit variable, enclosed by a unit ball. The inverse uses \((1-pv)/p\) around a proposal \(v\), and the square root uses \((p-v^2)/(\sqrt p+v)\) with checked denominator. These identities give enclosures regardless of the proposal's accuracy. Exponentials here have affine argument, and the degree-52 Taylor remainder is bounded using the full exponential range and the absolute slope.

In extend98 lines 13–28 the small quadratic root is evaluated by the rationalized formula of §313. The stationary slopes have opposite signs and the leading divisor is positive. Lines 29–46 implement §314 **without** the mesh scaling. In particular the divisor is
\(A(1-z^{n-1})(1-rz^{n+1})\), using the quadratic identity \(1+\beta z+rz^2=0\). For \(n\ge2\) neither factor vanishes. At \(n=1\) the prescribed first height replaces the division. Lines 47–58 divide the width by the positive first width to the appropriate power, and the slope is exactly \(-(v_n+u_n)/(v_n-u_n)\). The normalization \(a_1=1\) is an identity, not inferred from the width of an interval. The new direct recursion in Part III bypasses the entire chord recursion.

V 24–27 check the base \(1\le i\le16\) with the exception \(D_2<5a_2\). In particular \(D_2=1\). The preliminary slope loop in extend98 only imposes the upper bound from 3 onward. V 54–56 also bound the **first two** slopes, so none are omitted. At 28–45 the symmetric interval around zero of radius \(\mu^{17}\), \(\mu=|z|\), covers all signed powers from 17. The formula \(2-\chi+4rx/(1-rx)\) equals \(k\) above. For \(j\le14\), \(S^{(j)}(\alpha)\) is the sum of \(\alpha^h/(h!(h+j+1))\) over \(h\) of parity \(j\), by termwise differentiation. Dropping parity for the tail gives a bound \(2/(2^{38}38!)\) from power 38, since \(\alpha<1/2\). The strict scalar tests include \(g>0,\ k>0,\ Q>U,\ Q\eta>1\). They justify every division for large indices without assuming the sign of \(a_n\).

### 2. Contraction and tail

**T 12, G 64–76, V 46–65.** The coefficient in the second of the two equations of §308, after division by \(\alpha^2g\), is \(a_n-\eta t_n+G_n\). In particular \(G_n\) contains only nonlinear terms of degree at least two in the series without constants. The ordered product for total degree \(m\), after symmetrizing the choice of \(j\) center slots, has kernel
\[
 d_{m,n}(b)=\frac{\alpha^{m-2}}{m!g}
 \sum_{j=0}^m e_j(b)
  \{\cosh^{(m-j)}\alpha-(j+\alpha k)S^{(m-j)}(\alpha)\}.
\]
Indeed \(1/((m-j)!j!)\) is divided by the number \(\binom mj\) of placements. The \(j\) in the braces comes from the explicit linear center beside its exponential. V updates elementary symmetric functions in descending order, which avoids reusing the current slot. Each kernel is symmetric and affine separately in each occurrence. This remains true when several occurrences refer to the same index, provided they are first treated as independent and then restricted to the diagonal.

For \(m\ge3,\ n\ge17\), all indices contributing to \([(a^2-Ma)a^{m-2}]_n\) are earlier. At lags \(i\ge3\) the induction makes every contribution nonpositive. At lag one the coefficient is \(-M\). Lag two costs at most \(1-M/5\), since \(a_2>1/5\). For \(k=m-2\ge1\) increasing the first part maps the compositions of \(n-2\) injectively into those of \(n-1\) and costs at most 5 by \(a_{i-1}\le D_i\le5a_i\). Thus the possible excess costs at most \(5-M<M\) in units of \([a^k]_{n-1}\). Empty composition sets cost zero. This proves \([a^m]_n\le M[a^{m-1}]_n\) without a bound on \(D_n\). Consequently \([a^m]_n/[a^3]_n\le M^{m-3}\). The denominator is positive because \(n\ge17\) and the parts are positive earlier indices.

The normalized remainder \(e\) of orders \(m\ge4\) therefore lies in the computed interval. For \(4\le m\le14\) the \(m+1\) counts of the upper vertex cover the full slope cube. The hull with zero is needed because the ratio of coefficient sums can be smaller than its upper bound, even when the entire kernel interval is negative. For \(m\ge15\) the absolute majorant is
\[
 \frac{\alpha^{m-2}M^{m-3}2^m e^\alpha(m+1+\alpha k)}{m!\,g}.
\]
Here \(\sum e_j(b)\le2^m\) since \(b_i<1\) and all derivatives are bounded by \(e^\alpha\). The ratio is at most \(2\alpha M(17/16)/16<.22\alpha M\). The first omitted term has \(\alpha^{13}M^{12}\). V 59 uses \((\alpha M)^{12}\), enlarging that term by an allowed factor \(1/\alpha\). No power of \(M\) is missing. The new verifier keeps the original factor \(\alpha\).

### 3. Exact target rows

**T 14–18, G 78–91, V 121–136.** Write \(\Delta=Q\eta-1>0\). The two equations imply
\[
 \Delta a_n=\eta A_n+G_n,\qquad \Delta t_n=A_n+QG_n.
\]
In all rows, test the signed sum of a quadratic kernel \(P\) and a cubic kernel \(f(d_{3,n}+e)\), \(e\) being the actual normalized remainder from the last paragraph. If \(W=(x+y)/2\) denotes the average of two slope slots, the unsigned targets are
\[
\begin{array}{c|c|c|c}
 \text{row parameter}&P& f&\text{sum}\\ \hline
 B=L,U &(Q-B)d_{2,n}+(1-B\eta)W&Q-B&\Delta(t_n-Ba_n)\\
 B=E_-,E_+ & -BW&1&A_n(E_{3,n}-B)\\
 M & d_{2,n}+\eta W-\Delta/M&1&\Delta(a_n-D_n/M).
\end{array}
\]
Here \(E_{3,n}\) is \(G_n\) minus the ordered quadratic sum, divided by \(A_n\), which is positive by induction. Signs \(+,-,+,-,+\) are applied to both parts of the row. The last equality uses \(\sum a_i a_j W=A_n\) and \(\sum a_i a_j=D_n\). If all signed targets are positive, the fifth first yields \(a_n>D_n/M>0\), then the first two give \(L<b_n<U\), and the middle two give \(E_-<E_{3,n}<E_+\). This order precludes circular division by a new coefficient.


### 4. The cyclic replacements and all vertex classes

**T 20, G 93–95, V 67–119 and 137–164.** With \(i=p+q\), the inner pair contributes
\[
 (H,T)=
 \frac{(\eta_i W+C,\ W+Q_i C)}{Q_i\eta_i-1},
 \quad W=(b_p+b_q)/2,\quad C=d_{2,i}(b_p,b_q)+E_{3,i}W .
\]
Summing against \(a_p a_q\) gives \((a_i,t_i)\). At \(i=2,3\) use the constant pair \((a_i,t_i)/D_i\) directly. For \(4\le i\le16\), V 67–83 computes the actual \(E_{3,i}\) from \(G_i=a_i(\eta_i b_i-1)\). The coefficients \(c_0,c_1,c_2\) in lines 74–78 agree with expansion of \(d_{2,i}\). From 17 on, only earlier indices are lifted, so the two endpoints of the inductive interval suffice. No individual lifted pair has to be positive.

For each ordered pair of sizes \(i+j=n\) the two reflected weights sum to two. The case \(i=1\) has zero weight and needs no split. If \(j=1\) the weight is two. For \(2\le j\le4\) it is \(r_j\), for \(2\le i\le4\) it is \(2-r_i\), and otherwise it is one. These cases are disjoint since \(n\ge17\), and when \(i=j\) the weight is one. Because \(P\) is symmetric the original sum is unchanged. For \(P=c_0+c_1(x+y)+c_2xy\) each split becomes
\[
 \sigma w_{ij}\{H(c_0+c_1b_j)+T(c_1+c_2 b_j)\}.
\]
The added correction for \(i\ge17\) is
\[
 \theta_j(LH-T)+\nu_j(T-UH).
\]
For fixed exterior \(j\), summation first against \(a_pa_q\) yields \(\theta_j(La_i-t_i)+\nu_j(t_i-Ua_i)\le0\). Only this sum has a known sign. It is essential that line 143 is outside the signed, weighted expression in line 141. The code divides by 1000 once for both weight and multiplier units. For \(j\ge5\) each multiplier is the affine interpolant in \(b_j\) through its two nonnegative endpoint values. Since the correction contains no further \(b_j\), separate affinity survives.

V 84–107 implements the four separate size classes and the two endpoint choices for every slot of size at least five. When both inner parts are small the sum is exact. In the other cases a lower bound on the inner size is the sum of the two class minima, also subject to \(i\ge17-j\) if the exterior size is known. The algorithm then includes all remaining possible small sizes and the single large-size class. If both inner parts are small and the exterior is small, the triple has sum at most 12, and line 148 deletes it. Every surviving triple has a legitimate list of candidates in each placement. The special treatment of small widths when \(i=2,3\) preserves separate affinity because both split sizes then have fixed slopes.

Lines 108–110 recover the outer bilinear kernel by interpolation. By symmetry the three placements in line 151, with each slot playing exterior once, give the cyclic average. Summation against all ordered products preserves its value, including the case of repeated sizes. The computed lower bound chooses endpoint **occurrences** at fixed sizes before minimizing over the admissible inner sizes in each placement. This avoids requiring a minimum of affine functions to be affine. Independent choices of lifts and remainders across placements can only enlarge the comparison set. For six slot labels there are \(\binom83-\binom63=36\) unordered triples including a large endpoint. The integer enumeration in Part III independently reproduces all these types. The signed cubic is added after averaging. The original [log](../computations/lower102.log) gives respective margins above .01549, .00128, .00097, .00728 and .12054 on the 68 cells.

### 5. Jacobian and final consequences

**T 22–26, G 97–110.** Work after the simultaneous induction has given all coefficients. Whenever \(a^2\preceq d a\), the positive Taylor series and \(S=S(\alpha(1+a)),\,S_0=S(\alpha)\) give
\[
 S-S_0\preceq \frac{S((1+d)\alpha)-S_0}{d}\,a.
\]
Use \(d=5,\ \alpha\le.325\) and \(S(y)-1\le y^2/(6(1-y^2/20))\) for \(0\le y\le1.95\). This gives \(S-S_0\preceq.16S_0a\). Also \(S'(\alpha h)\preceq\alpha h S/3\) by the ratio \(1/(2j+3)\) in odd degree \(2j+1\), with \(h=1+a\). If \(S-S_0\preceq\gamma S_0a\), then in general
\[
 J-J_0\succeq S\left\{(2-3\gamma-8\alpha/3)a+a^2+t^2
          -\tfrac23(2+d)\alpha\, at\right\}.
\]
This follows by dropping the positive-degree terms of \(\chi^2S+2\chi h S'\), using \(\chi\le\alpha\), \(0\preceq t\preceq a\), and \(th^2\preceq t+(2+d)at\). With the above values the linear coefficient exceeds .65 and the negative mixed coefficient costs less than 1.52. The symmetrized kernel \(1+xy-.76(x+y)\) has minimum .24 by its four vertices on \([0,1]^2\). Strict positivity in every degree follows already from the positive linear part. This checks §391, including \(n=1\), where the quadratic kernel alone has no contribution. The width and height signs follow from §308 and the positive input coefficients.

## II. A stronger contraction at two lags

For the corollary in [§398](../paper/Lower103.tex) use the same five row targets and \(N=16\). Take
\[
 L=.50,\quad U=.99,\quad M=2.35,\quad E_-=-.15,\quad E_+=.34,\quad
 C=2.9,\quad B=5.1 .
\]
At all earlier indices require \(D_i<Ma_i\), with \(D_2<Ba_2,\ D_4<Ca_4\) instead at the two exceptions. This is verified at the base by the second program. It also checks
\[
 \frac C2(D_j-Ma_j)< Ma_{j-1}-D_{j-1},\qquad
 Ma_{j-1}-D_{j-1}>0,\qquad j=2,4 .
\]

The original one-lag estimate with \(M\) would no longer follow, since \(B-M=2.75>M\). There is a stronger inequality for bounded arity. Fix \(n\ge17,\ 3\le m\le14,\ k=m-2\). For \(j=2,4\), every composition of \(n-j\) into \(k\) positive parts has some part at least two, since \(n-j\ge13>12\ge k\). Increment the **first part at least two**. The incremented part is still first among the parts at least two, so this map is injective. A new part \(i\) satisfies \(3\le i\le n-1\). In the convolution \(D_i\), the two end terms are distinct and each equals \(a_{i-1}\). Thus \(a_{i-1}\le D_i/2\le (C/2)a_i\). This proves
\[
 [a^k]_{n-j}\le(C/2)[a^k]_{n-j+1}.
\]
The two positive-part excesses of \([(a^2-Ma)a^k]_n\) at lags 2 and 4 are absorbed at lags 1 and 3, respectively. The checks just given are sufficient even if either excess happens to be negative. Each absorber is used once. All higher lags are nonpositive by induction. The resulting contraction gives
\[
 [a^m]_n\le M^{m-3}[a^3]_n\qquad(3\le m\le14).
\]

At \(m\ge15\) an all-ones composition can now defeat the improved injection. The old lag-one estimate applies for all \(m\ge3\) with \(C\) instead of \(M\), because \(D_i<Ca_i\) for \(i\ge3\) and \(B-C<C\). The tail is therefore bounded by \(C^{m-3}[a^3]_n\) in these orders. Using the two bounds on their separate ranges gives the revised \(e\) enclosure. The fifth cyclic row **still tests \(M\)**. Consequently the simultaneous induction closes with the original two exceptional indices only.

Finally the Jacobian argument of Part I.5 applies with \(d=B=5.1\), \(\alpha\le.34\). Since \(6.1\alpha\le2.074<2.1\), \(S(2.1)-1\le2.1^2/(6(1-2.1^2/20))<.19d\). Thus \(\gamma=.19\) suffices, the linear coefficient exceeds .52 and the mixed coefficient costs less than 1.62. The kernel \(1+xy-.81(x+y)\) is at least .19 on the entire square by its four corner values. This proves all the joint signs through \(34/25\).

## III. Reproduction and independent controls

Use Python 3.12 and python-flint 0.9.0 in the extracted directory.

    python -B lower102.py
    python -B fifth103.py

The second calculation uses the Taylor arithmetic from jets97 with 320-bit working precision. It reads the 75 original multiplier integers as a literal from lower102. It does not call that verifier or extend98 for this run. The additional integers in lines 75–81 were obtained by exploratory linear optimization and rounded to thousandths. The mathematical tests use those integers directly in interval arithmetic. No optimizer output is used as evidence for feasibility.

**Lines 12–58.** To bypass the chord recurrence, take \(a_1=1\), \(t_1=Q_1\) from the linear equation. Form \(z\) with the independent expression for \(\beta\) in §309, using \(J=\sinh(2\alpha)/(2\alpha)\) there. This scalar \(J\) in the code is unrelated to the determinant series. Store
\[
 C=\cosh(\alpha(1+a)),\quad B=\sinh(\alpha(1+a)),\quad
 S=B/(\alpha(1+a)),\quad E=e^{\alpha t},\quad R=tS .
\]
At step \(n\) denote by a tilde the coefficient evaluated with \(a_n=t_n=0\). In particular
\[
 \widetilde C_n=\frac{\alpha}n\sum_{i=1}^{n-1}i a_i B_{n-i},\quad
 \widetilde B_n=\frac{\alpha}n\sum_{i=1}^{n-1}i a_i C_{n-i},\quad
 \widetilde E_n=\frac{\alpha}n\sum_{i=1}^{n-1}i t_i E_{n-i}.
\]
Divide before extracting the current unknowns to get
\(\widetilde S_n=\widetilde B_n/\alpha-\sum_{i=1}^{n-1}a_iS_{n-i}\). For \(n\ge2\) the forcing is the coefficient of \(E(C-\alpha(k S+R))\) at zero current inputs, divided by \(\alpha^2 g\). Solve the two linear equations in Part I.3. Restore the terms in the new unknowns to the five stored variables. In particular the adjustment for \(S_n\) is \(a_n(C_0-S_0)\), since the denominator changes with \(a_n\). These computations use interval polynomials on the whole cell.

**Lines 60–81.** Enumerate all ordered positive sizes \(p,q,j\) between 1 and 17 with sum at least 17. This is exact for the class test. Replacing larger parts by 17 preserves the lower threshold on the total, all four exceptional classes, and the clipped inner sum \(\min(17,p+q)\). Give every part from five onward both endpoint labels. The result comprises 152 ordered placements and 36 unordered triples. The stored set for each ordered placement lists all clipped inner sums, independent of the size-generation rule of V 85–106.

**Lines 82–148.** Check all base coefficients and compensations on the entire cell. The parity sums now end before exponent 47 with error \(2/(2^{47}47!)\). A separate product of the linear polynomials \(1+b_i v\) computes every elementary symmetric sum by its coefficients. The tail uses the full first majorant term including the extra \(\alpha\) and the bound \(2\alpha\,\mathrm{cap}\,(17/16)/16\) on its ratio. Here \(\mathrm{cap}=2.75\) before the extension and \(2.9\) in the extension. For orders 4–14 the factor is always \(M^{m-3}\) with the corresponding row parameter \(M\). For \(4\le i\le16\) the denominator of the inner remainder uses the symmetrized slope average as a separate check on V 79.

**Lines 149–191.** The inner lifts use the expanded two-by-two solve, with each remainder endpoint in the single large class. The outer kernel coefficients are obtained directly by the formula in Part I.2. In particular \(b_0\) in line 168 multiplies the sum of the two slope slots, so that line 178 has \(2 b_0 t_0\) where \(t_0=(H b_j+T)/2\). Lines 179–183 assemble the three types of target, including the correction with no exterior sign or reflection factor. The cyclic average in lines 186–189 uses a different ordering of the inner slots from V. The full ordered enumeration and the symmetry check at line 71 justify this choice.

**Lines 193–211.** The first interval is covered by 136 adjacent cells from \(1164/1000\) to \(1300/1000\). The next 60 start at \(1300/1000\) and end at \(1360/1000\). The tests cover whole closed cells, including every seam. The program rejects a nonpositive lower bound and also any margin not exceeding .0007. The [saved results](../computations/fifth103.log) give the following downward-rounded margins.

| Rate range | Lower slope | Upper slope | Lower remainder | Upper remainder | Fifth row |
|---|---:|---:|---:|---:|---:|
| 1.164 to 1.300 | .022751 | .003401 | .000975 | .007429 | .118633 |
| 1.300 to 1.360 | .014588 | .001395 | .000796 | .005580 | .014270 |

As an additional control I replaced only the new base routine in memory by the original chord recursion of extend98 with \(N=16\), preliminary slope interval \((0,1)\), at 380 bits. On the same 60 cells the minima were again above all five numbers in the last row. The earlier failed enclosure beyond 1.31 with the old weights is consistent with this positive result, since the new contraction and rational multipliers change the inequalities. These tests imply no maximality of the new endpoint.
