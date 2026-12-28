# Error disks, linear information and the missing first moment

This audit uses [Data130](../paper/Data130.tex), [Info130](../paper/Info130.tex), [Moment130](../paper/Moment130.tex) and the unchanged definitions of Sections 790–793, 812, 820, 827–830 and 833–835. I found no counterexample on the four stated classes. The most consequential restrictions are the fixed observation model in 315–316 and exact real data in 317–318. Below I give a different constructive estimator that improves the quadratic factor in 317 to a linear one.

## Theorem 315

**Data130, lines 4–31.** Use the old evidence in [circle129](../computations/circle129/runs.jsonl), including the second dyadic position field read by [evidence129](../computations/evidence129.py). The later evidence in circle131 defines a different interpolation problem. Here \(a=4096(6381510/10^{12})\), \(n=429\), and the logarithm is the branch vanishing at zero. At node zero the ordinate is real. The remaining 214 representatives are completed by conjugacy. Thus the \(c_k\) are real even for \(k=0\) or \(428\). The upper mean uses \(E_0\) once and every other representative twice. The first cap is the sharper projected value in Section 791, reproduced in [transfer130.log](../computations/transfer130.log) below \(2.0180\cdot10^{-55}\). The admissible disks in the theorem are a model for the *stripped residual*. They do not assert that every interpolant can occur as a stationary displacement.

**Lines 33–40.** For \(0\le k<429\) averaging against the negative phase and dividing by \(a^k\) leaves precisely the powers \(k+\ell n\), \(\ell\ge0\). For each summand the aliases with \(\ell\ge1\) cost at most \(B_jg_j^{-k}q_j/(1-q_j)\), \(q_j=(a/g_j)^n\). The argument works with open disks by taking smaller circles and passing to the radius limit. The node errors cost \(\bar E a^{-k}\). In [transfer130.py](../computations/transfer130.py) lines 38–75 the held coefficients are the 340-bit midpoints, restored by powers of two. The solver ledger returns sorted indices. The phase, denominator and coefficient weights in lines 55–65 give exactly \(\sum |c_l|g_1^l\). Subtracting only the low Taylor slots of the product after transformation would miss the held aliases.

**Lines 46–65.** Interpolating the values \(E_i\omega^{ik}\) gives real coefficients by conjugacy. Each slot \(l\) has modulus at most \(\bar E a^{-l}\), with equality and positive sign at \(k\). Since both \(C,D\) are charged to the first disk, the relevant comparison is
\[
 2.215\cdot10^{-80}+10^{-500}
 <1.2\cdot10^{-25}(2.02\cdot10^{-55}).
\]
In the variable \(\zeta=(w/g)^n\), the difference of the squared moduli of denominator and numerator of the fractional linear factor is \((1-q^2)(1-|\zeta|^2)\). This verifies its norm, including the case \(k=0\). The nodes give \(\zeta=q\) exactly. The leading contribution in slot \(k\) is \(qg^{-k}\). Thus the relative losses are at most \(\lambda+q_1\) and \(q_2\), both below the displayed allowance. A single common sign in both summands is necessary. Convex combinations preserve each cap and the data constraints. This is a coordinatewise interval conclusion. Its Cartesian product over slots is not justified.

**Lines 67–81.** The coefficient of \(-\log(1-z)/(2z)\) in slot \(k-l\) is \(1/[2(k-l+1)]\), so restoration through held degree 62 uses the whole sum even at \(k=272\). The positive conversion is \(4096^k A^k/[(k-3)!\,226\cdot227 b]\) for a coefficient in the scaled variable. Apply the sign to both position terms and keep the analytic term outside it. The recorded measured radius \(47323.758799\) alone overwhelms the center \(24.096909748\) and the replacement price below .005983, even after the relative loss. Neither this uncertainty nor the old designation of 273 as “first undecided” applies to the later grid.

## Theorem 316

**Info130, lines 4–42.** Section 835 specifies the directional cap \(e^{6n_*}\) and endpoint analytic cap \(e^{200Y}\) by reference to Section 794. The smaller caps in Sections 833–834 concern the true input. Requiring them of all alternatives would defeat this proof. The angular variable is the undifferentiated residual divided by \(b\). For either choice of sequence, polynomial perturbation by \(p\) changes slot \(j\) by \(\pm j[x^j]p/b\), with the prescribed orientation. The fixed \(jJ_j\) cancels in the difference. The negative part follows subtraction in \(F'\). Both sums are finite by Bessel with exponential damping and the \(O(j^{-11})\) cut estimate. At fixed \(s>0\), \(C_K\le C_{272}\). The comparison is not uniform as \(s\downarrow0\).

**Lines 47–60.** For \(q=0\) the known head still removes every frequency below \(K=272\). For positive \(q\) measure 272 through \(K-1\) inclusively. Since
\[
 (1-\rho_j^2)^{-1}=(j+3)^2/(48(j-9))<j,
\]
a term \(v_j^2\) contributes at most \(2j+2(j+2)\le6j\). Bessel on the difference of traces costs \(4B^2/b^2\). Multiplying by the supremum of \(j^3e^{-2s(j-K)}\) gives the claimed upper constant. The actual input remains among the admissible competitors.

**Lines 62–82.** The \(q+1\) dimensional real polynomial subspace gives a nonzero common null vector for all queries selected on the actual transcript. Exact deterministic adaptivity preserves that transcript inductively. Normalize by the *circle maximum*, so the angular cap follows from \(B_0+B/2\le B\). The directional bound holds by the maximum principle and the actual \(e^{.01n_*}\) bound. The exterior estimate follows by applying the maximum principle to the degree-\(K\) reversal, including a possible vanishing high coefficient. Since \(d=2^{-78}\) and \(Y=2^{74}n_*\), \(Kd\le199Y\). Hence the polynomial contribution is below \(e^{200Y}/2\) throughout either endpoint disk, allowing the original analytic term there. Adding an entire polynomial preserves the multipliers and the branch jumps. At a point of maximum modulus the triangle inequality gives the claimed coefficient sum with no factor depending on dimension.

**Lines 88–112.** Since \(s\le2^{-159}\), \(s(K+2)\le199n_*/128+2^{-158}<1.56n_*\). The cut is at most \(10^{30}\delta^{12}/(132b)\) before multiplication by \(j\). This and \(bR^{K+2}<B_0\) give the stated base bound, also for the sequence with the cut removed. The starting data are the rows with angular indices 249 and 250 in [readout129](../computations/readout129.log), exceeding .63 even after cut removal. Therefore the one-sided forward recursion gives \(a_j\pm v_j\ge-\sqrt U\), including the two different parities. For \(t=hK\), use \(\log K=\log t+\log(1/h)<t+112\) and \(R^{-K/2}\le e^{-t/2}\). The two elementary maxima at 3 and 5 give the factor 1000. No early contribution occurs for \(K<544\).

**Lines 114–142.** Solve each parity backward using its own zero at \(K+1\) or \(K+2\). The coefficient of \(-\Delta_\ell v\) is exactly the product of inverse ratios from \(j+2\) through \(\ell\) in steps of two. The logarithm is bounded by \(\sum 24/(i-21)\le\sum27/i\le(27/2)\log(\ell/j)\) for \(i\ge274\). This justifies rounding the exponent up to 14. In the high sum \(\ell/j\le2+4/K\), so the power 15, including the inverse index, costs less than \(2^{16}\). Dropping parity leaves a geometric sum at most \(1/h\). At \(K=272\) one must retain the difference at 274. The larger negative part for the two signs is \((|\Delta_\ell v|-\Delta_\ell a)_+\), and its square is bounded by the sum of the two tested squares.

**Lines 143–169.** The base charge uses \(2(1+R^2)<5\). For \(K/2<\ell\le K+2\),
\[
 \sum R^{2\ell}(1-\rho_\ell^2)/\ell^2
 \le384R^{2(K+2)}/(K^3 h),
\]
using \(1-R^{-2}\ge h\). The square root and the factor \(D\sqrt2\) give \(2^{16}\sqrt{768}R^2<2^{23}\) even with \(R^2<4\). The two base charges cost below \(B/4\), since \(D<2^{176},K<2^{160}n_*,n_*>2^{4096}\) and \(B/B_0=e^{.01n_*}\). Combining the high and low costs and squaring gives \(2^{-52}h^3 A_K\) for both choices of \(U\). This is a worst-case uncertainty in the larger class. The signed physical response is not bounded below by this construction.

## Theorem 317

**Moment130, lines 4–37.** Omit zero entries and apply the negative entries first since the operators commute. For all equal negative entries the polynomial after dividing out the zero roots is monic with nonzero constant and alternating coefficients. Real-rootedness follows from Section 827. The ODE rules out a double root at a positive point by local uniqueness. Its first derivative gives \(\lambda^2L'''/L'=u(u-1)-(m-1)\lambda\), with \(u=\lambda-\alpha-1\). The cases \(m=0,1\) need no spacing calculation.

**Lines 43–54.** At a simple root, factor out \(x-\lambda\) and differentiate the logarithmic derivative of the remaining factor. The factor \(1/3\) in front of \(L'''/L'\) is essential. Completing the square gives
\[
 12\sum_{\mu\ne\lambda}\frac{\lambda^2}{(\lambda-\mu)^2}
 =4[m(N+1)-(\alpha+1)]-(\lambda-\alpha-1-2m)^2 .
\]
For \(m\le N-2\) the bracket is less than \(N^2\). Applying this at the larger modulus of a pair gives the stated relative spacing.

**Lines 56–85.** For every \(b_i>0\), multiplication by \(\prod b_i\) after polarization at \(x/b_i\) acts diagonally on \(\binom mjx^{m-j}\) with nonzero factors. Therefore the map is invertible and commutes with \(x\mapsto Hx\). Section 829 covers the lower-degree members of a pencil as well. For \(1<H<(1-\sqrt3/N)^{-1}\), the numerator \(L(Hx)\) has the sign of \(L'(x)\) at each root. Its ratio to \(L\) has positive residues and strictly negative imaginary part in the upper half-plane. Every nonzero real pencil member is thus real-rooted. After polarization the pencil remains independent, so its quotient never takes a real value in that half-plane. The sign at infinity follows from the strictly positive root sum. For generic \(H\) avoid the finitely many ratios of distinct roots. No poles then cancel, so the fixed half-plane sign forces simple poles with positive residues. A repeated root of \(Q\) is excluded at this step. If two consecutive roots violate the ratio, increase \(H\) just past that ratio while avoiding all other coincidences. Exactly one additional sign change appears in the numerator at the smaller root, a contradiction.

**Lines 87–113.** Applying \(1+cD\), \(c>0\), leaves a zero of positive multiplicity throughout, since at most \(N-2\) nonzero operators occur. At an old positive pole the new polynomial is nonzero. Each positive intervening interval has one simple root by strict decrease of the logarithmic derivative, and beyond the largest pole the logarithmic derivative is positive. When \(H\mu_j>\lambda_j\), the compared denominators are both positive for \(i<j\) and both negative for \(i\ge j\). The inequality uses decreasing reciprocal on each of those two ranges. For a nonpositive pole \(\gamma\), \(H\mu_j-\gamma\le H(\mu_j-\gamma)\), so the same lower bound holds. The unmatched terms have the required signs. For \(H\mu_j\le\lambda_j\) the desired inequality is immediate. For negative roots, reflection means restarting the argument with all signs reversed, permitted by commutation. Across zero the distance dominates both moduli.

**Lines 118–153.** With \(m=N-2\), the completed square places every positive root below \(4N\). Their sum follows from the coefficient of degree \(m-1\). If fewer than \(m/7\) lay above \(N/2\), the sum would be below \(mN\). Pigeonholing the bulk gives the claimed sharp order. Rank-one eigenvalue comparison puts the displacement of *every* ordered root in the same interval \([-N\sum a_i^+,N\sum a_i^-]\), with sums over omitted entries. This interval has length \(E\), so a gap changes by at most \(E\). Two truncated zeros force a closest full gap at most \(E\). Its truncated gap is at most \(2E\), including tied minima and multiple zeros. Then \(1+2N/\sqrt3\le 3N/2\) for \(N\ge3\). The known polynomial is \(J_N(x-S_1)\), so the shift is restored with positive sign. Section 832 uses \(N-J\) only for sufficiently large \(N\), preserving the tail estimate when the exponential budget is exact.

## Theorem 318

**Lines 158–174.** For support at most \(N-2\), reorder the nonzero entries first and apply 317 with zero tail. In the converse construction the Jacobian is square of size \(N-2\) and invertible by distinctness and positivity. This includes \(N=3\), where the matrix has one nonzero entry. The new coordinate enters only in powers of degree at least two, so the derivatives of the other entries vanish at zero.

**Lines 176–193.** Take the linear combination of differentiated moment equations pointwise, with coefficients frozen at the parameter in question. The leading monomial cancels in \(P\), and the values at the moving old entries are exactly \(a_i^{N-1}\). This yields \(S_N'=Nt\prod_i(t-a_i(t))\), with nonzero second derivative at zero. The two branches follow by locally inverting \(t\sqrt{1+O(t)}\), choosing the positive square root of the analytic unit. Both lists have the same power sums through order \(N\) starting at two, with opposite signs of the extra entry. The first sums differ by \(2\epsilon+O(\epsilon^2)\). Either branch error divided by its corresponding tail, maximized over the two, has lower limit at least one. This argument needs signed real entries and uniform recovery over both lists.

## Supplement. A linear tail factor by testing two derivatives

The construction below uses exact real data, as in Section 827. It changes the estimator. No improved conditioning or optimality of the new factor is claimed.

**Claim.** For \(N\ge3\), a real absolutely summable list, and \(\tau=\sum_{i>N-2}|a_i|\) in any ordering, the powers \(S_2,\ldots,S_N\) give a finite algebraic estimator \(\widehat g_N\) satisfying
\[
 |\widehat g_N-S_1|\le64N\tau .
\]
Thus one can use the better of \(3N^2/2\) and \(64N\), choosing the estimator by \(N\). The factor for this argument enters Section 831 as \(64NAC\sum_{i>N-2}i q^i=O(AN^2q^N)\).

**The test.** Form the known monic polynomial \(Q(x)=J_N(x-S_1)\) from Section 827. Minimize \(t\ge0\) over pairs \(x,t\) satisfying
\[
 |Q^{(j)}(x)|\le\sum_{i=1}^{N-j}t^i |Q^{(j+i)}(x)|,\qquad j=0,1 .
\]
Take the least minimizing \(x\). This is a finite real algebraic specification, since signs can be split. Let \(P=\prod_{i\le N-2}(1+a_iD)x^N\), \(D=\partial_x\). With \(T=\prod_{i>N-2}(1+a_iD)\), we have \(Q(x)=(TP)(x-S_1)\). In the ring modulo \(D^{N+1}\), the degree-\(i\) coefficients of both \(T\) and \(T^{-1}\) have modulus at most \(\tau^i\), by expanding elementary and complete homogeneous symmetric functions and using absolute convergence. Since \(P(0)=P'(0)=0\), applying \(T^{-1}\) proves feasibility at \((S_1,\tau)\). For bounded \(t\) the first inequality excludes unbounded \(x\) by the leading term of \(Q\). Closedness therefore ensures existence of both minima. Neither the ordering nor the value of \(\tau\) is used to compute this estimator.

**A root comparison used below.** For monic real-rooted \(F\) of degree \(m\), use the linear map \(T_F\) of Section 828. It takes a monic \(q\) with real roots \(r_i\) to the polarization of \(F\) at \((x-r_i)_i\). The ordered output roots are nondecreasing in each \(r_i\) and change by at most the largest coordinate change. Here are details. Holding all but one \(r\) fixed gives \(B(x)-rA(x)\) with \(A,B\) monic of degrees \(m-1,m\). At any \(z\) in the upper half-plane with \(A(z)\ne0\), polarization stability from Section 829 gives
\[
 \Im(B(z)/A(z))\ge\Im z,
\]
since otherwise \(r=B(z)/A(z)\) would leave \(z-r\) and all the other arguments strictly in the upper half-plane at a zero. The quotient after cancellation can have no nonreal poles, by this sign and conjugacy. Its real poles are simple with negative residues by the upper-ray test. Thus it equals \(x+C-\sum d_i/(x-p_i)\) with \(d_i>0\), real \(C,p_i\). Every moving root solves \(B/A=r\) in a pole interval and increases with \(r\), with the common factors giving fixed roots. Sorting preserves monotonicity, and shifting every \(r_i\) by the same amount translates the output. This proves the comparison. Normalization by the leading coefficient handles nonmonic \(F\).

**A scalar recurrence estimate.** For any real-rooted \(F\) of degree \(m\le N-2\), put \(E_l=((1+D)^lF)(0)\). I claim that for \(1\le l<N\),
\[
 l|E_{l-1}|\le16N\max(|E_l|,|E_{l+1}|).
 \tag{1}
\]
A nonzero constant is immediate. Otherwise suppose (1) fails. Set \(H=(1+D)^{l-1}F\), \(A_0=E_{l-1}\ne0\), \(u=E_l/A_0\), \(v=E_{l+1}/A_0\), \(c=1/(1-u)\). Then
\[
 |u|,|v|<l/(16N),\quad |c-1|<l/(15N),\quad
 (H+cH')(0)=0,\qquad
 S=-\left(H'/H\right)'(0)=u^2-v .
\]
Since \(H\) is real-rooted and nonconstant with \(H(0)\ne0\), \(S>0\). This root of \(H+cH'\) is simple, and its speed in the parameter \(c\) has absolute value \(1/(c^2 S)\), by differentiating \(H'/H=-1/c\).

Bound the speed first for the model \(H_0=(1+D)^{l-1}x^m\). For all nearby parameters with \(|c-1|<l/(15N)\), the roots of \(H_0+cH_0'\) are nonpositive. At \(c=1\) their moduli are below \(4N\). Indeed the expansion for \((1+D)^l x^m\), after reflection and removal of \(x^{(m-l)_+}\), gives the monic Laguerre polynomial of Section 850 with degree \(a=\min(m,l)\) and parameter \(\alpha=|m-l|\). This also follows by comparing the coefficient ratios. Its roots are bounded by
\[
 \alpha+1+2a+2\sqrt{a(\max(m,l)+1)-(\alpha+1)}<4N
\]
from the completed square above, since \(m\le N-2,\ l\le N-1\). At other allowed \(c\) the rank-one bound adds at most \(m|c-1|\), so every nonzero root has form \(-r\) with \(0<r<5N\).

The model satisfies
\[
 xH_0''+(x+l-m)H_0'-mH_0=0
\]
by expansion. Its nonzero roots are therefore simple. At a nonzero root \(-r\) of \(H_0+cH_0'\), the value \(H_0(-r)\) cannot vanish. Substituting \(H_0'/H_0=-1/c\) in the equation gives
\[
 c^2\!\left[-(H_0'/H_0)'(-r)\right]
 =1-c+\frac{c(l+m(c-1))}{r}
 >\left(-\frac1{15}+\frac{(14/15)^2}{5}\right)\frac lN
 >\frac{l}{10N}.
\]
Thus every nonzero model root moves with speed below \(10N/l\). Any zero roots persist with fixed multiplicity \((m-l)_+\), since \(c>0\). The map \(T_F\) takes this entire model pencil to \(H+cH'\), after leading normalization, because \(T_F(D^j x^m)=D^j F\). Its ordered-root comparison therefore transfers the same Lipschitz bound to the simple root at zero. We conclude
\[
 S\ge \frac{l}{10Nc^2}\ge\frac{225l}{2560N},
 \qquad
 S=u^2-v<\frac{17l}{256N},
\]
a contradiction. This proves (1). A direct comparison of \(\partial_c\) and \(\partial_x\) away from a root would be unsafe. Tuning \(c\) creates the required root before the comparison.

**Derivative control and conclusion.** For \(\xi=x-S_1\ne0\) use \(F(t)=\prod_{i\le N-2}(1+a_i t/\xi)\) in (1). The convention \((N)_j=N!/(N-j)!\) gives
\[
 P^{(j)}(\xi)=(N)_j\,\xi^{N-j} E_{N-j}.
\]
Put \(L=16N/|\xi|\), \(M=\max(|P(\xi)|,|P'(\xi)|/L)>0\), using simplicity of the nonzero roots of \(P\). With \(l=N-j\), (1) gives
\[
 |P^{(j+1)}(\xi)|
 \le L\max\bigl(|P^{(j)}(\xi)|,(l+1)|P^{(j-1)}(\xi)|/|\xi|\bigr)
 \qquad(1\le j<N).
\]
Consequently \(|P^{(j)}(\xi)|\le ML^j\) by induction. If \(\tau L\le1/4\), then
\[
 |Q^{(j)}(x)-P^{(j)}(\xi)|\le ML^j/3,\qquad
 |Q^{(j)}(x)|\le4ML^j/3 .
\]
For the maximizing \(j=0\) or \(1\) the tested left side is at least \(2ML^j/3\), whereas the right side for \(t\le\tau\) is at most \(4ML^j/9\). This is impossible. Every minimizing pair therefore has \(x=S_1\) or \(|x-S_1|<64N\tau\), proving the claim.

**Scope and tests.** The proof requires exact real arithmetic. The test uses a different estimator from the closest pair and is independent of the physical continuation. As a finite diagnostic I checked (1) in 196,560 integer-scaled instances and the algebraic inequalities at the true translation and at both \(64N\tau\) boundaries for 1,170 signed heads of degrees \(3\le N\le41\), with omitted list \(1,-2,3\). All true translations passed and all 2,340 boundary tests failed as required. This diagnostic does not prove the universal estimates. The sharp constant and its growth between the lower bound of one and the new linear upper bound remain open.


## Supplement. The exact extremizer for relative separation

For \(N\ge4\) let \(d_N\) be the least value of \(|X-Y|/\max(|X|,|Y|)\) over nonzero root pairs and all real lists of \(N-2\) entries. Then **\(N-2\) equal entries of one sign attain \(d_N\)**. If \(0<\lambda_1<\cdots<\lambda_{N-2}\) are the roots of the monic Laguerre polynomial of Section 850 with parameter 2, then
\[
 d_N=1-\max_i\frac{\lambda_i}{\lambda_{i+1}}
 =\frac{\pi}{N}+\frac{\pi-\pi^2}{2N^2}+O(N^{-3}).
\]
The case \(N=3\) has no such pair.

**Reduction.** For \(m\ge2\) let \(g_m\) be the least gap between consecutive logarithms of the positive roots for \(m\) entries all equal to \(-1\) and \(N-m\) zero roots. Sections 851–852 work unchanged for every \(1<H<e^{g_m}\). Thus the positive roots for \(m\) arbitrary negative entries, followed by any allowed positive entries, have logarithmic gaps at least \(g_m\). For negative roots reflect the list. Across signs relative separation exceeds 1. It remains to minimize \(g_m\) over \(2\le m\le N-2\).

**Comparison.** In \(s=\log x\), put \(Z(s)=x^{\alpha/2}e^{-x/2}L(x)\), \(\alpha=N-m\). Section 850 gives
\[
 Z''+V_m Z=0,\qquad
 V_m=\frac{(2N+1)(2m+1)-(x-N-m-1)^2}{4}.
\]
For \(c>0\) choose a continuous angle by \(Z=r\sin\theta,\ Z'=cr\cos\theta\), with \(r>0\) by uniqueness. Then \(\theta'=c\cos^2\theta+(V_m/c)\sin^2\theta\). At each zero of \(Z\) the angle crosses a multiple of \(\pi\) in the increasing direction. Between consecutive zeros the net angle change is \(\pi\). Taking \(c^2=\max V_m\) proves \(g_m\ge2\pi/\sqrt{(2N+1)(2m+1)}\). Conversely on an interval with \(V_m\ge c^2>0\) of length above \(2\pi/c\) in \(s\), the angle increases by more than \(2\pi\). There are two consecutive zeros inside at distance at most \(\pi/c\).

**The largest count.** At \(m=N-2\), \(\max V_m=N^2-N-3/4\). For \(N\ge12\) take \(|x-(2N-1)|\le7\), where \(V_m\ge N^2-N-13\). The logarithmic length exceeds \(14/(2N-1)>7/N\), while \(7\sqrt{119/144}>2\pi\) and \((N^2-N-13)/N^2\ge119/144\). Thus
\[
 \frac{\pi}{\sqrt{N^2-N-3/4}}\le g_{N-2}
 \le\frac{\pi}{\sqrt{N^2-N-13}}
 <\frac{\pi}{\sqrt{N^2-2N-5/4}}\le g_m
 \quad(2\le m\le N-3).
\]
The strict middle comparison uses \(N>47/4\).

**Small counts.** For \(4\le N\le11\) take the integer pairs \((a,b)\) in this order
\[
 (20,60),(43,91),(69,124),(96,158),(126,192),(156,227),(187,262),(219,298).
\]
For \(N=4\) the roots are 2 and 6. For each other pair the scaled polynomial
\[
 T(t)=\sum_{j=0}^{N-2}(-1)^j\binom{N-2}j (N)_j\,10^j t^{N-2-j}
\]
has signs \(+,-,-,+\) at \(a,a+1,b,b+1\) respectively, by integer substitution. Consequently \(g_{N-2}\le\log((b+1)/a)\). For these pairs direct squaring gives
\[
 \frac{(b+1-a)^2(2N+1)(2N-5)}{4a(b+1)}<(31/10)^2.
\]
Since \(\log u\le (u-1)/\sqrt{u}\) for \(u\ge1\), this places \(g_{N-2}\) strictly below the lower bound for smaller eligible counts. The integer substitutions are checked by [spacing132.py](../computations/spacing132.py). This proves the extremizer claim. The two large-\(N\) bounds give \(g_{N-2}=\pi/N+\pi/(2N^2)+O(N^{-3})\), and \(d_N=1-e^{-g_{N-2}}\) gives the asserted expansion.

For the original closest-pair estimator, Section 853 therefore permits the uniform factor \(N(1+2/(1-e^{-\pi/N}))\) in place of \(3N^2/2\). Indeed \(g_m>\pi/N\) for every allowed count. The separate linear estimate above uses its own two-derivative test. Neither estimate supplies the physical angular moments.

