# Prices and angular criteria, review of Theorems 275–279

The earlier arguments in [Prices128](../paper/Prices128.tex), [Mean128](../paper/Mean128.tex), [PriceReview128](PriceReview128.md), [MeanReview128](MeanReview128.md) and [Folded128](Folded128.md) survive under their stated premises. The line references below refer to the two TeX files before this review. The new bounds are in [Price129](../paper/Price129.tex). [The independent scalar check](../computations/pricetest129.py) runs from the [computations directory](../computations/README.md) with python -B pricetest129.py and python-flint 0.9.0. It imports no other project code. It uses [chart125](../computations/chart125.json), [proj125](../computations/proj125.json), [samplecheck127](../computations/samplecheck127.log) and [transfer128](../computations/transfer128.log) with fixed hashes. The residual and identification hypotheses underlying those data are retained. The program checks their consequences, including interior and exterior multipliers, without verifying the full physical trace or the stationary solves.

## Theorem 275, Prices128 lines 4–45

**4–17, 21–31.** The signed expansion at degree \(j\) must use \(-(-1)^j\Im J_{-D}-(-1)^n\Im J_D\). Here \(J_D\) already has the minus sign in Part 3 of PriceReview128. Complex conjugation applies to coefficients of the harmonic. A wrong sign in the positive exponent or conjugating the whole negative phase would change the integer even if positivity survived. The new check uses the truncated power series operations of FLINT with precision 12, enough to recover \(u\) through degree 10 by deleting the constant of \(1-1/H\). Its first terms are \(1/2,1/12,1/24\). It uses complex exponential roots of unity for the projection. The same \(b\) normalizes all numerators. The alias and forcing estimates in Part 3 are already scaled, and the successive telescoping ratios are \(2^{j-108.5}\) because the spatial exponent is 222 and the prefactor power is \(5/2\). With the first factor \(2^j\) both terms increase through degree 14. The worst radius fits \(10^{-11}r^{14}\) before rescaling. The stored chart and projection ball widths and the additional stationary position radius are included. This step retains the physical chart and projection assumptions of Sections 708–709.

**33–42.** The independent interval for the shifted center is strictly between \(k_*-1+.12179\) and \(k_*-1+.12180\). There is a shorter direct proof of global separation which bypasses the localization in Theorem 271. Remove the small geometric debit and the positive jump contribution and interpolate the even prices by
\[
 P(x)=\gamma(sx)\sum_{j=0}^{10}\frac{A_j}{(x-1)_j},\qquad
 \gamma(sx)=\int_0^1 e^{tsx}\,dt.
\]
All \(A_j\) are positive, \(A_0=1\), and the denominator is a falling factorial. Each summand is log convex for \(x>10\), by Hölder and convexity of \(-\log(x-i)\). The constant numerator term alone contributes at least \(s^2/3\) to the second derivative. Hence the two neighbor inequalities imply the same lower separation on the respective rays of even integers.

The scalar check uses only \(1,A_1\) for \(P(k_*)\), enclosing the rest by \(24(249/(k_*-10))^2\gamma(sk_*)<10^{-67}\). For the differences retain \(1,A_1,A_2\) with their multipliers grouped separately. Indeed at \(x\in[k_*-2,k_*+2]\), each omitted summand has logarithmic derivative bounded in modulus by \(s+10/(k_*-12)\). By comparing to the positive sum at 250, the total difference lost is at most
\[
 2\big(s+10/(k_*-12)\big)\,24(249/(k_*-12))^3\gamma(s(k_*+2))<10^{-135}.
\]
The gaps exceed \(1.79916\cdot10^{-108}\) on the left and \(1.40849\cdot10^{-108}\) on the right. For \(m=k-1\ge800\) the geometric debit times \(e^{ks}\) is below \(10^{-380}\), by its initial value and consecutive ratio below \(100e^s/(m+1)\). Thus the same estimate covers the debit times \(\gamma\). At \(k_*\) the bank charge is below \(10^{-740}\). Elsewhere it helps the lower comparison. The short indices have \(C_m>2\) and the odd frequencies above the short range have extra constant reserve \(2K/b>10^{-7}\) before the tiny debit. These checks justify the uniform \(1.40\cdot10^{-108}\) separation used in Theorem 279.

**44–45.** The index minimizes a comparison price over possible failures. It gives no evidence of a physical failure there.

## Theorem 276, Prices128 lines 48–87

**48–71.** The branch and jump premises are essential. The function \(P\) inside the circle has no negative Fourier modes at the inner boundary. The exterior extraction has opposite sign to the inward contribution of the cuts. At \(-j\) the density uses \((-j-1)\bmod 2\), since the parity is that of the differentiated order. The change of variable \(u=e^v-1\) contributes \(du=e^v\,dv\), giving exactly \(e^{-j(s-v)}\) and a positive \(b_j\). Keep \(1/s\) outside the integral.

**72–79.** All terms are nonnegative, so interchange the sums and integrals by monotone convergence. After bounding the two densities by common multiples the summed kernel is \(e^{-250a}/(1-e^{-a})\) at \(a=2s-u-v\). The stated loose exponential bounds follow from \(0<a\le2s\). The singular endpoint is negligible. The net power of \(s\) is \(22-1=21\). For an independent evaluation split the unit square by \(1-v\le1-u\), set \(1-u=x,1-v=xt\), and double the resulting integral. Expanding only \((1-xt)^{11}\) gives
\[
 I=2\sum_{j=0}^{11}(-1)^j\binom{11}{j}\frac{j!\,11!}{(12+j)!}L_j,\qquad
 L_j=\int_0^1\frac{t^j}{1+t}\,dt .
\]
Polynomial division gives the recurrence used in the paper. This integral and the common density bounds give the narrow interval for \(N^2\).

**81–87.** The distance includes the full negative tail because subtraction ends at 249. Orthogonality adds \(N^2\) in squared units. To prove nonattainment choose a fixed logarithmic radius strictly between \(s\) and \(\log(1+2s)\). Extraction there leaves an exponentially small outer term and the remaining bank integral divided by \(s\). Scaling the latter by \(y=k(v-s)\), continuity at the lower endpoint and an exponential majorant give \(h_\nu(s)/(ks)\) to leading order. The inner coefficient contributes \(O(k^{-12}/s)\). Both leading constants are positive. Every individual finite change therefore leaves infinitely many positive coefficients, excluding equality at the single-mode lower bound.

## Theorem 277, Prices128 lines 92–130

**92–112.** The conversion uses \(n=m+2=k+1\) and denominator \(m(m-1)\). Use both signs of the fixed error and the amplified residual, then subtract the reserve and the bank debit. The three independent lower endpoints exceed the three decimals printed in the proof. The checker confirms the squared norm exceeds 1.1641 using the intervals and exceeds 1.14 even with only the three printed lower inputs for \(X_n\).

**113–120.** For \(k\ge250\), \(kg(kh)\) increases. A test covering 250 must consequently pay for all three frequencies at the weakened multipliers \(250\tau/k\). The resulting squared ratio exceeds 1.15585. If the exterior test covers 250, its multiplier there is at least \(\max(\tau,250s)\), and it increases on the next two modes. Charge the cut against that larger quantity first, even for arbitrarily tiny \(\tau>0\). This avoids dividing the cut estimate by an uncontrolled threshold. The conclusion concerns the common-threshold projected tests without a model.

**122–130.** The ten-mode claim requires the stronger transfer premises. The new calculation starts from the printed center and fixed charge intervals with the mean input \(4.05\cdot10^{-1163}\). It retains a conservative positive lower bound for \(b\) when computing amplification. The result checks both squared charges and leaves the proposed .99986 norm affordable. Rounding the ten output balls a second time can give a wider and inconclusive answer. A failed unmodeled projected test does not imply a failure of the underlying signs.

## Theorem 278, Prices128 lines 135–211

**135–151.** Feasibility at \(J\) implies \(\mu([0,1])\le T_J<1\), with \(0^0=1\). Therefore all multipliers are positive. If one squared term costs at least one, the rest cannot vanish because the physical density excludes a polynomial. The necessity discussion in PriceReview128 Part 6 uses its stated mass bound. For an unrestricted multiplier with possibly negative \(Q_m\) the condition for a universal norm test would involve \(|Q_m|\). For example \(2\delta_1\) gives \(Q_m=-1\) throughout. This does not contradict the theorem's explicitly feasible comparison class.

**153–170.** The unshifted mass is \(q=T_J\). In the Jacobian the derivative in \(p\) has sign \(C_m(e^{-hn}-e^{-gn})\), while the two derivatives in the steps are positive and the derivative in \(W\) alternates between \(-1\) and 0. The independent checker forms linear solves against the center Jacobian, bounding the induced infinity norm on the entire box and the displacement at the center. The self-map charge is less than \(10^{-24}+10^{-14}10^{-22}<10^{-22}\). Both roots therefore exist with the required ordering and reported costs. The sweep multiplies the weights successively, skips only the five contacts, and checks every other index through 27999. At 28000 use the undebited decreasing bases separately on the two parities for the upper bound. Since \(e^g>1+1/28577\), each term of the moment times \(m+577\) decreases thereafter and the lower bound follows from \(C_m>1+577/m\).

**175–194.** The new solve uses signed coefficients and the derivative weighted by the radius. The constant term has derivative zero. The positive nodes are distinct and nonzero, so both are double roots at least. Descartes counts multiplicities. Four sign changes and value 1 at 0 now force the only zeros on the interval and global nonnegativity. The even moments in the upper estimate use the lower constraint of the primal problem and the odd moments use its upper constraint. Every coefficient multiplying a slack is strictly positive. Thus equality fixes all five moment values and forces the support onto the two nodes. Two of the moments determine the two weights uniquely.

**196–211.** The new sweep also tests the exact rounded values by their own inequalities. For the single atom the endpoint ratio uses \(580-249=331\) and the two equalities are exact. Hölder bounds all intermediate moments by the geometric interpolation of the two endpoint upper bounds, even if a competitor has an atom at zero. The rounded and single-atom tails are both checked starting at 28000.

## Theorem 279, Mean128 lines 4–118

**4–23.** Keep the primitive coefficients fixed through 254 or 259. Real changes above them can set any finite set of corresponding positive secant coefficients because their multipliers \((e^{ks}-1)/s\) do not vanish. The negative modes are unaffected. The original and stronger prefix assumptions really differ. The claimed tiny correction compares quantities with identical exact inputs.

**25–43.** Pairing here means the real part of the integral against the conjugate of the displayed test. After shifting, the low free interval is \([-499,-1]\). The first negative test mode avoids this interval only for \(d\ge500\). The short frequencies are excluded by their own coefficient bounds. No frequency other than \(k_*\) can approach the infimum, by the uniform gap proved above and the much smaller uniform charge of the negative series. The phase multiplier on the failing coefficient is \(-t\), so the lower bound has \(+tB\).

**48–60.** On the stated interval the geometric sums for the correction and its first two derivatives cost less than \(1000\sup b_j\), preserving strict concavity. The signs at .7527 and .7528 hold for the full interval of \(a\). For the inverse filter the coefficient at \(jd\) is \((j+1)t^j\). Its action gives \(h_d=S'\) and \(h_d-th_{2d}=S/t\). In particular \(p_0=a-S-th_d\), and the coefficient at \(d\) of \((1-tz^d)^2p\) is
\[
 -(1+t^2)h_d-2tp_0=-(1-t^2)S'-2t(a-S)=-B.
\]
The last equality requires the shifted optimizer. Using the maximizer of the uncorrected parabola would generally miss it.

**62–78.** Removing .01 at the zeroth entry costs at most \(.01(1+.95)^2\) in the transformed row sums. The finite Gram shift extends to an orthogonal map by matching complementary dimensions. In its squared norm polynomial, lag \(j\) occurs \(500-j\) times, accounting for the Toeplitz rescaling. Since the cutoff greatly exceeds \(2d+499\), the low and failing coefficients are preserved. The norm before restoring the tail is \((1+t^2)p_0+2th_d=\Phi(t)\) by the identities just verified. The exact repair multiplies the entire omitted negative series by the same quadratic. Simply filling in the coefficients beyond the cutoff would miss the nearby shifted modes. The repair is square summable, lies below the protected indices, and vanishes in cost at the required scale. Free positive coefficients can then be set exactly through a growing finite cutoff with the failing coefficient retained.

**81–96.** The factor bounded away from zero gives the claimed limit of the phase defect. Cauchy–Schwarz uses \(|w-Y|^2=2w(w-\Re Y)\), where \(w=|Y|\). For every fixed order the Fourier coefficients of \(w-Y\) then vanish in the sequence limit. Apply the positive Fejér mean before letting its order grow. Interchanging the limits without a rate would leave a gap. The weighted harmonic sum is unbounded.

**98–118.** At the two trial points \(t\) and \(B/(2a)\), the respective maximality inequalities put the difference of maxima between the two correction values. In the lower estimate one may replace \(e^{-(jd-250)s}\) by the smaller \(e^{-jds}\). The new checker obtains a lower bound above \(4.7154\cdot10^{-765}\) and an upper bound below \(4.7167\cdot10^{-765}\). The finite restoration charge remains within the stated slack.

## A two-sided bound for the folded residual

Keep the preceding notation. Let \(A=10^{693}\), \(H=\lfloor e^A\rfloor\). Write
\[
 l=\frac{6.3262\cdot10^{28}}{11b},\qquad
 u=\frac{6.3266\cdot10^{28}e^{11s}}{11b}.
\]
On \(0\le v\le s\), both densities lie between \(lv^{11}\) and \(uv^{11}\), and \(u/l<1.000064\). Thus \(b_j\le\min(us^{11}/12,us^{10}/j)\). It follows that
\[
  h_\ell<10^{-760},\qquad h_\ell\le7.76\cdot10^{-692}/(\ell-250).
\]

**Upper comparison.** Instead of removing .01 before representing the low data, reserve \(.0103+.35K_{500}\), where \(K_n=n^{-1}|1+\cdots+z^{n-1}|^2\). The reserved entries in the scaled Toeplitz matrix are .35 everywhere plus .0103 on the diagonal. The independent transformed row test leaves margin above .002 for both prefixes. It allows \(10^{-28}\) additional error on each low entry, more than the folded changes. The preliminary polynomial therefore exceeds \(.0103+.35K_{500}\) or equals it.

The full sum of absolute charges through \(H\) is below 156. On \(|\theta|\le.001\), \(\sin(250\theta)/(500\sin(\theta/2))\ge1-.25^2/6\) by the elementary sine inequalities, giving more than 160 just from the reserved spike. On the complementary principal arc use the common lower profile \(lv^{11}\) in place of both densities. This changes the entire charge by at most \(156\cdot.000064<.0100\). The common coefficients decrease because \(\ell\) now enters only the negative exponential. Summation by parts uses geometric partial sums bounded by \(1/|\sin(\theta/2)|\), giving an absolute charge below \(10^{-755}\) for that profile. Thus \(p>.0002\) after prescribing all paired coefficients through \(H\).

Set \(T=-\sum_{\ell>H}h_\ell z^{-\ell}\). By concavity of the square root,
\[
 |p+T|\le p+\Re T+|T|^2/(2p).
\]
The linear term integrates to zero against \(|1-tz^d|^2\), supported on \(0,\pm d\). The remaining charge is at most \(10^4(7.76\cdot10^{-692})^2/(H-250)<e^{-A}/2\). This proves \(I-\Phi(t)<e^{-A}\) using the same approximation by free polynomial changes.

**Lower comparison.** Write \(N=e^{2A}\). Consider any comparison with \(\|Z\|_1-\Phi(t)\le2/N\). It has to fail at \(k_*\). The unimodular pairing and \((1-t)^2>.06\) imply
\[
 \int(w-\Re Y)\le2/(.06N),\qquad Y=Z/(1-tz^d)^2,\qquad w=|Y|.
\]
In every comparison the inverse series determines \(Y_{-\ell}=-h_\ell\) for \(\ell\ge500\) and \(Y_j=p_j\) for \(0\le j\le4\), with the same low entries as in the extension. Hence \(Y_0\le a\), \(|Y_4|<.545\), \(\int w<.665\), \(\|Y-w\|_1<10^{-750}\). This reasoning does not assume evenness or reality of the comparison function.

Let \(P\) be the degree 499 symmetric Fourier sum of \(w\). For the nonnegative mean \(K_{10^{10}}*w\), the low weights differ from 1 at a total cost below \(2(.665)\sum_{j=1}^{499}j/10^{10}<.00007\). All higher modes in that mean cost below \(2\cdot10^{10}10^{-749}\) because \(w\) is real and its negative coefficients differ from those of \(Y\) by less than \(10^{-750}\). Hence \(P+.0001\ge0\). The degree of \((P+.0001)|1+z^4|^2\) is at most 503. Its average on the 504th roots equals its integral. Keeping just the contribution from 1 gives
\[
 4(P(1)+.0001)\le504(2(.665+.0001)+2(.546)),
\]
so \(P(1)<306\). Retaining this fourth reading strengthens the bound compared with using the mean alone.

Take \(\rho=1-100/N\), \(G=(1+\rho z)/(1-\rho z)\) and \(U=\Re G\). For \(\ell\ge M=\lceil10^6/s\rceil\) and \(0\le j\le64\), one has \(\ell+jd-250<1.00001\ell\). Integrating over \(s-20/\ell\le v\le s\) gives
\[
 h_\ell\ell\ge l s^{10}(1-2\cdot10^{-5})^{11}
 \frac{1-e^{-20}}{1.00001}\sum_{j=0}^{64}(j+1)(.7527)^j
 >7.7\cdot10^{-692}.
\]
The exact power sum is \(\sum_{\ell\ge1}\rho^\ell/\ell=2A-\log100\), with the portion before \(M\) at most \(1+\log M\). Consequently \(2\sum_{\ell\ge500}h_\ell\rho^\ell>307\). In \(\Re\int GY\), the constant and the first 499 nonconstant terms differ from \(P(1)\) by less than .01, since \(1-\rho^\ell\le100\ell/N\) and \(\|Y-w\|_1<10^{-750}\). Thus \(\Re\int GY<-.99\). On the other hand \(|G|^2/U=|1+\rho z|^2/(1-\rho^2)\le.04N\). With \(X=\int Uw\) Cauchy–Schwarz gives
\[
 X\le-.99+\sqrt{.04NX\cdot 2\int(w-\Re Y)}
 \le-.99+\sqrt{(.16/.06)X}.
\]
The largest value of \(\sqrt{(.16/.06)X}-X\) for \(X\ge0\) is \(2/3\). This contradiction gives \(I-\Phi(t)\ge2/N>e^{-2A}\). The factors 2 in the trial bound and 100 in the radius leave strict slack at the infimum.

## What the derivative tests require from the physical input

Use \(x_j=d_{249+j}\) and \(F(z)=\sum_{j\ge0}x_jz^j\). The model and finite differences in [Price129](../paper/Price129.tex) apply to the derivative trace including the regular part. To match this to the secants, \(x_j=(\widehat V(k)+e^{ks}J_k/s)/\gamma(ks)\) for \(k=250+j\). For \(k\le259\) the difference from the secant is less than \(10^{-28}\) on the stated readings. This justifies both the positive polynomial extension and the measured cost estimates. In the first five readings of the original test the printed transfer boxes bound \(X_n\) directly. The ten stronger readings use the mean premise in Theorem 277. The scalar checker inflates each one before forming differences.

The real trace \(W=2\Re F-x_0\) has mean \(x_0\) and positive-frequency coefficients \(x_j\). For each \(j>0\), \(|x_j|\le\int|W|=x_0+2\int W_-\). In particular the bound \(\int W_-\le.16788\) suffices, with the negative sign already known at 229 and the prefix through 250. There is also a pointwise sufficient condition \(\Re F\ge x_0-1/2\) by replacing \(W\) with the nonnegative function \(2\Re F-2x_0+1\) of mean one. Uniform lower bounds for the real part on any sequence of complete inward circles tending to the unit circle would suffice by continuity.

The negative-mass infimum for a failure is sharp in the comparison class. The witness in Price129 uses a real even positive polynomial \(p\) representing the measured data. Since \(j>998\), the bands in the modulated product are disjoint, and the two shifts in that product leave the constant factor multiplying \(p\) equal to one. Its negative integral is at most \(u\int p K_m(j\theta)=u x_0\). The test at the single index \(j\) is a failure at equality. For each fixed pair \(j,m\), changing the finitely many free real Taylor coefficients through a growing cutoff leaves an absolutely summable old tail of vanishing mean cost. Every such change preserves the jumps. First pass to this cutoff limit, then let the even \(j\) and \(m\) tend to infinity. A true failure always costs strictly more because \(C_{249+j}>1\). The same extension \(p\) without any modulation shows why fixed data alone cannot settle the question either way.

For the complex test, \(2(1-\beta)\Re E+2i\beta\Im E=E+(1-2\beta)\overline E\). No negative mode can feed a positive mode in this identity. On the first nine nonconstant differences from the model, the coefficient at zero vanishes and the two sets of modes are orthogonal. The computed squared cost below .000180 therefore gives norm below .019 throughout \(0\le\beta\le1\). A remaining norm no greater than .981 suffices without removing this head. Removing it by \(L\) when its signs are known restores the entire unit budget. At either endpoint this criterion integrates only one real function. Optimizing the phase separately at each angle would generally invalidate the coefficient identity.

For the adjacent difference test, the exact cost to reach \(x_n=-C_{249+n}\) when fixing through \(q\) and minimizing subsequent squared differences is
\[
 \frac{(C_{249+n}+r^{n-q}x_q)^2(1-r^2)}{1-r^{2(n-q)}} .
\]
Here the full future is free in the first minimization and continued geometrically from the failing index. This cost is strictly greater than \(1-r^2\) for \(x_q\ge0\). To recover the comparison class, restore the actual sequence after a growing cutoff. The change in the norm of the differences is at most \(1+r\) times the square norm of the tail change, by the shift isometry. The minimum becomes an infimum with the same value. The ratio tends to \(1-r^2\) on the even subsequence in \(n\), since the differentiated degree \(249+n\) is then odd. At \(r=.95\) the certified first nine differences cost below .0000172, leaving .0974828 for the rest if starting at zero. Restarting at 9 uses its verified positive value and needs only the tail cost at most .0975.

These are estimates for the budget and the finite readings. A rigorous bound on the infinite derivative trace or its filtered tail remains missing. A polynomial perturbation realizing a comparison failure need not be a solution of the stationary system.
