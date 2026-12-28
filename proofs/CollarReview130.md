# Contour bounds, folded prices and linear observations

The references below follow the source of edition 129. The [exact supplementary checks](../computations/collar130.py) take the old physical and analytic inputs as given. They include independent bounds for the two harmonic barriers, the folded precision, 15 separated spectra, 12 finite controls and 45 rational examples of the forward and backward difference estimates. Run `python -B collar130.py` from this directory. These arithmetic checks do not evaluate a stationary trajectory.

## 1. Theorem 292

Use [Collar129.tex](../paper/Collar129.tex) together with [the full estimates](CollarReview129.md), Parts 3–7. The earlier analytic corridor and the stronger low-jet assumptions enter separately. I find no failed inequality at the new start. This is a review of the changes in the proof, conditional on the underlying critical and sector constructions.

**Lines 4–37.** The exponent is exactly \(5851/1500\) in powers of \(S\), since \(S=P^{30000}\). In particular \(n_*<Y<S^4\), \(dY=n_*/16\), \(\delta=d^2/8=2^{-159}\). Distinguish the physical height \(Y\), the cost \(n_*\), the endpoint disk radius \(d\) and the much smaller cut length \(\delta\). The upper bound for \(U_\pm\) is for the holomorphic part after one local log is removed. The outer bound is for the global subtraction at both ends. Positivity of the two cut densities and the six jet signs require the additional chart and projection inputs.

**Lines 39–49.** In the critical coordinates of [ScaleCheck114, Part 2.1](ScaleCheck114.md) the mesh charge has the factor \(r_l^{3/2}\) at each site. Thus the sum costs at most \((2S+3)(2S)^{3/2}P^{10}|h|\). At \(S^{-2.6}\) the bound is \(10P^{-2990}\). This leaves the old nonlinear margin. The \(4\cdot10^8S^{-2.6}\) argument and fast estimate of the review are for entry at the seed. A claim of that size for the full driven chain would be unjustified. On the half disk, Cauchy on lines applied to the bounded response at site 100 costs at most \(10 S^{2.6}\). The last regular steps multiply this by at most \((2P)^{101}\). The resulting exponent is below 78300 in powers of \(P\), so the \(S^{-2.9}\) input changes the delayed data by less than \(P^{-8700}<P^{-6000}\). Use the frozen inverse on just the final pair. Even \(20P^{603}S^{2.61}<S^3\). Charging the entire chain again in the inverse bound would be circular.

**Lines 54–67.** At \(i_0=4096 S\), \(S/(8i_0)=2^{-15}\), and the preimage argument places the fixed seed to the right of the obstacle. Using the divided-residual shrinking disk directly at this seed would fail. At graph cost \(l\), the applicable small variable is \(2c/l\). Cauchy on the short fixed disk contributes \(16Pi_0|h|\). The old graph and the longer graph are compared at their actual common mesh, with exponential tails on both. On the two match sites the separate mesh disk \(S^{-2}\) controls the change \(2PS^2|h|\). The relevant exponents are
\[
 PS/n_*=P^{-87019},\quad PS^2/n_*=P^{-57019},\quad P^{10}/n_*=P^{-117010}.
\]
These beat the thresholds \(P^{-87000},P^{-57000},P^{-117000}\) even with the stated fixed factors. In the last estimate one uses the geometric sum on the final negative half and \(r_l\ge S/5\). A bound on the total time drift alone cannot yield the fast exit. On the negative side first freeze the entire outgoing translation. The resulting residual is below \(2 S^{-1.9}\). Dividing by the lower speed and using the normalized inverse gives \(200P^3S^{-.4}<P^{-22}\). The positive side separately allows the transverse \(10^6P^{-21}S^{-3/2}\) state error before converting to time.

**Lines 69–78.** The floor operations in \(n=\lfloor 2^{-18}y\rfloor\), \(j=\lfloor 2^{-54} n\rfloor\) give \(j\ge 2^{-72} y-2\ge4n_*-2\). This lies above the analytic start even after reducing the high-line index. The high-line agreement uses invertibility of the mean current derivative and uniqueness of the small continued pair on the fixed argument disk. Translate the time before reindexing. Retaining the bottom mean and the product term in Section 545 is essential. The errors there have a double midpoint factor before the normalization by the jump. The rates after this normalization include \(7\cdot2^{-76}\), \(Ap/2\) and \(c/4-Ap\), each exceeding \(3\cdot2^{-75}+2\cdot2^{-100}\) at the stated parameters. A first midpoint error divided by a second-order jump would not prove this.

**Lines 80–92.** The scaled direction is \(x/R\), including interior points. The inequality on the real part and \(1/1.1<(1-e_0)/R\), \(e_0=d^2/4\), give the two required projection bounds. For \(|v|\ge1/4\) the nonzero-period estimate uses the imaginary projection onto this direction. For smaller \(|v|\) the direct \(|hw|\le3/4\) bound suffices. The quantitative slack before exponentiation is \(\lambda-AR\beta=3\pi e_0/8>e_0\). The extra hull price fits \(2^{200}S e_0/100\) with room. The seed charge with \(J=S\) is at most \(56(1+2^{200})P^{-87019}\) plus the tail. It stays below \(S^{-2.9}/4\) even with a factor 1024. This permits shortening the start of this sum in Sections 823 and 833, without moving the start of the high-line comparison. For continuation to an interior point, keep the contour fixed while going from 0 to the point. In particular no differentiation through a direction-dependent contour is needed. The two local representations meet this continuation on inward overlaps.

**Lines 97–119.** For \(k=0\) the regular coefficients of the integrated exponential have sign \(-1/(l!\,l)\) in the variable \(-z\). In \(k E_{k+1}=e^{-z}-z E_k\) the diagonal increment is \(1/k\) in the harmonic sum. Off the diagonal the coefficient is \(1/(l!(k-l))\). This gives one exponential in \(|\zeta|Y_j\), enough because
\[
 1.1Ad+2^{-77}<3\cdot2^{-75}=2^{-18}(3\cdot2^{-57}).
\]
The strict inequality also follows with \(A\) replaced by \(2(22/7)^2\). The mesh ratio after multiplying by \(Y_j^{-k}\) is \(1/32\). The log coefficient cancels the \(Y_j\) powers, permitting regrouping there alone. Moving the initial circle or the analytic part down to \(n_*\) lacks justification. On the cut the Cauchy radius \(1/D\) around every point lies in the endpoint chart, since \(1/D<\delta\) and \(2\delta<d\). This gives \(e^{351}De^{Du}\). The direct test has \(k_0\delta/4=256S^4\), and \(P n_*<S^4\) absorbs the stated derivative price. Its physical index is \(1+k_0\).

**Lines 121–137.** Only the infinite chain needs the \(j!\) allowance. In the finite chain use the smallest common mesh radius for all increments. For \(q^{(i)}\), multiply the amplitude bound by \(2\cdot20^j/(j-1)!\) and differentiate \(u^{j-11}\). For \(W^{(i)}\) use \(2\cdot20^j/((j-12)!\,10^{33})\) and differentiate \(u^{j-12}\). The worst ratio from \(j\ge30\) is below .048 even after differentiating. The independent rational check sums through 33 and charges the next term twice. The errors at the new cut are below \(3\cdot10^{-70},8\cdot10^{-22},2\cdot10^{27},3\cdot10^{-45},6200\), respectively. In particular the last two derivative signs use the lower bounds for \(2q_2\) and \(a_2\) from [the low coefficients](../computations/jetcheck126.log), which exceed these errors. The average of \(q\) against the normalized \(u^{10}\) density is positive at the endpoint by continuity. The individual log coefficients use \(20^j/(\pi j!)\) after converting to the scaled coordinate. Bounds for the parity difference alone would not suffice to bound each coefficient.

## 2. Theorems 293–295

Use [Price129.tex](../paper/Price129.tex), [Mean128.tex](../paper/Mean128.tex) and [PriceReview129.md](PriceReview129.md). Here \(s=2^{-236}\), \(A=10^{693}\) in Section 797 and \(d=k_*-250\). Reusing the collar's new \(s=\log(1+\delta)\) in this calculation would change the answer.

### Theorem 293

**Lines 4–23.** The free entries after shifting are precisely \(-499,\ldots,-1\). The unimodular pairing misses these, and the primal construction must preserve every other prescribed entry. Keep the exact maximizing \(t\), since the coefficient at \(d\) is identified using \(\Phi'(t)=0\). The reserved spike uses normalized \(K_{500}\). Its lag \(j\) coefficient is \(1-j/500\), so the loss in the rescaled Gram matrix is the constant .35 on all specified diagonals with an additional .0103 on the diagonal. The adjacent differences are a nonsingular congruence. Positive dominance after this congruence suffices, even though row dominance of the original matrix would fail. Extend the isometry of the two Gram blocks by an isometry of the orthogonal complements to get a 500-term squared norm polynomial as in Section 774.

**Lines 25–35.** Both densities are trapped between \(l v^{11}\) and \(u v^{11}\) with \(u/l<1.000064\) as in PriceReview129. The square geometric sum for the inverse factor costs \(1/(1-t)^2\). The two bounds \(us^{11}/12\) and \(us^{10}/(\ell-250)\) before that cost give \(10^{-760}\) and \(7.76\cdot10^{-692}/(\ell-250)\) afterwards. Even doubling for both signs of each frequency, the sum through \(H\) costs less than 156. Near zero, periodicity understood, the reserved spike exceeds \(.35\cdot500(1-.25^2/6)^2>160\). Elsewhere first substitute the common lower density before summation by parts. The parity-dependent coefficients need not themselves decrease. The loss is below \(156\cdot .000064=.009984\), and the geometric partial sums cost at most \(1/\sin(.0005)<2001\). Thus the polynomial stays above .0002 even after counting both frequencies.

**Lines 37–42.** The tail \(T\) enters *before* multiplication by the quadratic. In this order it restores all the large negative modes and has no effect at the protected modes, since \(H>2d+499\). The pointwise square root inequality holds even wherever \(p+\Re T<0\), by concavity at \(p^2>0\). Its linear integral vanishes by Fourier support. The quadratic price uses \((1+t)^2/(2\cdot .0002)<10^4\), then the square tail is bounded by \((7.76\cdot10^{-692})^2/(H-250)\). This gives strict room for the infimum. One may approximate the free positive modes by finite changes and leave the fixed modes intact. A direct absolute harmonic tail estimate would diverge.

**Lines 48–59.** The old \(10^{-108}\) exclusion dwarfs \(2/N\). At the sole remaining failing index the pairing is at least \(\Phi(t)\). Divide the phase defect by the squared factor, bounded below by \((1-t)^2>.06\). The inverse series takes the coefficients at indices \(-\ell\), \(\ell\ge500\), solely from the fixed negative data, and \(Y_0,Y_4\) from their respective prescribed low coefficient and fixed negative data. Thus \(Y_0\le a<.6642250\), \(|Y_4|<.545\), and \(\int w<.665\). The identity \(|w-Y|^2=2w(w-\Re Y)\) gives the stated \(L^1\) estimate without a reality assumption on \(Y\).

**Lines 61–67.** For \(w\) real we may bound the positive coefficients above 499 using their negative partners. There are fewer than \(2\cdot10^{10}\) of these in the mean. The low error is bounded by \(2\cdot.665\sum_{j=1}^{499}j/10^{10}\). After the .0001 lift the integrand in the quadrature is nonnegative and has degree at most \(499+4=503\), so no nonconstant term aliases to zero on 504 points. The weight at 1 is 4. This proves \(P(1)<306\). The fourth coefficient is essential for this constant.

**Lines 69–82.** For \(0\le j\le64\), \(\ell\ge M\), the exponential rate \(a_j=\ell+jd-250\) lies below \(1.00001\ell\). For \(j=0\) it is slightly *below* \(\ell\). A safe proof of the integral bound is to replace all rates by \(1.00001\ell\) **before** integrating over a segment of length \(20/\ell\). This gives at least \((1-e^{-20})/(1.00001\ell)\). The density loses at most a factor \((1-2\cdot10^{-5})^{11}\) on this segment. Summing the 65 terms with \(t>.7527\) proves the advertised \(7.7\cdot10^{-692}\). The low harmonic sum through \(M-1\) and \(\log100\) together cost less than 200. The resulting weighted high part exceeds 307. Since \(G\) has only nonnegative modes it pairs with exactly the prescribed negative tail. For the low part use \(1-\rho^\ell\le100\ell/N\) and the bound on \(\|Y-w\|_1\), with total loss below .01. Finally \(|G|^2/U\le 4/(1-\rho^2)\le .04N\). In Cauchy–Schwarz use the identity for \(|Y-w|^2\), assigning zero to the quotient at \(w=0\). The maximum of \(\sqrt{(.16/.06)X}-X\) over \(X\ge0\) is \(2/3<.99\). Excluding every trial with gap at most \(2/N\) gives an infimum at least \(2/N>1/N\), including a nonattained one.

### Theorem 294

**Lines 88–113.** At positive frequencies the real trace \(2\Re F-a_0\) has coefficients exactly \(x_j\). Its integral is \(a_0\), hence its norm is \(a_0+2\int W_-\). With \(a_0<.664224\) even the rounded .16788 gives strict slack. Failure requires strictly more than one because every finite threshold exceeds one. The original and extended measured heads rely on their respective transfer hypotheses. The \(10^{-28}\) conversion tolerance allows the same Gram construction using the derivative readings directly.

**Lines 115–126.** Frequencies in two distinct translates of \([-499,499]\) cannot collide for \(j>998\). The DC factor of the modulator is 1 and its first lag is \(-(1+2u)(1-1/m)\). Multiplying by \(p\) gives the claimed low coefficients and equality at the failing mode. The charge estimate follows by dropping the positive term and using \(\int p K_m(j\theta)=a_0\). The polynomial modification sets **all positive-frequency coefficients**, including those with negative values, through a cutoff beyond the final band. For a fixed pair \(j,m\) the remaining old tail tends to zero in mean by square summability. Negative mass changes by at most that norm. Now take \(j\) even and \(m\) tending to infinity, so \(249+j\) is odd, \(C_{249+j}\to1\) and \(ua_0\to(1-a_0)/2\). The unmodulated extension gives zero infimum without the failure constraint.

### Theorem 295

**Lines 131–145.** The expression before subtracting \(L\) equals \(E+(1-2\beta)\overline E\). For \(j>q\) the conjugate term contributes zero and \(M_j\ge0\). This justifies the norm test even at \(\beta=0,1\). The model matches at zero. Orthogonal positive and negative heads cost at most \(2\cdot .000180<.019^2\) in squared norm, requiring the stronger measurements.

**Lines 147–172.** At a given \(n>q\) the minimum cost of failure with free continuation is
\[
 \frac{(C_{249+n}+r^{n-q}x_q)^2(1-r^2)}{1-r^{2(n-q)}}.
\]
Cauchy–Schwarz gives necessity. Negative innovations proportional to \(r^{n-j}\) and zero future innovations attain it. The initial sign and \(C_{249+n}>1\) force strict excess at each finite \(n\), including \(x_q=0\). For fixed \(n\), restoring the actual tail perturbs the innovations in square norm by at most \(1+r\) times the tail error in square norm, including the joining difference. Taking even \(n\) to infinity then yields the infimum. At the restart \(q=9\) the initial value is independently positive, so only the future innovations need be charged. This gives a criterion, with no claim of a measured full future sum.


## 3. Theorem 301

Use [Moment129.tex](../paper/Moment129.tex), lines 461–502. Return to \(s=\log(1+\delta)\), \(R=1+\delta\) and to the full logarithmically subtracted primitive on the **new** collar.

**Lines 463–486.** The identity from [Section 776](../paper/RelativeAngle128.tex) gives \(R_m v_m=R_m+y_m\). In the signed variable the physical input to [Section 566](../paper/FurtherReviewed116.tex) is \(-f(-z)\). The coefficient of the derivative of \(z^k\) at \(m=k-1\) is \(k\). After the eleven subtractions, exclude the entire correction \(g_m\) in the residual. It is already counted in \(R_m\). Thus the normalized inner coefficient at \(k\) is \(y_m/k\), and a change of the original coefficient by \(c\) changes \(y_m\) by \((-1)^{k+1}kc/b\). The associated physical index is \(n=k+1\). Forgetting the primitive index shift would change both the sign and the scale.

**Lines 488–494.** The zero initial jump and [Section 736](../paper/Signed126.tex) give the oriented primitive jump \(G(u)=\int_0^u t^{10}q(t)\,dt\), including the parity change at the negative cut. The tangential reversal there supplies the second minus sign. The small circles at the endpoints vanish, since the local singular part of the primitive is \(O(u^{11}\log u)\) and the retained analytic part is bounded. Outer lip values at the two isolated joins do not affect Fourier integrals. The coefficient contour gives \(y_m/k=R^{-k}h_k+J_k\), hence the factorization in the statement. The normalized primitive bound from Theorem 292 is \(e^{202Y}/b\). Bessel applies even though the outer trace has both signs of frequencies. Summing squares of real parts only decreases the result.

**Lines 496–502.** The cut density lower bound gives \(G(u)\ge u^{11}\). At \(k\ge K_0\), \(1/k<\delta\) and the weight is bounded below by \(1/6\) over \([0,1/k]\). Thus \(bJ_k\ge k^{-12}/72\). The outer error is at most \(e^{202Y-sk}/b\) before multiplying by \(k\). Since \(s\ge\delta-\delta^2/2\), \(sK_0>202.5Y\). The logarithmic derivative \(12/k-s\) is negative and \(12\log K_0+\log72<Y/2\), so the cut dominates strictly. The result \(y_m>0\) implies the stronger conclusion \(v_m>1\).

## 4. Theorems 303 and 306

Use [Lens129.tex](../paper/Lens129.tex). The regular analytic terms are retained throughout these arguments.

### Theorem 303

**Lines 4–30.** In the rectangle \(|\Re v|\le d/5\), \(|\Im v|\le.975d\), and \(1/25+.975^2<1\). On the left edge \((1-d^2/2)^2+.975^2d^2<1\) and the real projection is within \(1-d^2/4\). The lower bound \(|v|\ge d^2/2\) controls the log on this edge, so \(200 e^{350+Dd}\) bounds the removed term. Use the directional estimate for the full germ and add this cost before taking the logarithm. This gives \(7n_*\) for the holomorphic part there. The other three sides have the full \(200Y\) bound.

**Lines 32–42.** The arctangents are arguments of \(c\mp y+ix\), harmonic on the rectangle, nonnegative and tending to \(\pi/2\) on their respective horizontal edges. The term \(x/a\) supplies the right edge. The open left edge gives zero. The logarithms added at corners are harmonic in the interior, nonnegative since the whole rectangle has diameter less than \(2d\), and dominate any finite boundary values at the corners. Use the subharmonic maximum principle on \(\log|U_\pm|\), allowing zeros. Applying this step to the unremoved log germ would introduce a slit through the domain.

**Lines 48–69.** The exposed arcs have \(0<x\le5d^2/8\) and \(y^2<.867^2d^2\), so both lie in this rectangle. The denominator bounds hold in either order. Using \(\arctan t\le t\) and \(\pi>3.14\) gives \(H<8d\). Then \(7n_*+200Y\cdot8d=107n_*\). On the outer circle the two endpoint distances lie between \(\delta\) and \(3\), so the logs including their limiting arguments have modulus below 200. Each subtracted multiplier coefficient through degree ten costs at most \(e^{350+Dd}d^{-10}\), and \(Dd<2^{-60}n_*\). Summing both degree-ten polynomials and the applicable local log leaves the stated \(e^{2n_*}\) allowance. On the complementary arcs start from the directional bound. Reflection has modulus one, and Bessel uses normalized arclength.

**Lines 71–81.** The same decreasing expression as for 301 now has \(108n_*\) in place of \(202Y\). Here \(sK_1>127n_*\) and \(12\log K_1+\log72<n_*\). The gain \(203\cdot2^{67}\) follows by direct division.

### Theorem 306

**Lines 216–245.** The shortened directional sum starts at \(l=n_*/8\). Its seed correction is multiplied by eight, still below \(S^{-2.9}/8\). The disk condition \(7/(l+C_0)<1/[8(S+C_0)]\) survives. This changes neither the high-line start nor the local log coefficients. In the two directional price terms the larger exponential charge is \(4(l+C_0)\), below \(.51 n_*\). The prefactors have logarithm \(o(n_*)\) with enormous explicit slack from \(n_*=P^{117020}\), \(C_0=2^{200}P^{30000}\). The initial circle in the endpoint representation costs less than \(e^{42Y}\), the first moment has a smaller exponent, and the convergent tails from Parts 5–6 of [the collar review](CollarReview129.md) fit well inside \(e^{100Y}\).

**Lines 251–274.** The radius \(1-2\delta\) equals \(1-d^2/4\), so its whole circle is directional. With \(j\delta\le n_*\), Cauchy and \(-\log(1-2\delta)<3\delta\) give the stated \(e^{4n_*}\). Changing that coefficient to a prescribed sign costs at most \(2 e^{4n_*}R^j\le2e^{5n_*}\) on the outer disk and \(2 e^{4n_*+jd}\) on the endpoint disks. Since \(jd\le128Y\) both changes fit their respective slack. The head is unaffected even at \(j=272\). All jumps are unchanged. The angular estimate follows by reapplying the rectangle argument. The sign orientation above shows which choice fails. This construction provides separate counterexamples at prescribed frequencies in the comparison class. It imposes no return equations on any modified coefficient.

## 5. The sharper arc argument

Use [Arc129.tex](../paper/Arc129.tex), Sections 833–834. The slack beyond the printed angular estimate is needed again below.

**Lines 4–25.** The seed charge increases to \(57344(1+2^{200})P^{-87019}\). The logarithmic price of the directional sum is now bounded by \(.004 n_*\) plus the logs of its prefactors and a factor of two. They cost less than \(.006 n_*\). The full analytic term at an endpoint fits \(e^{43Y}\) since \(2A<40\), \(\log(M^{10}Y)<Y\), and the first moment and geometric remainder fit into the margin left after \(e^{42Y}\). The scaled constant \(A=2\pi^2\) is used here.

**Lines 27–35.** The half disk lies in the local chart by \(a+3d^2/8<d\). The outer directional radius \(R\) matters on the diameter. Requiring it all to be in the unit disk would fail at the ends. Expanding the endpoint inequality gives
\[
 R^2-(1-3d^2/8)^2-a^2=2d^3-9d^4/8>0.
\]
The diameter's real projection also satisfies the directional bound. The log term is controlled because \(|v|\ge3d^2/8\) there. Combining it with \(e^{.01 n_*}\) gives the stated \(.015 n_*\) logarithmic price.

**Lines 40–58.** The real and imaginary numerators of the Möbius map, after multiplying by the conjugate of the denominator, are \(a^2-|w|^2\) and \(2a\Re w\), both positive. This verifies the argument branch, zero limit on the open diameter and \(\pi/2\) on the open semicircle. Corner treatment is as above. On the exposed arc, \(2\Re v=R^2-1-|v|^2\) implies \(|v|^2<.751d^2\) and \(2\Re w=d^2-|v|^2+d^4/64\). For the denominator, \(|w|\le|v|+3d^2/8\) gives \(a^2-|w|^2>d^2-|v|^2-3d^3\). Write \(u=d^2-|v|^2>.249d^2\). Then \((u+d^4/64)/(u-3d^3)<1.001\), checked at the lower endpoint. This proves \(H<.64d\).

**Lines 58–76.** The final exponent is \(.015+43(.64)/16=1.735\) in units of \(n_*\). The smaller log charges fit \(e^{.01n_*}\), so the sum fits \(e^{1.74 n_*}\), leaving slack for the comparison arguments. With \(sK_2>1.99n_*\), the squared tail exponent before polynomial factors is below \(3.5-2(1.99)=-.48\), allowing \(-.4\) even with the two-index shift. For the smaller monomial comparison \(j\delta\le n_*/4\) and \(jd\le32Y\), giving the announced bounds. These perturbations preserve the declared \(1.75\) estimate. They need not preserve the smaller intermediate proof estimates.


## 6. Theorem 310 and the Fourier variant

Use [Information129.tex](../paper/Information129.tex). This is a deterministic lower bound at the transcript of the physical germ. The competing inputs share the head, analytic continuation, logarithmic multipliers and **stated** bounds, including \(6n_*\) and \(200Y\) for the directional and local analytic exponents. The auxiliary \(.01 n_*\) and \(43Y\) estimates hold for the true input. Requiring all competitors to satisfy the same auxiliary estimates would narrow the class and invalidate the stated slack argument.

**Lines 4–28.** The signed head ends at physical order 272, hence Taylor order 271. The first missing test is \(k=272\). The count is over real scalars. A complex reading with two free components therefore imposes two constraints. Arbitrary known offsets disappear on subtraction. Only the reported cost of the transcript on the true germ is used. The lower bound concerns a successful positive certificate, so it is conditional on success. A procedure that finds a failure and stops is outside this conclusion.

**Lines 30–40.** All counts are integral since \(d=2^{-78}\), \(T=2^{159}n_*\) and \(M=7dT-4d^2T\). The threshold satisfies
\[
 sN\ge(1-\delta/2)(7/4+d)n_*>(1.75+.99d)n_* .
\]
The log of \(N\) is below \(.01d n_*\), for example by \(\log n_*<\sqrt{n_*}\) and \(n_*>2^{4096}\). Thus \(k e^{-sk}\) decreases from \(N\) onwards, giving the indicated exponentially small loss. The jump contributes positively, and the reserve exceeds one. For \(272\le k<N\) testing raw Taylor signs with the prescribed orientation is equivalent to testing the comparison because the subtractions are fixed. This exact decision includes equality as failure.

**Lines 45–57.** There are \(L-271\) independent real coefficients. The two orders of vanishing together impose at most \(2M\) constraints, regardless of their linear dependence on the measurements. Restrict each of the \(q\) functionals selected along the true transcript to this space, taking its linear part. The common kernel has dimension at least \(L-271-2M-q>0\). For affine observations specified only on the admissible inputs, the same argument uses a small real neighborhood of zero perturbation in this finite dimensional space, available by slack. Normalization by the largest *weighted coefficient* gives \(B R^{-j}\) at some index \(j\). One overall sign lowers the \(j\)-th comparison by exactly \(jBR^{-j}/b\).

**Lines 58–65.** In these units the contribution from the true outer trace is at most \(e^{1.74 n_*}\). For the rest use \(R_{j-1}<24\), \(0\le J_j<1\), \(sL\le(1.75-d)n_*\) and \(\log(25b)<d n_*/4\). The combined bound divided by \(B\) is at most
\[
 e^{-(.01-d/2)n_*}+e^{-d n_*/4}<1.
\]
The perturbation therefore forces a *strict* failure even if the original comparison was very close to equality. A sign choice that merely changes the normalized residual without paying the reserve would be insufficient.

**Lines 67–84.** On the outer disk at most \(L+1\) terms of modulus at most \(B\) appear. The true angular bound with exponent \(1.74\) and the inequality \(\log(2(L+1))<d n_*/2\) give the needed room, with still more in the directional bound. For the endpoint estimates expand around \(+1\) and \(-1\) separately. Each degree \(i\ge M\) costs at most \((L+1)B(Ld)^i/i!\) throughout the disk by \(\binom ji\le L^i/i!\). Ratios after the first term are below \(1/4\), and \(M!\ge(M/e)^M\) gives \(2(L+1)B(e/4)^M<1\). There is ample slack since \(M>100n_*\). The changes to the analytic terms introduce no jump or change to the reserve. The first observation is unchanged. Conditional on the first \(i\) agreeing, determinism selects the same next functional or stopping action, proving transcript agreement by induction. No continuity of an adaptive choice is assumed. Finally the difference of the counts in the strict comparison is exactly
\[
 (L-271-2M)-(1-10d)(N-272)
 =1+(1.5T-2720)d+18Td^2>0 .
\]

**Lines 89–128.** \(Z\) uses the primitive normalized by \(b\) and multiplied by the radial derivative \(z\partial_z\). For \(k<N\), discrete orthogonality of the exact analytic series gives only the forward aliases \(k+\ell N\), weighted by \(r^{\ell N}=e^{-\ell}\) after rescaling. The noise contributes at most \(r^{-k}\epsilon<e\epsilon\) for positive \(\epsilon\), by the complex RMS on the full grid. Paired readings must count twice, with both coordinates charged. A componentwise error bound by itself would need conversion to this norm. For a high frequency \(h\), extending the upper majorant to the whole positive axis gives
\[
 h\int_0^\infty u^{11}(1+u)^{-h-1}\,du
 =\frac{11!}{(h-1)\cdots(h-11)} .
\]
Multiplication by \(10^{30}/(11b)\) leaves the stated \(10^{31}h^{-11}\) bound even using every factor \(\ge h/2\). The outer loss uses Section 835, and \(\sum_{\ell\ge1}e^{-\ell}<1\). The conclusion requires comparison with a strict margin after accounting for every error source.

## 7. Additional quantitative comparison for the adverse energy

The proof is in [Info130.tex](../paper/Info130.tex), Sections 846–849, label `informationEnergy130`. It applies to the same class as 310. The new statement estimates the largest possible adverse cost inside a transcript, as well as the cost of changes relative to the true input. The adverse cost is one-sided, so subtract the observations **before** applying the difference and negative part. In particular \(F'\) need not be the difference between any two scalar energies.

**Lines 4–42.** Both versions of \(z\) give the same perturbation because the cut \(kJ_k\) is fixed. In Section 820, \(m=k-1\), so the coefficient becomes \(\rho_k=(k-21)/(k+3)\) and
\[
 (1-\rho_k^2)^{-1}=\frac{(k+3)^2}{48(k-9)}<k.
\]
The energy sums both parities. The head supplies \(k=250,251\) as the starting values for the separate iterations. It is harmless to include the remaining known differences starting at 252. The angular part gives finite energy by Bessel and exponential damping. The cut term is \(O(k^{-11})\) by Section 837, hence has finite energy as well. The comparison constants are stated for the fixed radius. The upper constant is uniformly bounded in \(K\ge272\) by its value at 272 for this radius, but grows as \(s\) goes to zero.

**Lines 47–60.** With the first \(q\) unknown coefficients measured, \(v_j=0\) below \(K=272+q\). A single \(v_j^2\) occurs at \(j\) and \(j+2\), costing at most \(2j+2(j+2)\le6j\). The differences of the outer coefficients have square sum at most \(4B^2/b^2\). For \(t=j-K\ge0\), \((K+t)e^{-2st/3}\le K+3/(2s)\). Cubing and taking the supremum gives exactly the constant \(24(1+3/(2sK))^3\). The argument for \(F\) uses \((u+v)_-\le u_-+v_-\). It does not require symmetry of the debit.

**Lines 62–82.** Normalize the polynomial by its maximum modulus on \(|x|=R\). This controls the whole perturbation uniformly there. A factor \(K\) lost at this stage would change the power in the estimate. There are \(q+1\) coefficients even at \(q=0\), and at most \(q\) linear conditions. No endpoint conditions are needed in this shorter range. For \(|x|>R\) the reversed polynomial gives \(|p(x)|\le(B/2)(|x|/R)^K\). Thus \(Kd\le199Y\), \(1.75n_*<Y\) give simultaneous feasibility of both signs. The two angular estimates add to at most \(B\), since the true one is at most \(B_0<B/2\). Both choices reproduce all adaptive observations by the preceding transcript argument. At any maximum point on \(|x|=R\) the triangle inequality gives \(B/2\le b\sum R^j|v_j|/j\).

**Lines 88–112.** The full cost is tested with \(a=z(f)\), and the cost of changes with \(a=0\). For \(k\le K+2\), \(s k<1.56 n_*\) follows from \(\delta K\le199n_*/128\). Thus \(bR^k<B_0\). The base term is bounded in weighted units by \(2kB_0/b\) after allowing \(J_k<1\). The two required positive starts are the rows labelled **angular 249** and **angular 250** in [readout129.log](../computations/readout129.log), on lines 48 and 60. They exceed .63 also after removal of the cut. For either sign of the change, the forward iteration of Section 820 gives \((a_j\pm v_j)_-\le\sqrt U\). Taking the adverse sign separately at each index yields \(|v_j|\le|a_j|+\sqrt U\). For \(t=hK\), \(\log K\le112+t\) follows from \(1/h<2^{160}\). In the low sum \(R^{-K/2}\le e^{-t/2}\). The two maxima of \(t^{3/2}e^{-t/2}\) and \(t^{5/2}e^{-t/2}\) occur at 3 and 5, giving the 1000 allowance.

**Lines 114–142.** Solve each parity backward independently with terminal zeros at \(K+1,K+2\). For \(j\ge272\) in the support,
\[
 v_j=-\sum_{\ell=j+2,j+4,\ldots\le K+2}
       \Delta_\ell v\prod_{i=j+2,j+4,\ldots,\ell}\rho_i^{-1}.
\]
For \(i\ge274\), \(\log(1+24/(i-21))\le27/i\). The step-two right endpoint sum is bounded by half the corresponding integral, proving the power \(14\). On \(j>K/2\), \((\ell/j)^{15}\le(2+4/K)^{15}<2^{16}\). Summing backwards with ratio \(R^{-1}\) gives \(D=2^{16}/h\). If the low sum is empty, including \(K=272\), these estimates still hold. For \(K=272\) the only relevant difference in backward recovery is at 274. Omitting the last two differences could have hidden the entire perturbation. For \(e_\ell=\max_\pm(\Delta_\ell(a\pm v))_-\), the two tests give \(e_\ell\ge|\Delta_\ell v|-\Delta_\ell a\), and the weighted squared maximum costs at most the sum of the two full tests, \(2U\).

**Lines 143–169.** The base contribution uses \(2(1+R^2)<5\) in \(R^\ell|\Delta_\ell a|\), and at most \(K\) indices. Weighted Cauchy–Schwarz gives the geometric cost
\[
 \sum_{\ell>K/2}^{K+2} R^{2\ell}(1-\rho_\ell^2)/\ell^2
 \le 384 K^{-3}R^{2(K+2)}/h .
\]
Indeed the single factor is below \(48/\ell^3\), and \(1-R^{-2}\ge h\). With \(R^2<4\), \(2^{16}\sqrt{768}R^2<2^{23}\). Adding the low cost leaves \(2^{24}\). The base charge \((2+5D)K B_0<B/4\) follows by taking logs, since \(D<2^{176}\), \(K<2^{160}n_*\) and \(\log n_*<.001n_*\). Squaring the remaining \(B/4\) comparison gives \(2^{-52} h^3 K^3 B^2 R^{-2K}/b^2\). Including the physical input itself gives the additional lower bound for \(F\).

The adverse energy can therefore vary enormously under the listed bounds and linear measurements, even at the transcript of the actual solution. This gives no estimate from below of the physical energy beyond the measured head. The stationary equations may exclude all the constructed perturbations. Any proof exploiting them must establish a further constraint on the physical sequence or compute the missing signs directly.

