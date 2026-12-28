# Independent check of the sign test and normalized rim bounds

Line references below are to the preserved edition 112 files. I distinguish the sufficient test taken in isolation from its application to the physical analytic germs. A missing hypothesis in the former is real. The application supplies the needed extension. I also obtain a smaller explicit upper bound, still far too large to locate the first permanent sign.

## 1. Theorem 137 needs the full slit hypotheses

If “local log multipliers” refers only to the germs at the two branch points, with the multipliers themselves continued along the slits, the standalone assertion fails. In the normalized disk take
\[
 \delta=1,\quad K=1,\quad L=2,\qquad
 f(x)=-\log(1-x)+2\log(1+x)+\frac{1}{1.001-x}.
\]
Both local logarithmic multipliers are constant. The function is holomorphic in the open disk of radius two with the two outward real slits removed. After subtraction the outer bound is \(M_o=2<\exp(1)\), since \(2-1.001=.999\). Set \(P_\pm=T=D=0,\ w=1\). Both tests pass at \(N=101,\ k_0=100\), since \(4<99,\ 25>1,\ 64<100\). Yet
\[
 a_{100}=(1.001)^{-101}-1/100>0,
\]
using \((1-1/1001)^{101}\ge1-101/1001\). The required sign there is negative. The missing contour contribution is the pole on the removed segment. The counterexample can be read as a real coefficient sequence by taking \(B_{k+1}=a_k k!/A^k\) for any \(A>0\).

For a clean sufficient version assume that on neighborhoods of the **whole closed segments** from \(1\) to \(1+\delta\) and \(-1\) to \(-1-\delta\) there are single-valued holomorphic analytic parts and multipliers, and that their stated representations with the chosen outward log branches agree with the analytic function on both sides. Require extension to the outer arcs, or an equivalent contour limiting bound. In this form shrinking the endpoint circles is justified, and the jump divided by \(2\pi i\) is the multiplier minus its endpoint constant, up to sign. There are no additional excisions on the slit. The remaining estimates in §541 follow. In the physical application the log decompositions hold on radius \(2d\) in the normalized variable, while \(\delta=d^2/8<d\). The circle away from these disks is strictly inside the continuation rectangle. Thus the example does not attack Theorem 138.

## 2. Common domains and division in Rim112

**Lines 19–38, 61–78.** Use \(R=\mathcal P^{10000}\). With total cost at most \(l+5,\ l\ge10R+100\), the original obstacle diameter bound is
\[
 B=2R+\tfrac54(l+5)<1.45l.
\]
To make the phrase “enlarged obstacle” in §543 unambiguous, take the escape collar \(B/8\) in this estimate. Its enlarged diameter is \(5B/4<1.82l\). The original formula \(\kappa B/(8\pi)\) in Geometry110 with \(2\pi-\kappa=1\) combined with the crude \(B\) bound alone would only give \(2.06l\). The smaller collar suffices. It retains clearance \(B/800>B/1000\) after mapping, using the lower Lipschitz constant \(1/100\). The original domain and the terms evaluated remain unchanged. On the enlarged body the scaled diameter for \(|h|\le1/(4l)\) is below \(1/2\). The difference quotient is \(e^{hw_2} Q(h(w_1-w_2))\) with \(Q(z)=(e^z-1)/z\). Its modulus lies between \(1/100\) and \(100\) by the hyperbolic sine formula. The image lies in \(|u|<4l\), so \(|s|\le1/(3\sqrt l)\) is safe.

The first-contact estimate uses \(|u|\ge R/100\) and \(|h|(l+5)<1/2\). With \(|\sigma|\le3\) the pulled-back nonlinear term costs less than \(10^5/R\) per unit length, below \(1/800\). A primitive without its factor \(V\) costs at most \(10^{15}/\sqrt R\) by integrating \(1/(2|u|^{3/2})\) over the normal, collar arc and radial pieces of Geometry110. On the two rays the initial half uses the real projection and the remainder uses \(\sinh(\pi t\sin\theta)\). The weight margin is \(\pi\sin(\pi/3)-1>1\). Small-height caps must be estimated from the unclosed integrals for \(T<1\), exactly as in Trees110. The bound \(10^4\) on the weighted cap cost applies to \(T\ge1\). A uniform cap-kernel bound as \(T\downarrow0\) would be false. The factor for a fast edge is \(r_0 e<.09\). With \(M_*=\mathcal P^{-30}\) the source sum and denominator in Trees110 (4) are strictly inside the margins in Rim112 line 67. For a product exceeding the budget, apply the separate child estimates at the common shifted site. A single enlarged tree for that product need not be admissible.

**Lines 40–56.** The integral of the odd integrand \(g_+/V\) with sign-reversed lower limit has equal values at the two roots. All other slow terms and the fast terms vanish as stated. The analytic residual vanishes on \(s=0\) and \(h=-s^2\) inside the domain. Successive analytic division is justified even at their intersection because after division by \(s\) the second vanishing extends by continuity. There is no need for both roots to lie inside the small \(s\) disk for every mesh value. On the specified torus
\[
 |V|\ge\frac{(1/5)(1/8-1/25)}{2(1+3/(25l))}\,l^{-3/2}
       >l^{-3/2}/200.
\]
Cauchy on the larger graph disk gives the derivative bound \(10 C_T\sqrt l\). The time-axis reparametrization costs \(1+O(C_T/l)\) in its derivative, and the induced transverse adjustment has two factors of \(V\). The polynomial losses multiplied by \(e^{-l}\) are absorbed by \(e^{-l/2}\). The strict margin in the fast row allows \(1/2\).

**Lines 82–97.** At the fixed seed or on the entire corridor one must use the preimage test, since the small \(s\) disks shrink with the tree cost. For \(|hY|\le4.8\) the lower bound on \(|Q(-hY)|\) follows already from \(e^{-5/2}\sin(5/2)/(5/2)>1/100\). The nonzero logarithm is continued locally. The true preimage \(w=Y+\sigma\log U/(1+h\sigma)\) is to the right of \(R\), whereas the negative obstacle is to the left of this line and \(|h(w-w_0)|\le5+2c<2\pi\). This test must hold for every cost up to \(m+5\), including the unit shifts in the contour and their homotopy. The undivided residual suffices on the finite corridor. On the half-period and exterior tails the divided residual is needed, with the common time assigned at both cycle points. Summable variation and the derivative of the mean within \(1/2\) of one give the factor four in the shooting estimate.

## 3. The two scales, signs and final normalization

**Lines 102–117.** For \(|Z|\le2y\), the lower quotient bound follows from \(e^{-1}\sin(1)>1/5\), allowing the tiny enlargement from \(a/h\). When \(|Z|>2y\) the imaginary height limit \(y+2\pi p y+20\) gives \(|\Re Z|>1.7y\). On the infinite sides the modulus gap of the exponential is at least \(p/4\), and in the finite left strip one uses the phase interval in line 107 instead. In the slab \(4.6\le\Re Y/y\le4.8\), the sine is bounded away from zero in modulus by .99, allowing the \(p\)-dependent phase shift. The cost-\(m\) graph condition follows from \(2\sqrt c=1/32<1/10\). For cost \(j\), the stronger claimed condition is \(100\sqrt{\alpha/p}=100/32768<1/100\). The test in budget112.py explicitly checks the weaker disk condition \(100^2\alpha/p<1/100\), which also suffices. On the short observation strip there are more than \(.03y\) further steps within the slab. The bottom and side errors are paid from the higher cost, giving the necessary exponent \(c/4>Ap\).

**Lines 121–145.** On the central mesh disk fix the translated sites before varying the mesh. The signs of the three first harmonics in the order of the table are \(-\chi,\chi,\chi\). Subtracting \(2\pi i/h\) changes \(e^{-hY/2}\) by a minus sign, whereas subtracting \(Q'\) in the direct \(u\) equation preserves its upper branch. Choosing one even integer over a full two-unit observation interval keeps the sign consistent. A change of \(n\) moves each end and changes \(j\) by at most one. The outgoing transverse component needs its own \(n/3\)-step damping before changing the endpoint, even though time products are bounded. The first harmonic comparison rate is much smaller than \(Ap\). It cannot be charged as an absolute error in the final scalar.

**Lines 150–179.** The cotangent kernel has opposite signs on the two lines, canceled by the reversed orientation. At the middle height the projected errors are \(v\Delta\), and a separate integration of the bottom estimate gives the stronger mean allowance \(100(1+y)\epsilon\) for \(S\). Multiplication gives \(S_1'D_1=-i\pi L_nU_n E\). The zero mean of the full connection thus gives the opposite sign for the mean of the finite right time. Products of a remainder with a first harmonic or the small mean acquire another factor \(v\). At bounded heights the factor is \(v^2\) directly. The positive ray has the negative character from the removed period. Dividing by \(q^2=e^{-Apy}\) is now valid, with rates bounded below by \(\min(2^{-78},Ap/2,c/4-Ap)>2^{-82}\). No assertion of uniformity in shrinking tilt is needed.

**Lines 183–215.** Translate the actual data by the actual time, then compare the transverse components. The autonomous map transports both to the common seed with cost at most two plus the summed graph residual. At the translated position evaluate both stationary equations at the actual current center. The residual error for the second equation uses the partial derivative at fixed delayed data. Using the two-variable inverse in Local112 avoids a derivative of the unknown time shift. The gauge contributes \(D/2\) because its position term is \(-h\Omega/2\). The difference from replacing the phase by the cost-\(n\) phase has a further factor of \(q^2\) before normalization. All exponential margins survive the integer choices at either end of an annulus.

## 4. A smaller symbolic witness

Keep \(\mathcal P,R_s,S,c,p,r,\alpha,\nu\) as in edition 112. The same estimates prove the following substitution, with all uses of \(\mathcal M,Y,d,e_0,\delta\) in the corresponding bounds changed consistently.
\[
 M=2^{S^2},\qquad Y=M^{45},\qquad d=2^{-116},\quad
 e_0=d^2/4=2^{-234},\qquad\delta=d^2/8=2^{-235}.
\]
Then the index
\[
                      N=1+2^{245}Y
\]
suffices. The bound is conditional on the same underlying analytic constructions as Theorem 138. No first-order optimality is claimed.

1. In Local112, \(100(10S+100)\log_2(2\mathcal P)<2000S\mathcal P<S^2\), so \(Q_*^{100}<M\). Also \(H=R_s=S^{1/3}\), and \(e^{10\pi(H+20)+40A}<M\). The seed derivative sum with first cutoff \(l_0=\lceil10R_s+100+S^2\rceil\) is \(<M\). The seed error estimate on \(|h|\le2c/l,\ l\ge M^{40}\) still costs at most \(2C_Te^{-l}+2c M^2/l\). The stationary neighborhood thus has ample room.

2. At \(y\ge Y\), \(m\ge2^{-12}y-1,\ n\ge2^{-18}y-1,\ j\ge2^{-72}y-2\), so all are \(>M^{40}\). The earlier analytic approximants down to \(n=M^{40}\) use \(j=\lfloor2^{-54}n\rfloor\), possibly below \(M^{40}\). Only the central graph at cost \(j\) is needed there. Its cutoff requirement is \(10R_s+100\), and \(j>M^{39}\) suffices. The stationary solve in that comparison uses \(n\), never \(j\). For \(x\ge M^{39}\), \(100\log M+20\log(1+x)\le43\sqrt x<2^{-100}x\), so polynomial prefactors still fit. In particular all three relative rates and the increment rate retain their original lower margins. For the physical annuli \(cY,rY\) are integers.

3. In the compact arc proof use \(\cos\theta=e_0/1000,\ \eta=\tau_s=e_0/10000,\ \lambda=\pi(1-e_0/8)\) and the corresponding \(\beta=(1-e_0/2)/(2\pi(1+\delta))\). The projection margin is at least \(e_0/(2(1+\delta))-4e_0/10000-e_0/100>e_0/4\). The ray margin exceeds \(e_0/4\) since \(\sin\theta> .99\) and \(\gamma=1.1\). The unary factor is still \(<3/4\). The same bounds \(2^{-450},2^{35},2^{1500}\) on the lower and upper Lipschitz constants and primitive cost apply because the separation and collar fractions have increased, and \(|hw|\le21\) remains valid. The first-contact inequality also improves. The common base and \(C_0=S^3\) remain unchanged. Keep the directional comparison index \(J=S^{12}\) of Onset112 Part 6. Its two error terms are \(<1/(8M)\) each since \(\lambda>3,\ J=S^{12}\) and \(56\mathcal P(J+C_0)<M\) while \(m\ge M^4\). The same proof also works with \(J=S^3\). Thus the off-axis bound is \(\exp(M^5)\).

4. The strictest test for \(\tau=2Ad\) is \(6\tau<\nu r\). Indeed \(6\cdot40<256\), hence \(6\tau<2^{-108}\). Both other endpoint tests have greater slack. Use the late-start bound \(\exp(3\tau Y)\) for the initial entire coefficient, and the decay of the subsequent terms as in Onset112 Part 7. The outer bound is still at most \(\exp(201Y)\) because \(M^5<Y\). Only the logarithmic multiplier can be telescoped back to \(j_\dagger=M^{40}<rY\). Since \(\tau/b_0<\nu/2\), the same derivative constants \(T=M^{45}\), \(D=2^{13}A M^{40}\) apply. The off-axis comparison index \(J\), the endpoint analytic index \(j_\dagger\), and the central graph cost \(j\) are distinct.

5. For \(k_0=2^{245}Y\) one has \(k_0\delta/4=256Y>201Y\) and \(4D<k_0\). Also \(32T+64/\delta^2=32Y+2^{476}<33Y<k_0(L-K)\) since \(Y>2^{476}\) and \(L-K>4503000000\). The repaired sign test applies on both entire closed slits. This proves the stated substitution.

The extra pole in Part 1 also shows why a smaller witness cannot be inferred solely by sharpening the two leading constants. Even if the log multipliers were known exactly, early poles of the remaining analytic term along a removed slit would have to be excluded or counted. The physical construction excludes these locally but gives no useful moderate cutoff for the preceding range.

