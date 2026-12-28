# Theorems 236–237 and a smaller analytic starting index

[Original proof](../paper/Distant124.tex) · [Previous supplement](Distant124.md) · [Scale argument](ScaleCheck114.md) · [Independent scalar checks](../computations/remote125.py) · [Output](../computations/remote125.log)

Theorems 236–237 survive this audit, subject to the inherited analytic, critical and branch identifications. A minor point in transferring a graph error to a physical state deserves clarification below. Parts 2–5 give a further quantitative proof. The main improvements are a stationary comparison that separates the final two-equation solve from the long chain, a new analytic start \(S^9\), and an angular contour starting at \(S^{12}\) in place of \(S^{45000}\). The explicit limits remain extremely large.

Use \(P=2^{2^{10^8}},\ H=P^{10000},\ S=H^3,\ M=S^{1000},\ A=2\pi^2\). As before
\[
 c=2^{-12},\quad r=2^{-18},\quad p=2^{-24},\quad
 \alpha=2^{-54},\quad \nu=2^{-90},\quad
 d=2^{-116},\quad\delta=2^{-235},\quad b_0=c/2.
\]
The \(b_0\) here is a Cauchy radius parameter. The normalization in Section 683 uses \(b=L-K\).

## 1. Line review of Distant124

**Lines 4–39.** The distance down a slit is in \(x=t/A\). For \(f(x)=B_\epsilon(Ax)\) we have \([x^k] f=A^k B_{k+1}/k!\). The endpoint multipliers of the two logs use \(f\) before taking a derivative. A coefficient of index \(n\) thus tests \(k=n-1\). The assumptions include the exact chart identities of [Chart110](Chart110.md), the small-disk bounds and regular inverses of [Local112](Local112.md), the signed-tree estimates of [Rim112](Rim112.md), [the critical connection](Horn109.md) and identification with the physical germ. The bound uses only the short cuts, with local representations covering both full segments. Ignoring the cost of the entire parts of the moments, moving the true jump integral to an earlier lower limit, or controlling only the endpoint values would each invalidate the conclusion.

**Lines 44–62.** The critical polynomial and its fixed fast vector are in physical state coordinates. The normalized fast variable used outside the central block includes a generator factor. At \(|\Im w|>29\), \(|d_l|<.001\), the lower bound \(r_l\le|u|\) follows from invariance of the half-plane in the log contraction and \(2(\log |u|+\pi)+.01<|u|/2\) at \(|u|\ge26\). On the near-real track \(\Re u\ge50\) suffices. The current argument is \(t_l(d_{l+1})\), and the delayed state is evaluated at the same delay with opposite character. Multiplying the constant mesh error by the critical inverse costs three. The linear delayed fast column costs \(1/6\). At radius \(10^{-13}\) the variation of the derivative due to the mesh fits the difference between the bounds .01 and .02. For \(E,B\ge0\),
\[
 3E+B/6+.02\max(B,4E+B/4)\le4E+B/4 .
\]
The factors \((1+1/52)^{3/2}<1.04\) transfer adjacent weights. With at most 106 central sites and two monotone tails, the weighted sum of the free errors is below \(10^{-20}\). The mesh sum is also below \(10^{-20}\). The incoming fast datum is external to the solved sum, giving
\[
   \sum_{\text{solved }l}r_l^{3/2} A_l
      \le (8\cdot10^{-20}+.26\cdot10^{-19})/.74<1.44\cdot10^{-19}.
\]
The time estimate is obtained on each inverse segment using \(100r_l^{3/2}\), including the large negative sites. At \(-S\) a small weighted sum alone does not prove \(S^{-25}\). Use the last negative half with \(r_l\ge S/5\), mesh at most \(S^{-100}\), and geometric ratio \(1/4\) as in [ScaleCheck114, Part 2.1](ScaleCheck114.md).

**Lines 64–77.** The derivative inverse is \(L^{-1}\mathcal C'(f)\), directly from [Horn109, equation (1)](Horn109.md). The radius \(10^{-24}\) is in the argument and fast coefficient. The polynomial norm .6 on .27 gives second derivative below 1000 on .21 by Cauchy, so multiplication by \(10^8\) still gives a contraction there. A small state error must be converted to a small argument first and then to time. Both are uniform at \(S\) with the stated \(S^{-10}\) input. The finite bridge has the prescribed critical value by induction using invertibility of the mean current derivative on the state balls in Horn109, Part 4. The position variable at the fold is varied while the derivative in the center holds the delayed data fixed. Keep \(2Q,2Q^2\) and the data radius \(Q^{-20}\). Using the coarser \(Q^{40}\) in the old calculation would overspend the new budget. Part 2 below separates the losses more closely.

**Lines 82–103.** Continue the first log from the selected half-plane before taking the local ratio. The enlarged disk in the mesh is used only for the charts evaluated at the two matching sites. The two degree-60 prefixes really do coincide at zero mesh by Chart110. On the long central block the argument inverse and the normalized inverse at the exit act on different variables. At \(-S\) the full outgoing delay can exceed the normalized chart radius by many orders. Freeze it in the base grid for the outgoing portion. The normalized inverse acts on the remaining small difference divided by \(V\) at that shifted site. On the high lines the physical states are small by \(H\gg P^4\). Equality follows by a stepwise mean-current inverse. To identify the time as well as the state, convert the original output to the critical coordinates, use injectivity in the argument disk and recover the same local log, as detailed in Part 3. This puts the shift in the small translation disk on the high lines. Applying the translation identity with a mere .001 bound on the shift would be unsupported.

**Lines 105–117.** The shift by two preserves the character. The incoming overlap is \(+n\), the outgoing overlap \(-n+2\). The reindexed construction must be identified on the high lines before moving them. The lines are interior to the larger open strips, permitting the identity theorem. Cauchy on the **total** time, for a fixed common spatial interval with variable incoming pair, handles variation of the frozen shift. The two extra outgoing steps separately need the \(n/3\)-step damping of the fast discrepancy. The vertical defect multiplies \(e^{\pi H}\), while the shifted horizontal part costs \(e^{30\pi}\). The resulting finite first harmonic estimate need not hold if vertical sides are omitted.

**Lines 121–142.** The middle-line argument uses a separate small bound on the short left mean. A pointwise bound at the first Fourier scale would be insufficient after division by the product scale. Keep the leading derivative product of the holomorphic first harmonics with the sign in [Rim112, Part 7](Rim112.md). Every remaining height factor \(e^{O(H)}\) multiplies a decaying error. The analytical start \(M^4\) is used only in the logarithmic multiplier. The smaller central graph index exceeds \(M^3\) there. For the seed estimate it is helpful to distinguish correction and physical units. The bound \(2P^{100}e^{-n}\) is immediate in correction coordinates. If only the generic correction bound is used, allow \(10P^2\) additionally for the physical state by Cauchy on the chart, hence \(P^{104}e^{-n}\) there. Alternatively the actual weighted graph bound \(P^{-30}\) in Rim112, Part 3, gives the smaller cost directly for truncation tails. Either allowance leaves the same result. The direct state calculation of Part 2 avoids the distinction.

**Lines 144–158.** The moment formula of [Onset112, Part 2](Onset112.md) cancels \(Y_j^{-k}Y_j^k\) exactly in the log coefficient. Across the finite change of the initial index telescope the Taylor coefficients degree by degree. The resulting double sum is absolutely convergent on \(|v|\le\delta+M^{-5}\) since \(2^{13}A |v|<\nu/2\). The entire terms retain the lower limits and the exponential cost on the initial circle. The Cauchy circles cover every point \(0\le u\le\delta\), and \(e^{D M^{-5}}<2\). This gives the stated Taylor remainder, including at both endpoints.

**Lines 164–187.** In the difference the lower index of the scaled Borel coefficient is \(k=m-1\). At \(m=2^{245}M^{45}\), the bound \(k\delta/4>255M^{45}\) still holds, while equality with \(256M^{45}\) would be false at this lower index. On the outer arcs the added log polynomials cost at most \(24\cdot200\cdot3^{12} M^{65}<M^{66}\). With the residual \(e^{202M^{45}}\), use \(\log(1+\delta)\ge\delta/2\) and \(14\sqrt{k}<k\delta/4\) for the bound \(k^{-14}\). On both cuts combine the \(e^{Du}\) inside the error with the kernel decay before integration. Each contributes one copy of the order-thirteen remainder since the \(2\pi i\) of the jump cancels the contour denominator.

**Lines 188–205.** The parity sign multiplying the Borel coefficient is \((-1)^{l+2}\) with \(k=l+1\). The scaling \(k(l)_{11}/(bF)\) costs at most \(k^{12}\). The first eleven log terms refer to degrees zero through ten. Since \((l)_{12}=(l)_{11}(l-11)\), the next two terms are exactly constant and reciprocal on a parity. The geometric correction costs less than \(l^{-2}\) for \(l\ge1024\) by the displayed factorial estimate in [Distant124](Distant124.md). The two remainders cost at most \(1+4\) units of \(M^{71}/m^2\) for \(m\ge26\), and the reciprocal costs at most eight. The sum \(13M^{71}<M^{72}\) proves both conclusions of 237. To deduce a sign statement from a finite set of steps one also needs the initial physical signs and the positive margins in the prefix test.

## 2. Lowering the seed comparison to \(S^9\)

Retain the same analytic inputs and critical branch as Theorem 236. The following estimates apply to the same finite approximants even at the earlier starting index. Keep the factor \(M=S^{1000}\) in polynomial error allowances. No comparison uses \(S^{12}>M\), which would be false. Use
\[
 n_* = S^9,\qquad Y_* = S^{12},\qquad D_*^{\rm rate}=2^{13}A S^9,\qquad K_*=2^{245}Y_* .
\]
Below \(D\) denotes this rate, distinct from the residual function in Section 566. We prove that for either logarithmic factor \(\Lambda(v)\) of \(f\) centered at \(\pm1\), with \(x=\pm(1+v)\),
\[
 |\Lambda(v)|\le e^{350+D|v|}\qquad (|v|\le2\delta).
\]
The original physical sign holds from \(1+K_*\). The analytic statement uses the earlier physical comparison and can also be proved without changing the original physical start. The angular and jump estimates with \(Y_*\) are needed for the improved sign bound.

### A larger data disk on the central and real corridors

For \(|h|\le S^{-4}\) on the central interval use precisely the critical coordinates and weights in [ScaleCheck114, Part 2.1](ScaleCheck114.md). The rate variation \(2P^2|h|\) is within the \(1/8\) local rate disk. Thus the change of the residual on the .01 disk costs at most \(P^{10}|h|\), and the preconditioned nonlinear derivative at \(10^{-13}\) changes by at most \(10^5P^{10}|h|<.01\). The weighted mesh sum is at most \(10S^3P^{10}S^{-4}<10^{-20}\). This proves exactly the same induction and total drift as in Part 1. For later use, if \(|h|\le S^{-9}\), the exit estimate from the last negative half is now
\[
 4^{-S/2}+\frac{16}{3}\left(4\cdot10^{-25}(125/S)^{30}
                         +P^{10}S^{-9}\right)<S^{-8}.
\]
This is sufficient for the new exit inversion. It does not assert the previous \(S^{-25}\) on the larger disk.

On the real-centered track, take data consisting of the seed state function on the fixed spatial disk \(|w-\omega|\le2^{-24}\) and the mesh. Use the maximum of the uniform and absolute norms. At \(+S\) the critical seed differs from the polynomial by less than \(S^{-18}\). Thus on data radius \(S^{-4}\) the argument and physical fast corrections cost at most \(4\cdot10^8 S^{-4}\). Time and weighted fast corrections then cost at most \(4\cdot10^{10}S^{-5/2}\) each, fitting the incoming bounds \(10^{-4},10^{-19}\). The map to site 100 has norm below two. Its Lipschitz constant on the half disk is at most \(10S^4\) by Cauchy on lines. At the critical data this is the required physical solution by the current-state uniqueness in Part 1.

Restrict the input to radius \(S^{-5}\). The last at most 100 steps before the fold cost at most \((2P)^{101}\), including mesh variations. The delayed functions for the two final equations therefore have Lipschitz cost less than \(S^{4.01}\), since \(10(2P)^{101}<S^{.01}\). Every intermediate perturbation is below \(S^{-.99}<1/P\). Keep the original spatial disk until taking fixed Cauchy losses at the fold.

### The final two equations

Apply [Local112, Part 3](Local112.md) to the delayed functions themselves. The data size now includes their variation, **already** charged through \(S^{4.01}\), and the mesh. On disks of size \(P^{-300}\) in these data and the two unknowns, a cost \(Q=P^{300}=S^{.01}\) suffices for the residual pair, its first two derivatives in the unknowns, the Lipschitz constants in the data of the pair and first derivative, and the central inverse. Indeed the bounds \(2^{300}\) for the delayed data and \(2^{220}\) for the inverse are those of Local112. Dependence on the mesh through the rate costs at most \(2P^2\) per first variation. Spatial Cauchy losses on quarter disks of the fixed \(2^{-24}\) radius are included there. Even an extra \(2^{300}P^{10}\) factor stays inside \(Q\). These estimates use the two equations before elimination and their critical inverse, so the incoming chain's Lipschitz factor is absent from \(Q\).

For seed radius \(S^{-5}\) the delayed data lie inside \(S^{-.99}<Q^{-20}\). On unknown radius \(Q^{-10}\) the Newton map frozen at the critical inverse has derivative at most \(Q^2(Q^{-10}+Q^{-20})<1/2\) and displacement at zero at most \(Q^{-18}\). Thus the output displacement is at most \(2Q^{-18}\), residual inverse cost at most \(2Q\), and delayed-data cost at most \(2Q^2\). Keep the center as an unknown when comparing residuals. The chain, position and gauge together cost less than \(S^5\) for variations of the initial seed and mesh on this radius. In fact \(2Q^2 S^{4.01}\) suffices for the pair, and the explicit analytic gauge contributes at most \(10P^3\) times this by Cauchy and the linear dependence on the position. The position has norm below ten and the scalar below \(S^5\).

### A direct estimate at the fixed seed

Put \(i_0=\lceil S^2+10H+100\rceil\), so \(S^2<i_0<2S^2\). Let \(Z_i(h)\) here denote the physical state produced by the cost-\(i\) graph at \(S+w\). For \(i\ge i_0\), the fixed preimage in [Rim112, Part 4](Rim112.md) avoids the negative obstacle on \(|h|\le1/(8i)\). Its preimage has real part above \(H\) and the scaled argument difference from any obstacle point has modulus less than \(2\pi\). The chart argument is at most \(300/\sqrt{S-10}\) and its corrections at most \(P^{-30}\). Thus \(\|Z_i(h)\|\le P\). The difference between the cost-\(i\) and cost-\(l\) states at the same mesh with \(l\ge i\) on \(|h|\le1/(8l)\) is at most \(P^{104}e^{-i}\) by (1) of Rim112 and Cauchy in the correction pair. The limit at zero is the critical seed, by the zero-terminal comparison there.

At \(l\ge n_*, |h|\le2c/l\), split at \(i_0\). This mesh lies within \(1/(16i_0)\). Cauchy from zero on the fixed \(i_0\) disk and the two uniform truncation bounds give
\[
 \|Z_l(h)-Z_\infty(0)\|
 \le 2P^{104}e^{-i_0}+16P i_0 |h|< S^{-5}/4.
\]
This proof needs no derivative estimate on a variable number of increments. In particular both input and mesh fit the preceding stationary comparison. On the common disk \(|h|\le2c/(l+1)\), the two positions and the two scalar outputs each differ by at most \(S^5P^{104}e^{-l}<M^{10}e^{-l}\). The estimate is on the position itself before using the gauge.

## 3. Complex projections on the earlier disks

Fix \(n\ge n_*, j=\lfloor 2^{-54}n\rfloor>S^8,\ |h|\le c/n\). Use the open strips and fixed endpoints of Section 701. The large \(u\) root on the outer parts \(|l|\ge S\) uses \(\operatorname{Log} Z+\log(u/Z)\) on the disk of relative radius \(1/4\), \(Z=w+l+d_l\). The strict contraction and the bounds \(10/\sqrt{|l|}\), \(10^5 |l|^{-3/2}\) for the chart argument and generator are unchanged because \(|hZ|\le2c\). The product is below two and the source sum below \(P^{-100}\). The \(P^{-22}\) input polydisk therefore gives corrections at most \(3P^{-22}\) at \(+S\). The last portions \(|l|\ge n/2+4\) meet \(40/\sqrt n<1/(10\sqrt j)\), and \(c/n<1/(8j)\), for the divided graph residual.

Use \(|h|\le S^{-2}\) only in the two matching charts at \(\pm S\). It retains \(|hZ|\le2c\). For fixed delay below .01, the nontransverse discrepancy now costs at most
\[
 4P(20P/\sqrt S)^{61}+2PS^2 |h| < S^{-6}
 \quad\text{at the actual mesh } |h|\le c/n.
\]
Here the first term uses the common spatial prefix at zero mesh. The second term uses Cauchy on the enlarged matching-site disk, with the composition bounded there by \(P\). At \(+S\) add the physical transverse term \(10^6 P^{-21} S^{-3/2}\) and use the argument inverse and time cost of Part 1. The total change of time and weighted fast input are each below \(P^{-18}\), validating the central bridge.

At \(-S\), keep the full outgoing critical time \(d_0\), with \(|d_0|<.001\), as a translation of the outgoing base. The discrepancy from the moving chart at this translated argument is below \(S^{-6}+3 S^{-8}<2S^{-6}\). Here \(|V|\ge1/(100 S^{3/2})\) as in [ScaleCheck114](ScaleCheck114.md). Chart110, Part 4, applies to the discrepancy divided by that generator. Its inverse cost on the half disk is bounded by \(P^3\) by the local construction and Cauchy. The outgoing corrections therefore cost less than \(200P^3 S^{-4.5}< S^{-4}\). This is within the outer-track hypotheses on the translated grid. Keep the translation fixed for the given input. The total outgoing time, including that shift, has modulus below one.

For identification at height \(H\) or \(-H\), the old fixed-coordinate corrections are below \(3P^{-22}\) because the source sum over the high line is below \(P^{-100}\). On the central block both constructions give state norms below \(P^{-2}\) in equilibrium-centered coordinates, by \(|s|\le20/\sqrt H\), \(|t|\le\sqrt{2/H}\), the weighted fast estimate and Cauchy on the moving chart with zero equilibrium value. The current derivative inverse at equilibrium is bounded by \(2^{1024}\) and its change costs less than \(2^{110}(P^{-2}+2P^2|h|)\), giving invertibility of each mean derivative. The physical states agree inductively. At \(-S\), applying the incoming match to the old small pair gives critical time below \(P^{-15}\). Both critical coordinates are in the same \(10^{-24}\) argument and fast disk, using \(|\partial_Y t|\le100 S^{-3/2}\) for the small displacement. Injectivity and the continued local log give identical times, so the shift is small enough there for the fixed-coordinate translation identity. This proves agreement of the normalized outgoing graph time as well.

Reindex \(w+2\) first on these interior high lines. Equality continues throughout the common strip. On the common cuts \(n,-n+2\) changes in the incoming graph cost at most \(10P^{300}e^{-j/2}\) by the divided graph residual. For the common interval the total outgoing time is holomorphic in the incoming pair on radius \(P^{-22}\) and bounded by one. Thus its change costs at most \(10P^{22}\) times the input change on the half disk. At least \(n/3\) final steps in the outgoing small chart give fast error at most \(10P^{300}(2^{-n/3}+e^{-j/2})\) by (3) of Rim112. The two extra outgoing steps use that error on their own translated base. This gives a total time defect below \(P^{700}(2^{-n/3}+e^{-j/2})\). It follows that the vertical sides together cost less than one even including \(10H e^{\pi H}\). Shifting just the two finite projections gives \(|U_n|,|L_n|\le1+e^{30\pi}<e^{96}\).

For the consecutive estimate one may remain on the high lines. The comparison changes each end by one and the graph index by at most one. Its horizontal products and outgoing contraction give the same exponentially decaying terms with the polynomial allowance of Rim112, Part 6. For every \(x\ge S^8\) use
\[
 e^{100\pi(H+100)} M^{100}(1+x)^{20}<\exp(2^{-100}x).
\]
Indeed \(100\log M=100000\log S\), \(H=S^{1/3}\) and the log of the left side is below \(2^{18}\sqrt x\). This absorbs the high-line weight on errors. The graph half-exponent has rate \(2^{-55}\) up to the floor. The same argument applies to unit shifts with character reversal. Hence the analytic inputs of Section 545 have
\[
 |C_{a,n}|\le e^{260}\quad (|h|\le c/n),\qquad
 |C_{a,n+1}-C_{a,n}|\le e^{-\nu n}
 \quad (|h|\le c/(n+1)).
\]
For the absolute bound use \(|\sigma|\le3,\ |\widetilde\Omega_n|<10\) and the explicit two products there. Even the larger costs at most \(e^{60+96}(e^{32}+4e^{96})/2\). The change of the position enters through the analytic exponential with a bounded derivative on the convex position disk. This step avoids charging a power of \(M\) on the initial analytic amplitude.

## 4. The logarithm, angular remainder and physical threshold

### Regrouping the logarithm

Use the exact multiplier series of [Onset112, Part 2](Onset112.md) and the same physical branch in [Sections 539–540](../paper/Endpoints111.tex). At either endpoint, write \(v\) for the normalized radial displacement and \(t=\pm A(1+v)\). On the upper ray, \(|\zeta|=A|v|\). Use the Cauchy radius \(b_0/j\) in inverse height. The analytic mesh factor costs \(e^{70}\). For the first term put \(j=n_*\), and on each subsequent term use the difference at \(j\) and \(j-1\). The finite change of initial order is allowed because the coefficient of \(\log(1-t/a)\) in the \(k\)-th moment is \(-(-\zeta)^k/k!\), independently of the lower limit of integration. In each Taylor slot a finite telescope therefore gives the original first term. No earlier annular estimate is needed for this regrouping.

For \(|v|\le2\delta\), \(2^{13}A |v|<\nu/2\). Summing the Cauchy bounds in the Taylor index and including both orientations gives an absolutely convergent majorant
\[
 10e^{70}\left(e^{260}e^{D |v|}
       +2\sum_{j>n_*}e^{-\nu j/2}\right)
       \le e^{350+D|v|}.
\]
Here \(\sum_{j\ge1}e^{-\nu j/2}\le 2/\nu\). The estimate holds for either log multiplier. For any integer \(j\ge0\), Cauchy on radius \(1/D<\delta\) along the whole cut yields
\[
 \frac{|\Lambda^{(j)}(u)|}{j!}\le e^{351+Du}D^j,\qquad
                     0\le u\le\delta .
\]
For the Taylor remainder after degree \(J-1\) use \(e^{351+Du}(Du)^J\) by the integral Taylor formula. A sharper coefficient bound, if needed, is \(e^{350+D t_j} t_j^{-j}\), \(t_j=\min(2\delta,j/D)\) for \(j\ge1\). These estimates are in the scaled coordinate, so no further factor \(A^j\) is required. This part alone follows using the older angular comparison and merely lowering the analytic start.

### Moving the physical start separately

To obtain the new onset bound we also need the physical comparison on \(y\ge Y_*=S^{12}\). Use the same rotations, signs, functions and integer choices as in [Rim112, Parts 4–9](Rim112.md) and [Sections 544–547](../paper/Revised113.tex), with the following checks.

1. At the initial circle \(cY_*,rY_*\) are integers. For all \(y\ge Y_*\), \(m\ge cy-1,\ n\ge ry-1,\ j\ge2^{-72}y-2\) exceed \(S^9\). The short graph uses the fixed seed estimates of Part 2. At the probe, \(N/y\in(4.69,4.74)\) and the exclusion and log bounds of Rim112, Part 4, apply from \(S-10\) to \(N+10\). The real lower bound and \(|h(w-w_0)|<2\pi\) have the same margins. The products stay below two since \(10^{15}/\sqrt H+2^{300}/\sqrt y<P^{-100}\).
2. Exterior and interior tracks use \(100\sqrt{\alpha/p}<1/100\) at low graph cost \(j\) and \(2\sqrt c<1/10\) on the slab and bottom tracks at cost \(m\). All local disk and generator estimates have smaller errors than the stated fixed margins since \(H\ll 2^{-72}y\) and \(P^{300}\ll\sqrt H\). At the cycle the exact graph calibration and the inverse of the mean give the error of order \(e^{-j/2}\). Transport to the fixed seed uses (2) of Rim112 near the cycle and (1) on the remaining corridor. Thus both sector seeds are within \(S^{-5}\) of the critical one by Part 2 and the exponential bound, and the translated probe errors remain inside the stationary disks. The exterior scalar comparison is bounded by \(M^{20}(1+y)^3e^{-j/2}\). The step defects, fast and bottom errors fit \(\epsilon=e^{-cy/4}\) as before. These comparisons identify the same physical germ. The actual alternate proposal is never substituted for the common graph on just one side of a jump.
3. On the original high lines use the same character reversal for the exponential frame and unchanged character for the direct frame. The errors of the first harmonics fit \(\Delta=e^{-2^{-78}y}\) since \(j/2\ge2^{-73}y-1\) and the polynomial and high-line losses satisfy Part 3. For the midpoint set \(q=e^{-Apy/2}\), \(e^{-2A}q\le v_{\rm mid}\le e^{2A}q\), using \(v_{\rm mid}=|E|^{1/2}\) in the notation of Rim112. Use \(10 e^{2\pi(H+2)} v_{\rm mid}^2< v_{\rm mid}\Delta\) on the middle line and \(10 e^{2\pi(H+100)}q^4<q^3\) at bounded heights. Both follow from Part 3 and \(Ap/2>2^{-22}\). This explicitly replaces the pure high-line exponential bound by a bound on the weighted error. The first harmonics themselves are bounded by Part 3.
4. Keep the short left mean bounded by \(100(1+y)\epsilon\). The small initial absolute displacement gives \(O(M^{10}v_{\rm mid})\) on averaging the composition. The two first harmonics in the derivative product have mean \(-i\pi L_n U_n E\). The error products each carry a second factor at the midpoint or are paid by the bottom estimate. Thus the resulting scalar error before division by \(q^2\) is at most \(M^{100}(1+y)^3(q^2\Delta+q^3+\epsilon)\), exactly as in Section 545. At the probe the fixed chain sees only the transverse discrepancy after translation. Evaluate the two equations with the actual center and the shifted position. Both pairs are in the Newton neighborhood of Part 2, including the negligible shift. The \(2Q\) inverse on residual differences applies with the same delayed graph data. The gauge gives the scalar comparison. Absorption as in Part 3 and the strict rates \(2^{-78}, Ap/2,c/4-Ap>2^{-82}\) give normalized error \(e^{-\nu y}\). This is the step that requires a new lower limit on physical \(y\).
5. Near each endpoint retain the entire parts at the new physical start, \(Y_*\). In the moment split \(\tau=2Ad\) satisfies \(\tau<\min(\nu/2,\nu r/6,c/2-Ap)\), and the geometric Taylor ratio is \(r/b_0=1/32\). The initial entire cost keeps its factor \(e^{3\tau Y_*}\). Subsequent terms have rate \(\nu/2\) with the logarithmic weight of Section 547. The initial circle costs at most \(e^{70}M^{10}Y_* e^{2AY_*}\), and the remaining short arcs, using exponent one in the consecutive estimates, decay with rate at least \(1/2\). These bounds still give \(e^{200Y_*}\) for the analytic coefficients, by the absorption in Part 3. No assertion of \(3\tau Y_*<1\) is used.

### Rest of the outer circle

Use the unchanged geometry of [ScaleCheck114, Part 1](ScaleCheck114.md) with \(e_0=2^{-234},\ R=1+\delta,\ C_0=S^3\) and the directional tree sum of [Onset112, Parts 5–6](Onset112.md). Only the indices at which the seed and contour are evaluated change. Use \(J=S^4,\ m_*=S^{10}\). On \(m\ge m_*\) all mesh points satisfy
\[
 |h|\le 7/(m+C_0)<1/(8(J+C_0)).
\]
The common projection and contact margins remain \(>e_0/4\), \(>c_*e_0/10000\) respectively in the sense of the width slack and permissible contact error in ScaleCheck114. The primitive cost is \(2^{1500}/\sqrt H\), the fast unary factor below \(3/4\), and \(\lambda-AR\beta>e_0\). The physical seed difference between successive directional sums is bounded by \(e^{-\lambda m}\). The Cauchy split at the same \(J\) for all \(m\) gives
\[
 \frac{2e^{-\lambda J}}{1-e^{-\lambda}}
 +\frac{56P(J+C_0)}{m+C_0}< S^{-5}/4 .
\]
This fits Part 2. On the next domains the scalar increments cost at most \(S^5e^{-\lambda m}\). The first contour and the remaining sum in Onset112, Part 6, are therefore bounded together by
\[
 64 e^{70} S^5
 \left[(m_*+C_0)e^{4(m_*+C_0)}
    +e^{4(C_0+1)}\left(4/e_0^2+2(C_0+1)/e_0\right)\right]
       <e^{S^{11}}.
\]
Here the unweighted perimeter bound \(8\pi\), factor 64 and uniform direction estimates use the same mesh unions. Identity with the physical germ follows individually on each direction's domain. Since \(S^{11}<Y_*\), combining with the endpoint estimates proves the bound \(e^{201Y_*}\) on the outer arcs after the two constant logarithms are removed. The logarithms on this circle have moduli below 200. Up through degree 15 the additional subtractions cost at most \(30\cdot200\cdot 3^{15} e^{351}D^{15}<S^{136}\), giving \(e^{202Y_*}\) after subtraction.

## 5. Consequences and limits

In [Section 541](../paper/Revised113.tex) use \(T=e^{351}D,\ w=201Y_*,\ k_0=K_*\). Then \(k_0>4D,\ k_0\delta/4=256Y_*\) and \(32T+64/\delta^2<k_0(L-K)\). This proves the positive signs from \(1+K_*\), under the inputs stated above. The new upper index replaces \(S^{45000}\) by \(S^{12}\). It is still far too large for a direct finite computation.

For the comparison with Theorem 237 write \(l=m,m-2,\ k=l+1,\ m\ge K_*\). After subtracting the local log polynomials through degree \(J-1\), for \(J=13,15\), the Borel coefficient costs at most
\[
 k^{-J-1}+2e^{351}D^J J!(4/k)^{J+1}.
\]
Indeed \(k\delta/4>255Y_*\), and \((J+1)\sqrt k<k\delta/4\) controls the outer term. Each cut is charged by its integral of \(e^{351}D^J u^J e^{-ku/4}\), since \(k>4D\). Multiplying by \(k(l)_{11}/(bF)\le k^{12}\) and including the geometric correction gives error below
\[
                   \frac{S^{9J+1}}{l^{J-11}} .
\]
The geometric bound from Distant124 is also below \(l^{-4}\) for \(l\ge1024\). The constants \(1+2e^{351}(2^{13}20)^J J!4^{J+1}+1\) are below \(S\). For \(J=13\) the numerator of the degree-12 reciprocal term costs less than \(S^{109}\) by the same coefficient calculation. Thus \(|u_m|\le13 S^{118}/m^2<1\) for every \(m\ge S^{60}\), without requiring any new finite jets.

For \(J=15\), the error in each \(Z_l\) is at most \(S^{136}/l^4\). This permits recovering the sign of the differences using the degree-12 coefficient provided one has certified the sizes of the next two coefficients separately. In particular for \(m\ge S^{72}\), the two errors multiplied by \(m^2\) sum to at most \(17S^{-8}\). The all-orders estimate on \(\Lambda\) controls only a small physical neighborhood. It supplies neither a bound on the full excursion at radius \(1.10\) nor the sign through every intervening index.
