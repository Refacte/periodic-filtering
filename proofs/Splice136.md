# Moving the right seed and the two matching sites

This is a further reduction of the angular bound. It uses the physical, critical, sector, gauge and exact tree hypotheses of §§716–717 and 794–796 and the normalization of §812. In particular the comparison here presupposes the normalized divided residual, the calibrated left sector, the fixed critical branches and the simple stationary inverse in those arguments. It makes no claim about an arbitrary function with the same jumps. All bounds below are analytic. No new physical trajectory is used.

Keep $P=2^{2^{10^8}}$, $H=P^{10000}$, $S=H^3$, $M=S^{1000}$, $A=2\pi^2$, $d=2^{-78}$, $\delta=d^2/8=2^{-159}$, $R=1+\delta$ and $s=\log R$. Here $S$ occurs in the large polynomial allowance $M$. Move the finite seed and the two matching sites to the following scale and use the following starting indices.
$$
 T=P^{11000},\qquad L=P^{36000},\qquad
 Y'=2^{74}L,\qquad D'=2^{13}A L.
$$
Thus $T$ here denotes a site, distinct from the count called $T$ in §835. The contour constants $c=2^{-12}, p=2^{-24}, r=2^{-18}, \alpha=2^{-54}$ are unchanged. Write $f(x)=B_\epsilon(Ax)$.

**Claim.** With the preceding inputs the original physical germ has
$$
 b\|V\|_\infty\le e^{1.75L},\qquad
 b^2\sum_{k\ge250}h_k^2\le e^{3.5L}.
$$
Here $V$ on $|x|=R$ is the undifferentiated outer residual of §812 after the degree-ten logarithmic subtractions, including the regular part, divided by $b>0$, with the prescribed sign and reflection. Its readings are $h_k=\Re\widehat V(k)$ in the normalized circle measure. The same bound applies to the two limiting lips.

## 1. What is moved and what identifies the resulting germ

Use the spatial disk $|w-\omega|\le2^{-24}$ at the seed $Y_s=T+w$, the portion $100\le l\le T$ of the real-centered chain, the same critical matching charts at $l=\pm T$, and the central strip of [ScaleCheck114, Part 2.1](ScaleCheck114.md) on $-T\le l\le T$. Keep its imaginary clearance $29<|\Im w|<H+1$, the upper and lower lines at $\pm H$, and the outer coordinates of [Rim112, Parts 2–8](Rim112.md). The lower hundred sites, the final two equations with delayed functions held fixed, and the exact gauge of §420 are unchanged. All sites are integers. The old and new right sites are both even. In every chain use the actual character $\chi(-1)^l$.

The critical estimate of [Infinity100](Infinity100.md) holds on the whole right portion, in particular at $T+w$. The critical prefix through degree 60, the local time and transverse inverses at small argument, and the regular and stationary inverse tests refer to the same functions at any such site. The displacement at $T$ from the critical polynomial is bounded by
$$
 3\cdot10^{-17}(36/(T+20))^{20}<T^{-18}.
$$
At $h=0$ the critical state has corrections tending to zero at the right, since the discrepancy from the chart is $O(x^{-4})$ and the generator has size comparable to $x^{-3/2}$. The graph limit at zero has that same terminal condition. Indeed the tail of the tree sum tends to zero uniformly as the cost increases and every fixed finite sum vanishes at argument zero. At each fixed site the residual tends to zero by the undivided estimate (1) of Rim112. This use of (1) needs the preimage exclusion in Part 3 below. The generator sum on the positive half-line from $T-10$ is at most $10^{15}/\sqrt T$, so the return product is below two. Comparing from finite endpoints and passing to the limit identifies the critical data at $T+w$. The same proof works for the directional tree with its summable weights, or one can use the real-mesh argument below.

For small positive real $h$, the exact solution selected at infinity is independent of the choice of intermediate site. In [Trees110, Part 5](Trees110.md), the physical normalization makes the far-right error $O_h(|s_{\rm chart}|^2)$ while the generator is comparable to $|s_{\rm chart}|$ for fixed $h>0$. Thus its corrections tend to zero. The bound by a constant times $x^{-3/2}$ for the generator and the product estimate give uniqueness down to $T$. For the portion from $S$ to $T$, if needed, take $h$ initially so small that $|h|(S+20)<c$. On that finite portion the large root of Part 4 below gives the summable product directly. At zero the critical solution agrees at every site by local current uniqueness. For sufficiently small positive $h$ all the finitely many regular inverses agree by continuity and local uniqueness, as does the simultaneous stationary solve. There is no extra translation in the gauge, because the shorter chain starts at $T+w$ with the actual orbit there.

In the left sector the common time at the cycle is fixed by the zero mean on the interior connection, independently of the intermediate site. Use that same time, the same exterior ray and the same continued logarithms. On an overlap at sufficiently small mesh the exact orbit from the calibrated cycle therefore restricts to the same data at $T$. The right sector has the zero terminal condition. Holomorphy on the extended parts of these sectors follows from the uniform comparisons below and the fixed inverse domains. Uniqueness on the overlap identifies the continuations. The original estimates need only hold on that overlap for identification.

Finite proposals made at $S$ and $T$ need not agree. For either tree construction use its own fixed seed at $T$ throughout. For the directional tree take the positive-mesh truncation of [Trees110, Parts 4–6](Trees110.md) with any fixed sufficiently small cost fraction inside the centered disk. Its error in the seed tends to zero faster than each power of the mesh by (8) there. On this real mesh the preimage on the whole positive track has real part above $H+1$, including for complex seeds in the fixed disk, and every period is purely imaginary. Thus the negative obstacle remains excluded. The summable tails plus continuity of each fixed sum at zero identify the zero-mesh limit, also for this tree. Passing through the fixed regular chain and gauge gives the same physical asymptotic coefficients by uniqueness and the shrinking-disk Taylor argument there. For the annular proposals use the sector comparison in Part 4 below. Neither identification uses a lower bound at an unverified coefficient.

## 2. Separate input disks and the fixed stationary inverse

Follow [ScaleCheck114, Parts 2.1–2.2](ScaleCheck114.md) and [DistantReview125, Part 2](DistantReview125.md). The heights satisfy $H/T=P^{-1000}$. With $r_l=\max(26,|w+l|/2)$, the neighboring weight ratios remain below $1.04$ in both directions and $r_l\le2T$. Keep the full unforced sum bound $10^{-20}$, including both tails, and the denominator $1-1.04/4$. Take the independent input radii
$$
 \|\mathrm{seed}-\mathrm{seed}_{\rm crit}\|\le T^{-1.54},
 \qquad |h|\le T^{-2.54}.
$$
The seed norm is the uniform norm on the fixed spatial disk. The sum of the additional weighted mesh errors on either chain is at most
$$
 (2T+3)(2T)^{3/2}P^{10}T^{-2.54}
 <10P^{-430}<10^{-20}.
$$
The rate variation $2P^2|h|$ and derivative charge $10^5P^{10}|h|$ remain in the local disks. At the real seed the chart inverse costs $2\cdot10^8$ on state errors below $10^{-35}$. The argument and physical fast errors are below $4\cdot10^8 T^{-1.54}$. At this site $r_T\le T$, so after the time conversion each entry price is at most $4\cdot10^{10}T^{-.04}$, below both $10^{-4}$ and $10^{-19}$. Hence the original contraction in critical coordinates applies, with total time below $.001$ and states bounded by two. At zero input it follows the critical solution by the mean current inverse test in ScaleCheck114. None of these estimates multiplies a fixed large factor over $T$ steps.

By Cauchy on lines on the half-sized input disks the map to $100+w$ has variation bounded by
$$
 10\left(T^{1.54}\|\delta\mathrm{seed}\|+T^{2.54}|\delta h|\right).
$$
Keep the full spatial disk. Now restrict the seed and mesh radii respectively to $T^{-2.15},T^{-3.15}$. The remaining regular steps through the delayed functions, including the direct mesh changes, cost at most $(2P)^{101}$. Since $10(2P)^{101}<P^{110}=T^{.01}$, their displacement is less than $2T^{-.60}=2P^{-6600}$. The same upper bound at every intermediate step keeps the inputs within $1/P$. The two variation coefficients are bounded by $T^{1.55},T^{2.55}$.

For the final simultaneous solve alone keep $Q=P^{300}$ on the fixed data and unknown disks in [Local112, Part 3](Local112.md) as specialized in DistantReview125. The spatial Cauchy losses are taken here. The preceding bound is below $Q^{-20}$. The frozen Newton map on $Q^{-10}$ has gain at most $Q^2(Q^{-10}+Q^{-20})<1/2$, residual inverse price $2Q$ and data price $2Q^2$. The root displacement is at most $2Q^{-18}$. Including the gauge, the total Lipschitz cost in the maximum input norm is below $T^3$, since
$$
 10P^3(2Q^2)(T^{1.55}+T^{2.55})<T^3.
$$
The position is below ten in modulus and the scalar below $T^3$. These comparisons retain the current center as an unknown, with the delayed functions fixed when forming the derivative in that center.

## 3. The two seed estimates

For the annular tree put $i_0=4096T$. For cost $i\ge i_0$, on $|h|\le1/(8i)$ write
$$
 W_s=(Y_s+\sigma\log u)/(1+h\sigma),\qquad
 u=E_h(W_s)=(e^{hW_s}-1)/h.
$$
On $|u-Y_s|\le T/4$ the principal log has modulus below $2\log T$. Since $|h|T\le2^{-15}$ and $|\sigma|\le P$, the deviations are bounded by $4P\log T+4P|h|T<T/100$ and $3|h|T^2<T/100$, respectively. The derivative is below $10P/T$. Thus $\Re W_s>H+1$, $|W_s|<2T$, $|hW_s|<1$. The original negative obstacle through cost $i+5$ has $\Re w_0\le H$ and $|hw_0|<1$, as $i>10H+100$. The images cannot coincide, including by a nonzero period. This is the preimage test of [Geometry110, Part 4](Geometry110.md), not a requirement that the fixed seed be in the shrinking polydisk for the divided residual.

The state bound $P$ and fixed-mesh tail $P^{104}e^{-i}$ follow from Rim112 (1) and Cauchy in the corrections. For $l\ge L$, $|h|\le2c/l<1/(16i_0)$, split at $i_0$, applying Cauchy to the first sum and the two tails at their actual arguments. Then
$$
 2P^{104}e^{-i_0}+16Pi_0|h|
 \le 2P^{104}e^{-i_0}+32P^{-24999}
 < T^{-2.15}/4 .
$$
Also $2c/L<T^{-3.15}/4$, since $T^{3.15}=P^{34650}$. The stationary bounds apply, with position and scalar increments at most $T^3P^{104}e^{-l}<M^{10}e^{-l}$ on $|h|\le2c/(l+1)$.

For the directional tree use the construction of [CollarReview129, Part 7](CollarReview129.md), [Onset112, Parts 5–6](Onset112.md) and [Directions110](Directions110.md). Write
$$
 e_0=d^2/4,\quad C_0=2^{200}T,\quad J=T,\quad
 \beta=(1-e_0/2)/(2\pi R),\quad\lambda=\pi(1-e_0/8).
$$
Keep the tilt $\cos\theta=e_0/1000$, $\gamma=11/10$, both widths $e_0/10000$, and the mesh union for $\xi=x/R$, $|\xi|\le1$, $|\Re x|\le1-e_0$. The fixed hull allowance
$$
 2H+4T+40<(e_0/100)C_0
$$
still gives scaled diameter at most 21 and separation $e_0/16$ from the nonzero periods. The same preimage test applies since $|h|T\le7\cdot2^{-200}$. The contact and primitive estimates still use $H$, with $7/C_0<P^{-4900}$ and $7/C_0<2^{450}/H$. Thus the Lipschitz bounds $2^{-450},2^{35}$, primitive constant $2^{1500}/\sqrt H$, contact allowance $2^{-450}e_0/10000$ and graph increment bound $e^{-\lambda m}$ in state units are unchanged. In particular the fixed seed does not enter the obstacle itself.

Start already at $l=L/1024$. For $m\ge l$, $|h|\le7/(m+C_0)<1/(8(J+C_0))$, so Cauchy from zero for the fixed $J$ sum and the two tails give
$$
 \frac{2e^{-\lambda J}}{1-e^{-\lambda}}
 +\frac{56P(J+C_0)}{m+C_0}
 \le\frac{2e^{-\lambda T}}{1-e^{-\lambda}}
 +57344(1+2^{200})P^{-24999}<T^{-2.15}/8 .
$$
The mesh is at most $7168/L<T^{-3.15}/8$. Apply Part 2 to obtain $T^3$ and $T^3e^{-\lambda m}$ for the scalar and its increments. The perimeter estimate with $AR\beta<4$, $\lambda-AR\beta>e_0$, yields
$$
 |f(x)|\le64 e^{70}T^3
 \left[(l+C_0)e^{4(l+C_0)}
 +e^{4(C_0+1)}(4/e_0^2+2(C_0+1)/e_0)\right]<e^{.01L}.
$$
Indeed $4(l+C_0)<.004L$ and the other log losses together are below $.001L$. The contour remains fixed along the segment from zero to $x$, with strict slack for normal convergence on a neighborhood. Part 1 identifies this sum with the germ.

## 4. Matching the finite maps and the actual sectors

For the analytic amplitudes take $n\ge L$, $j=\lfloor\alpha n\rfloor>T^3$ and $|h|\le c/n$. On $T\le |l|\le n+4$ the translated site $Z=w+l+d_l$, $|d_l|\le.01$, satisfies $|hZ|\le2c$. Use the equation
$$
 u=\frac{\exp(h(Z+\sigma\log u)/(1+h\sigma))-1}{h},
 \qquad \log u=\operatorname{Log}Z+\log(u/Z)
$$
with the first logarithm from the appropriate half-plane. On $|u-Z|\le|Z|/4$ the image deviation is at most $10\log(2|Z|)+10c|Z|$ and the derivative below $10/|Z|$, as in ScaleCheck114, Part 2.3. This avoids resetting a principal log at a large negative site. The signed argument has modulus at most $10/\sqrt{|l|}$, the generator at most $10^5|l|^{-3/2}$. The product is below two, with source sum $10^7P^{20}/\sqrt T<P^{-100}$. Initial corrections in the radius $P^{-22}$ disk lead to corrections at most $3P^{-22}$ at $+T$. The last segments $|l|\ge n/2+4$ retain $40/\sqrt n<1/(10\sqrt j)$ and $|h|<1/(8j)$ for the divided graph estimate.

Only at $l=\pm T$ and **fixed translation** enlarge the chart mesh disk to $|h|\le T^{-1.1}$. Indeed $|hZ|\le 2T^{-.1}<2c$. The moving chart is bounded by $P$ there, and the generator has modulus at least $1/(100T^{3/2})$ by $|u|\le4T$, $|hu|\le1/10$. At the true mesh the nontransverse state discrepancy, using the common critical prefix and Cauchy, is bounded by
$$
 4P(20P/\sqrt T)^{61}+2PT^{1.1}c/L<T^{-2.1}.
$$
The second term is $2cP^{-23899}$ and $T^{-2.1}=P^{-23100}$. At $+T$ add $10^6P^{-21}T^{-3/2}$ for the transverse state. The argument inverse and $100r_T^{3/2}$ conversion keep both the time change and weighted fast entry below $P^{-18}$. Thus the central induction in Part 2 applies on the complex strip as well.

The last negative half has $r_l\ge T/5$, so the terminal physical fast coefficient is bounded by
$$
 4^{-T/2}+\frac{16}{3}
 \left(4\cdot10^{-25}(125/T)^{30}+P^{10}c/L\right)<T^{-3.2}.
$$
At $-T$ first translate the base by the full outgoing critical time, of modulus below $.001$. Only the state error at this translated argument, below $T^{-2.1}+3T^{-3.2}<2T^{-2.1}$, is divided by the generator. The normalized inverse of [Chart110, Part 4](Chart110.md) costs $P^3$ on the smaller disk. Its output is below $200P^3 T^{-.6}<P^{-22}$. Continue the outgoing steps on this translated grid.

For clarity, identification of this map on the high lines uses the original small pairs there. The bound for their sources is $P^{-100}$ from the unchanged $H$-estimate. The states of both constructions in centered coordinates are below $P^{-2}$, by the small chart arguments $20/\sqrt H,\sqrt{2/H}$, the zero equilibrium and the fast bounds. The mean derivative is invertible by the equilibrium inverse $2^{1024}$ and variation $2^{110}(P^{-2}+2P^2|h|)$. The actual states agree inductively. Converting the old small pair at $-T$ to critical coordinates by the incoming estimate gives time below $P^{-15}$. Both argument and fast pairs are in the same $10^{-24}$ disk, so injectivity there and the continued time log identify the times. The fixed-coordinate translation identity is valid on these lines. Reindex by two there first and extend on the common open strip by the identity theorem.

The total outgoing time on a common interval is holomorphic in the incoming pair on radius $P^{-22}$ and bounded by one, including the dependence of the frozen translation on that input. Thus a change on the half disk costs at most $10P^{22}$ times the incoming change. The incoming residual costs at most $10P^{300}e^{-j/2}$, and at least $n/3$ final steps of the outgoing fast contraction cost at most $10P^{300}(2^{-n/3}+e^{-j/2})$. The two extra outgoing steps on the translated base give the same combined end price $P^{700}(2^{-n/3}+e^{-j/2})$ as in DistantReview125, Part 3. The vertical sides with factor $10H e^{\pi H}$ cost less than one. Projection at height 30 bounds the two harmonics by $1+e^{30\pi}<e^{96}$. With the stationary position bounded by ten this gives the original $e^{260}$ amplitude bound.

For all $x\ge T^2$,
$$
 100\pi(H+100)+100\log M+20\log(1+x)
 <2^{18}\sqrt x<2^{-100}x.
$$
Here $H<T$ and $100\log M=100000\log S$. In particular even two such losses applied to $j/2\ge2^{-55}n-1$ leave the rate $\nu_a=3\cdot2^{-57}$. The changes of the amplitudes at consecutive analytic indices on the common disks are at most $e^{-\nu_a n}$, using the one-site end comparison, character reversal and the position increments of Part 3. High-line weights are absorbed against the decaying errors, never bounded by a fixed power of $M$ alone.

For the actual rays $y\ge Y'$ put $n=\lfloor ry\rfloor,\ j=\lfloor\alpha n\rfloor$. Now $j\ge2^{-72}y-2\ge4L-2>L$. Use $m\le cy\le m+1$ and probe $N=\lfloor(3\pi/2)m/c\rfloor$. On the corridor $T-10\le\Re Y_{\rm site}\le N+10$, $|\Im Y_{\rm site}|\le10$, one has $|hY_{\rm site}|<4.8$. In the preimage estimate of Rim112, Part 4, solve for the auxiliary $U$ on radius $10^6(1+\log|Y_{\rm site}|)$ about $Y_{\rm site}Q_0(-hY_{\rm site})$, $Q_0(z)=(e^z-1)/z$. The continued log gives $|W-Y_{\rm site}|=|\sigma\log U/(1+h\sigma)|\le10^6(1+\log|Y_{\rm site}|)$. This is less than half the real part and its product by $|h|$ is below $.1$, so $\Re W>H$, $|hW|<5$ and $|h(W-w_0)|<5+2c<2\pi$ for the obstacles through $m+5$. The generator sum on this corridor is at most $10^{15}/\sqrt T$. The exterior tails, equilibrium and cycle comparison, mean inversion and three observation strips in Rim112, Parts 4–7, retain the bounds
$$
 100\sqrt{\alpha/p}<1/100,\qquad
 2\sqrt c<1/10,\qquad
 10^{15}/\sqrt H+2^{300}/\sqrt y<P^{-100}.
$$
In particular only the slab and bottom tests use cost $m$ on their unbounded parts. Each exterior sector seed differs from its finite graph by an exponentially small error on top of the Part 3 prices. These errors fit the remaining seed budget because $j/2\ge2^{-73}y-1$ and the polynomial losses obey the preceding logarithmic bound. This proves admissibility of the same stationary pair on both sectors.

To track the relative error, take $\Delta_y=\exp(-7\cdot2^{-76}y)$, $q=\exp(-Apy/2)$. The edge and high-line errors fit $\Delta_y$. At the midpoint retain the bottom mean $100(1+y)e^{-cy/4}$ separately. The first-order product in the translated mean has mean $-i\pi L_nU_n E$ in the notation of Rim112, Part 7. Every other nonconstant error receives another midpoint factor. Indeed the midpoint modulus $v_{\rm mid}\le e^{2A}q$ satisfies $10 e^{2\pi(H+2)}v_{\rm mid}^2<v_{\rm mid}\Delta_y$, and $10 e^{2\pi(H+100)}q^4<q^3$. At the probe translate first by the full time and compare the transverse error to the graph at the translated argument. The residual is then evaluated after propagation to the translated seed, retaining the actual current center and fixed delayed data in the stationary derivative as in Rim112, Part 8. Part 2 pays for its inverse. With the gauge of §420 this gives the error before division by $q^2$ of §§544–545,
$$
 M^{100}(1+y)^3\big(q^2\Delta_y+q^3+e^{-cy/4}\big).
$$
The rates $7\cdot2^{-76},Ap/2,c/4-Ap$ all exceed $\nu_y+2\cdot2^{-100}$ for $\nu_y=3\cdot2^{-75}$. Thus the normalized physical error is at most $e^{-\nu_y y}$. This argument keeps the leading mean product before the relative estimate.

## 5. Endpoint disks, exposed arcs and outer readings

Here are the remaining inputs from [CollarReview129, Part 6](CollarReview129.md) with their new lower limits. For $a=\pm A,\ t=a(1+v)$, use its upper and reflected rays, $\zeta=(a-t)/z_{\rm ray}$, and the log continued from the inward wedge. Write
$$
 f(\pm(1+v))=U_\pm(v)+\Lambda_\pm(v)\log(-v).
$$
Put $\tau=1.1Ad$. The strict inequalities $\tau+2^{-77}<\min(\nu_y,r\nu_a)$, $\tau<c/2-Ap$, $2^{13}\tau<\nu_a/2$ persist. Start the annuli at $m_0=cY'$ and the radial inputs at $j_0=rY'$, both integers. The radial height is $Y_j=j/r$ there and thereafter. For $b_0=c/2$ the mesh circle $b_0/j$ gives ratio $j/(b_0Y_j)=1/32$. Its mesh factor costs $e^{70}$, and the amplitude costs $e^{260}$ initially and $2e^{-\nu_a j}$ on differences.

Specifically the moment of order $k$ uses $Y_j^{-k}E_{k+1}(\zeta Y_j)$ with
$$
 E_{k+1}(x)=\frac{(-x)^k}{k!}(c_0+H_k-\log x)
 -\sum_{a'\ge0,\ a'\ne k}\frac{(-x)^{a'}}{a'!(a'-k)},
$$
where $|c_0|\le2$ and $H_k$ is the harmonic number. By splitting the log on the inward wedge each analytic coefficient costs at most $(12+k+\log Y_j)e^{\tau Y_j}$ before the geometric ratio. The sum over $k$ costs $2(13+\log Y_j)e^{\tau Y_j}$ times its analytic input. The remaining rate in $j$ exceeds $2^{-59}$ and the normalized physical integral costs at most $2e^{70}/(\nu_y-\tau)$. The short arcs retain the rate $1/2$ of §547. Keep the true lower height on the initial circle and the first moment. The initial circle costs $e^{70}M^{10}Y'e^{2AY'}<e^{42Y'}$, since $2A<40$ and $\log(M^{10}Y')<Y'$. Together the two orientations and all the preceding contributions give $|U_\pm|\le e^{43Y'}$ on $|v|\le d$.

Only the log coefficient is regrouped back to $L$. Its $k$-th multiplier $-(-\zeta)^k/k!$ is independent of the radial lower height. Telescoping the finite changes in that slot and applying Cauchy on $b_0/j$ gives
$$
 |\Lambda_\pm(v)|
 \le 10e^{70}\left(e^{260+D'|v|}+2\sum_{j>L}e^{-\nu_a j/2}\right)
 \le e^{350+D'|v|}\qquad (|v|\le d).
$$
The strict margins give normal convergence on a neighborhood. The two lips use the same analytic decomposition. The directional part of Part 3 covers the complement of these endpoint disks on $|x|\le R$, since there $|\Re x|\le (R^2+1-d^2)/2<1-d^2/4$. The inward overlaps and the germ identification give one continuation.

Finally use the half disk of [§§833–834](../paper/Arc129.tex). With $w=v+3d^2/8$, $a_0=d(1-d)$, take $\Re w>0,\ |w|<a_0$. This lies within $|v|<d$. The diameter lies in the directional region as $(1-3d^2/8)^2+a_0^2<R^2$. There the local log term costs at most $200e^{350+D'd}$, giving $\log|U_\pm|\le.015L$ since $D'd<2^{-60}L$. The harmonic measure of the semicircle is
$$
 \mathcal H=\frac2\pi\arctan\frac{2a_0\Re w}{a_0^2-|w|^2}.
$$
The maximum principle gives $\log|U_\pm|\le.015L+43Y'\mathcal H$, dropping the corner values by adding vanishing positive multiples of $\log(2d/|w\mp i a_0|)$ and passing to the limit.

On $|1+v|=R,\ \Re v>-d^2/4$ one has $|v|^2<.751d^2$, $2\Re w=d^2-|v|^2+d^4/64$, and $a_0^2-|w|^2\ge d^2-|v|^2-3d^3>0$. Thus $\mathcal H<(2/\pi)1.001d<.64d$. As $dY'=L/16$, the analytic term costs at most $e^{1.735L}$. The outer logs have modulus below 200. Cauchy at radius $d$ bounds each multiplier coefficient through ten by $e^{350+D'd}d^{-10}$, and the arguments of these polynomials have modulus at most three. Together all log terms and subtractions cost less than $e^{.01L}$. On the rest of the circle use the directional bound directly. This proves $b\|V\|_\infty\le e^{1.75L}$ after reflection and division by $b$ in the definition of $V$. Bessel's inequality gives the square bound.

The new estimate concerns the same outer residual. It supplies no estimate of the early signed readings by themselves.
