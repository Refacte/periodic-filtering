# Audit of Theorem 139 and a smaller sufficient index

This note uses line numbers of Bounds113.tex and Revised113.tex. Section 1 checks the change of scales, including the necessary inherited estimates. Section 2 gives a separate research argument removing an exponential level. Neither result determines the first permanent sign. All norms on finite state vectors are maximum norms.

## 1. Substitution in the original proof

**Bounds113, lines 25–35.** Put \(P=\mathcal P=2^{2^{10^8}}\), \(H=R_s=P^{10000}\), \(S=H^3\), \(M=2^{S^2}\) and \(Y=M^{45}\). The small width is \(d=2^{-116}\), the compact arc clearance \(e_0=d^2/4=2^{-234}\), and the slit length \(\delta=e_0/2=2^{-235}\). The signs concern the physical regular coefficients after the analytic logarithmic subtraction. The assumption \(L-K>4503000000\) is justified by endpoint111.log. It is the smaller leading modulus after removal of the factor \(1/k\), at even \(k\).

**Line 37 and Revised113, lines 54–91.** With \(Q_*=(2P)^{10S+100}\), one has
\[
 100(10S+100)\log_2(2P)<2000SP<S^2.
\]
The assertion uses the bound for the full fixed corridor, including the inverse of the simultaneous stationary equations. The analytic chart size obtained by at most \(10^6\) applications of \(Q\mapsto Q^{10000}\) from \(2^{1024}\) uses \(\log_2\log_2 Q<10+14\cdot10^6<10^8\). In particular the numerical slack in Local112 is unchanged. This uses the explicit operation count and the exact vanishing identities there. A small computed residual would not justify the divisions.

The second tree construction in Rim112 retains its own rules. With \(\ell\ge 10H+100\), the diameter bound \(B=2H+5(\ell+5)/4\) enlarged by the collar \(B/8\) on both sides is \(<1.82\ell\). The scaled diameter under \(|h|\le1/(4\ell)\) stays below \(1/2\). Use the original ray and primitive expressions for cap heights below one. On the divided-residual torus the lower numerator factor is \((1/5)(1/8-1/25)\). After dividing by \(2(1+3/(25\ell))\) the result exceeds \(1/200\). The double division is applied to a residual vanishing on both \(s=0\) and \(h=-s^2\), using the common primitive time and zero fast correction at the two roots. Separately, the long fixed-seed corridor uses the preimage test. At large costs the small spatial disk would exclude the fixed seed. The derivative sum for the latter comparison starts at \(S^2+10H+100\) and costs less than \(M^2\) including the seed, so its total variation \(2cM^2/\ell\) at \(\ell\ge M^{40}\) and the critical tail \(2P^{100}e^{-\ell}\) fit the \(1/M\) input ball.

**Line 37 and Revised113, lines 94–146.** The fixed parameters are \(c=2^{-12},p=2^{-24},r=2^{-18},\alpha=2^{-54},\nu=2^{-90}, A=2\pi^2\). On the physical annuli with \(y\ge Y\), the short cost \(m\ge cy-1\), central cutoff \(n\ge ry-1\) and lower graph cost \(j\ge2^{-72}y-2\) all exceed \(M^{40}\). The last inequality allows both floor operations. In the earlier analytic approximation at \(n=M^{40}\), \(j=\lfloor 2^{-54}n\rfloor\) may be smaller than \(M^{40}\). It exceeds \(M^{39}\) and is used only for a graph. The stationary solve uses \(n\). The stringent disk tests are \(2\sqrt c=1/32<1/10\) at the slab and \(100\sqrt{\alpha/p}=100/32768<1/100\) on the outer tracks. Mesh disks of the corresponding costs also contain these sites' mesh parameters.

The table of signs in Rim112 Part 6 must be kept. Removal of \(2\pi i/h\) from the exponential frame reverses the character. Removal of \(2\pi i(1/h+\sigma)\) from the direct time equation leaves the chosen logarithm and character unchanged. In the midline comparison one requires the separate mean bound for the short left time from the bottom edge. The bounded first-mode errors carry one factor \(v\) and gain the second in the product. The first-order derivative product has mean \(-i\pi L_n U_n E\), so the mean of the other time has leading term \(+i\pi L_n U_n E\). At the bounded probe the first-mode errors already carry the full exponential. Both the time displacement and its transverse error must be compared in the translated frame. The stationary equations hold the delayed data fixed in their partial center derivative. Dividing an unprojected error \(v\Delta\) by the jump would fail.

Quantitatively \(e^{10\pi(H+20)+40A}<M\), and, for \(x\ge M^{39}\),
\[
 100\log M+20\log(1+x)\le 43\sqrt{x}<2^{-100}x .
\]
Indeed \(\log M\le(\log x)/39,\ \log(1+x)\le2\log x\). The physical half-graph exponent starts at \(2^{-73}y-1\), leaving room for the rate \(2^{-78}y\). After dividing the three error terms in Revised113 lines 138–142 by \(e^{-Apy}\), the three rates \(2^{-78}, Ap/2,c/4-Ap\) all exceed \(2^{-82}\). The analytic increment half-graph rate before absorbing losses is \(2^{-55}\) per order up to a fixed factor. These tests support the same \(\nu\) for relative errors and analytic increments. The annular costs \(cY,rY\) are integers.

**Line 39 and Revised113, lines 152–174.** For \(R=1+\delta\) and a target \(x=R\xi\) outside the two radius-\(d\) disks, \(|\Re x|\le(R^2+1-d^2)/2\le1-e_0\). With \(\gamma=1.1\), \(|\Im\xi|/\gamma\le1/\gamma<(1-e_0)/R\). Thus the projected width after the thickenings has slack
\[
  \frac{e_0}{2R}-4\frac{e_0}{10000}-\frac{e_0}{100}>\frac{e_0}{4}.
\]
This calculation uses \(\xi\), including the factor \(1/R\). For the union of mesh disks in Section 546 use \(v=(m+S^3)h\). At \(|v|\le1/4\) the scaled distances in the obstacle test are at most \(3/4\) before subtraction of a nonzero period. At \(|v|\ge1/4\) separation from every nonzero period is at least \(e_0/16\) by projection. Everywhere the scaled diameter is at most 21. The lower Lipschitz constant follows from
\[
  (2/\pi)e^{-36}\min(1,e_0/384)>2^{-450},
\]
including the prefactor \(e^{hw_2}\). The derivative gives the upper bound \(e^{24}<2^{35}\). The normal segment, collar and possible radial pieces in the primitive have combined constant below \(2^{1500}\) by Onset112 line 186 with collar fraction \(e_0/10000\). In particular one may use \(c_*\tau_s>2^{-698}\) in that line. The contact correction is far below \(c_*e_0/10000\) because \(H=P^{10000}\). Only the original obstacle must exclude the seed. The added hull containing the seed preimages tests injectivity.

For \(\cos\theta=e_0/1000\), \(\lambda=\pi(1-e_0/8)\), \(\beta=(1-e_0/2)/(2\pi R)\), the ray margin exceeds \(e_0/4\) by \(\sin\theta>.99\), and \(\lambda-AR\beta=3\pi e_0/8>e_0\). The fast unary factor is less than \(3/4\) since \(4\alpha_0-\gamma\lambda>3.8-1.1(22/7)>\log(4/3)\). With the coefficient majorant of Onset112 lines 192–204 the inverse ray margin costs at most \(4/e_0\), and the primitive costs \(2^{1500}H^{-1/2}\). Even after multiplying by \(P\), these costs times the corresponding generator or primitive size fit \(P^{-4}/16\) in the source sum. The comparison index here is \(J=S^{12}\). At \(m\ge M^4\),
\[
 \frac{2e^{-\lambda J}}{1-e^{-\lambda}}<\frac1{8M},\qquad
 \frac{56P(J+S^3)}{m+S^3}<\frac1{8M}.
\]
For the second inequality use \(56P(J+S^3)<M\). The Cauchy coefficient sum is taken on the centered disk of the \(J\)-th approximant. No change of the fixed seed with \(m\) is allowed in telescoping. The directional contour then costs at most \(e^{M^5}\) by the length \(8\pi/(m+S^3)\), the inner radius \(1/(4(m+S^3))\) and the two geometric sums bounded by \(2/e_0,4/e_0^2\). Each direction separately is identified with the physical germ by the positive-mesh comparison and uniqueness of analytic continuation.

**Line 41 and Revised113, lines 177–193.** With \(\tau=2Ad\) one gets \(6\tau<240\cdot 2^{-116}<2^{-108}=\nu r\), \(\tau<\nu/2\), \(\tau<c/2-Ap\) and \(\tau/b_0<\nu/2\) for \(b_0=2^{-13}\). Use the full exponent one in the short proposal increments, yielding decay at least \(1/2\) per order on the short arcs. Denote the later moment index by \(i\). The moment is \(Y_i^{-k}E_{k+1}(\zeta Y_i)\) with \(Y_i=i/r\) after the initial term. Its Taylor sum has geometric ratio at most \(r/b_0=1/32\) before logarithmic splitting. The analytic coefficients of the split cost \((15+\log Y_i)e^{3\tau Y_i}\) as in Onset112 line 46. The factor \(e^{3\tau Y}\) must be retained in the initial term. A requirement \(3\tau Y<1\) would be false. Later terms cost a summable series with exponent at least \(\nu/2\). Together with the initial circle \(e^{70}M^{10}Ye^{2AY}\), short arcs and radial error these fit \(e^{200Y}\) for both analytic coefficients. On the circle the two logarithms have modulus at most \(6+\log(1/\delta)\). The original subtractions cost at most this factor times \(K+L\). The bound \(M_o\le e^{201Y}\) follows.

In the log multiplier only, cancel \(Y_i^{-k}Y_i^k\) before regrouping. The initial Taylor coefficients at \(rY\) are finite telescopes from \(j_\dagger=M^{40}\). This operation never moves the actual jump integral's starting point. Cauchy in the inverse height and the normalized derivative factor \(A\) give the displayed derivative estimate of Revised113. The first prefactor is at most \(Ae^{70} M^4(1+2^{13} M^{40})<M^{45}/2\). The remaining sum, bounding \(e^{2^{13}Au i}\) by \(e^{\nu i/2}\), costs less than \(M^{45}/2\). Thus \(T=M^{45}\) and \(D=2^{13}AM^{40}\) work on both full cuts. The radius \(2d\) used in the endpoint argument exceeds \(\delta\), and the overlap with the continuation rectangle includes the inward radius at each end.

**Lines 43–47.** For \(k_0=2^{245}Y\), \(k_0\delta/4=256Y>201Y\), \(k_0>4D\) and
\[
 32T+64/\delta^2=32Y+2^{476}<33Y<k_0(L-K).
\]
Indeed \(Y>2^{476}\). The jump remainder costs \(2T\int_0^\infty u e^{-ku/4}\,du=32T/k^2\). The normalized outer contour costs \(e^{-k\delta/4}\le64/(k\delta)^2\). The last strict inequality gives error less than \((L-K)/k\). The required physical index is \(k+1\). I find no failed scale inequality in Theorem 139, subject to the underlying analytic constructions. The bound does not use a continuation down to small fixed heights.

## 2. Removing one exponential level

Here is an additional analytic argument for review. It combines the proposed continuation in TransferCheck113 Part 4 with the smaller exponents above. The fixed analytic and critical inputs are those of the preceding proof and Horn109 Parts 1–2. In particular the determinant frame of Chart110 and the critical transverse column of Horn109 play different roles. Retain \(P,H,S,c,p,r,\alpha,\nu,d,\delta\), and throughout this section **replace** \(M,Y\) by
\[
                    M=S^{1000},\qquad Y=M^{45}=S^{45000}.
\]
I get the sufficient index
\[
                     1+2^{245}S^{45000}.
\]
Two estimates from Section 1 must be replaced. In fact \(Q_*^{100}>M\) and \(e^{\pi H}>M\). Using the old product of regular inversions or the trivial first-harmonic bound would invalidate this substitution.

### 2.1 Uniform estimates in critical coordinates

On \(Y_l=w+l\), \(-S\le l\le S\), take \(|\Re w|<12\) and \(29<|\Im w|<H+1\). This includes the original high lines in the open strip. Also consider separately \(100\le l\le S\) with \(|w-\omega|\le2^{-24}\). In the latter case use the branch with \(\Re u\ge50\). Put \(r_l=\max(26,|Y_l|/2)\), and use the two critical coordinates
\[
    f(t_l(d))+e_f b_f,\qquad t_l(d)=\chi(-1)^l u^{-1/2},
       \qquad u=Y_l+d+\sigma(0)\operatorname{Log}u .
\]
Here \(f\) is the degree-60 polynomial of Horn109, \(e_f\) its fixed fast vector and \(b_f\) a physical state coefficient. The critical logarithm is principal. On either strip Horn109 and its reflection give, for \(|d|\le .01\),
\[
   r_l\le|u|\le4r_l,\qquad (r_l/r_{l+1})^{3/2}<1.04
\]
in both directions. For the interval near the real axis the equation maps \(\Re u\ge50\) to itself with derivative bounded by \(2/50\). The upper and lower bounds follow from \(2(\log |u|+\pi)+.01<|u|/2\). The ratio bound also follows directly from \(|r_l-r_{l+1}|\le1/2\). At consecutive sites the critical translation is exactly \(X\) by the small quotient identity of Infinity100. These statements hold on small open enlargements of the closed disks where used.

Use the **actual** residual equations at mesh \(h\), expressed at the critical state coordinates. For \(|h|\le S^{-10}\) the residual changes by at most \(P^{10}|h|\) on the three-variable radius-.01 polydisk in Horn109. The states on this disk have norm below 2. The rate changes by at most \(2P^2|h|\) by Cauchy, and the bounds for the centered blocks and derivatives in Local112 Part 3 fit \(2^{100}\) before the rate change. After multiplication by \(L^{-1}\), the change in derivative on the \(10^{-13}\) disk is below \(10^5 P^{10}|h|\) by Cauchy. In a current solve, use the critical argument \(t_l(d_{l+1})\) and let \(\Delta_l\) be its increment. The preconditioned nonlinear remainder, with the constant mesh error removed, has Lipschitz bound \(.02\) there. With
\[
    E_l=4\cdot10^{-25}(25/r_l)^{30}+P^{10}|h|,\qquad
    A_l=\max(|\Delta_l|,|b_{f,l}|),
\]
the contraction maps the ball \(A_l\le4E_l+|b_{f,l+1}|/4\) to itself. Indeed its image costs at most \(3E_l+|b_{f,l+1}|/6+.02\max(|b_{f,l+1}|,4E_l+|b_{f,l+1}|/4)\). Integrate the derivative of the local inverse \(t^{-2}-\sigma(0)\log(t^{-2})\) to get \(|d_l-d_{l+1}|\le100 r_l^{3/2}|\Delta_l|\).

For the unforced term the sum \(\sum r_l^{3/2}E_l\) is below \(10^{-20}\) by the maximum 106 central sites and the two integral tails of Horn109. The extra term is at most \(10 S^3P^{10}|h|<10^{-20}\). With \(|d_S|\le10^{-4},r_S^{3/2}|b_{f,S}|\le10^{-19}\), summing over any final segment gives
\[
   (1-1.04/4)\sum r_l^{3/2} A_l
       \le8\cdot10^{-20}+(1.04/4)10^{-19}.
\]
Here the sum is over the solved sites only. These bounds close by induction, with every prospective solve ball inside \(10^{-13}\), the inverse time increments in their small branches, and all \(|d_l|<.001\). Uniform contraction gives holomorphy by finite composition. All states have norm below 2. On the last half of the negative part, \(r_l\ge S/5\). For \(|h|\le S^{-100}\), summing the geometric bound of ratio \(1/4\) there gives
\[
 |b_{f,-S}|\le4^{-S/2}+
 \tfrac{16}{3}\big(4\cdot10^{-25}(125/S)^{30}+P^{10}S^{-100}\big)<S^{-25}.
\]

At the matching sites \(l=\pm S\), the derivative matrix \([f'(t),e_f]\) has inverse \(L^{-1}\mathcal C'(f(t))\) of norm below \(10^8\). This follows from the critical inverse and the \(10^6\) derivative bound in Horn109. On the radius-\(10^{-24}\) disk in \(t,b_f\) the derivative of the preconditioned iteration is below \(1/2\) by Cauchy using \(|f|\le.6\) on radius .27 and \(|t|<.21\). A state error below \(10^{-35}\) therefore costs at most \(2\cdot10^8\) times this error in the two coordinates. Conversion of the \(t\) increment to time uses the additional \(100r_l^{3/2}\) factor whenever the time bound is below \(10^{-6}\), as it will be. The local inverse logarithm is continued from the site. In particular the inverse is unique in the indicated coordinate disk.

### 2.2 The real seed and regular inversions

On the real-centered spatial disk, the critical input at \(+S\) is within \(3\cdot10^{-17}(36/(S+20))^{20}<S^{-18}\) of the critical polynomial by Infinity100. Vary the seed input and mesh by at most \(S^{-10}\) about these critical values. The preceding matching test gives \(|d_S|<S^{-7}\) and \(r_S^{3/2}|b_{f,S}|<10^{-19}\). Transport to \(100+w\) as in Section 2.1. At zero mesh and the central input this gives exactly the critical state, by stepwise local uniqueness. To see this, the known critical state is within \(3\cdot10^{-17}\) of the polynomial, and the transported states there are within \(10^{-12}\) by the summed time increments, \(|\partial_Y t|<1\), \(|f'|<5\) and \(\|e_f\|<3\). The critical current Jacobian inverse at the polynomial has norm below 21, with variation below .001 on this state ball as in Horn109 Part 4. The mean derivative between any two solutions is invertible.

The map to \(100+w\) has norm below 2 on the entire data disk. Cauchy on complex affine lines gives Lipschitz cost at most \(10S^{10}\) on the half disk, uniformly in the spatial variable. The remaining at most 100 regular steps cost \((2P)^{101}<S\) by Local112. Thus input radius \(S^{-20}\) and Lipschitz bound \(S^{15}\) suffice to reach the delayed data of the fold, including the mesh variation. On data and stationary unknown disks of radius \(S^{-30}\), bound the two residuals, the first two derivatives in the unknowns, the Lipschitz costs in data for the pair and its first derivative, and the central inverse by \(S^{30}\). Indeed the fixed spatial Cauchy losses and \(2^{300}\) cost of Local112 Part 3 fit \(S^{15}\) in addition to the incoming cost. The same contraction with \(Q=S^{30}\), unknown radius \(Q^{-10}\) and input radius \(Q^{-20}\) gives residual inverse cost \(2Q\) and data Lipschitz cost \(2Q^2\). The displacement of the root is at most \(2Q^{-18}\). The gauge and a further shrinking to \(1/M=S^{-1000}\) thus give the stationary bounds required in Rim112 and Onset112. No exponential product over the entire \(S\)-step corridor enters this calculation.

### 2.3 Continuing the finite projection

Fix \(n\ge M^{40},j=\lfloor2^{-54}n\rfloor, |h|\le c/n\). Consider the maps \(T_{n,\chi}(w,h)\) defined in Rim112 lines 129–137, initially at heights \(\pm H\). We continue only these finite maps in \(w\). Use the two outer portions \(S\le|l|\le n+4\) with the original normalized step, and the interval \(S\) to \(-S\) with Section 2.1. The sign is \(\chi(-1)^l\) throughout. Real window \(|\Re w|\le8\) leaves space for two-site reindexings.

On either outer portion, for \(|d|\le.01\), use \(Z=w+l+d\), \(a=h/(1+h\sigma)\) and the equation \(u=(e^{a(Z+\sigma\log u)}-1)/h\). Set \(\log u=\operatorname{Log} Z+\log(u/Z)\) in the disk \(|u-Z|\le |Z|/4\), with the first logarithm from the relevant half-plane. This is important at negative sites where the disk can straddle the conventional cut. Because \(|hZ|\le2c\), the image deviation is at most \(10\log(2|Z|)+10c|Z|\) and the derivative below \(10/|Z|\). For example write the principal quotient \((e^v-1)/v\) as its exponential integral for \(|v|\le3c\), and use \(|\log u|\le\log |Z|+\pi+1\) and \(|\sigma|\le3\). This gives the analytic branch, including its derivative flow. Adjacent-site continuation uses the same local logarithms. The signed roots obey
\[
     |s_h(Z)|\le10/\sqrt{|l|},\qquad |V(s_h(Z))|\le10^5 |l|^{-3/2}.
\]
At the matching sites \(|V|\ge1/(100 S^{3/2})\) by \(|u|\le4S\) and \(|hu|\le1/10\). **Only at those two sites** use the enlarged mesh disk \(|h|\le S^{-5}\), which still satisfies these estimates. The outer transports have product cost below two at fixed translated bases by the summable generator bound. The accumulated source cost is at most \(10^7P^{20}/\sqrt S<P^{-100}\). The right transport therefore admits all inputs \(|d|,|b|\le P^{-22}\) at the right cut, including the graph, and reaches \(+S\) within \(3P^{-22}\) in both corrections.

At \(+S\) compare \(\varphi(s_h(Y_S+d),h)\) with \(f(t_S(d))\). The difference is at most
\[
       4P(20P/\sqrt S)^{61}+2PS^5|h|<S^{-25}
\]
by the common degree-60 prefix, Cauchy at spatial radius \(1/(2P)\), and the enlarged matching-site mesh disk. The fast physical term costs at most \(10^6 P^{-21} S^{-3/2}\) since the transverse vector is bounded by \(P\). The matching inverse in Section 2.1 bounds both the time change and the weighted fast input by \(P^{-18}\). Thus the central transport is valid.

At \(-S\) write \(d_0\) for its entire outgoing delay. We have \(|d_0|<.001\) and \(|b_{f,-S}|<S^{-25}\). **Shift the outgoing base grid by \(d_0\)**, keeping this shift fixed on the entire outgoing portion for that input. There is no need to insert a delay of size .001 into a chart defined only on \(P^{-1}\). The state differs from \(\varphi(s_h(Y_{-S}+d_0),h)\) by at most \(4S^{-25}\) by the same degree-60 comparison. After division by \(V\) at the translated site this costs less than \(S^{-22}\). The normalized inverse of Chart110 Part 4 on radius \(1/P\) has Lipschitz cost at most \(P^3\) on its half disk by the implicit solve budget of Local112. Both remaining corrections are smaller than \(S^{-20}\). This permits left transport on the shifted grid. The outgoing total graph time is \(d_0\) plus the small graph time on that grid. Its modulus is below one, uniformly on the whole right input polydisk.

On the high line this is the original map. Indeed \(|Y_l|\ge H\) throughout the central interval there. The original states have norm below \(P^{-2}\) by the centered analytic chart, \(|s|\le20/\sqrt H\), and the small correction bound. The critical-coordinate states have the same bound since \(|t|\le\sqrt{2/H}\) and the physical fast coefficient is bounded by \(10^{-17}r_l^{-3/2}\). This last bound follows from the weighted sum and terminal constraint. The mean current derivative between any two such states is invertible, using the equilibrium inverse bound \(2^{1024}\) and the \(2^{100}\) derivative allowances at the actual rate in Local112. With identical right input the physical states therefore agree step by step. At \(-S\) the old small corrections give critical coordinates with time smaller than \(P^{-15}\) by the incoming-site comparison. Their \(t,b_f\) and the new ones lie in the same injectivity disk about \(t_{-S}(0),0\), since a .001 time variation costs less than \(100S^{-3/2}\) in \(t\). The local logarithm inverse recovers the identical time. Thus \(d_0\) is tiny on that line, and the translation identity in Rim112 line 24 yields exactly the old graph time. All constructions are holomorphic in the respective open strips. This proves continuation, without postulating that every infinite trajectory continues down to height 30.

### 2.4 Cost of the vertical sides

For the Fourier integral compare \(T_{n,\chi}(w+2,h)\) and \(T_{n,\chi}(w,h)\). On the high line the first is computed on the \(w\) grid from \(+n+2\) to \(-n+2\) with the same central interval \([ -S,S]\) and the same graph cost \(j\). The character is unchanged by the two-site shift. Equality with this reindexed construction holds on the high line by the preceding uniqueness test and hence on the entire strip by the identity theorem, for each fixed mesh in its disk. In particular one can compare with **common cuts** at \(+n\) and \(-n+2\), including the same choices of logarithm. The two extra incoming steps change the incoming graph at \(+n\) by at most \(10P^{300}e^{-j/2}\) by the divided residual of Rim112. Both inputs lie in the half disk of radius \(P^{-22}/2\).

On this common interval, the total time at \(-n+2\) is holomorphic in the right correction pair on radius \(P^{-22}\) and bounded by one, including the data-dependent shift \(d_0\). Cauchy therefore costs at most \(10P^{22}\) on the half disk. To compare with the two remaining outgoing steps, use graph coordinates on the final portion \(|l|\ge n/2+4\). The shifted base still satisfies the graph disk bound since \(|s|\le40/\sqrt n\) and \(40\sqrt{2^{-54}}<1/10\). There are at least \(n/3\) such steps before the common cut. The factor \(1/2\) per step in Rim112 (3) and the geometric sum of its inhomogeneous term give fast discrepancy at most \(10P^{300}(2^{-n/3}+e^{-j/2})\). The two final time increments use this estimate and keep the outgoing shift fixed. Altogether the two-site time defect is bounded by \(P^{700}(2^{-n/3}+e^{-j/2})\). This argument uses Cauchy on the **total time**, without comparing small corrections at two slightly different grids directly.

The vertical sides in moving a width-two first Fourier integral to height 30 or \(-30\) cancel up to the two-site defect, since its exponential weight is two-periodic. Their total cost is bounded by \(10H e^{\pi H}P^{700}(2^{-n/3}+e^{-j/2})<1\). The moved integral, including its factor \(1/2\), costs at most \(e^{30\pi}\). Hence
\[
                      |U_n|,\ |L_n|\le1+e^{30\pi}
\]
on the full mesh disks needed for the analytic terms. The zero-mesh limits retain their old critical identification by equality on the high lines.

### 2.5 Remaining exponentials

Continue to use the original high lines for the jump comparison and for the increment bounds. In every edge or difference estimate involving the projection weight, the factor \(e^{\pi H}\) now multiplies an exponentially decaying error. The inequality
\[
 e^{100\pi(H+100)} M^{100}(1+x)^{20}<\exp(2^{-100}x)
                    \qquad(x\ge M^{39})
\]
holds by \(H=S^{1/3}\), the logarithmic estimate of Section 1 and \(M=S^{1000}\). This covers the earlier analytic cutoff as well as the physical comparisons. For the geometric remainders on the midline, \(10e^{2\pi(H+2)}v^2<v\Delta\) by \(v\le e^{2A}e^{-Apy/2}\) and \(\Delta=e^{-2^{-78}y}\). At bounded heights, putting \(q=e^{-Apy/2}\) gives \(10e^{2\pi(H+100)}q^4<q^3\). Both follow from \(y\ge M^{45}\). Thus the products used in the mean argument have the original margins. The unweighted first harmonics themselves now use Section 2.4. The earlier seed comparison \(S^2+10H+100\), directional split \(S^{12}\), directional additive constant \(S^3\) and geometric tails at these indices meet the same inequalities as in Section 1. In particular \(\exp(-3S^{12})\ll 1/M\) and \(56P(S^{12}+S^3)<M\). The endpoint and transfer calculations of Section 1 apply without further changes. This completes the smaller sufficient-index argument under the stated analytic and critical inputs.

This additional bound is a hand argument. Its most sensitive interfaces for further review are the identification of the shifted output with the high-line time, the common cut comparison of holomorphic finite maps, and the separation of exponentially weighted errors from the first harmonic itself.
