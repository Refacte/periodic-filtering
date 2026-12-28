# Negative junction, quantitative audit of Theorem 133

Independent check against Sections 530–538 of edition 111, the corrected chart of Section 521 and the two companion audits. This note gives sufficient inequalities for effective estimates. Numerical constants here are generous envelopes, not results of a numerical search for a first alternating index. The normalized jump estimates below can be used in place of inferring effectiveness from an unspecified little-oh.

## 1. Time selection and the cycle

Write $k_0=60$, $V=-s(h+s^2)/(2(1-\sigma s^2))$, $X=-\Phi_1$, $q=\sqrt{-h}$ with positive real part. Use the fixed determinant chart
\[
 {\cal Z}(s,d,b)=\varphi(\Phi_d s)+e(\Phi_d s)V(\Phi_d s)b.
\]
The delayed base is $X(s)$ and the step goes from the delayed state to the current one. Thus $V(X)=X' V$, $\Phi_d X=X\Phi_d$ and the exact translation law is
\[
 T_s(\tau+d,b)=(\tau,0)+T_{\Phi_\tau s}(d,b).
\]
Taking the law first off the zero set of $V$ and then extending holomorphically prevents an illegal inverse at the cycle. The determinant gauge gives $T_s(d,b)=(d,r(h)X'(s)^2 b)$ on that zero set. In particular prescribing the limiting *state* at $q$ alone cannot determine a time. One must shoot with a common terminal time.

Fix a bidisk of corrections of radius $\eta<1/32$ on which Section 521 applies. On smaller base disks take $C\ge1$ bounding the derivative row sums by $1+C|V|,1/3$, and the source $\|T_s(d,0)-(d,0)\|$ by $C|V||s|^{k_0-1}$. All radii can be reduced. These are inequalities between quantities obtained by analytic division, including at the zeros. Use Cauchy bounds on slightly larger disks for the divided expressions. If $P$ bounds the sum of $|V|$ and $M$ bounds $|s|$ along a track, require
\[
 CP\le1/4,\qquad CP e^{CP} M^{k_0-1}<\eta/32 .
\]
Terminal data $(\delta,0)$ with $|\delta|\le\eta/4$ stay within $\eta/32$ of their initial values by induction against that constant comparison sequence. Every product costs at most $e^{CP}<2$. The tails of the source sum give the Cauchy criterion from right infinity and uniqueness for the prescribed limiting corrections. On continuing left the time increments are absolutely summable since the time row is $d+VG$ with bounded $G$. The fast correction tends to zero by convolution of the source against $3^{-j}$.

The limiting time $D^A_\chi(Y)$ is two-periodic by reindexing the entire track and interchanges the characters after one unit. Either character gives the same mean. If $m(\delta)$ denotes this mean, then $|m(\delta)-\delta|\le\eta/32$ and $|m'(\delta)-1|\le1/4$ on $|\delta|\le\eta/8$ by Cauchy. Thus $\delta\mapsto\delta-m(\delta)$ maps the latter disk strictly inside itself and contracts there. The inverse error factor for a proposed zero in the disk is at most $4/3$. All limits are locally uniform in the parameters by the tail estimates below. One may parametrize the mean by $x$ real in $Y=Q'/2+x$, which varies holomorphically in $h$.

The formal correction is well defined. The retained prefix gives a factor $s^{k_0+1}$ and exact evaluation at $h=-s^2$ gives another factor $h+s^2$ by dividing first by the power of $s$ and using that $\mathbb C[[s]]$ has no zero divisors. Divide by $V$ before applying the inverse with invertible constant linear part. Its correction at zero vanishes. At $q,-q$ the fast equation twice gives an invertible factor $1-r(h)^2 X'(q)^2 X'(-q)^2$ since its constant term is $1-r_0^2$. Hence the fast data vanish and the times agree. At $h=-q^2$ each weighted homogeneous piece is an ordinary monomial in $q$, so the identities survive every weighted cutoff $D_j=(d_j,b_j)$. A cutoff in $s$ alone would lack this argument.

The residual $T_s(D_j(X(s)))-D_j(s)$ has weight at least $j+1$ and vanishes at $s=0$ and $h=-s^2$. Divide successively by $s$ and $h+s^2$. The quotient by $V$ has weight at least $j-2$, with no estimate involving the reciprocal distance to a cycle point. On a track with $M\le C_p y^{-1/2}$ and $P\le C_p y^{-1/2}$, $y=1/|h|$, this gives a total error $O_{p,j}(y^{-(j-1)/2})$ for fixed $j$. On the interior track the polynomial comparison has left limit zero and terminal data $(d_j(q,h),0)$. The inverse bound just proved gives this same error in $\delta$. The exterior from any fixed positive fraction of $y$ to infinity then has this error in its terminal corrections. Fixed prefix comparison at the cut, taking as many individual terms as necessary before estimating the geometric tail, gives Section 532. A version using growing $j$ is given below.

## 2. Logarithms and quantitative tail estimates

Set $a=h/(1+h\sigma)$, $Q'=2\pi i/a$. Substitution of $\log u=hY+\log U$ into the $u$ equation gives the $U$ equation exactly because $a(1+h\sigma)=h$. The signs of $s=\chi\exp(-\log u/2)$ therefore depend on the actual lifted logarithm. On $Y=Q'/2+x$ the seeds are
\[
 u_0=-(1+e^{ax})/h\quad (x\ge0), \qquad
 U_0=(1+e^{-hx-i\pi h\sigma})/h\quad (x\le0).
\]
Start with $-\log(-h)$ on the right and $-\log(-h)-i\pi$ on the left, adding the logarithm of the corresponding parenthesis. At zero, addition of $hQ'/2=i\pi(1+h\sigma)$ cancels the $-i\pi$. Both lifted $u$ logs differ from $-\log(-h)+\log 2$ by $o(1)$, so the local uniqueness disk identifies them exactly. The reflected connection with $-Q'/2$ has the same entire right seed at the same $x$ and the opposite choice of the half turn in the other frame. Continuation by the flow gives identical roots at matching $x$. This checks the reality condition on the selected mean.

Here are explicit ways to make all little-tail tests strict. Take $0<p<10^{-4}$, $b_*=p/1000$, $|\sigma|\le2$, $y\ge10^8/p$, $|a/h-1|\le4/y$, $\Re a\le-p/(2y)$ on the closed left sector. On the interior track for $|x|\le y/2$ the exponentials have positive real part. Beyond that the drop in modulus bounds the two parenthesized factors below by $b_*$, even allowing the $O(1/y)$ term containing $\sigma$. Both are bounded above by 3. For either implicit equation take $m_0$ the modulus of the initial seed. For the $u$ equation assume $|e^{aY}|\le200$ with $Y$ replaced by the relevant shifted argument. For the $U$ equation this factor in the correction is just 1. For seed logs of imaginary part at most 9, on a disk of radius $m_0/4$ about the seed use the log continued from the center. With $m_0\ge2^{24}$ and $|a\sigma|(\log(2m_0)+10)\le1/10$, the correction is bounded by $2000(\log(2m_0)+10)$ and its derivative by $2000/m_0$. These follow by bounding $e^w-1$ by $|w|e^{|w|}$ and differentiating. This is a strict contraction. The log need not stay in any global principal domain. For $x\to+\infty$ use $1+hu=e^{aY}e^{a\sigma\log u}$ and for $x\to-\infty$ use $s=\chi e^{-hY/2}U^{-1/2}$. After enforcing $|\sigma s^2|\le1/2$ one may take
\[
 M\le4/\sqrt{b_*y},\qquad
 |V|\le64(b_*y)^{-3/2} e^{-p|x|/(4y)},\qquad
 P\le 1024 b_*^{-3/2}/(p\sqrt y).
\]
The geometric sums allow arbitrary real offsets of the integer lattice.

On the upper left ray let $h=(-p+i\beta)/y$, $a=(-p'+i\beta')/y'$, and $W=-\Im Q'=2\pi p y-2\pi\Re\sigma$. For $Z=Y-Q'=x+it$ the right seed apart from $a/h$ is $P_0=(e^{aZ}-1)/a$. Its derivative has phase $(\beta'x-p't)/y'$. **Minima** of $\Im P_0$ in the strip occur at phase $2\pi j$ for $j\ge0$ with values
\[
 \beta'y'(1-\exp(-(t/y'+2\pi j p')/\beta'))\ge H-1 .
\]
The derivative of the imaginary part starts negative at the left edge. For the lower bound increase $y$ until $H^2/(2\beta'y')\le1$. The corresponding left seed $P=(1-e^{-hY})/h$, $Y=x-it$, has derivative phase $-(\beta x+pt)/y$. Its imaginary part has **maxima** at $(\beta x+pt)/y=2\pi j$, $j\le0$, of values
\[
 -\beta y(1-\exp((2\pi j p-t/y)/\beta))\le-H+1 .
\]
At the right endpoint $x=4.8y$ use $\Im P/y=-\beta(1-R\cos\theta)-pR\sin\theta$, $R=e^{(px-\beta t)/y}$, $\theta=(\beta x+pt)/y$, giving $<-0.8$. The other extrema at odd multiples of $\pi$ must not be excluded when stating this test. The relevant one-sided bounds suffice.

Choose the upper log of $P_0$ plus $\log(a/h)$ and lower log of $P$. At the common slab $4.6\le\Re Y/y\le4.8$, $-W+H\le\Im Y\le-H$, the argument of $U$ is within $0.2$ of $-3\pi/4$ for large $y$ and $\Im hY$ within $0.2$ of $3\pi/2$. Thus $\log U+hY$ selects the upper log and matches the other solution by the same local disk uniqueness. Removing $Q'$ in the $u$ equation preserves the lifted log and the character. Removing $2\pi i/h$ in the positive $U$ frame changes the sign via $e^{-i\pi}$. Interchanging these operations would change the answer.

For $|Z|\le2y$, $m_0\ge|Z|/8$ follows from $|(e^v-1)/v|\ge e^{-|\Re v|/2}\sin(|\Im v|/2)/(|\Im v|/2)$ for $|v|\le2.1$. Take $|s|\le16/\sqrt{|Z|}$ and $|V|\le8192 |Z|^{-3/2}$ after the above contraction and the exact formula for $V$. For $|Z|>2y$ the right strip has $x>1.7y$ for all sufficiently large $y$. On the left either $x<-1.7y$ or the phase stays in a compact interval separated from $0,2\pi$. Thus $m_0\ge b_*y$ by modulus drop or phase separation. One may use $8/\sqrt{b_* y}$ and $1024(b_*y)^{-3/2}$ with the previous exponential decay factor for $V$ toward each infinite end. On the bounded positive-$x$ part of the left strip no decay factor is needed. Thus both tracks admit
\[
 P\le2^{18}/\sqrt H+2^{16} b_*^{-3/2}/(p\sqrt y).
\]
In the exterior bounded-height tube starting at $X$ sufficiently large compared with the height divided by $p$, the same bound holds with $H$ replaced by $X$. For $x\le y$ use the small $v$ estimate and for $x\ge y$ the modulus drop. These suffice to enclose the critical limit at a fixed collar. First take a large fixed cut $J$ beyond the collar, bound the two discarded sums by the estimates with $X=J$, and bound the terminal time by the interior shooting estimate. On the remaining finite interval use the analytic dependence at zero and Cauchy on a small disk, or interval contraction about the critical roots. Enlarge $J$ before decreasing $|h|$. This order proves termination for every fixed positive tolerance at a regular collar. A simple stationary inverse requires its own nonzero determinant bound on the chosen finite neighborhood.

## 3. An alternative short approximation for effective rates

The following is an auxiliary construction for coefficient extraction. It changes the short analytic polynomials and cut positions in the contour proof, while preserving the formal series and the limiting first harmonics. It avoids needing an explicit optimal coefficient majorant. It does **not** show the original fast rate $.01$ for these different polynomials.

Use Section 536 on smaller polydisks $|s|\le a_1/\sqrt m$, $|h|\le b_1/m$ with margin for $X$ and bounded complex time translations. Keep the prefix fixed. Obtain $C,\nu>0$ such that
\[
 \|D_m\|+m^{-1/2}\|\partial_s D_m\|\le C m^{1-k_0/2},\qquad
 \|\operatorname{res}D_m\|\le C|V|e^{-\nu m},\qquad
 \|D_{m+1}-D_m\|\le C e^{-\nu m}
\]
on the smaller common domains. For explicit losses, use a weighted Cauchy circle of radius 2 after shrinking and absorb each $m^d2^{-m}$ into $C2^{-m/2}$ by the maximum of $x^d2^{-x/2}$ on $[1,\infty)$. On the quotient torus of Section 536 use $|h+s^2|\ge b_2/(2m)$ and $|V|\ge a_2 b_2/(8m^{3/2})$. Only the small-circle proof of Section 421 enters the polynomial majorization. No closeness of its rate to the first obstruction is required.

Use the translated normalized coordinates
\[
 (d,b)=(\tau+d_m(\Phi_\tau s),B+b_m(\Phi_\tau s)).
\]
On smaller disks their change and inverse have norm at most 2 by the derivative bound. The exact translation identity in Part 1 gives
\[
 |\tau'-\tau|\le C|V|(|B|+e^{-\nu m}),\qquad
 |B'|\le r_f|B|+C|V|e^{-\nu m},\quad r_f<1 .
\]
For the change of the fast interpolant bound the derivative by $C\|\partial_s D_m\||V|$ before multiplying by $|\tau'-\tau|$. For example $r_f=2/3$ suffices after shrinking. These coordinates thus permit the polynomial state with zero translated corrections as the terminal proposal and for the short-probe measurement. The translation is exact even when the fast correction is held fixed. The transverse error pays a bounded product in the original normalized coordinates, with no reciprocal $V$.

Take an integer $B_0$ sufficiently large, $N=B_0m$, $c=4.7/B_0$, $m/c\le y\le(m+1)/c$. The short proposal starts at $N+\Omega$ with $D_m$, with the character $(-1)^N$. For $|h|\le4.8/(B_0m)$ and bounded $\Omega$, $|hY|\le4.9$, $|aY|\le5.1$ for large $m$ on the short chain. Now $|(e^v-1)/v|\ge e^{-2.55}\sin(2.55)/2.55>1/100$ for $|v|\le5.1$. The log continued from zero here has imaginary part less than 6 in magnitude. Indeed factor out $e^{v/2}$ and use $\sinh(v/2)/(v/2)=\int_0^1\cosh(tv/2)\,dt$, whose imaginary part has the sign of $\Re v\,\Im v$ off the axes and whose value is positive on the axes. With a sufficiently large collar at $x=\Re Y$ one gets $m_0\ge x/200$, $|s|\le32/\sqrt x$, $|V|\le2^{20} x^{-3/2}$, using the same contraction. At $h=0$ use removable values. The products are bounded after increasing that collar.

All terminal sites in comparing adjacent proposals, including $B_0$ extra steps on the common disk, have $|s|\le C_0/\sqrt{B_0m}$. In the slab of either probe on its entire vertical range, the imaginary phase is separated from $2\pi\mathbb Z$ by the bounds $4.6\le\Re Y/y\le4.8$ and $|\Im Y|\le y+O(1)$. For both bottom tracks at $\Im Y=-y$ the appropriate exponential in the seed is bounded away from unit modulus on the infinite part of the track by the sign of the real exponent. Thus $|s|\le C_0/\sqrt y$ there. These coarse bounds admit an absolute $C_0$, for example 128, independent of $p$ for large $y$ on the rays. The $p$-dependent thresholds may be increased later. Take
\[
 B_0>\max\{(10 C_0/a_1)^2,10/b_1\}.
\]
These tests ensure spare space for $D_m$ at all the stated sites. On $|h|\le4.8/[B_0(m+1)]$ consecutive short chains agree at the common cut to within $C'(B_0+1)e^{-\nu m}$ by summing the extra steps in the normalized coordinates and changing degree. Products and the simple stationary inverse preserve this rate. The critical root and inverse neighborhood can be checked on the fixed regular part, using the tail truncation in Part 2 and Cauchy in the position on an enlarged neighborhood. Each proposal has the same limiting position at $h=0$ up to the exponentially small truncation error. Work with positions directly and set $P_m$ by the exact stationary scalar formula, so the difference of the scalars has the extra factor $h$.

The right end of the slab leaves at least $.03y$ steps for fast damping, and the bottom errors sum against $|V|$. Consecutive character and time comparisons use just one step followed by a bounded product. Take a conservative
\[
 \kappa=\tfrac14\min\{.03(1-r_f),\nu c\}.
\]
Choose $p$ **after** this, with $Ap<\kappa/2$. The absolute side, bottom, composition and stationary residual errors can be bounded simultaneously by $d=D_0e^{-\kappa y}$, increasing $D_0$ and the threshold depending on $p$. The short arcs also have strict exponential margin since $\nu c>Ap$.

On the interior connection and exterior portions outside the central cuts one can now use much smaller degrees $j=\lfloor\alpha n\rfloor$, $n=\lfloor r y\rfloor$ as in Sections 536–538. Here $\alpha$ may depend on $p$ and $r$. By the $C_{p,r}/\sqrt y$ bounds the entire comparison fits the $D_j$ disks. The cycle shooting error is bounded by $(4/3)e^{CP} CP e^{-\nu j}$ with an enlarged $C$. At a short probe the difference $D_m-D_j$ is at most $Ce^{-\nu j}/(1-e^{-\nu})$ by telescoping, since these sites fit even the higher degree. On the full left exterior arc start the comparison at infinity and stop at $N$, using this same switch of degrees. On the positive exterior arc use the zero data at $s=0$. These estimates give all fixed orders of agreement needed in the annular contour. The central block and Fourier projections can use an arbitrarily slow **positive** exponential rate. Their errors are multiplied by the first harmonic weights before division by the leading exponential.

## 4. A bound on the surviving mean

Use $E=e^{-i\pi Q'}=e^{A/h+A\sigma}$, $v=e^{-\pi W/2}$, so $|E|=v^2$. Take $H$ fixed, $\rho=e^{\pi(H+1)}$, $\rho v<1/2$, $W>2H+4$. Assume $|D|,|S|\le1/8$ on the enlarged probe rectangles, from Part 1 and the small interpolant change. Let $d$ bound each two-step discrepancy, the bottom value of $S$, the composition error in
\[
 D^A(Y)=D(Y)+S(Y+D(Y))+\mathrm{error},
\]
and the position error in the stationary comparison. For first harmonics let $e$ bound each discrepancy after projection and removal of its oscillatory factor, including the factor $e^{\pi H}$ when converting a pointwise rim error. Assume $|L_n|,|U_n|\le e^{\pi H}$. Use the same bounds for either character. Here $e$ is a nonnegative error bound.

On $|\Im Y+W/2|\le1$ write
\[
 D=\mu+D_1+R_D,\quad S=S_1+R_S,\qquad
 D_1=\chi U_n e^{i\pi(Y-Q')},\quad S_1=\chi L_n e^{-i\pi Y}.
\]
Here $\mu$ is the mean of $D$ on the central length-two interval. For a centered width-two rectangle use the Cauchy kernel $(\pi/2)\cot(\pi(z-Y)/2)$. The two vertical kernels agree and have modulus at most $\pi/2$ there. The horizontal constant terms average the top and bottom means. Those differ from the midline mean by at most half the intervening height times $d$ by closing the rectangle without kernel. Moving the length-two interval over a bounded real distance costs at most half that distance times $d$. Project on the moving interval, including bounded interval shifts in $e$ for the first harmonics. The geometric series on the near rim has ratio at most $\rho v$. The far rim has distance at least $y-1-W/2$. These facts give, for offsets bounded by 6 and large $y$,
\[
 |R_D|,|R_S|\le R=32(1+y)d+\rho v e+2(\rho v)^2+2e^{-\pi(y-1-W/2)} .
\]
For $S$ the mean is included in this remainder by moving the bottom mean. On the observation strip $|\Im Y|\le1$ for $D$ one can use $R'$ given by replacing $v$ by $v^2$ in the middle terms and the last distance by $y-1$. For the elementary Theorem 133 estimate one uses the constants $\overline{c_1},c_1$ and $e=O_p(y^{-1/2})$. For the strengthened estimate use $U_n,L_n$ and $e=O_p(\exp(-\nu' y))$ with $\nu'>0$ independent of the rate comparison $Ap<\kappa$.

Averaging the composition first gives $|\mu|\le \rho v+R+d$, hence $|D|\le M_1=2(\rho v+R)+d$ on the middle line. Cauchy gives $|R_S'|\le4R$ there. The second order Taylor remainder in $S(Y+D)$ is at most $4(\rho v+R)M_1^2$ by the radius-one disk and $|D|\le1/8$. The mean of $S$ costs at most $32(1+y)d$. The product $\mu S_1'$ integrates to zero over two units, while $S_1'D_1=-i\pi L_nU_n E$ identically. Thus
\[
 |\mu-i\pi L_nU_n E|\le E_\mu
 =33(1+y)d+\pi\rho v R+4RM_1+4(\rho v+R)M_1^2 .
\]
This is why imposing zero mean at the probe would give an incorrect residue. Every term permits division by $v^2$. In particular
\[
 d/v^2\le D_0 e^{2A}\exp(-(\kappa-Ap)y)
\]
for $|\sigma|\le2$. The contribution of the first-harmonic replacement to $R/v$ and $R'/v^2$ costs only $\rho e$, with no comparison between $\nu'$ and $Ap$.

At $Y=N+\Omega_-$ the character $(-1)^N$ cancels the integer phase. The short position and the full position obey $\Omega_m-\Omega_-=D(Y)+O(d)$ by the simple stationary inverse with translated time. Hence, taking $|\Im\Omega|\le1$ throughout the segment between the positions, the normalized scalar error against Section 538 is at most
\[
 \left|\frac{F_- - P_m}{h e^{A/h}}-
 \tfrac12 e^{A\sigma}U_n(e^{i\pi\Omega_n}+i\pi L_n)\right|
 \le\frac{e^{2A}}2
 \left(\frac{R'+E_\mu+d}{v^2}+\pi\rho |\Omega_--\Omega_n|\right).
\]
Use $d+R'+E_\mu+(\rho+\pi\rho^2)v^2$ for the difference from $\Omega_m$ and add the geometric tail of the short increments from $n$ to $m$. A larger fixed bound for the imaginary parts can be accommodated by enlarging the observation strip and $\rho$.

Finally the upper boundary of the left sector runs outward. For $d_t=t+A$ inward the upper integral has prefactor $+1/(2\pi i)$ and leading integral $-\log d_t$ plus a finite part. Pairing with its reflected partner and using the physical multiplier $e^{-A/2}$ gives
\[
 -\frac{e^{A(\rho_c-1/2)}}{2\pi}
 \Im(\overline{c_1}e^{i\pi\omega}+i\pi |c_1|^2).
\]
This confirms the sign of both terms and the positive total in the accompanying endpoint enclosure. On any smaller wedge $|\arg d_t|\le\theta<\arcsin p$, a $y^{-1/2}$ remainder after normalization has differentiated integral bounded by a constant times $|d_t|^{-1/2}$. Integration gives the asserted finite part and square-root error. These estimates supply the left-junction contribution to an effective onset calculation. One still needs bounds from the remainder of the contour, both mesh multipliers and coefficient extraction to state a certified numerical index.

