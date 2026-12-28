# A signed junction test for the physical series

Parts 1–3 give the contour implication. [Passage109.md](Passage109.md) proves its hypothesis with the signed coefficient from [Horn109.md](Horn109.md). The required estimate is for a projected physical scalar after the stationary solve. A large discrepancy of the remote pair in norm is insufficient. We retain the exact physical branch on the right sector and shrink the short arc angle only as needed. All other analytic inputs are those of [Theorem 100](Regular105.md), [Theorem 117](../paper/Physical108.tex) and the [angular estimates](Critical110.md).

## Statement

Write \(E(h)=1-e^{-h}\), \(F(h)=\mathcal H(E(h))\) on the selected branch, and \(P_m(h)\) for the short regular proposal in §480 expressed in \(h\), with terminal degree \(m\) and distance \(\lfloor\rho m/D\rfloor\). Use
\[
 D=23\pi/20,\quad \rho=3\pi/2,\quad
 R_*=.445D,\quad L_*=D\rho/2,\quad \tau=2\pi^2 .
\]
Choose a fixed
\[
 0<p<R_*/(\tau-L_*),\qquad z=p+i\sqrt{1-p^2}.
\]
The upper bound on \(p\) is approximately .1432. Choose \(c<D\) sufficiently close to \(D\), as made precise in Part 2. The proposals and the physical solution commute with complex conjugation since they are real on the positive axis and continue on conjugation-symmetric domains.

Assume for \(m\to\infty\) and \(m/c\le y\le(m+1)/c\) the uniform upper-ray estimate
\[
  F(z/y)-P_m(z/y)=\frac{z}{y}e^{-\tau y/z}\big(C+r(y)\big),
     \qquad \sup_{[m/c,(m+1)/c]} |r|\longrightarrow0 .             \tag{1}
\]
At shared endpoints use either one-sided value for integration. This hypothesis includes a phase, not just an estimate of the modulus. The lower-ray relation follows by conjugation. Write \(B_h=\mathcal B_h F\), \(B_\epsilon=\mathcal B_\epsilon\mathcal H\) for the derivative Borel germs.

Then both germs continue along \([0,\tau)\). As real \(t\uparrow\tau\), put \(d=\tau-t\). With \(a_h=1,\ a_\epsilon=e^{\tau/2}=e^{\pi^2}\), one has for \(b=h,\epsilon\)
\[
 \boxed{\quad B_b(t)=a_b\frac{\Im C}{\pi}\log d+o(|\log d|),
 \qquad d B_b'(t)\longrightarrow -a_b\frac{\Im C}{\pi} .\quad}      \tag{2}
\]
If \(r(y)=O(y^{-\delta})\) for some \(\delta>0\), or more generally \(\int^\infty |r(y)|\,dy/y<\infty\), the remainder after the logarithm has a finite limit. Without such information, an \(O(1)\) remainder is not asserted. The asymptotics are radial. No arbitrary punctured-neighborhood continuation is claimed.

In particular \(\Im C\ne0\) implies
\[
 \mathfrak b(\mathcal H)\le 2\pi^2,\qquad
 \limsup_{n\to\infty}\left(\frac{|B_n|}{n!}\right)^{1/n}
          \ge \frac1{2\pi^2}, \qquad
 \limsup_{n\to\infty}|B_n|^{1/n}=+\infty.
\]
This proves ordinary divergence under (1) and nonreality. The statement does not exclude a closer nonreal singularity. It does not assert equality of the Borel radius or an asymptotic for each Taylor coefficient. If the jump is first computed for the position \(\Omega\) with the same analytic gauge and the convention actual minus short, multiply its coefficient by \(-1/2\) to obtain \(C\), by §420.

## 1. Defining the contour and identifying the germ

All sufficiently small \(h\) in the closed right sector \(\Re(h/|h|)\ge p\) satisfy \(|\arg E(h)|\le\theta<\pi/2\) for some fixed \(\theta\) slightly above \(\arccos p\), because \(E(h)/h\to1\). Choose the angle and radius with slack. Theorem 100, specifically [Regular105.md](Regular105.md), lines 24–29, gives holomorphy of \(F\) on a punctured open enlargement of this sector, the all-orders estimates, and \(F(h)=O(h)\). We use only a fixed sector. There is no limit in \(p\). The sector need not reach the imaginary axis.

The short \(P_m\) are holomorphic on \(|h|\le c'/m\) with \(c<c'<D\) for all sufficiently large \(m\). For some \(\kappa>0\) their increments are \(O(e^{-\kappa m})\) on \(|h|\le c'/(m+1)\). If starting with the disk in \(\epsilon\), use a still larger constant below \(D\) before composing by \(E\). The coefficientwise limit is the formal expansion of \(F\) by §480 and formal composition. For each fixed integer \(N\ge1\) one has
\[
  F(h)-P_m(h)=O_N(m^{-N})\quad (|h|=c/m,\ \Re(h/|h|)\ge p).        \tag{3}
\]
Indeed the true expansion has this error. In \(P_m\), the Taylor remainders of the increments from each fixed late index \(j\) through \(m-1\) are bounded by
\[
 C e^{-\kappa j}\frac{(c(j+1)/(c' m))^N}{1-c/c'} .
\]
The sum is \(O_N(m^{-N})\) and so is the remainder of the fixed starting proposal. The missing coefficients below \(N\) in the increment tail from \(m\) to infinity contribute \(O_N(e^{-\kappa m/2})\) by Cauchy. This argument avoids assuming an exponentially accurate short proposal throughout the wide right sector.

On \(|h|=c/m\), set \(U_m=F\) on the right arc and \(U_m=P_m\) on its complement. In this proof the right arc consists of \(\Re(h/|h|)\ge p\). For \(b=h,\epsilon\) put \(E_h(h)=h,\ E_\epsilon(h)=E(h)\) and
\[
 K_b(t,h)=\frac{E_b'(h)}{E_b(h)^2}e^{t/E_b(h)},\qquad
 I_{m,b}(t)=\frac1{2\pi i}\int_{|h|=c/m} U_m(h)K_b(t,h)\,dh.
\]
The circles are positive. Every \(I_{m,b}\) is entire in \(t\). Using \(P_m\) all around the circle instead gives the derivative Borel transform of its corresponding analytic germ, by Cauchy and the local change of variable \(E_b\). In every fixed degree \(j\) in \(t\), the change to \(I_{m,b}\) costs \(O_{N,j}(m^{j+1-N})\) by (3). Hence if a normal limit exists near \(t=0\), its Taylor coefficients identify exactly the desired germ. This reasoning does not integrate the sectorial \(F\) through the puncture.

## 2. Separating the two boundary rays

For bounded \(t\) and small \(h\)
\[
 K_b(t,h)=h^{-2}e^{t/h}A_b(t,h),\quad A_h=1,\qquad
 A_\epsilon=\frac{h^2 e^{-h}}{(1-e^{-h})^2}
      \exp\!\left[t\left(\frac1{1-e^{-h}}-\frac1h\right)\right].
\]
The multiplier extends holomorphically to zero with \(A_\epsilon(t,0)=e^{t/2}\) and \(A_\epsilon(t,h)=e^{t/2}+O(h)\), also after a \(t\)-derivative on compact sets. This gives the leading mesh factor directly without a formal interchange at a singularity.

Fix a sufficiently late \(m_0\). In each annulus \(c/(m+1)\le|h|\le c/m\), write \(O,I\) for old outer and inner arc integrals, both counterclockwise, and \(J\) for the old radial sides with positive sector orientation. There is no pole in that annular sector, so \(O-I+J=0\). Consequently \(I_{m+1,b}-I_{m,b}\) is the inner arc difference **plus** the radial sides. The right inner difference vanishes identically. For \(h=c\zeta/(m+1)\), \(|\zeta|=1\), \(q=\Re\zeta\le p\), the left inner difference costs the bound in §480
\[
 C_\delta\exp[-m(.445+\rho q_+/2-\delta)] .
\]
The same bound holds in the \(h\)-parameter by the proof of §480. Indeed the two scaled \(h\)-arguments tend uniformly to \(c\zeta\) and the angle-dependent bound uses exactly those arguments. It also follows by allowing an arbitrarily small change of radius and angle after applying \(E\).

At limiting \(c=D,\delta=0\) the minimum exponential margin on the short arc for \(0\le t\le\tau\) in units of inverse \(h\) is
\[
 \min_{-1\le q\le p} (R_*+L_* q_+-\tau q_+)
                    =R_*-(\tau-L_*)p>0 .
\]
Choose \(\delta>0\) with \(\delta D\) smaller than half this margin, then \(c<D\) sufficiently close for the §480 estimates and a strict positive remaining margin. A fixed open neighborhood of the whole closed segment therefore has normally summable short-arc contributions, since each factor from \(dh/h^2\) costs only \(O(m+1)\). The starting \(I_{m_0,b}\) and their sum define a holomorphic function \(L_b\) there, with bounded derivatives near \(\tau\).

On the upper side of the right sector the positive orientation is inward, so \(h=z/y\) with \(y\) increasing and \(dh/h^2=-dy/z\). The lower side is outward. Combining the opposite contributions from the short sector leaves the difference \(F-P_m\) on each positively oriented right side. By (1), normal summation therefore gives
\[
 B_b(t)=L_b(t)+J_b(t)+\overline{J_b(\bar t)},\qquad
 J_b(t)=-\frac{1}{2\pi i}\int_{m_0/c}^\infty
  e^{-(\tau-t)y/z}\,(C+r(y))\,A_b(t,z/y)\,\frac{dy}{y}.               \tag{4}
\]
The upper integral converges normally where \(\Re((\tau-t)/z)>0\), and its reflected partner where \(\Re((\tau-t)/\bar z)>0\). Their common domain near the real interval contains every \(0\le t<\tau\). The germ identification in Part 1 applies. The exact opposite orientation at the lower ray matters, as does conjugation of \(1/(2\pi i)\).

## 3. The signed singularity and what can cancel

For \(Y=m_0/c\) and \(d=\tau-t\downarrow0\),
\[
 \int_Y^\infty e^{-d y/z}\,\frac{dy}{y}=-\log d+O(1).
\]
In fact substitution \(v=dy\), and subtraction of 1 on \(0<v\le1\), give a finite constant after adding \(\log d\), since \(\Re(1/z)=p>0\). With \(r(y)=o(1)\) the error in this integral is \(o(|\log d|)\) by splitting at a fixed large \(y\), then making the bound beyond it arbitrarily small. The multiplier error \(O(1/y)\) gives an absolutely integrable remainder. Replacing \(e^{t/2}\) by \(e^{\tau/2}\) in the leading term costs \(O(d|\log d|)\). For a derivative, the kernel derivative contributes \(y/z\), and
\[
 \frac{d}{z}\int_Y^\infty e^{-d y/z}\,dy=e^{-dY/z}\longrightarrow1.
\]
Here the error with \(r(y)\) tends to zero by the same splitting and \(d\int_Y^\infty e^{-p d y}dy\le1/p\). All terms from the derivative of the multiplier or the \(1/y\) error vanish after multiplication by \(d\). Adding the reflected integral yields (2). In particular the coefficient of \(\log d\) has the same sign as \(\Im C\) for the convention (1). It changes sign if the order of subtraction is reversed.

If the difference has the form \(F-P_m=h C e^{-\tau/h}\) with a real \(C\), the leading logarithms disappear. In the pure \(h\)-transform the corresponding two integrals together extend analytically across \(t=\tau\), since their derivatives are constant multiples of
\[
              \frac{e^{-dY/z}-e^{-dY/\bar z}}{d}
\]
with removable singularity. As a control, taking \(P_m=0\) and \(F=h C e^{-\tau/h}\) throughout the right sector satisfies the all-orders matching and exactly this jump, while the formal series is zero. Thus a lower bound on the size of one junction or either of the two separate transforms would not suffice.

**Weaker hypothesis.** Formula (2) still holds if the quantity \(y e^{\tau y/z}(F(z/y)-P_m(z/y))/z\) is bounded and has Cesàro mean \(C\) at infinity. The normal estimates use boundedness only. For the scaled derivative, the primitive of the centered quantity is \(o(y)\). Integration by parts gives an error bounded on the tail by \(o(1)\) since \(d^2\int_Y^\infty y e^{-pdy}dy\le p^{-2}\). Integrate the scaled derivative asymptotic once to recover the logarithm with the stated small-oh remainder. A finite constant after subtraction would require further control.

The physical input for the contour argument is (1) or its weaker alternative with \(\Im C\ne0\). A contour norm upper bound by itself does not supply that input.

## 4. A quantitative version of the physical matching estimate

The preceding contour argument is independent of the mechanism yielding (1). This section sharpens the error in that hypothesis for the passage constructed in [Passage109.md](Passage109.md) and [Horn109.md](Horn109.md). It uses their fixed small \(p>0\), the uniform projected-orbit estimates, the exponentially accurate return-free block, the bottom estimate and the holomorphic stationary solve. We need no derivative of an infinite orbit with respect to the mesh. The key is to differentiate a **finite central block** on a small disk in its own mesh variable.

Keep \(\tau=2\pi^2\) for the action. Write \(T=2\pi i/h\) for the spatial period, \(h=z/y\) as in (1), and take the upper edge of the spatial rectangle at \(\Im Y=\Im T-H\) for fixed \(H\ge27\). Its real parts satisfy \(\Re Y=\rho m/D+O(1)\). Put \(Z=Y-T=x-iH\). The rightward sequence has sites \(Z+j=x_j-iH\), \(x_j=x+j\), \(j=0,1,\ldots\). It starts a distance comparable to \(y\) to the left of zero. All constants may depend on \(p,H\). The estimates are uniform in the fractional part of \(x\), the parity, the bounded offsets of the rectangle and \(m/c\le y\le(m+1)/c\).

Use the same exact gauge for the degree-60 chart \(f_h\) as for the short chart of degree \(m\). In the translated variable take
\[
 P_h(W)=\frac{1-e^{-h W}}{h},\quad
 V=U^{h\sigma/(1+h\sigma)},\quad
 U=P_h(W)+(V-1)/h,\quad
 t_{s,h}(W)=s e^{-hW/2}/\sqrt U .
\]
Here \(P_h(W)\) denotes only an elementary coordinate function and the index \(h\) distinguishes it from the proposal \(P_m\). At \(h=0\) use the removable values, including the log term in the equation for \(U\). The large branch of \(U\) agrees with the one at \(W+T\) on the upper edge by the passage proof. Consequently the half-exponential changes the sign exactly. At site \(j\) the appropriate character on \(Z+j\) is \(s_j=-s(-1)^j\) if the original character at \(Y\) is \(s\).

### 4.1. The finite central map

Fix a large real \(L\), with \(L>2H\), and retain sites \(-L\le x_j\le L\). Use one further site on the right as input, and the leftmost retained site as output. In this finite calculation **freeze** \(x,H,s_j\) and the indices. Vary the mesh in the translated coordinates, with no occurrence of \(T\). Denote this variable by \(h'\). At each site use the two correction coordinates
\[
 f_{h'}(t_{s_j,h'}(Z+j+d_j))+e_f b_j,\qquad
 r_j=\max(26,|Z+j|/2),\quad w_j=r_j^{3/2}.
\]
Use the fast column of the passage construction. The same estimates hold for a holomorphic perturbation of that column equal to \(e_f\) at zero.

There is an absolute small \(\delta>0\) such that for all sufficiently large \(L\) the output time \(D_L(h')\) with zero input is holomorphic and uniformly bounded for
\[
                             |h'|<\delta/L^2.                 \tag{5}
\]
The input-to-output map for \((d,w b)\) is uniformly Lipschitz on a fixed smaller polydisk about zero. Here is a verification of both assertions.

For \(|d|\le .01\), \(W=Z+j+d\) has \(|W|\le 2L\) including the input site. Uniformly on (5),
\[
 |P_{h'}(W)-W|\le |h'||W|^2 e^{|h'W|}/2=O(\delta).
\]
The critical solution \(u=W+\sigma(0)\log u\) has \(\Im u\le-26.99\), \(r_j\le |u|\le4r_j\) by Horn109. On \(|U-u|\le .1\) the correction in the equation for \(U\) differs from \(\sigma(0)\log U\) by \(O(|h'|\log^2(2L))\). It has derivative in \(U\) of modulus below \(1/8\), by \(\sigma(0)<2\) and the displayed lower bound on \(|u|\). Take \(\delta\) small and then \(L\) large. Contraction gives \(|U-u|\le .01\), with the same principal logarithm throughout. In particular
\[
  |t_{s_j,h'}(W)|\le 1.002/\sqrt{r_j}<.2 .
\]
This is the branch used on the actual edge when \(h'=h\) lies in (5), by the same fixed point and sign. The adjacent coordinate identity persists either by the small-quotient formula of the passage or by analytic continuation of that formula. Explicitly, for \(u_*=e^{h' W}U\) the adjacent quotient \(q=u_*(W+1)/u_*(W)\) has small log \(h'+\log U(W+1)-\log U(W)\). The identity \(1+h'u_*=e^{h'W}V\) then gives the shift equation of [Chart102.md](Chart102.md), with the branch near \(q=1\). The small-log bound follows from \(|u(W+1)-u(W)|\le26/24\) and the two .01 perturbations.

The matrix, nonlinear and defect estimates of Horn109, Parts 1 and 2, persist. In detail, the linear inequalities there are strict on \(|t|\le .2\) and involve analytic finite-chart data. The nonlinear Lipschitz estimate has slack also with \(2\cdot10^5\) in place of \(10^5\) in that proof. The analytic defect divided by \(t^{61}\) has a removable singularity jointly in \(t,h'\), by exact cancellation through degree 60. Its bound at zero mesh thus yields
\[
 \|\mathrm{defect}\|\le 5\cdot10^{-25}(5|t|)^{61}
                 \le 8\cdot10^{-25}(25/r_j)^{30}=E_j'
\]
for large \(L\). For the time change,
\[
 \frac{\partial_W t}{t}=
       -\frac{V}{2((1+h'\sigma)U-\sigma V)}.
\]
The reciprocal derivative has modulus at most \(100w_j\) in the same \(d\)-disk by \(|U|\le4r_j+.01\), \(V=1+o(1)\) and the formula for \(t\). A local inverse continues along the short increment segment by integrating its bounded derivative, since the total displacement stays inside the disk. Thus if \(\Delta_j\) is the change in chart argument at this step, the estimates are
\[
 \max(|\Delta_j|,|b_j|)\le |b_{j+1}|/4+4E_j',
 \qquad |d_j-d_{j+1}|\le100w_j|\Delta_j|.                 \tag{6}
\]
As in Horn109, the ratio of consecutive \(w_j\)'s is below \(1.04\) in either direction. The unforced sum \(\sum w_j E_j'\) is below \(2\cdot10^{-20}\). This proves the induction on the fixed small input polydisk \(|d|\le .001,\ |w b|\le10^{-18}\), including all smallness conditions of the local inversions. It bounds both outputs uniformly. Holomorphic dependence on the two scaled inputs and Cauchy on smaller disks prove the length-independent Lipschitz bound. Holomorphy in \(h'\) follows at every step by the same contractions. This proves (5).

For \(|h|\le\delta/(2L^2)\), Cauchy on this finite map gives
\[
                         |D_L(h)-D_L(0)|=O(|h| L^2).       \tag{7}
\]
No moving floor or translating period is differentiated in (7).

### 4.2. Discarded parts of the orbit

The cost of either discarded end in the time coordinate is \(O(L^{-27})+O_p(y^{-28})\) for \(L\ll\sqrt y\) and \(L\to\infty\). For the critical comparison omit the last term. We detail this step because the outgoing transverse coordinate at the left end of a truncated block need not vanish.

Use weights comparable to \(|U|/|t|\) on the actual edge, as in the projected one-step estimates, and \(w_j\) on the critical edge. Write \(B_j\) for the weighted modulus of the fast coefficient and \(A_j\) for the weighted defect bound at site \(j\). With a fixed \(q<1\) the estimates take the form
\[
 B_j\le q B_{j+1}+C A_j,\qquad
 |d_j-d_{j+1}|\le C(B_{j+1}+A_j).                         \tag{8}
\]
Indeed the fast gain is at most \(1/3\) in the argument projection with strict slack, adjacent actual weights have ratio below 2 in either direction, and the reciprocal derivative is bounded by a fixed multiple of the weight. For the weight ratio one may use
\[
 U'=e^{-hW}U/(U-\sigma V/(1+h\sigma))
\]
and the formula for \(t'/t\) above along a unit segment, with \(|U|\ge25\), \(|e^{-hW}|\le1.1\), \(V=1+o(1)\). Bounded small translations preserve the estimates. On the central block these weights are uniformly comparable to \(w_j\), so one may switch norms at its two endpoints with a constant factor only.

On \(|x_j|\le\delta_1 y\) for fixed sufficiently small \(\delta_1>0\), \(|U|\asymp 1+|x_j|\) and \(|e^{-hW/2}|\asymp1\). Indeed \(P_h(W)=W(1+O(\delta_1)+o(1))\), the correction is \(O(1+\log |U|)\) and \(|U|\ge25\). Thus \(A_j=O((1+|x_j|)^{-28.5})\) by the degree-60 defect bound, even using only its power 60. The critical version holds on the full line. In the remaining actual range \(|U|\asymp_p y\). To check this, for \(x_j\ge\delta_1 y\) the modulus of \(e^{-hW}\) is bounded strictly below one for fixed \(p>0\). For \(x_j\le-\delta_1 y\) the scaled real parts lie in a compact negative interval, and the limiting exponentials have modulus strictly greater than one. The \(O(\log y)\) correction is harmless. On that range the full degree-61 estimate gives
\[
 A_j\le C_p y^{-29} e^{-30p x_j/y}.
\]
Its sum is \(O_p(y^{-28})\) by geometric summation on the positive end and by the \(O(y)\) length on the negative end.

It follows by summing (8) from vanishing corrections at the right that the actual and critical inputs at the central cut each cost \(O(L^{-27})+O_p(y^{-28})\) in scaled units. Use the uniform Lipschitz estimate to replace them by zero. At the leftmost retained site, iterate the first bound of (8) to the right over \(\lfloor L/2\rfloor\) sites. The local defects give \(O(L^{-28.5})\) there by a geometric sum, and the incoming bounded \(B\) gives \(O(q^{\lfloor L/2\rfloor})\). Hence the outgoing fast coefficient in scaled units is also \(O(L^{-27})\). Summing (8) over the remaining left segment gives the asserted cost in time, all the way to the observation point on the actual edge or to minus infinity on the critical edge. This last argument uses the actual bounded solutions before replacing their central inputs.

Take \(L=y^{1/4}\). Equations (7) and (8) show that the degree-60 time on the top edge equals \(D_{-s}(Y-T)+O(y^{-1/2})\), with the notation of Horn109. At the observation point replacing the degree-60 projection by the degree-\(m\) projection costs only \(O(y^{-4})\) in time. Indeed \(|t|\asymp y^{-1/2}\), and both charts agree through degree ten with remainders \(O(|t|^{11})\) on this block by §479. Inverting the projection along the fast column costs a bounded factor in chart argument by transversality and \(O(y^{3/2})\) in time. Transversality of the higher chart follows from the same prefix bound and Cauchy on a slightly larger disk using the strict terminal margin. If the two projections use fast columns differing by \(O(h)\), the extra cost in time is \(O(|h| B_j)=O(y^{-1})\), which also suffices.

### 4.3. Retaining the error through the stationary solve

For clarity, the period rectangle uses the kernel
\[
             \cot\big(\pi(Y-Y_0)/2\big)+i
\]
with prefactor \(1/(4i)\), vertical sides one real unit from \(Y_0\) and positive orientation. Here \(Y_0\) ranges over the bounded-height terminal observation disk. On the top the kernel is \(O(e^{-\pi(\Im T-H-\Im Y_0)})\). The uniform error just proved therefore contributes \(O(y^{-1/2}e^{-\tau p y})\). The bottom and side errors from the return-free block are exponentially smaller for the fixed \(p\) chosen in the passage. Integrating the periodic critical function on top yields \(D_{-s}(Y_0-T)\), by closing downwards and using periodicity on the two sides. With \(c_1\) the first coefficient of \(D_+\) in Horn109, the degree-\(m\) time thus satisfies
\[
 d_s(Y_0)=-s c_1 e^{-i\pi Y_0} e^{-\tau/h}
                         +O(y^{-1/2}e^{-\tau p y}) .       \tag{9}
\]
The higher harmonics have cost \(O(e^{-2\tau p y})\).

In transporting this estimate to the stationary collar, retain the **exact shifted argument** in the short orbit. Only the exponentially smaller transverse error pays the polynomial transport factor. At the delayed terminal point \(Y_0=\Omega+j\) the character is \((-1)^j\) for the positive fold, so the first factor \(-s e^{-i\pi Y_0}\) is \(-e^{-i\pi\Omega}\). The stationary equations use the argument through their delayed data. Their simple simultaneous zero in position and stationary variable therefore gives
\[
 \Omega_*(h)+d_s(\Omega_*(h)+j)
                         =\Omega_m(h)+O(e^{-\kappa y}),\qquad
                         \kappa>\tau p,
\]
as in the passage proof. This comparison evaluates the short stationary system at the shifted position, so the \(O(y^{-1/2})\) in (9) incurs no polynomial loss. The regular expansion and analytic gauge give \(\Omega_*(h)=\omega+O(h)\). Inserting (9) in §420 proves (1) with
\[
                C=-\tfrac12 c_1 e^{-i\pi\omega},
                \qquad r(y)=O(y^{-1/2}).                   \tag{10}
\]

### 4.4. The finite part and a signed subsequence

Write \(L_b=a_b\Im C/\pi\). For some real constants \(D_b\), (10) sharpens (2) to
\[
 B_b(\tau-d)=L_b\log d+D_b+O(|d|^{1/2}),\qquad
 B_b'(\tau-d)=-L_b/d+O(|d|^{-1/2}) .                     \tag{11}
\]
Here \(d\to0\) in any fixed closed sector \(|\arg d|\le\theta<\arcsin p\), with principal log. In (4) and the reflected integral both exponential factors are bounded by \(e^{-c_\theta |d| y}\) for some \(c_\theta>0\). After differentiation the remainder from \(r\) costs \(O(\int_Y^\infty y^{-1/2}e^{-c_\theta |d| y}\,dy)=O(|d|^{-1/2})\). Multiplier corrections and their derivatives cost at most \(O(1+|\log |d||)\) besides the explicit pole. Thus the derivative estimate follows directly. Integrate the derivative after subtracting the pole, first radially on the positive line and then along arcs of radius \(|d|\). This proves the common finite limit and the error in (11). The sector need not surround the singular point.

In the physical mesh, the sign from Horn109 has a further consequence even without identifying the full radius of the Borel series:
\[
 \boxed{\displaystyle
 \limsup_{k\to\infty}\frac{k\tau^k B_{k+1}}{k!}
                   \ \ge\ -L_\epsilon
                   =-\frac{e^{\pi^2}}{\pi}\Im C>241 .}    \tag{12}
\]
The last inequality follows already from \(-\Im C>.03927\), \(3.14159<\pi<3.14160\) and the exponential series through degree 24 at \(3.14159^2\). In particular the conclusion certifies infinitely many **positive** coefficients at the indicated factorial scale. It does not state eventual positivity.

Indeed \(B_\epsilon(\tau x)=\sum_{k\ge0} b_k x^k\) as germs with \(b_k=\tau^k B_{k+1}/k!\). If this series has radius one, compare on \(0<x<1\) with \(\sum_{k\ge1}x^k/k=-\log(1-x)\). An eventual bound \(k b_k\le M<-L_\epsilon\) contradicts (2). A larger radius is excluded by (2).

If the radius is \(R<1\), even an eventual finite upper bound \(k b_k\le M\) is impossible. Otherwise subtract the germ from \(-M\log(1-x)\) and adjust finitely many coefficients by a polynomial to obtain a series \(\sum a_k x^k\) with \(a_k\ge0\), radius \(R\), and analytic continuation through the positive point \(R\) by Part 2. For each \(j\), the \(j\)th derivative divided by \(j!\) at \(R\) equals \(\sum_{k\ge j}\binom{k}{j}a_k R^{k-j}\), by monotone convergence from below. Sum these identities against \(v^j\) for small \(v>0\) inside the continuation disk. Nonnegativity permits summation in either order and forces \(\sum a_k(R+v)^k<\infty\), a contradiction. Apply the same proof to the negative germ. In this smaller-radius case \(\limsup k b_k=+\infty\) and \(\liminf k b_k=-\infty\). The signed result only requires the logarithmic leading term of (2).
