# From the critical translation to the physical jump

The notation and coefficient $c_1$ come from [Horn109](Horn109.md). The required contour convention is (1) in [Jump109](Jump109.md). This proof supplies that hypothesis. We use a long complex spatial interval, but use the short proposal for the parameter contour. All limits below are for fixed positive $p$, chosen sufficiently small once. Constants need not remain bounded as $p$ tends to zero.

## Claim

Use $D=23\pi/20$, $\rho=3\pi/2$, $A=2\pi^2$, and the exact gauge of [Regular105](Regular105.md). Put
\[
 z=p+i\beta,\quad\beta=\sqrt{1-p^2},\qquad h=z/y,\qquad
 \tau=2\pi i/h=2\pi\beta y+2\pi i p y .
\]
Here $\tau$ denotes a spatial period, distinct from the action called $\tau$ in Jump109. For all sufficiently small fixed $p>0$, $c<D$ sufficiently close to $D$, $m/c\le y\le(m+1)/c$, the physical function $F(h)=\mathcal H(1-e^{-h})$ and the regular proposal $P_m(h)$ of §480 satisfy
\[
 F(h)-P_m(h)=h e^{-A/h}\left(-\tfrac12 c_1e^{-i\pi\omega}+o(1)\right),
 \qquad \omega=\Omega(0).                                      \tag{1}
\]
The errors are uniform on the indicated intervals. We give the power saving separately at the end. The integer $N$ is the distance from the stationary site to the terminal chart, including any fixed prefix, so $N=\lfloor\rho m/D\rfloor+O(1)$ and $4.69<N/y<4.74$ for large $y$. The fold starts in character $+1$. At $N$ the sign is $(-1)^N$.

## 1. Continue the spatial coordinate below the first return

Take $0<p<.001$. Use
\[
 \Re Y\ge4.6y,\qquad -y\le\Im Y\le H_y:=\Im\tau-27 .
\]
Write $Z=Y-\tau=x-it$, so $x\ge-1.7y$, $27\le t\le(1+2\pi p)y$. Put
\[
 P=(1-e^{-hY})/h=(1-e^{-hZ})/h,\quad
 V=\exp(h\sigma(h)\log U/(1+h\sigma(h))),\quad
 U=P+(V-1)/h,\qquad \xi_s(Y)=s e^{-hY/2}U^{-1/2}.
\]
The log is principal. We need this choice even when $\Re P<0$. The derivative of $\Im P$ in $x$ is $-e^{-(p x+\beta t)/y}\sin((\beta x-p t)/y)$. Its phase starts above $-\pi$. Its maxima, at phase $2\pi l$ for $l\ge0$, have values at most $-\beta y(1-e^{-t/(\beta y)})$. The endpoint at the far left of our range has negative phase and the limit at the right is $-\beta y$. Thus $\Im P<-26.9$ for large $y$, also with a translation of modulus at most $.02$ and a small open enlargement (using the slightly perturbed lower bound on $t$).

We have $|P|\asymp |Z|$ for $|Z|\le2y$ by the nonvanishing quotient $(1-e^{-v})/v$ on $|v|\le2$. For $|Z|>2y$ the restrictions above force $x>1.7y$ for sufficiently small $p$ and large $y$, hence $|P|\asymp_p y$ by $\Re(hZ)\ge1.7p$. These comparisons include bounded translations with harmless slack. If $|P|$ stays bounded along a sequence, then $Z$ stays bounded and the limiting implicit coordinate is $u=Z+\rho_c\log u$ of Horn109, with $\Im u\le-26.9$. The local root follows by the implicit function theorem. If $|P|\to\infty$, use the disk of radius $C\log(2|P|)$ about $P$ with the local continuation of $\log P$. The contraction of Regular105 applies on that disk, with
\[
 (V-1)/h=\rho_c\log U+O((1+\log^2 y)/y).
\]
The continued log has imaginary part at most $o(1)$ and at least $-\pi-o(1)$ there. The solution therefore stays below $-26$ in imaginary part. Its log coincides with the principal one since the segment from $P$ to this solution stays below the cut. The two constructions agree on overlap by contraction for large bounded $P$ and continuation from $h=0$. Thus $U$ is holomorphic in $Y$, with $|U|\asymp |P|$ and $V=1+o(1)$ uniformly.

At bounded imaginary heights of $Y$ these are precisely the distant sector coordinates of Regular105. The finite proposal uses the same branch there by continuation from positive $h$ in the overlap of the parameter disk and the sector. The identity $X_h(\xi_s(Y))=\xi_{-s}(Y+1)$ holds throughout by analytic continuation, since the arguments lie in $|\xi|<.2$ by $|U|\ge26$ and $\Re(hY)\ge-.002$. The simple near-one quotient branch on the larger critical circle in Infinity100 deforms analytically on this closed smaller disk for small $h$. At a bounded distance from the return, the formula is **exactly** the same coordinate construction in $Z$ with sign $-s$, since $e^{-h\tau/2}=-1$ and $P$ is unchanged. In particular no additional logarithmic translation occurs. This direct formula avoids subtracting two separately continued logarithms.

## 2. Uniform passage in a fixed chart

Let $f_{k,h}$ be the vector chart through degree $k$ and $e_f$ the critical transverse vector of Horn109, kept fixed. Use the coordinates
\[
 f_{60,h}(\xi_s(Y+d))+e_f b,\qquad W(Y)=|U|/|\xi_s(Y)|.
\]
These are state variables in unscaled width excess and center. The exact identities
\[
 U'=\frac{e^{-hY}U}{U-\sigma V/(1+h\sigma)},\qquad
 \frac{\xi_s'}{\xi_s}=-\frac{V}{2((1+h\sigma)U-\sigma V)}
\]
show $1/|\xi_s'|\le 3W$ for large $y$, also up to a small factor for $|d|\le .01$. The ratio of adjacent weights in either direction is below $1.12$ since $|U|\ge26$, $|\sigma|<2$, $|U'|\le1.2$ and $W=|U|^{3/2}e^{\Re(hY)/2}$. These estimates also give a local inverse bound $100 W|\delta|$ on the time change for a change $\delta$ in the coordinate with $W|\delta|\le10^{-6}$. For instance on displacement radius $.005$ about $d$ the derivative is bounded by $2/W$ by the displayed formulas. On radius $.0001$ its variation is at most $(2/W)(.0001/.0049)$ by Cauchy, below half the center modulus. Integrating or applying Rouché proves the assertion.

Use a finite backward interval with zero terminal corrections. Denote the current site by $Y_j=Y+j$ and its sign by $s(-1)^j$. At the delayed time displacement $d_{j+1}$ write $\xi=\xi_{s(-1)^j}(Y_j+d_{j+1})$ and
\[
 E_j=5\cdot10^{-25}(5|\xi|)^{61}.
\]
The step defect is bounded by $E_j$ by analytic division by $\xi^{61}$ and continuity on the closed disk in Horn109 (1). All coefficients depend analytically on $h$ at this fixed degree. With slack in (2) there, the same local inverse gives
\[
 \max(|\delta_j|,|b_j|)\le |b_{j+1}|/3+5E_j,\qquad
 |d_j-d_{j+1}|\le100W_j|\delta_j|.                           \tag{2}
\]
Here $\delta_j$ changes the current $\xi$ at the delayed displacement to the one at $d_j$. In particular there is no error proportional to $d_{j+1}$ alone. A common time translation is transported exactly before charging the defect.

The sums of $W_j E_j$ are uniformly small and concentrated about $Z+j=0$ in the following sense. Take the supremum over individual translations $|d_{j+1}|\le.01$. The summand is bounded by a constant times
\[
 |U(Y_j+d_{j+1})|^{-29}\exp(-30\Re(hY_j)).
\]
For $|Z+j|\le2y$ this is at most $C(1+|Z+j|)^{-29}$, since $\Re(hY_j)\ge-1.7p$. Beyond that range the entire sum is $O_p(y^{-28})$ by the geometric exponential tail. Thus the limsup of the sum outside $|Z+j|\le L$ is $O(L^{-28})$, uniformly in the initial $Y$. The numerical smallness follows by taking the compact limit first on every bounded window, including fractional lattice offsets and both parities. There $W_j\le 8r_j^{3/2}$ in the limit, with $r_j=\max(26,|Z+j|/2)$, and the defect at most $5/4$ times the critical majorant of Horn109. A lattice subsequence with $t\to\infty$ has zero limit. Hence the limsup is at most $10\cdot10^{-20}$ by that summation, and the sum is below $10^{-18}$ for large $y$.

Multiplying (2) by $W_j$ gives a geometric gain at most $1.12/3$. The sum of weighted maxima is below $10^{-17}$ for zero terminal data. These bounds close every finite induction and include the inverse-time smallness conditions. They still hold with a slightly larger constant for terminal $|d|\le .001$, $W|b|\le10^{-18}$. The outputs $d,Wb$ on all subintervals are therefore uniformly Lipschitz on smaller terminal polydisks by Cauchy, with weights at the unperturbed sites held fixed. Letting the endpoint tend right gives a locally holomorphic solution with $d,Wb\to0$ at the right. Indeed the discarded tail has norm controlled by its weighted defect sum before applying that uniform Lipschitz estimate. This also gives uniqueness for such data in the chosen local inverses. For each fixed $h$ and bounded imaginary height the solution in Regular105 differs from this degree-60 chart at the right by $O_h(|\xi|^2)$ by its tube bound and the common linear term. After multiplication by $W$ this tends to zero. Local inversion and right-end uniqueness identify the two solutions, and then the common regular steps continue that identification down to the terminal site. This identifies the physical branch without making any assumption about summability of the formal series.

## 3. Upper-edge matching

Let $d_s^{[60]}(Y)$ denote the resulting time at the initial site. For $4.6y\le\Re Y\le4.8y$ on the upper edge,
\[
 d_s^{[60]}(Y)=D_{-s}(Y-\tau)+o(1).                           \tag{3}
\]
To see this, keep only the sites with $|\Re(Z+j)|\le L$ and set terminal corrections zero at the right cut. The effect of the right tail tends uniformly to zero as $L$ tends to infinity after $y$, by the Lipschitz estimate. On the left, sum (2) from the cut to the initial site. In addition to its own weighted defects this costs a constant times the weighted fast coefficient at the cut. That coefficient is bounded by a geometric convolution of the future weighted defects, hence by $O(L^{-28})+O((1.12/3)^{L/2})+O_p(y^{-28})$ by splitting at $L/2$. At fixed $L$ the central steps in the variable $Z+j$ have the critical limit with opposite sign. The same two tail bounds hold in the critical problem. The identity $D_{-s}(Z+1)=D_s(Z)$ accounts for any change of initial lattice index and its sign. This proves (3) uniformly, including when the fractional part at the cut moves. The quantitative version follows by taking $L=y^{1/4}$ as explained below.


## 4. Replace the fixed chart only in a region of strict margin

Use the closed slab $4.6y\le\Re Y\le4.8y$ in the strip, and also the full bottom ray $\Im Y=-y,\ \Re Y\ge4.6y$. Here $|e^{hY}-1|>1.2$, even for bounded translations and a small enlargement. Indeed on the slab $\Re(hY)\ge-.002$ and $4.598<\Im(hY)<4.802$, so its cosine is below $.1$. On the bottom $\Re(hY)\ge\beta$. Hence $|U|\asymp y$ and $|\xi|^2=(1+o(1))/(y|e^{hY}-1|)$ with uniform relative error. Use $G$ of §478. Since $|G(mh)|^2\ge D e^{-3\eta}$ with $\eta=.116$,
\[
 m|\xi|^2/|G(mh)|^2\le e^{.348}/1.2+o(1)<1.2 .
\]
This uses only the weaker bound $\Re I\le3$. Choose the circle in §479 with $c_*^2=2$. Its estimates give
\[
 f_{m,h}(\xi)-f_{60,h}(\xi)=O(|\xi|^{61}),\qquad
 |\mathcal C_h(f_{m,h}(\xi))+\mathcal B_h(f_{m,h}(X_h(\xi)))|
       \le C e^{-\kappa_0 y}(\sqrt m|\xi|)^4 .                \tag{4}
\]
For the first assertion use degrees 61 through 100 directly and the estimate there for $i\ge101$ since $(1-3\eta)101>61$. This bounds the tail by $O(m^{-61/2})$ on the larger circle. Divide by $\xi^{61}$ there and use the maximum principle. For the second, retain four powers in the Schwarz estimate and apply the strict ratio to all remaining powers. The exponent $\kappa_0>0$ can be fixed independently of all sufficiently small $p$ and $c$ sufficiently close to $D$. The derivative of the new chart tends uniformly to the limiting linear vector on the smaller disk, with bounded second derivative there by the same argument.

Project the *same* states onto $f_{m,h}(\xi_s(Y+d_s^m))+e_f b_s^m$. This is a local holomorphic inverse, since applying a fixed linear functional that kills $e_f$ leaves nonzero derivative in $\xi$ at zero, by Horn109 (1). The change in $\xi,b$ is $O(|\xi|^{61})$ and that in time is $O(W|\xi|^{61})=O(y^{-29})$. These estimates also hold at the far end of the bottom ray. In particular $d_s^m,b_s^m$ are small throughout, and vanish at the right end of that ray. In its own coordinates the step bound (2) holds with $E_j$ replaced by the right side of (4), allowing a fixed constant and a fast gain $q<1$ independent of $p,c$. This follows by the linear inverse in Horn109 at zero, uniform derivative convergence and the bounded second derivative. Equivalently, move first with the delayed translation and apply the local inverse to the residual and the delayed transverse discrepancy. Both time coordinates are already small, so the inversions select this same solution by the uniqueness bounds in Part 2.

For $|\Re Y-N|\le10$ there are at least $.03y$ subsequent steps within the slab. Iterate the fast inequality, then use the time inequality once, with $W=O(y^{3/2})$ there. For some $\kappa>0$ independent of $p,c$ (decreased to absorb powers) this gives
\[
 |b_s^m(Y)|+|d_s^m(Y)-d_{-s}^m(Y+1)|\le C_p e^{-\kappa y}.       \tag{5}
\]
On the bottom the sum of $W_j$ times the new defects is $O_p(e^{-\kappa y})$, since $W_j=O(y^{3/2}e^{\Re(hY_j)/2})$ and $\sqrt m|\xi_j|\le C e^{-\Re(hY_j)/2}$. One may take $q=1/2$, with $1.12q<1$. Summing from infinity yields $|d_s^m(Y)|=O_p(e^{-\kappa y})$ there. On the top (3) holds unchanged for $d_s^m$. It is important that the exponentially accurate comparison only uses the slab and bottom. No growing-degree estimate through the return itself is used.

## 5. A spatial projection with no constant mode

Fix $p$ so small that $A p<\kappa$, and let $Y_0=N+\Omega'$ for $\Omega'$ in a fixed small complex disk about $\omega$. Use the rectangle with vertical sides at $\Re Y_0\pm1$, bottom $-y$, top $H_y$. For large $y$ it contains $Y_0$. Integrate $d_s^m(Y)K(Y)$ counterclockwise and divide by $2\pi i$, with
\[
 K(Y)=\frac\pi2\left(\cot\frac{\pi(Y-Y_0)}2+i\right).
\]
Its only enclosed pole is at $Y_0$ with residue one. It is bounded on the sides and bottom. By (5) twice the side contributions cancel to $O_p(y e^{-\kappa y})$. The bottom is exponentially small by Part 4. At the top
\[
 K(Y)=-\pi i\sum_{l\ge1} e^{i\pi l(Y-Y_0)}.
\]
Replacing $d_s^m$ by $D_{-s}(Y-\tau)$ costs $o(e^{-\pi(H_y-\Im Y_0)})=o(|e^{-A/h}|)$ by (3). In the remaining integral from right to left, each nonzero Fourier mode of $D_{-s}$ pairs with the equal positive index of $K$, with multiplier $(-2)(-\pi i)/(2\pi i)=1$. One can integrate the uniformly convergent kernel series first, using the continuous boundary values of $D$ for Fourier extraction. This avoids assuming absolute convergence of the boundary Fourier series. We obtain
\[
 d_s^m(Y_0)=D_{-s}(Y_0-\tau)+o(|e^{-A/h}|)
  =-s c_1 e^{-i\pi Y_0}e^{-A/h}+o(|e^{-A/h}|).                 \tag{6}
\]
Here $e^{i\pi\tau}=e^{-A/h}$. The smallness of the discarded higher modes follows from (3) in Horn109 with fixed $p>0$. Suppression of a possible constant mode uses the bottom bound and the added $+i$ in the kernel.

## 6. Transport through stationarity without losing the leading term

For $\Omega'$ in that disk the actual terminal data at $Y_0$ equal the short data at $N+\Omega'+d_s^m(Y_0)$ plus $e_f b_s^m(Y_0)$, with $s=(-1)^N$. The equations from the terminal to the delayed fold data are autonomous in the spatial variable. Thus the translated short chain has exactly the same steps as the actual one. Only the transverse error in (5) pays the cost of transport.

More explicitly, §430 and the finite-block comparison of §§442, 480 give a polynomial Lipschitz cost for exponentially small terminal perturbations on these disks. One may see this by following the unperturbed translated short chain. Its distant part is in the fixed-degree reference tube with derivative bound $1+C/x$ at distance $x$, on enlarging by a sufficiently small inverse power of $m$ (the additional derivative cost is of that order by bounded second derivatives). This follows also from the moving-frame estimate $1+O(|h|+|\xi|^2)$ there, with $|\xi|^2=O(1/x)$ and $|h|=O(1/m)$. The product is polynomial, closing the enlarged-tube induction with the exponentially small initial error. The remaining finite regular steps have bounded cost. This argument stays on the selected branches. For bounded spatial heights and fixed $p$, the true distant solution of Regular105 stays near the same chart by its sector tube for large fixed $x$, so the local backward inverses agree by uniqueness. On the remaining fixed segment the common critical limit selects each regular inverse. No derivative estimate for a root at collision is used.

Use the scalar residual obtained by eliminating the current width and solving for the stationary center locally at each spatial argument. This is analytic with bounded derivatives in delayed data, as in Ray106.md Part 2, by the nonzero width pivot and nonzero second derivative in §420 and its fold construction. Write its short version as $R_m(\Omega')$. On a smaller disk $R_m$ has the factor $(\Omega'-\Omega_m)$ times a uniformly invertible analytic unit, by convergence to the simple limiting residual and Cauchy. Evaluating the comparison at the actual $\Omega=\Omega(h)$ gives
\[
 |R_m(\Omega+d_s^m(N+\Omega))|\le C_p m^C e^{-\kappa y},
 \qquad \Omega-\Omega_m=-d_s^m(N+\Omega)+O_p(m^C e^{-\kappa y}).
\]
The dependence of the time translation on $\Omega'$ causes no derivative term here. Stationarity differentiates the current center with the delayed data fixed. At $Y_0=N+\Omega$ the sign $s$ cancels $e^{-i\pi N}$ in (6). Since $\Omega=\omega+O_p(h)$, the exact gauge formula $F-P_m=-h(\Omega-\Omega_m)/2$ proves (1). Inverting the sign of just the time shift or forgetting the return sign would reverse this coefficient.

## 7. Quantitative remainder

In Part 3 use $L=y^{1/4}$. On the central interval hold the translated sites $Z+j$ and parity fixed, replacing $h$ by a complex parameter $h'$ **after** removing the period and flipping the sign. The finite central answer with zero terminal data is holomorphic and bounded for $|h'|\le c_0/L^2$ with a small absolute $c_0$. Indeed $P-(Z+j)=O(c_0)$ there, $\Im P<-26.9$ on taking $c_0$ small, and the coordinate, defect and contraction bounds of Part 2 hold with slack by the same compact limit and integrable majorant. At $h'=0$ this is exactly the critical cut. Cauchy bounds the change by $O(L^2/y)$, while the two cut errors of Part 3 are $O_p(L^{-28}+(1.12/3)^{L/2}+y^{-28})$. All further changes in (3)–(6) are either $O(y^{-29})$ on the upper edge, exponentially smaller after projection, or $O_p(1/y)$ in the final phase. Thus the remainder inside parentheses in (1) is $O_p(y^{-1/2})$. In particular it is integrable against $dy/y$. The finite radial constant in Jump109 follows.

