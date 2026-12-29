# Review of the signed stationary response

Line numbers refer to [Response132.tex](../paper/Response132.tex). Hypotheses throughout are the selected physical branch and its prescribed-position identification, the analytic estimates in Sections 420, 550, 596–597, 839–840, 855 and 858, and the interval and execution hypotheses for the stated computer-assisted inputs. The numerical checks below neither select the branch nor reconstruct the terminal chart from scratch.

**Verdict.** I found no counterexample to 324–328 with these hypotheses. Two places need explicit care. The sharper matrix bound at lines 247–249 needs the entrywise calculation, and the derivative at lines 330–342 concerns the upper orbit as a function of prescribed position. Differentiating a system in which the fold has already fixed the position would invalidate that argument. The operator and budget claims control specified data. They do not prove small physical forcing.

## Lines 1–41 and Theorem 324

* **1–15.** The exact residual and the arbitrary comparison problem have different admissible inputs. In [Station130.tex](../paper/Station130.tex) the exact prescribed position is $Y=a(U-\mathcal G/Z)$, $a=2Z/\log(1+Z)$, so $a(0)=2$. The multiplier in the first equation comes with a minus sign.
* **17–24.** In the sharpness construction for Theorem 320, restoring both parities at a fresh block is legitimate. The unused parity starting above zero with zero innovations follows its twelve-factor product and is $O(k^{-12})$. An original centered value is $O(k^{-1})$, and $(1-r_k^2)^{-1}=O(k)$, so the restoration costs $O(k^{-1})$. This changes only a finite polynomial and does not preserve the stationary equations.
* **26–41.** A block or nonempty prefix with product $p$ takes any real $x$ down to $px-\sqrt{E(1-p^2)}$ at fixed uniform budget $E$ by the precise one-parity extremizer in Section 838. No sign of the incoming value is needed. Earlier endpoints enter with positive multipliers. The recursively minimized preceding value is $u_ix-\sqrt E\,d_i$ and the displayed denominator is strictly positive. All prefixes pass strictly at $4095/8192$ by Section 857, so the minimum for finitely many of them is strictly greater. The late-prefix attack in that section gives the limit. Use the complete preceding blocks when the final one is truncated.
* **43–65.** Let $m=\lceil(K+L)/2\rceil$. Then $m\le K$, and $2K,K+m,2m$ are all at least $K+L$. This squares away both perturbations in the quotient. The center agreement means all slots **strictly below** $m$. At $L=1$, this includes exactly through $\lfloor K/2\rfloor$. At $L=K$ the existing center through degree $K-1$ is needed.
* **67–74.** Write $D=2+\chi-t$ and $w=(2+\chi-G_1)/D$. At fixed position the upper variables are independent of the fold center. Hence $w_t=w/D$ and $R_t=f_{-,T}+f_{-,w}w/D=S/D$. The unit $D$ has positive constant. At the solution the raw second residual vanishes. The first-residual derivative in $t$ therefore vanishes as an entire formal series. The Jacobian in the order $(Y,t)$ is lower triangular there with unit diagonal factors by the fixed-point inverse bound at constant order. Its upper left inverse entry equals $1/R_Y$, giving $H=-(\log(1+Z)/Z)(\mathcal J^{-1})_{11}/2$.
* **75–84.** The first residual at the reference equals $R_Y a(U^0-U)$ modulo $Z^{K+L}$. The constant multiplier is $H_0=-1/(2R_Y(0))$. The residual starts at $K$, which licenses using only $L$ multiplier slots. Replacing the center order by $m-1$ without further information fails in the general stationary model $R=Y+t^2,\ S=2t$ at $(0,0)$. A trial $t^0=Z^{m-1}$ creates the unwanted term $Z^{2m-2}$, strictly below $K+L$. This is a test of the formal argument, not a physical counterexample. The previously solved preconditioned second equation and raw $S=0$ agree at the solution. No off-solution equivalence is required.

## Theorem 325

* **86–104.** Use the weighted coefficient sum norm and the maximum component norm of [FiniteWide118.md](FiniteWide118.md). The enlarged-ball remainder tests in [slope132.py](../computations/slope132.py) give $A_1=10^9 V^2+10^{-88}$, $A_0=10^{20}(3V+d)^2+10^{-88}$, $190000E+1.3\cdot10^8A_1<\rho$ and $.09d+2.7\cdot10^{-60}+\rho<V$. The gain of the site correction is bounded by $1.3\cdot10^8(2\cdot10^9V+10^{-80})<8\cdot10^{-20}$. At the fold the image relative to the trial pair costs at most $M=8(14\cdot10^{-80}+10\rho+A_0)<2.82\cdot10^{-50}$. On the half ball Cauchy gives $g=2M/d<1.88\cdot10^{-14}$. Since $\mathcal J^{-1}=(I_0\mathcal J)^{-1}I_0$, the difference from $I_0$ costs at most $8g/(1-g)$. Multiplying by $\|h_e/2\|<.501$ yields the stated bound. It would not suffice to use only the old $.00033$ gain for these four signs.
* **105–116.** The reduced inverse uses the same retained data, with its own residual and affine guard checks. The first four slots are also a quotient algebra in their own right. A terminal solver may return different rounded coefficient centers between truncations. The proof applies the residual test at the actual returned center. The mesh scaling is $(-4096)^j$, including its sign, and error $8\cdot10^{-14}4096^j$. At $j=3$ this costs approximately $.00550$. The signed intervals contain the inflated multipliers. Omitting the negative scale would reverse odd coefficients.
* **118–130.** The finite convolution correction uses $m=k-j\ge500$, hence no input beyond $m-250$ is required. These indices are bounded by 277, 278 and 279 in the three cases. The factor $(m-499)/(m-1)$ counts possible splittings divided by the factorial denominator. For the multiplier use the exact falling product $\prod_{r=m}^{k-1}r$ in the denominator. These bounds are for the reference of Section 839. They do not bound the unknown linear correction.
* **132–147.** At each strip reset, retain the true two anchor values. The values of $x$ outside that strip are zero only in its own formulas. In particular the predecessor in the first two rows has zero **error**. The true predecessor need not vanish.
* **149–165.** Subtraction of the two predictions uses $c_k=c_{k-2}$. The conversion in the shifted subtraction is
  $$
  \frac{W_{k-2}/W_{i-2}}{W_k/W_i}
  =\frac{(k-1)(k-2)}{(i-1)(i-2)}.
  $$
  Reversing this factor underestimates the subtracted term. If $x_{i-2}<0$, replacing the subtraction by a larger multiplier times the signed $x_{i-2}$ would give an invalid lower bound. This explains the inner positive part.
* **166–173.** The maximum numerator $r_k(k-1)(k-2)$ occurs at the end of the full length-four strip, even if that last slot is discarded. Use $W_k/W_i\le(20/K)^j$ and
  $$
  \sqrt{(1-r_i^2)/(1-r_k^2)}
     =\frac{k+3}{i+3}\sqrt{\frac{i-9}{k-9}}
     \le1+\frac j{K+3}.
  $$
  For each fixed $j=0,1,2,3$ the restricted shifts are partial injections on the entire block. An odd shift exchanges parity. Taking the larger of the two input norms before the triangle inequality is valid, and replacing it by the same-parity norm in each inequality need not work. The upper sum is largest at $K=272$, is below 4.24 and its square divided by 36 is below $4095/8192$. A new strip is required when $K$ changes.

## Theorem 326

* **175–189.** The relevant root is the large one. The function $v-\sigma\log v$ increases for $v>\sigma$. At $j$ its value lies below $j+Y$ and at $1.02j$ above it. The second margin is increasing since $.02-\sigma/j>0$ at and above 2450. The bound $j+32$ for a finite interval would fail eventually. The variable $s_j$ flips sign at every step. The profile normalization is $\ell=(2W)^{-1/2}$ from Sections 352–355, where $W$ differs from $W_k$.
* **191–203.** Current and outgoing equations use $C_i x'_i=\mathrm{diag}(-1,1)D_{i+1}x'_{i+1}$ in differential notation. The delayed Jacobian $V$ of the normalized **residual** already has the negative on its second row. The implicit solve costs $-Q^{-1}V$. Hence $a_{j+1}=-a_j(T_{11}+\beta_jT_{21})$, and the two minus signs in the projective ratio cancel. Using a positive matrix here changes the limiting character.
* **205–216.** [tangent132.py](../computations/tangent132.py) checks the true constant-order enclosures in the unscaled coordinates. An old-frame displacement bounded by $10^{-46}$ has physical norm below $3\cdot10^{-46}$. The first raw derivative with respect to the outgoing pair is $(-f_{-,w}/D,-1)$. Propagate the row on the right as in [TangentReview132.md](TangentReview132.md), with the shifted outgoing block at $i+1$. The left column of the change to $P(s_J)$ gives $a_J/H_0>14770(1.3456-.0205\cdot.148)>19829$. The other absolute contribution is bounded by $144+14771\cdot.0205\cdot.502$, enough for $|\beta_J|<.016$. Here $J$ is even and $H_0>3.938$.
* **218–239.** Keep $u,p,g,r$ in their indicated entries and use $p+r\omega=\omega$. The sign of the drift is determined by $u+\omega g$, not $u-\omega g$. A direct low-degree recomputation in [weight133.py](../computations/weight133.py) forms the unscaled derivatives of the two hyperbolic formulas and solves for the linear frame from the first-row coefficient of the raw transfer. It gives $1.00855450<\theta<1.00855453$. The low chart inputs still come from the triangular recurrence. Interval agreement with zero is only a consistency check.
* **241–252.** Use the state estimate of [Infinity100.md](Infinity100.md) with input $y=j+Y$. On the real orbit its weight exceeds $j$. The perturbation identity is
  $$
  T-T^c=(I+Q_c^{-1}\Delta Q)^{-1}Q_c^{-1}(\Delta V-\Delta Q\,T^c).
  $$
  The straight segments lie in the state disks and the frames are held fixed. This yields the derivative charges $22.5=12.2+10.3$ and $4.6=2.2+2.4$ of [Orbit118.md](Orbit118.md). **Citation detail.** The coarse bound $1+5|s|^2$ alone only gives $1+5/2450>1.002$. For the printed $1.002$ use the entrywise bounds of [NativeReview125.md](NativeReview125.md). On $.0205$ the first row costs at most $1+2.248(.0205)^2<1.001$ and the fast row below $.027$. Alternatively take $1.003$ in line 248 everywhere. The charge is still below $31\eta$ and $31\eta(1.02j)^2<10^{-14}$ at $J$, decreasing thereafter. There is no need to bootstrap from the true-transfer conclusion.
* **254–263.** Differentiate the *physical* chart equation as an identity modulo $s^{61}$ before converting to moving frames. This loses one degree and yields $y=-T^c y(X)X'+O(s^{60})$ with $y=P^{-1}f'$. Differentiating $P^{-1}f$ instead would introduce an unwanted term. The fast tangent has zero constant, and the off-diagonal upper entry starts at order two. As $-X'=1-3s^2/2+O(s^4)$, the first component forces $[s]y_1=0$ by parity and then $([s^2]T^c_{11}-3/2)\ell=0$. The exact linear-row cancellation is from Section 420 and the shear in [Infinity100.md](Infinity100.md).
* **265–284.** Divide the determinant series before bounding its weighted tail. The absolute sum through slot 31 and the Cauchy tail from radius $.2$ majorize the remainder at $w=.0205$. After division by $w^m$ all remaining powers are nonnegative so this controls every $0<t\le w$. Subtract the absolute tail beyond order four for the **lower** bound on the real quartic. The $10^{-14}t^4$ state charge fits each bound. The critical entries without state error satisfy the same displayed inequalities, useful for later approximate rows.
* **285–294.** $\delta=1+\sigma\log(1+\delta/v)$ and the logarithm upper bound give $\delta\le1/(1-\sigma/v)\le1+1.90/v$ using the actual $\sigma<1.89$. In the cone $v|\beta|\le b$, $U_j\ge1+(1.5-(1.22+.164b)t)t^2>1$ even for $b=50$. Then $b'$ is bounded by $V(.722+.023b)$, giving $50\to2\to.8\to.8$. The upper bound on $U_j$ from $J+2$ follows with $b=.8$.
* **296–304.** Subtract $\omega U_j(t')^2$ **inside** the ratio numerator. Besides the two residuals $T_{12}-pt^2$ and $\beta(T_{22}-r)$ this leaves $r(\beta-\omega t^2)+\omega(t^2-U_j(t')^2)$. The last term costs at most $.73(1.54+1.001)t^4$. Dividing by $U_j(t')^3$ produces the factor $V^{3/2}/U_j\le V^2$. Initially $m\le1.53\sqrt{1.02\cdot2452}<77$. The update $.79+.023m$ is below one after two steps and preserves it. Starting the estimate at $J+2$ without these two steps is unsupported.
* **306–315.** Decompose $\beta T_{21}-\omega gs^3=g s(\beta-\omega t^2)+\beta(T_{21}-gs)$. The bound $.152+.8\cdot.603=.6344$ leaves the quartic inside $[3.95,5.55]$.
* **316–328.** Set $x=\delta t^2$. Taylor's quadratic remainder in $(1+x)^{3/2}$ has coefficient between $3/(8\sqrt{1+x})$ and $3/8$. Subtract $(1+1.5t^2+\theta s^3)(1-\theta s^3/2)$ before dividing. The remaining cross term divided by $t^4$ costs at most $.51t(1.5+1.02t)$. The denominator is between $1\pm.51t^3$. This gives the quoted $[.35,3.26]$, and $1<D_j<1.001$. The ratio excess is $(U_j-D_j)/D_j$, with lower coefficient $(3.95-3.26)/1.001>.6$ and upper $5.55-.35<5.3$. Dropping the correction would leave $\theta s^3$ larger than the quartic error on both parities. Reversing its sign would double the problem.
* **330–346.** At mesh zero the regular equations contain no explicit prescribed position. Hold the center fixed, vary the prescribed position in the upper solution and then evaluate at the physical point. Every dependence passes through $x_j$. Thus $L_jP(s_j)^{-1}x'_j=H_0R_Y=-1/2$. The frame here is **not being differentiated**. On $|Y-Y_c|\le1$ the right-germ input $j+Y$ has real part at least $j+.8$ and the weight $\Re(j+Y)+.8|\Im Y|+20$ exceeds $j$. The large clock is analytic there. Since the upper state agrees as a germ with this transform, its derivative at $Y_c$ is the derivative of that continuation. The derivative error in each physical coordinate is at most $\eta_j$ by Cauchy. No continuation of the entire fold solve on this unit disk is required. The clock derivative has the negative sign in line 338. From $P^{-1}f'=\ell e_1+O(t)$ and the cone, the row contraction equals $-A_j(\ell+O(t))/(2v_j^{3/2})$. Divide before taking the limit. The resulting normalization fixes $\lambda_\infty=1$. Since $\lambda_j<1$, each increment is at most $5.3/j^2$ and $5.3/2453<.002161$.
## Theorem 327

* **349–373.** Take the domain of convergent real scalar series indexed by $j\ge j_0$. Equivalently take tail vectors in $c_0$ via $t_j=S_j-S_{j+1}$. Every such scalar input is realized by choosing $q_{j,2}=0$, $q_{j,1}=\varepsilon_jt_j/d_j$. Quotient the site domain by the componentwise projection kernel before calling the tail supremum a norm.
* **375–382.** The finite identity is
  $$
  \ell\sum_{j=j_0}^nL_j q_j
    =\lambda_{j_0}S_{j_0}+\sum_{j=j_0+1}^n
       (\lambda_j-\lambda_{j-1})S_j-\lambda_n S_{n+1}.
  $$
  The terms in the mixture are absolutely summable by the bounded tails and total mass one. Only conditional convergence of the original scalar sum is needed. The final boundary vanishes because $S_{n+1}\to0$. The operator norm of the unnormalized response is $1/\ell$, and the inequality is strict for nonzero input after quotienting. Equality with norm one in the normalized formula would require every $S_j$ to equal the same $+1$ or $-1$ by the strict positive weights, contradicting $S\in c_0$. More precisely a family with $\sup_m|S_m|\le1$ tends to positive extremality if and only if each fixed $S_m$ tends to one. Necessity follows from $0\le\mu_m(1-S_m)\le1-\sum\mu_i S_i$ and sufficiency by the summable majorant $2\mu_m$. Reverse signs for the other extreme.
* **384–393.** Finite support through $n$ gives the exact norm $\lambda_n/\ell$. All coefficients through $n$ in the normalized mixture are strictly positive. Thus the only extremizers of unit tail norm on that finite domain are the unit impulse and its negative at $n$, modulo the site kernel. The bound by $.002161$ follows by subtracting $S_{j_0}$ inside the probability average and summing the mass away from the initial site. These assertions say nothing about realizability of those impulses by physical data.

## Theorem 328

* **395–415.** Use $K=k,L=1$ in 324. The degree-$k$ prefix defines $Y^0$ without the new physical coefficient of the position. The center through $\lfloor k/2\rfloor$ is exactly the required agreement. All lower jets of the prescribed-position orbit equal the physical ones. The trial states must agree with those lower jets. An arbitrary $k$th coefficient at every site would not meet the boundary condition automatically.
* **417–427.** The positive part to square is that of $-\Delta_k$, and the weights of the energy are $(1-r_k^2)^{-1}$. The same probability mixture is used for all frequencies because $P,L_j,\lambda_j$ are evaluated at mesh zero and the physical critical position. Convexity applies independently at each $k$, followed by the finite sum. The constant test is $.49+4.51\cdot.002161=.49974611<4095/8192$. The cutoff hypothesis and the two positive anchor values of [Restart130.tex](../paper/Restart130.tex) still enter the onset implication.
* **430–435.** The backward derivative is $-T_j$ in the chosen frames. Writing $h_j$ with trial minus prescribed sign therefore gives $q_j=h_j+T_jh_{j+1}$ exactly in the requested slot. The local equations have no additional explicit dependence on $Y^0$ at finite regular sites. Multiplication by $L_j$ produces a difference, not a sum, since $L_{j+1}=-L_jT_j$.
* **436–451.** The row norm is $O(j^{3/2})$ and the fixed $W_k$ introduces no growth with $j$. Hence $L_jh_j=o(1)$ under the stated condition. Conversely, if $\sum L_j q_j$ converges by telescoping, multiplying its terms by $\ell/\lambda_j$ preserves convergence by the bounded variation of the decreasing sequence. This proves convergence of $\sum t_j$ before using 327. The residual substitution at $j_0$ gives the exact difference $C_k-L_{j_0}h_{j_0}$ because the lower coefficients coincide. The prediction supplies precisely $c_k(z_k-r_kz_{k-2})$. No second-order terms survive in this slot.
* **453–466.** For a fixed $k$, depth $L=2k+40$ gives $p=(L+1)/2=k+20.5$. Consecutive cutoffs produce coefficient differences bounded by $C_k j^{-7} n^{7+k-p}=C_k j^{-7} n^{-13.5}$. The sum for $n\ge j$ is $O_k(j^{-19.5})$. The $j^{-7}$ multiplier is material. The shrinking-disk tube of [TrialReview132.md](TrialReview132.md) is valid at sufficiently large sites depending on $k$. Its fixed-order estimate does not by itself give a uniform block estimate. Identification follows by comparison at the common position and common time argument, using an arbitrarily large even cutoff multiplier and the previously constructed growing-degree jets.
* **468–472.** The little-oh boundary assumption cannot be relaxed to a big-oh assumption. With all lower coefficients kept exact, add $W_k^{-1}\partial_Y x_j$ at slot $k$ to the prescribed orbit for every $j\ge j_0$. This creates $h_j=P^{-1}\partial_Yx_j$ with $L_jh_j=-1/2$ at every site. Each regular $q_j$ vanishes by the variational equation, yet $C_k$ changes by $-1/2$. Dropping this terminal contribution would be incorrect. An equivalent boundary error occurs if one inserts the true physical position in the trial rather than the predicted position at first omitted order.

## Concentrating the mixture by using the tangent

See [the tangent result](../paper/Weight133.tex) and [the independent check](../computations/weight133.py). The new scale is different from the compensated scale in the publication. Every affected scalar and signed tail must be recomputed. In particular a bound on the old first energy cannot simply be inserted into the new test.

The matrix $P_c$ of [TangentReview132.md](TangentReview132.md) has inverse with rows $(2\alpha-\chi,1)/(2\alpha)$ and $(\chi,-1)/(2\alpha)$. Its norm is below two. Since $P_c^{-1}P(0)=\mathrm{diag}(1/\chi,1)$ and $\|P_c^{-1}P_1\|<.65$, the frame inverse costs at most $2/(1-.65\cdot.0205)<3$. Section 355 and the outward computation give $1.56<\ell<1.57$. Since $d_j\le(1.02j)^{3/2}+.51$ and $\lambda_j<1$, $A_j<.7j^{3/2}$.

Let $\eta_j=3\cdot10^{-17}(36/j)^{20}$, and define
$$
 p_j=-2\varepsilon_j(1,\beta_j)P(s_j)^{-1}\partial_Y f(s_j).
$$
The tangent in lines 330–346 is exact at the prescribed position. Replacing $\partial_Y x_j$ by $\partial_Yf(s_j)$ in it changes $1/A_j$ by at most $2(1+.016)3\eta_j=6.096\eta_j<8\eta_j$. This uses the Cauchy estimate on the radius-one disk proved above. Keep $P$ and the row fixed throughout this replacement. In particular $p_j$ uses the exact $\beta_j$, and only the differentiated state has been replaced.

Now set $D_j^*=1-A_j(p_j-j\eta_j)$. Then
$$
 0<(j-8)A_j\eta_j<D_j^*<(j+8)A_j\eta_j.
$$
In the upper bound at $j+1$ divide by the lower bound at $j$. The ratio is strictly below
$$
 \frac{(1+2/j)(j+9)}{(j-8)(1+1/j)^{20}}<1
$$
because $(j+20)(j-8)-(j+2)(j+9)=j-178>0$. The initial upper bound is below $2\cdot10^{-45}$, using $j_0=2454$ and $\sqrt{2454}<50$. Also $D_j^*=O(j^{-35/2})$. It follows that the denominator in $d_j^*=\ell/(p_j-j\eta_j)$ is positive, and $\lambda_j^*=1-D_j^*$ strictly increases to one. The small deliberate offset is important. Bounds of opposite sign on the errors in two consecutive $p_j$ would not control monotonicity with zero offset.

With $t_{j,k}^*=\varepsilon_jd_j^*(q_{j,k,1}+\beta_jq_{j,k,2})$, the identity $\lambda_j^* t_{j,k}^*=\ell L_jq_{j,k}$ preserves the terminal and all telescoping relations. Only the comparison tails change. In the Jensen test the first budget $.49$ and a supplementary budget $10^{42}$ give an upper bound $.492$.

Here is another sufficient test bypassing the secondary supremum. On a required parity block set $\|v\|_w^2=\sum_k |v_k|^2/(1-r_k^2)$. For each $k$, $\Delta_k-B^*_{j_0,k}=\sum_{j\ge j_0}D_j^*t_{j,k}^*/(\ell c_k)$. Therefore
$$
 \sqrt{\mathcal E(\Delta)}\le
 \sqrt{\mathcal E(B^*_{j_0})}+
 3\cdot10^{-43}\sup_{j\ge j_0}
   \|(t_{j,k}^*/(\ell c_k))_k\|_w .
$$
Indeed summing the decreasing majorant $C j^{-35/2}$ with its initial value below $2\cdot10^{-45}$ costs at most $2\cdot10^{-45}(1+2j_0/33)<3\cdot10^{-43}$. The supremum is finite on each fixed block by convergence of the individual input series. This does not give its size on a growing block. A first energy at most $.49$ and this per-site supremum at most $2\cdot10^{40}$ give a norm at most $.706$, which suffices. This route still requires control of the initial signed tail.

## Eliminating the exact incoming row on a late interval

See [the local row theorem](../paper/Window133.tex) and [its arithmetic checks](../computations/windowweight133.py). For $j\ge2482$ let $w_j$ be the first integer $w\ge0$ with $.016(.024)^w\le\eta_j$. The required number of previous sites is 32 at 2482, 35 at 4200, 40 at 10000 and 48 at 50000. It grows only logarithmically. This construction retains the true critical clock. It does not allow arbitrary rounding of $Y$, the chart data, the transfers or the forcing.

For $F(T,z)=(T_{12}+zT_{22})/(T_{11}+zT_{21})$, subtraction gives the exact identity
$$
 (T_{11}+zT_{21})(F(T,z)-F(V,b))
 =(z-b)(T_{22}-T_{21}F(V,b))
 +(1,b)(T-V)(e_2-F(V,b)e_1).
$$
On the cone $|z|,|b|\le.016$, both transfers have denominator above $.99994$ and ratio image of modulus below $.00067$. The Lipschitz cost in the ratio is below $.024$, while that in the transfer is below two in maximum row norm. A window starting at zero with only the polynomial transfers incurs error at most $.016(.024)^w+70\eta_j$ by induction, because $(.024\cdot70+62)(1+1/2450)^{20}<70$. At length $w_j$ this is at most $71\eta_j$. At 2482 the length fits with room to spare, and the inequality $w_j\le j-2450$ persists since $.024\eta_j/\eta_{j+1}<1$.

Denote the resulting approximate ratio by $\beta_j^\#$ and the recomputed tangent by $p_j^\#$. The extra error is at most $2\cdot71\eta_j\cdot3\cdot2.23j^{-3/2}$. The derivative bound $2.23$ follows from the $.27$ coefficient norm and $m(.0205/.27)^{m-1}\le1$ for $m\ge1$. This leaves $|p_j^\#-1/A_j|<8\eta_j$. Thus $A_jp_j^\#>.99$ and $1/p_j^\#<.71j^{3/2}$. The explicit row $L_j^\#=\varepsilon_j(1,\beta_j^\#)/p_j^\#$ satisfies
$$
 \|L_j-L_j^\#\|_1
 \le 1.016 A_j(8\eta_j)/p_j^\# +71 A_j\eta_j
 <5 j^3\eta_j.
$$
Sum by integral comparison with exponent 17 to obtain $5(2482)^3\eta_{2482}(1+2482/16)<6.1\cdot10^{-41}$.

On any required parity block choose an arbitrary finite or infinite site interval per coefficient. Compare two outputs with common $C_k$ and common site forcing, both divided by $c_k$. Keep the exact rows before 2482 and replace only the later rows by $L_j^\#$ in the second output. Extend the summands by zero outside the chosen intervals. The change in the square root of adverse energy is at most
$$
 6.1\cdot10^{-41}\sup_{j\ge2482}
       \|(\|q_{j,k}\|_\infty/c_k)_k\|_w
$$
by the reverse triangle inequality and the Lipschitz property of the negative part. In the full sum an approximate energy below $.49$ and per-site norm at most $10^{38}$ suffice since $.7061^2<4095/8192$. In a finite sum a separate terminal charge is necessary. The approximation error bound controls the row, and the magnitude and cancellation of the actual site forcing remain a separate problem.
