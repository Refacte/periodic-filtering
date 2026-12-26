# Independent second feedback at and near the critical rate

A separate working proof for review. This note extends the independent-feedback proposal of [Literature93 §3](Literature93.md) into a regime where the subcritical conjugacy coefficients may diverge. The argument has not had a second independent audit or an end-to-end Lean check. The prescribed case is already implicit in §§174–180. The new candidate is the fully free case with two independently adjustable unit-shift feedback coefficients.

## Proposed theorem

Use the single-pole integer grid, the two affine moments and the absolute second-moment condition of §106. Let \(L_B\) be the infimum of \(H-R\) when the taps satisfy a monic real recurrence in the forward unit shift of degree at most two, from \(j=B+1\) onwards. In the prescribed problem require the polynomial \(x^2-r^2\). In the free problem permit all such polynomials, including those with nonreal or repeated roots. There are two tail seeds and the last free lag is \(N=B+2\). The prescribed problem agrees with prescribed stride two. A free scalar multiplier of stride two still forces the two roots to sum to zero and belongs to a smaller class than the free problem here.

Take
\[
 h=h_c-\sigma/B,\quad\lambda=2h,\quad \Delta=h-h_c,
 \quad r=e^{-2h},\quad p_j=\lambda r^j,\quad
 \delta=y_B(h),\quad d_B=\Gamma\delta^2-\widehat k\Delta.
\]
In all constants below write \(r_*=r_c,\ s_*=\sqrt{r_*}\), \(U=a_c/2\), with \(\widehat k,\Gamma>0\) from §146. Then, uniformly in the noise width and in \(\sigma\) on any fixed compact real interval,
\[
 \boxed{\begin{aligned}
 L_B^{\rm pres}&\sim p_B\delta^2d_B^2\,
    \frac{U r_*^2}{(1-r_*)(1+r_*)^2},\\
 L_B^{\rm free}&\sim p_B\Gamma^2\delta^6d_B^2\,
    \frac{4U r_*^4}{(1-r_*)^3(1+r_*)^4}.
 \end{aligned}}
\]
In particular the ratio tends to zero as \(B^{-2}\). At the critical rate itself the two limits in common-lag units are
\[
 \frac{N^3 L_B^{\rm pres}}{p_N}\longrightarrow
   \frac{U}{\Gamma(1-r_*)(1+r_*)^2},
 \qquad
 \frac{N^5 L_B^{\rm free}}{p_N}\longrightarrow
   \frac{4U r_*^2}{\Gamma(1-r_*)^3(1+r_*)^4}.
\]
Consequently \(N^2 L_B^{\rm free}/L_B^{\rm pres}\to4r_*^2/(1-r_*^2)^2\) at criticality. By §174 freeing just the scalar stride-two multiplier improves the prescribed constant by a fixed factor \(4r_* /(1+r_*)^2\). Relative to that design the corresponding scaled ratio is \(r_* /(1-r_*)^2\). This comparison fixes lag and says nothing about equal arithmetic cost or coefficient precision. Use the physical \(p_B\) above even for bounded detuning. Replacing \(r^B\) by \(r_*^B\) would lose a nontrivial factor.

## 1. Scales and the local map through fifth order

By §146,
\[
 B\delta^2\longrightarrow
   \frac{1}{\Gamma}\frac{\widehat k\sigma}{e^{\widehat k\sigma}-1},
 \qquad
 Bd_B\longrightarrow
 \frac{\widehat k\sigma}{1-e^{-\widehat k\sigma}}
\]
in the sense of uniform differences on the given compact set, with removable values at zero. Thus \(e=|\delta|\asymp B^{-1/2}\), \(|\Delta|=O(e^2)\) and \(d_B\asymp e^2\) is positive for large \(B\). By the parity monotonicity and the same estimate at \(B+1\), the actual future deviations are all \(O(e)\). For the latter estimate replace \(\sigma\) by \((B+1)\sigma/B\), still in a fixed compact set.

Only a formal jet of the one-step map is needed. In the centered stationarity equation \(g\) of §148 assign weight one to \(x\) and two to \(\Delta\). There is a polynomial \(P(x,\Delta)\) through weighted degree five, with no term independent of \(x\), linear term \(-x\), and
\[
 g(x,P(x,\Delta),P(P(x,\Delta),\Delta))=O(e^6)
\]
when \(|x|=O(e)\) and \(\Delta=O(e^2)\). Indeed the centered equation is analytic in this neighborhood by simple switches and vanishes at its stationary triple. Adding a term \(c_{nm}x^n\Delta^m\) of weight \(n+2m\ge2\), \(n\ge1\), changes the coefficient of that monomial by the multiple
\[
 b_c+r_*a_c\big((-1)^n-1\big)
\]
of \(c_{nm}\). This comes from the outer term and the inner variation in \(P\circ P\). The divisor is at least \(a_c(1-r_*)>0\). The lower jet agrees with §148 by substituting \(P(x)\) for its central argument in the inverse-coordinate identity there. Hence
\[
 G=P\circ P=I+S,\qquad S(x)=\widehat k\Delta x-\Gamma x^3+O(e^4),\qquad
 S'(x)=\widehat k\Delta-3\Gamma x^2+O(e^3).
\]
Composition keeps \(\Delta\) fixed. Since the remainder here comes from an actual polynomial with all omitted monomials of weight at least four, the differentiated bound is justified directly. Also \(S''(x)=O(e)\) on this region.

The true one-step residual \(E_i=y_{B+i+1}-P(y_{B+i},\Delta)\) is \(O(e^6)\) uniformly in \(i\ge0\). Subtract the polynomial triple equation from the actual one at site \(B+i+1\). The two argument differences after the shared first argument are \(E_i\) and \(E_{i+1}+P'(\zeta)E_i\). The coefficient of \(E_i\) tends uniformly to \(b_c-r_*a_c=a_c\), and the absolute backward factor tends to \(r_*<1\). Iterating backwards from arbitrarily far ahead with \(E_i=O(e)\) proves the assertion. In particular \(y_{B+i+2}=G(y_{B+i})+O(e^6)\) uniformly. This step does not invoke hyperbolicity of the forward map at criticality.

## 2. The two parity curvatures and the unremovable residual

Abbreviate \(y_i^*=y_{B+i}\) within this section and set \(a=-d_B\), \(b=-d_B-2\Gamma\delta^2\). Then \(S(\delta)=a\delta+O(e^4)\), \(S'(\delta)=b+O(e^3)\). Since \(y_1^*=-\delta+O(e^2)\) and every two-step increment is \(O(e^3)\),
\[
 y_i^*=(-1)^i\delta+O(e^2+i e^3).
\]
Expanding the two-step increments a second time gives
\[
 y_{i+4}^*-2y_{i+2}^*+y_i^*
 =S'(y_i^*)S(y_i^*)+O(e^6)
 =(-1)^i ab\delta+O((1+i)e^6).
\]
For the last equality the derivative of \(S'S\) in \(x\) is \(O(e^4)\), and its leading weighted term is odd of degree five. Summing twice separately on each parity, for \(p=0,1,\ k\ge0\),
\[
 y_{2k+p}^*=y_p^*+k(y_{p+2}^*-y_p^*)+
    \binom{k}{2}(-1)^p ab\delta+O((1+k)^3e^6).
\]
No lower restriction on \(k\) or cutoff growing with \(B\) is needed. The polynomial majorant is summable after applying the cell weights.

For \(A=\lambda^{-2}-q_\lambda\), write \(Y_i=A-y_i^*\). Expand \(k=(i-p)/2\) on each parity and combine the two parity polynomials. The resulting coefficients \(C_\pm,D_\pm\) are defined by this expansion, keeping all constant and linear terms contributed by the binomial. In particular
\[
 \begin{aligned}
 Y_i&=C_++C_-(-1)^i+i(D_++D_-(-1)^i)
        -\tfrac18 ab\delta\, i^2(-1)^i+O((1+i)^3e^6),\\
 C_+&=A+O(e^2),\quad C_-=-\delta+O(e^2),\\
 D_+&=O(e^4),\qquad D_-=-a\delta/2+O(e^4).
 \end{aligned}
\]
The prescribed reference \(\bar Y_i=C_++C_-(-1)^i\) has scaled residual
\[
 \frac{\bar Y_i-Y_i}{\delta d_B}
 =-\tfrac12 i(-1)^i+O((1+i)^3 e).
\]
For the free reference let \(\bar t_\pm=\pm(1+D_\pm/C_\pm)\), and set \(\bar Y_i=C_+\bar t_+^i+C_-\bar t_-^i\). The coefficient of \((-1)^i\binom i2\) is \(D_-^2/C_-=-a^2\delta/4+O(e^6)\). The positive-root quadratic term is \(O(e^8)\). Since \(\bar t_\pm\to\pm1\), the remaining terms after the second binomial term are \(O((1+i)^3 M^i e^7)\) for any fixed \(M>1\) for large enough \(B\). Here one uses the amplitude \(C_-=O(e)\) as well as the pole drift \(O(e^2)\). Thus
\[
 \frac{\bar Y_i-Y_i}{\Gamma\delta^3 d_B}
 =\left(\tfrac14 i^2+\ell_B i\right)(-1)^i
     +O((1+i)^3 M^i e),\qquad
 \ell_B=\frac{d_B}{8\Gamma\delta^2}=O(1).
\]
In fact the \(i^2\) coefficient before scaling is
\(\delta a(b-a)/8=\Gamma\delta^3d_B/4\).
The linear term will be absorbed by the freely moving negative pole. The distinction between \(i^2\) and \(i(i-1)\) matters when describing that nuisance term.

## 3. Why competitors cannot evade the two-pole cost

Write \(m=1\) in the prescribed case and \(m=2\) in the free case. Use the signed scales \(q_B=\delta d_B\) and \(q_B=\Gamma\delta^3 d_B\), respectively. They have orders \(e^3\) and \(e^5\) in modulus. Denote the prescribed reference roots by \(\bar t_\pm=\pm1\). Restrict to competitors with excess \(O(p_B q_B^2)\). The construction in §5 below gives such designs. Local coercivity at each fixed site about the seam gives \(\widetilde Y_i-\bar Y_i=O(|q_B|)\) for bounded \(i\ge0\).

The polygon inherits the recurrence at \(i=0\) by summing the delayed tap equations against the distance. Normalize the roots by dividing by \(r\), and let \(P_0\) be the normalized monic quadratic, padding smaller degrees by zero roots. Testing at \(i=0,1\) gives
\[
 C_\pm P_0(\bar t_\pm)=O(|q_B|\|P_0\|)
\]
since the two-column Vandermonde matrix at \(\bar t_\pm\to\pm1\) has bounded inverse. Monicity and interpolation bound \(\|P_0\|\) by \(C(1+|q_B|e^{-1}\|P_0\|)\). Here \(e^{-1}\) is \(1/|\delta|\). The last multiple is absorbed since \(|q_B|/e\to0\). Thus \(P_0\to x^2-1\) and both roots are simple, real and nonzero for all sufficiently large budgets in such a sequence. Neither repeated roots nor degree reduction can supply other limiting directions. Factoring \(P_0\) gives
\[
 t_\pm-\bar t_\pm=O(|q_B|/|C_\pm|),\qquad
 \widetilde C_\pm-C_\pm=O(|q_B|).
\]
The amplitude estimate uses the first two sites and the bounded inverse at the perturbed roots. For prescribed roots there is no pole displacement.

Extract limits of the scaled amplitude changes and, in the free problem, of \(C_\pm(t_\pm-\bar t_\pm)/(\bar t_\pm q_B)\). Also extract a limit for \(\ell_B\). For each fixed \(i\), second-order terms in the power perturbations divided by \(q_B\) are bounded by \(O(|q_B|/e)\) and tend to zero. The possible limiting weighted errors
\(g_i=s_*^i(\widetilde Y_i-Y_i)/q_B\), where limits are understood, therefore lie in
\[
 c_m i^m(-s_*)^i+
 \operatorname{span}\{i^j(\pm s_*)^i:0\le j<m\},
 \qquad c_1=-1/2,\quad c_2=1/4.
\]
The linear nuisance term at \(m=2\) is already in the span.

As in §§107 and 176, take finite windows on both sides of the seam, discard nonnegative tangent remainders outside, and pass to the limit before enlarging the windows. The cell Hessian remains strictly positive definite at criticality. Finite cost enforces square summability of the limit in the weighted coordinates. Reflection \(g_{-i}=(-s_*)^i g_0\) eliminates the left square. Dividing by \(p_B q_B^2\), the right cost including the seam mass becomes
\[
 U\|(I+s_* S^*)g\|_{\ell^2(\mathbb N_0)}^2.
\]
Here \(S^*\) deletes the first coordinate. Reversing all signs from polygon to height has no effect on this expression.

## 4. A repeated-node projection

Use \(w=-s_*\), \(T=I+s_*S^*\), \(k_w(x)=1/(1-wx)\). The varying sequences in §3 have generating functions spanning the model space \(H^2\ominus\Theta H^2\) with
\[
 \Theta(x)=\left(\frac{x-w}{1-wx}\frac{x-s_*}{1-s_* x}\right)^m .
\]
Both \(T\) and its Neumann inverse preserve that space. The target sequence \(i^m w^i\) corresponds to \((w\partial_w)^m k_w\). Application of \(T\) multiplies its highest-degree part by \(1+s_*w\). The remaining lower-degree sequences are in the varying space. For a variable real \(u\) the projection of \(k_u\) onto \(\Theta H^2\) is \(\Theta(u)\Theta k_u\). Keep \(\Theta\) fixed and differentiate \(m\) times at \(u=w\). Norm differentiation is valid on compact subsets of the disk by the square-summable geometric majorant with polynomial factors. Since the zero at \(w\) has order \(m\), only the term \(w^m\Theta^{(m)}(w)\Theta k_w\) survives for \((u\partial_u)^m\). Now
\[
 \Theta^{(m)}(w)=\frac{m!}{(1-w^2)^m}
 \left(\frac{w-s_*}{1-s_* w}\right)^m .
\]
It follows that the minimum of the right cost is
\[
 U c_m^2(m!)^2 r_*^m(1-r_*)^{1-2m}
       \left(\frac{2s_*}{1+r_*}\right)^{2m}.
\]
Inserting \(m=1,2\) gives precisely the two constants stated above. For prescribed stride two, \(\Omega=U(1-r_*)\) and conversion from \(p_B\) to \(p_N\) gives the earlier coefficient \(\Omega/(\Gamma(1-r_*^2)^2)\) for the excess above the optimum, before dividing by \(R_c\).

## 5. Realization, positivity and uniformity

For any desired bounded tangent coefficients \(u_\pm,v_\pm\) in §3 take
\[
 \widetilde C_\pm=C_\pm+u_\pm q_B,\qquad
 t_\pm=\bar t_\pm\left(1+\frac{v_\pm q_B}{C_\pm}\right).
\]
For \(m=1\) set \(v_\pm=0\). For \(m=2\) subtract \(\ell_B\) from the desired coefficient of \(i(-s_*)^i\) when choosing \(v_-\). The coefficients of the minimizing projection are fixed and \(\ell_B\) stays bounded. These designs attain the desired limiting errors coordinatewise. Choose \(M>1\) with \(\sup r M^2<1\) on a fixed sufficiently small rate neighborhood. The difference-of-powers estimate and §2 bound all right normalized errors by \(C(1+i)^3 M^i\), uniformly after taking \(B\) large. At true right cells local Hessian bounds and global Lipschitz growth give a global quadratic upper bound for each tangent remainder in the displacement. This supplies a summable majorant after weighting.

For \(1\le i<B\), set the left normalized displacement to the actual seam displacement times \((-r)^i\), keeping the origin fixed. This realizes the critical reflection. The true prefix is uniformly inside the box off the origin by finite compactness and common entry. Its mixed pairs have uniform local Hessian bounds, using only the right coordinate on the initial cell. The scaled left costs are bounded by a constant times \(r^{i-1}\) including the cut cell. Thus both sides of the constructed cost converge to the limiting quadratic value.

The physical roots \(rt_\pm\) are inside the unit circle. In the free case
\[
 t_+=1+O(e^4),\qquad |t_-|=1-d_B/2+O(e^3).
\]
This uses \(D_-/C_-=a/2+O(e^3)\) and the fact that the free tangent perturbation of the negative root is only \(O(e^4)\). Thus the positive root eventually dominates the other modulus uniformly on the compact set of detunings. In the prescribed case their moduli are exactly equal. In either case the tail tap at lag \(B+i\), \(i\ge1\), is
\[
 p_B\sum_{\pm}\widetilde C_\pm(1-rt_\pm)^2(rt_\pm)^{i-1}.
\]
After division by \(p_B(rt_+)^{i-1}\), the positive contribution tends uniformly to \(A_c(1-r_*)^2>0\) and the other has magnitude \(O(e)\). The seam and earlier taps obey the box test since the origin is fixed and the first tail sites remain interior. Physical geometric decay gives all required absolute moments, and the unchanged initial height and the tail polygon construction give affine exactness. There is no noise penalty for these trials. The lower bound discarded the nonnegative penalty, establishing uniformity at every noise width.

All convergence arguments can be applied to arbitrary sequences of compact detunings and noise widths. Bounded scaled competitors permit the subsequence extractions in §3. The lower projection is independent of the extracted detuning, and the upper construction has uniform majorants and attains the same constant. This proves the proposed equivalents, subject to verification of the preceding argument. No fixed supercritical-rate formula, unbounded detuning statement, finite-budget certificate, or result for growing recurrence degree is claimed here.

