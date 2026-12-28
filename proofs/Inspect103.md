# Theorem 103 revisited. A larger Borel disk by cancellation

**Verdict.** The critical transport, coefficient extraction and explicit .156 estimate survive. They concern the selected physical fold with the earlier regular path and simple stationary Jacobian. The time-independent implicit blocks, the exact analytic normalization and the order of the two limits in the terminal argument all matter. I found no need to weaken the claims. The proof in Part II below raises the physical Borel radius lower bound to
\[
 S=\frac{\pi}{2}(1-e^{-3\pi/2})=1.5566854062\ldots .
\]
The estimate concerns \(\sum B_n z^n/n!\). The ordinary series still requires different information. No sharpness of this lower bound, ordinary convergence, divergence or Borel summability of the physical series follows from the proof.

References below count blank lines. Use [T](../paper/Rates106.tex), [R](Regular-review106.md), [G](Regular105.md), [I](Identity-review105.md) and [the new argument](../paper/Upgrade103.tex). The local matrices \(C,B\) are derivatives of the two centered blocks. Throughout this note \(\|\cdot\|\) is the maximum norm or its induced operator norm.

## I. Attempts to break the original argument

### Moving frame, transport and physical projection

**T 85–100, R 33–61.** The first formula concerns products in the specified tangent frame. An arbitrary bounded change of frame would preserve the exponent, but could alter the leading constant. The leading term holds uniformly over \(j\ge0\), with \(x\to\infty\) on the prescribed strip. For the sensitivity of the actual fold the seed itself is fixed, and later \(j\) can tend to infinity. There is no extrapolation to a seed crossing the collision or to a family of unbounded strip heights. The sector estimate of the truncation error is for the exact regular part in G 7–22. Subtracting a finite logarithmic polynomial instead would leave terms larger than the asserted exponential error.

**T 102–103, R 65–77.** Differentiate the residual of \(F_L\) at fixed \(h\) and use the chain rule on \(X_h\). This gives \(C F'_L+B F'_L(X_h)X'_h=O_L(\xi^L)\). The division by \(\ell_* X'_h\) is harmless because both factors stay away from zero near the critical origin. The first column of \(A\) is \(-e_1/X'_h+O_L(\xi^L)\). A second minus sign enters through implicit inversion. In particular the slow entry at zero in the actual backward map is \(-1/\mu\). The eigenbasis exists by the distinct roots in I 132–146 and the nonzero normalizations in [Chart102](Chart102.md), lines 52–57.

**R 79–93.** Right multiplication changes only the second column, and left multiplication subtracts \(g(\xi)\) times row two. The pivots at zero mesh are \(-1-r\) and \(1-r\). The shear preserves the first-column estimate because its inverse fixes \(e_1\). The derivative at delayed correction zero must be evaluated at the *solved* current correction, which is \(O_L(|\xi|^{L+1})\) by the local inverse. Perturbation of the inverse and the delayed Jacobian therefore costs \(O_L(|\xi|^{L+1}+\|w\|)\). After multiplication by \(X'_h\) the fast absolute row sum limits to \(r<1\). In the slow entry the expansion \(X'_0=-1+3\xi^2/2+O(\xi^4)\) gives the claimed upper bound. This calculation needs analyticity for a fixed polynomial degree only.

**T 105, R 97–108.** The sign and power of the derivative also follow without a global logarithm. Set \(U=e^{-hy}u\). The fixed point has \(1+hu=e^{hy} U^{h\sigma/(1+h\sigma)}\). The derivative of the left side of the rearranged equation for \(U\), with respect to \(U\), is \((1-\sigma/u)/(1+h\sigma)\). Thus \(u'=u(1+hu)/(u-\sigma)\). This gives R 99–101 with the indicated signs, including the alternating square root. In the sector \(|h|\log(2/|h|)\to0\) controls the small exponent of \(U\). Together with \(|U|\asymp\phi\), this gives \(|\dot\xi|\asymp d^{1/2}\phi^{-3/2}\) for \(d=e^{-x\Re h}\). On the finite disks the corresponding bounds require \(|u|\asymp x\) and \(1+hu\) separated from zero.

**R 110–115.** Writing \(a=\Re h\) and \(T=d/\phi\), the factor \(|\dot\xi_i/\dot\xi_{i+1}|\) cancels exactly in the weighted gain. The remaining linear part has expansion \(1-a/2-5T/2+O((a+T)^2)\). The extra relative cost is \(O(T^{3/2}+T\phi^{-3})\), uniformly absorbable by first increasing the strip abscissa and then restricting the mesh. The normalized forcing divided again by \(T\) is bounded by \(C(d/\phi)^{11/2}/(d^2\phi^{-5})=C d^{7/2}\phi^{-1/2}\). These strict margins give both invariance and decay of normalized terminal differences. At zero mesh this last argument uses \(\sum_i1/x_i=\infty\). The older orbit lies in this tube because its fixed initial jet agrees through ten and its remaining tube has higher decay. No extension of the actual infinite orbit throughout a full parameter disk has been assumed.

**T 109, R 117–124.** For the finite disks the normalized ratio has linear loss \(5/(2x)\) and gains \(O(x^{-3/2})\). The forcing divided by the radius is of order \(x^{-3/2}\). The exact power of \(x\) is needed since the allowed slack is of order \(x^{-1}\). In the sector the inequality \(d\phi^{-4}\le C x^{-4}\) follows by maximizing a bounded continuous function of \(ax\). Thus the product of normalized norms is at most \(\exp(C\sum (x+i)^{-3/2})=1+O(x^{-1/2})\). Telescoping on \(e_1\) uses prefix products and gives the reverse norm bound even for derivatives evaluated at unrelated points of the successive tubes. At zero mesh \(u=y+O(\log x)\), which makes the relative errors at both endpoints uniformly \(O((\log x)/x)\). For the terminal tail the ratio \(T(x+j)/T(x)\le\min(e^{-aj},x/(x+j))\) allocates half a power to exponential growth. The sum of the remaining powers is bounded by \(1+x/(\gamma-3)\) for \(\gamma=(m+1)/2>3\). This is bounded independently of \(m\) at the indicated terminal distance. A remote boundary of size \(O_h(e^{-aj})\) disappears first at fixed \(a>0\), and the critical case follows separately from \(O(x_j^{-4})\). The subsequent bound on the sum is uniform.

**R 128–142.** Cauchy on a larger strip estimates the derivative of the entire difference from \(F_L\). Dividing by \(|\dot\xi_i|\) leaves \(d_i^{1/2}\phi_i^{-5/2}=O(x_i^{-5/2})\). In the moving tangent computation the actual equation is autonomous in the translated variable, so no derivative of a coordinate-dependent forcing enters. The delayed correction derivative acts on the *physical* derivative expressed in the two frames. This gives \(J_i v_{i+1}=v_i\). The upper right entry is \(O(x_i^{-3/2})\) by the shear together with \(W_i-I=O(x_i^{-5/2})\). The determinant of \(-C_i^{-1}B_{i+1}\) is \(r\det C_{i+1}/\det C_i\) by [Cycle104](Cycle104.md), lines 7–21. The normalization is a scalar multiplying a two-dimensional matrix, hence its **square** enters the determinant.

**R 143–150.** Multiplication with the new factor on the right yields \(\tau_{i+1}=a_i+b_i\tau_i\). The determinant telescopes, and uniform \(|b_i|<q_0<1\) gives \(\tau_i=O(x_i^{-3/2})\) by increasing the starting abscissa so that \(q_0(1+1/x)^{3/2}<1\). Reversing this multiplication order could leave an error of fixed size as the endpoint recedes.

**R 152–161.** The joint stationary system has first differential \(F_y\,\delta y+\delta F=0\) since \(F_T=0\). The remaining equation can affect the varying center, but the derivative of a varying spatial input cannot enter the first equation at first order. Translation of the seed by \(+s\) moves the zero by \(-s\), so the first entry of the seed row is exactly \(-1/(\ell_*\dot\xi_0)\). Restoring the product factor \(\dot\xi_0/\dot\xi_j\) gives (6). At zero mesh \(\dot\xi_j\sim-\operatorname{sgn}(\xi_j)/(2x_j^{3/2})\) on the real orbit. The second component is bounded because its \(O(x_j^{-3/2})\) correction offsets the first scale, and the exact transverse combination removes this last polynomial response. This is infinitesimal sensitivity. No uniform nonlinear admissible perturbation radius follows.

**R 163–165.** At fixed \(q\) the higher shear equations have pivots \((-1)^s-r(0)\ne0\). Degree \(2q+6\) gives a free term of order \(T^{q+7/2}\), so the new forcing divided by \(ET\) retains the half-power gain. The transverse bound multiplies \(x_j^{-(q+1)/2}\) by \(x_j^{3/2}\), yielding \(x_j^{1-q/2}\). Allowing the frame to depend on \(q\) is essential.

### Increment summation, bootstrap and constants

**T 126–129, R 169–189.** All powers use \(\epsilon\). Cauchy on the increment beginning at \(m\) costs \(((m+1)/c)^n\). The first omitted increment for \(P_M\) begins at \(m=M\). Successive ratios are bounded by \(\exp(-\lambda+n/(M+1))\). For fixed \(d_0\), the \(n\)-th root of the resulting upper bound tends to \(e^{-d_0}/(\lambda c)\). With \(d_n\to\infty\), \(d_n=o(\log n)\), the limit vanishes and the degree and distance remain \(O(n\log n)\). This describes analytic sizes only.

**R 191–206.** On \([m+1,m+2]\) the integrand \(s^p e^{-\lambda s}\) is at least \((m+1)^p e^{-\lambda(m+2)}\). Include the analytic first chain once. For \(M=\lfloor cp/((p+1)t)\rfloor\) the last retained increment has scaled radius \(Mt/c\le p/(p+1)\). For omitted terms the inequality is reversed, strictly, and \((1+1/p)^p\le e\). The same factor and a fixed \(e^\lambda\) from the floor control the sector discrepancy. Stirling gives a power \(t^{-3/2}\), combining \(p+1\) with \(\sqrt p\); the floor changes the exponential by at most a constant.

**R 208–217.** The denominator zero is at \(-c/m\), strictly outside the required disk of the increment. Its coefficient at degree \(n\) has modulus \(e^{-\lambda m}m^{n-1}c^{-n}\), and each fixed degree has common sign across all \(m\). The first omitted term gives the stated threshold, and \(m=\lfloor n/\lambda\rfloor\) gives equality in the Borel-radius bound by Stirling. Reversing the signs after any prescribed prefix shows the corresponding information limit for that abstract class. This is not a lower bound for the physical filter.

**T 112, R 229–241.** For \(|h|\le 2/j\) the slow obstructions satisfy \((j-1)h\in 2\pi i\mathbb Z\), with parity restrictions. Only zero is possible and is removed by the exact-gauge argument I 124–136 before using any boundary bound. The other pencil root has modulus \(>10\) by continuity at \(1/r(0)\). On the large circles the smaller elementary hyperbolic lower bound is \(2e^{-1/2}(1-\sinh(1/2))=0.58094076\ldots>4/7\). The fast factor is at most \(e/(10-e)\). Thus \(1.75\) works eventually. For the initial majorization of I 148–170 the new inverse bound and the fixed constants in the shift estimate replace the smaller-disk bounds. Finitely many small degrees can be absorbed by growing the initial majorant.

**T 114, R 243–267.** All lower-degree disks contain the current circle. Cauchy with \(3/\sqrt j\) is used only for large \(j\), giving a geometric bound in the gap after \(\sqrt{i!/j!}\) normalization. For fixed gap \(2p\) the coefficient of \((X/(z\xi))^i\) is \(i^p(-1/2)^p/p!+O_p(i^{p-1})\) uniformly, since \(h=O(1/j)\). Odd gaps vanish. In the column sum the dependence of \(h\) on \(j\) is harmless because the bounds hold on each whole circle. The resulting limiting factor at .9 is \(1.75(e^{.405}-1)=.87377937\ldots<1\).

**T 116, R 269–286.** For each analytic nonlinear monomial restore all inputs of positive indices, using the suprema on the larger disks for each. For bounded indices the numerator with factorials restored grows at most exponentially with total degree, while the full \(\sqrt{j!}\) denominator remains. For largest index \(k\ge K\), adjoining any other index \(i\le k\) costs at most \(\max(2,1+K/i)^{-i/2}\). This tends to zero at fixed \(i\), dominated by \(2^{-i/2}\). The hypothesis at \(t/\sqrt2\) gives the summable majorant. The factor for designating the largest slot is at most the monomial degree. After summation the nonlinear cost is an arbitrarily small multiple of the partial sum, plus a bounded term. This uses a finite ascent in \(t\). An initial radius independent of the target \(N\) is needed.

**T 120, R 290–296.** The ratio \(1.41/(.9\sqrt e)=.95023136\ldots<1\). For each fixed \(L\), factoring \((k/m)^{(L+1)/2}\) out of the majorant for \(k>L\) bounds the tail by \(C_L m^{-(L+1)/2}\) on the outer circle. Division by \(\xi^{L+1}\) and the maximum principle extend the corresponding pointwise bound to its interior. Both arguments stay small. The residual has zero order at least \(m+1\), giving the required Schwarz factor. No analytic limit of the entire chart in \(\xi\) has been used.

**T 122–124, R 298–310.** The finite-disk margin is \(4(.249)=.996<1\). The lower bound .58 on the scaled coordinate gives \(|\xi|^2\le2/x\) eventually. At the sector overlap the tube multiplier needed is at most \((1-e^{-1})^{-5/2}<4\). In the infinite sector the \(1/\sqrt2\) margin on \(a/|h|\) gives the same constant 2 times \(T\). At the terminal block \(\sqrt{2/4}/1.4=.50507627\ldots<.51\), and \(-\log(.51)=.67334455\ldots>.65\), sufficient to absorb fixed polynomial factors. The stationary solve preserves the full asymptotic radii by telescoping from a late fixed degree, followed by continuity of that fixed chain as \(m\to\infty\) on \(|h|\le .249/m\). A crude Cauchy estimate with a fixed loss in disk radius would not give the displayed constant. The change from .249 to .24 is legitimate because \(h/\epsilon\to1\), with the margin in angle from \(\pi/6\) to \(\pi/4\). This proves the .156 conclusion within the previously established branch hypotheses.

## II. Inverting the limiting series before applying absolute bounds

Here is a proof of the extension in Sections 439–442. The main difficulty is that a limiting equation connects coefficients analytic on different parameter disks. We apply an exact *finite* combination of equations on the smallest of the relevant disks. Neither the solution nor its supremum norm enters the coefficients of that combination.

### 1. The exact equations on nested disks

Use \(P_0=P_0(h)\) in R 229 and put
\[
 D=P_0^{-1} C(0)^{-1} B(0)P_0=\operatorname{diag}(\mu^{-1},r\mu),\quad
 d_k=\min(\delta_0,\pi/k),\quad q_k=P_0^{-1}f_k/\sqrt{k!}.
\]
The functions \(f_k\) extend across their disks. In fact, after removing the odd degeneracy at zero as in I 124–136, the slow obstruction for \(k\ge2\) is \((k-1)h\in 2\pi i\mathbb Z\) with parity restrictions. Its modulus is below \(\pi\) here. The fast pencil root has modulus above 10 for small \(\delta_0\), whereas \(|z|^k\le e^{\pi/2}\). For \(k=1\) use the normalized kernel directly. On the large-index circles both inverse entries are bounded uniformly by compact separation since \(|(k-1)h|\to\pi\). Consequently I 148–170 gives summability of \(\sum (a_k+b_k)t^k\) at some \(t>0\), defining \(a_k,b_k\) as in R 229–233 with these new disks. A finite number of small rows does not affect this argument.

Take coefficient \(k\), multiply the original block equation by \(P_0^{-1}C(0)^{-1}/\sqrt{k!}\), and move the nonlinear terms to the right. Then
\[
 \sum_{i=1}^k L_{k,i}(h)q_i(h)=H_k(h),\qquad
 L_{k,i}=\mathbf1_{k=i}I+D[\xi^k] X_h(\xi)^i\sqrt{i!/k!}.
\]
At degree one \(H_1=0\) and the normalized kernel solves the singular row exactly. There is no inversion of this row. Only even gaps \(k-i\) contribute. The vector \(H_k\) involves only lower chart and shifted chart coefficients. With \(u_i=(a_i+b_i)t^i\), it satisfies
\[
 t^k\sup_{|h|\le d_k}\|H_k\|
 \le \sum_{\substack{s\ge2,\ i_1+\cdots+i_s=k\\i_\ell\ge1}}
 C_0 C_1^s \frac{\prod_{\ell=1}^s u_{i_\ell}}
 {\sqrt{\binom{k}{i_1,\ldots,i_s}}}.
\]
This uses bounded analytic changes of basis and the common analytic neighborhood of the centered nonlinear maps. For arbitrary fixed \(b>0\), Cauchy in \(\xi\) on \(b/\sqrt k\) gives
\[
 \sup_{|h|\le d_k}\|L_{k,i}\|\le C_b(\sqrt e/b)^{k-i}.
\]
Indeed \(k|h|\le\pi\), and \(|X_h/\xi|^i\le\exp(\pi/2+C b^2)\) for sufficiently large \(k\). For smaller \(k\) bound only the finitely many Taylor coefficients and enlarge \(C_b\). This also estimates the pure shift without \(D\) or the identity term.

### 2. A uniformly invertible series on each large circle

Fix \(0<t<\sqrt\pi\) and \(t^2<R<\pi\). On the circle \(|h|=\pi/j\) consider
\[
 M_j(w)=I+D z^j e^{-w/2}.
\]
The slow entry vanishes only when \((j-1)h+w\) is a multiple of \(2\pi i\). On \(|w|\le R\), its modulus lies in \([(1-1/j)\pi-R,(1-1/j)\pi+R]\). For all sufficiently large \(j\) this interval lies in a fixed compact subinterval of \((0,2\pi)\). The absolute perturbation of the fast entry from 1 is at most
\[
 |r(h)|\exp\big(((1+1/j)\pi+R)/2\big).
\]
This is bounded strictly below 1 since \(r(0)=e^{-4\alpha_0}\) and \(4\alpha_0>\pi\). For example, the positive root of \(\tanh(2\alpha_0)=\alpha_0\) exceeds .8 by evaluation at .8, strict concavity on the positive half-line and the negative sign at 1. Both inverse entries are therefore uniformly bounded on the closed \(w\)-disk, and
\[
 M_j(w)^{-1}=\sum_{p\ge0} U_{j,p}(h)w^p,\qquad
 \sup_{|h|=\pi/j}\|U_{j,p}\|\le C_R R^{-p}.
\]
This inverse need not be holomorphic on the *interior parameter disk*. That is immaterial because the only maximum principle in \(h\) used on the resulting equation is for \(q_j\), already holomorphic by removability.

### 3. Cancellation on the common boundary

At each one \(h\) with \(|h|=\pi/j\), multiply the row for \(k=j-2p\) by \(U_{j,p}(h)\) and sum over \(0\le 2p<j\). All these rows are valid at that same \(h\), since \(d_k\ge d_j\). The resulting coefficients on the left are
\[
 E_{j,l}=\sum_{p=0}^l U_{j,p}(h)L_{j-2p,j-2l}(h),\quad
 0\le2l<j,\qquad E_{j,0}=I .
\]
For fixed \(l\) and \(p\le l\), put \(i=j-2l,\ m=l-p\). Then
\[
 [\xi^{i+2m}]X_h^i \sqrt{i!/(i+2m)!}
 =z^i\left(\frac{(-1/2)^m}{m!}+O_l(j^{-1})\right).
\]
The fixed-gap expansion follows from \(X_h/(z\xi)=1+(-1/2+O(h))\xi^2+O(\xi^4)\) as in Part I. All estimates are uniform in the argument of \(h\). Since \(z^i=z^j e^{lh}\), this changes \(L_{j-2p,j-2l}\) to \([w^{l-p}]M_j(w)\) with error \(O_l(j^{-1})\). The leading coefficient sum is \([w^l] M_j(w)^{-1}M_j(w)\). Hence \(\sup\|E_{j,l}\|\to0\) as \(j\to\infty\) for each \(l\ge1\). The neighboring rows were evaluated at the same \(h\) *before* taking any supremum.

For all \(l\), choose \(b>\sqrt{eR}\). The preceding geometric bounds give
\[
 \|E_{j,l}\|\le C_R C_b R^{-l}\sum_{u=0}^l (eR/b^2)^u\le C'R^{-l}.
\]
Consequently the column sums
\[
 K_i=\sum_{l\ge1,\ i+2l\ {\rm transformed}}t^{2l}
 \sup_{|h|=\pi/(i+2l)}\|E_{i+2l,l}(h)\|
\]
are uniformly bounded and tend to zero by dominated convergence. The maximum principle for \(q_j\) on each large disk now gives, after summing the transformed equations through \(N\),
\[
 A_N:=\sum_{i\le N} a_i t^i
 \le C+\sum_{i\le N} K_i a_i t^i+
 \frac{C_R}{1-t^2/R}\sum_{k\le N}t^k\sup_{|h|\le d_k}\|H_k\|.
\]
The finite initial rows were included in \(C\). The rightmost estimate changes summation order via \(j=k+2p\) and only enlarges each supremum disk from \(d_j\) to \(d_k\). The pure-shift estimate gives \(\sum_{i\le N} b_i t^i\le C' A_N\) in the same way.

Choose a large column cutoff so the second term costs at most \(A_N/4\) plus a fixed constant. Assuming summability at \(t/\sqrt2\), apply R 269–286 to the displayed bound for \(H_k\). Choose the largest-index cutoff after the fixed multiplier \(C_R/(1-t^2/R)\) is known, making the last term at most \(A_N/4\) plus a bounded quantity. Thus \(A_N\) is uniformly bounded. The finite ascent from the positive initial radius now proves summability for all \(t<\sqrt\pi\). Neither \(R=\pi\) nor \(t=\sqrt\pi\) is used.

### 4. Extending the finite coordinate

Put \(\rho=3\pi/2\), \(L=\rho/(1-e^{-\rho})\), and \(Q(v)=(e^v-1)/v\), with the removable value at zero. Then
\[
 \min_{|v|\le\rho}|Q(v)|=1/L.
\]
The reciprocal maximum principle applies since the first nonzero zeros are at \(\pm2\pi i\). On the upper semicircle \(v=x+iy\), the part with \(y\ge\pi\) has \(\cos y\le0\) so \(|e^v-1|\ge1\). On the arcs \(0<y<\pi\) the derivative of \(|e^v-1|^2\) with respect to \(x\) is \(2e^x(e^x-\cos y-xg)\) with \(g=\sin y/y\). Here \(0<g<1\), and \(1-\cos y\ge2(1-g)\) because \(\tan(y/2)\ge y/2\). For \(x\ge-2\) the inner bracket is at least \((x+2)(1-g)\). For \(x<-2\) it is at least \(e^x+1\). Thus the left arc starts at its minimum at \(-\rho\), and the right arc starts at a value of modulus at least 1. Conjugation covers the other half.

Take a distant strip and write \(x=\Re y\) now for the spatial coordinate and \(v=h x\). In the finite disk \(|v|\le\rho\) one has \(p_0/x=Q(-v)+O(1/x)\). Define the logarithm of \(U\) by
\[
 \log x+\log Q(-v)+\log\!\left(\frac{U}{xQ(-v)}\right)
\]
on \(|U-p_0|\le C\log x\). The middle logarithm is continued from zero on \(|v|<2\pi\), and the last is within \(O((1+\log x)/x)\) of zero. This permits continuation even when a pointwise principal logarithm would be unsafe. For fixed \(y\) this is holomorphic in the parameter and \(U\). Though \(x=\Re y\) occurs in the bounds, locally the logarithm is a holomorphic branch in \(U\), by continuity and the discreteness of the choices. This yields joint holomorphy wherever needed. In the fixed point G 54–59 the correction has size \(O(\log x)\) and derivative \(O(1/x)\). The unique solution therefore satisfies
\[
 u/x=Q(v)+O((1+\log x)/x),\qquad
 |\xi|^2\le (L+o(1))/x,\qquad
 |\dot\xi|\asymp x^{-3/2}.
\]
Indeed \(1+hu=e^v+O((1+\log x)/x)\) stays bounded away from zero. The signs of \(\xi\) and the shift identity are fixed by continuation from the real germ on the common finite disks. For complex spatial points in a small neighborhood take the disk using the largest real part there, or first continue at fixed real \(h>0\) and then in \(h\). On the sector overlap the branch agrees by uniqueness of analytic continuation.

R 117–124 still holds on the extended disks with the radius multiplier chosen strictly above \(L^{5/2}\), since \(\phi/x\ge1/L\) on the overlap. This multiplier is fixed. The normalized derivative cost remains \(1+O(x^{-3/2})\), and the free term fits the same slack by increasing the starting abscissa. Only the finite chain uses this larger disk. For the true sector tail one can use R 304 directly.

### 5. Combining the constants

Fix \(0<c<c_h<2S=\pi(1-e^{-\rho})\), \(A=L/\pi>1\), \(N_m=\lfloor Am\rfloor\). For all sufficiently large \(m\), \(|h|\le c_h/m\) gives \(|h|x_i\le\rho\) up to \(N_{m+1}\), including the fixed seed disk, since \(A c_h<\rho\). The same parameter bound is below \(\pi/(m+1)\) eventually. The additional block has one or two steps and the character at its left endpoint agrees with the shorter chain, regardless of whether the length difference is odd.

Choose any \(\sqrt\pi<a_*<\sqrt{e\pi}\) and choose \(t<\sqrt\pi\) so \(a_*<t\sqrt e\). Leave a strict margin \(a_*<a'<t\sqrt e\) for the shifted argument. The Stirling argument of R 290–296 holds on \(|\xi|\le a_*/\sqrt m\), \(|h|\le\pi/m\) with factor \(a'/(t\sqrt e)<1\). In particular the residual and the nested difference have the Schwarz factor with denominator \(a_*\). On the bounded extra block and at the shared terminal position this factor has base at most
\[
 \frac{\sqrt{L/A}+o(1)}{a_*}=\frac{\sqrt\pi+o(1)}{a_*}.
\]
In the infinite sector tail the estimate \(|\xi|^2\le2T\) and \(2<L\) give a strictly smaller limiting base at the terminal point followed by the summable \(T\)-ratio in R 124. Both the shifted polynomial and the actual orbit lie inside the local tubes by the fixed-prefix estimate. For each \(0<\lambda<1/2\) choose \(a_*>\sqrt\pi e^\lambda\). This leaves strict room for the polynomial transport losses. Hence the analogues of G 100–103 hold with \(e^{-\lambda m}\) on the stated parameter disks.

The same telescoping from a fixed late chain as in R 310 transports this estimate over the fixed regular path and the joint stationary solve. The change to \(\epsilon\) permits \(c\) since \(c<c_h\). R 191–206 now gives radius at least \(\lambda c\) and the corresponding error estimate. Any fixed \(0<s<S\) can be attained by choosing \(c>2s\) and \(\lambda=s/c\). Taking the supremum proves the radius bound. The endpoint exponential estimate at \(s=S\) would require uniform control of the constants as the margins collapse, which this argument does not provide.

### 6. Consequences for the open ordinary series question

For testing mechanisms that might force divergence, the result excludes every proposed limsup \(\limsup (|B_n|/n!)^{1/n}>1/S\). In particular a putative leading term of factorial order with smaller action must cancel, or the model giving it is inapplicable. The result says nothing comparable about \(\limsup |B_n|^{1/n}\). The inverse \(M_j^{-1}\) was used on an auxiliary boundary for estimates. Its poles away from the boundary are not certified singularities of any physical coefficient. Their presence alone supplies no lower growth bound.
