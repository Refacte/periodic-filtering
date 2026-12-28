# Corrected charts, shift domains and analytic approximants to the two boundary harmonics

Sections 1–3 review Theorem 131 and the domain arguments for Theorem 129. Sections 4–8 give new arguments concerning the conditional comparison in Beyond110. They use the branch selection and strip estimates of Passage109 and the corresponding assertions in Negative110 for the left ray. They do not independently establish the latter assumptions. All exponential rates below are strictly positive with parameters fixed, and can decrease between estimates.

## 1. The three zeros in Theorem 131

I checked Chart110 against the unscaled blocks of Cycle104, the exact gauge of Regular105 and the formal lemma in Part IV of Identity-review105. The proof works with germs. No common domain of analyticity for infinitely many chart coefficients is used.

* Lines introducing the flow. In the notation of Section 421, \(u=e^{hY}U\) and \(1+hu=e^{hY}U^{h\sigma/(1+h\sigma)}\). With compatible local logarithms,
\[
   Y=(1+h\sigma)\log(1+hu)/h-\sigma\log u .
\]
Thus \(dY/du=(u-\sigma)/(u(1+hu))\). Differentiation gives the indicated vector field \(V\) for \(s=u^{-1/2}\). Integrating one unit gives the exact shift germ, with the parity sign supplied separately. In particular \(X'(0)=-e^{-h/2}\) and \(X'(\pm q)=-e^{h/(1+h\sigma)}\) when \(q^2=-h\).
* Chart110 Part 2. Evaluation at \(s=\pm q,h=-q^2\) sends the double formal series into \(\mathbb C[[q]]\), as does first differentiating in \(s\) at fixed \(h\) and then evaluating. The first width derivative is nonzero since it is the kernel component \(\ell_*(0)/\chi(0)\). The first rows enforce opposite excesses, and the odd residual has a factor of the half-width difference. The nonsingular regular system of Cycle104 has a unique formal solution by recursive inversion, hence the analytic cycle gives these precise Taylor data. The square root in the width is selected by that nonzero derivative.
* The matrix \(B(q)B(-q)\) uses the backward derivative in the order for a return at \(p(q)\). A nonzero constant component of the formal tangent is a unit. Applying the adjugate to the formal eigenvector identity shows the determinant at eigenvalue one is the zero series, hence the analytic determinant vanishes. Simplicity holds since the other eigenvalue at zero is \(r_0^2\). The projection onto eigenvalue one can be taken as \((B(q)B(-q)-\mu(q)I)/(1-\mu(q))\), where \(\mu\) is the other analytic eigenvalue. Symmetrization gives a one-step compatible analytic tangent. The quotient of the formal and analytic tangents is a scalar even unit by the one-step equation.
* Interpolating at \(s/q=\pm1\) is legitimate. The derivative datum is multiplied by \(q\), so omitting the term at degree \(L+1\) costs \(O(q^{L+1})\) also there. Four coefficients solve the constant invertible Hermite system. Uniqueness under simultaneous reversal of \(q\) and \(s/q\) gives parity \(i\bmod 2\) in the coefficient before division by \(q^i\). The normalized coefficient is even. To see both powers of \(h+s^2\), first divide the step residual by \(s^{K+1}\). In coordinates \(s,v=h+s^2\) the resulting series is \(vA(s,v)\). The original fixed-mesh derivative restricted to \(v=0\) then gives \(2s^{K+2}A(s,0)=0\). This forces the second division, including at \(s=0\).
* Chart110 Part 3. At a root, the derivative is \(-C(\varphi(s))^{-1}B_{\rm block}(\varphi(X))\). The two minus signs in its determinant cancel. Expanding the two matrices in Cycle104 using \(p j=\alpha g-b\) gives \(\det B_{\rm block}=r\det C\). If the fast transfer factor is \(k\), the oriented determinant in the normalized frame is \(k/X'\) and equals \(r\). This gives \(k=r X'\), with the second \(X'\) arising from \(V(X)/V\) only later. The shared weight of the two second rows cancels. The fast line is analytic and transverse near the origin by the separated eigenvalues. Vanishing on both \(s=0\) and \(h=-s^2\) gives the factor \(V\), by the same successive division as above.
* Chart110 Part 4. After division by \(V(z)\), \(z=\Phi_d s\), the current map at zero corrections has columns \([\varphi'(z),e(z)]\). The exact inverse on \(e(z)rX'(z)^2 b\) gives \((0,rX'(z)^2b)\). Subtract there before estimating the inverse. Taylor's formula and the double factor in the residual give one surviving factor of \(V\) in the full time correction. All identities extend holomorphically through the three roots.
* Chart110 Part 5. For positive mesh the right tube at fixed \(h\) differs from the reference by \(O_h(s^2)\), and the fixed-mesh inverse uses \(V\asymp_h s\). At zero mesh a common prefix through degree four suffices since \(V\asymp s^3\). These are end conditions for a fixed mesh. Uniform division of an arbitrary state error at a moving cycle would be invalid. The fast weighted factor has strict slack since \(4\alpha_0>\pi\).

## 2. The domains in Theorem 129

Geometry110 Part 1. For two paths with a common prefix, cancel the prefix before estimating the difference of their endpoints. The remaining lengths sum to at most the total edge length \(l\). The two collars together cost at most \(2R+2\eta l\). A convex hull preserves the diameter by taking products of convex-combination weights. One may use the same base \(R\) at every node. If a larger individual base is used, the enlarged hull must satisfy the mesh-diameter test too. The unmodified \(2R+(1+2\eta)l\) is the bound for the common-base construction. All applications here use that construction.

The exponential quotient estimate is correct at \(h=0\) and on the whole closed difference set. Images of closed disks contained in the convex body contain disks with radius multiplied by the lower Lipschitz constant. Indeed their boundaries map to Jordan curves and the center maps to the interior at least that far from the boundary. Only an interior lower Lipschitz bound is needed. The exterior on the sphere contains infinity. Inverting and taking the branched square root gives the normalized schlicht parametrization in Geometry110, with the two signed evaluations on one simply connected domain. The compact obstacle also proves openness at \(s=0\) for fixed finite lengths.

Part 2. The translated intermediate hull \(vd+K_v+\overline D_{\eta v|d|}\) lies in the parent convex hull. For the initial disk this is interpolation between that disk and the one at \(d\), for the rest it follows from edge nesting. Only the translated hull need lie in the parent. In particular the diameter and directional difference bounds both pass to \(K_v\), which contains zero. Before a first contact, \(|u|\ge cR\), and for \(R\) large
\[
  \left|\frac{\sigma(1+hu)}{u-\sigma}\right|
       \le 2\sup|\sigma|\big((cR)^{-1}+|h|\big).
\]
This gives (4) by the integrating factor. The affine preimage of a contact is the center of an image containing a disk of radius \(c\eta v|d|\). Taking \(R\) large with \(|h|=O(1/R)\) contradicts the upper displacement estimate. Growth at infinity is at most linear, and \(s=0\) is a direct equilibrium. The estimate on \(|s(d)|/|s(0)|\) follows from the preimage formula and \(|u(d)|\ge cR\).

Here is a separate way to check the contour concatenations in Trees110 Part 4. For \(z=1+w\) on the translated ray use
\[
               F(v)=\Phi_{z-v}(\Phi_v s),\qquad 0\le v\le1.
\]
The two-edge test applies throughout since \(v+|z-v|\le1+|w|\), both displacements are tilted, and the root seed is common. Each such continuation is locally analytic in \(v\) by the analytic ODE along compact segments. Direct differentiation gives \(F'=-V(F)+D\Phi_{z-v}(\Phi_v s)V(\Phi_v s)=0\) by the variational equation. This proves equality at the endpoints without a global choice of logarithm. The same test covers the horizontal real segment for the primitive. One adds the fixed extra unit once to the budget for that contour, independently of the number of descendants. The bounded kernel estimate for the caps only applies at height parameter at least one.

Part 3. With \(b=\kappa B/(8\pi)\) the diameter product on the enlarged hull is at most \((2\pi-\kappa)(1+\kappa/(4\pi))\le2\pi-\kappa/2\). For a point in the enlarged image lift to its unique preimage there. The nearest-point normal \(n\) from the old convex body satisfies \(\langle w_0,n\rangle\ge0\) because zero is inside. Travel distance \(t\) along it and the image modulus is at least \(c(|w_0|+t)/\sqrt2\). The boundary has length \(O(B)\) and modulus \(\gtrsim B\). A final radial segment from maximal modulus stays in the old exterior. If the initial point is outside the enlarged image and a radial path meets it, the starting modulus is \(O(B)\), so the extra boundary cost is affordable. Lifting the path gives length \(O(|s|)\) by exponent \(1/2\) in (6). For \(g=VG_0\), the primitive integrand is exactly \((G_0(v)-G_0(-v))/2\). No division remains at any root. The path may be chosen locally fixed apart from its endpoint for the mesh and the finite length variables. This justifies the primitive with all descendants on the same fiber, including products with both signs.

Part 4. Seed preimages are bounded on a fixed compact starting disk. Their real parts exceed \(R+1\), whereas the negative hull reaches at most \(R\). Add the fixed seed diameter allowance before testing injectivity. For positive real \(h\), use \(\Re Y+\sigma\log|U|/(1+h\sigma)>R\) at all subsequent sites. This follows from \(|U|\asymp(1-e^{-h\Re Y})/h\) and by moving the initial real part sufficiently far right. No unbounded seed preimages are needed on a complex mesh disk.

## 3. Directional separation

For \(N(w)=|\Im w|+\gamma|\Re w|\) the dual quantity is indeed \(q=\max(|\Re\nu|,|\Im\nu|/\gamma)\) for \(\Im(\nu w)\). Differences of hull points retain the two bounds under convex combinations and common translations. With the fixed seed allowance, enlarged collars of width \(\tau M\) add at most \(2\tau M\) to either difference estimate. The strict margin permits this cost. If \(|h|M>b\), apply \(\Im(\nu\,\cdot)\) to \(w-2\pi i n/h\). Its absolute value is at least \(2\pi|n|\Re(\nu/h)-|\Im(\nu w)|\). Multiplication by \(|h|\) gives the asserted separation. On the small disk a direct modulus test suffices. The resulting enlarged boundary has length \(O(M)\) and modulus bounded below by \(cM\), which is all the primitive argument requires. Sending the strict parameters to their limits after the proof uses no uniform constants across that limit.

On the boundary of the union of the two mesh disks one has \(\Re(\nu/v)\le\beta\), with equality on the exposed part of the directional circle. This union contains a neighborhood of zero and is star-shaped. The resulting continuation neighborhoods of the target segments can be convex, so overlaps are connected and include the germ. I found no obstruction in these steps to the claimed rectangle.


## 4. A growing version of Theorem 131

Fix a corrected finite chart \(\varphi_*,e_*\) with a fixed prefix through \(K_0\ge 60\), as in Chart110. Let \(f_{\le L}\) denote the uncorrected degree \(L\) exact-gauge Taylor polynomial. The constants below can be chosen so that, for every large \(L\), there is a corrected polynomial \(\varphi_L\) of degree at most \(L\) matching the first \(L-4\) coefficients and satisfying the following bounds:
\[
 |h|\le b_0/L,\qquad |s|\le a/\sqrt L,\qquad 0<\sqrt{b_0}<a,
\]
\[
 \|\varphi_L-f_{\le L}\|\le C e^{-\nu L},\qquad
 \left\|\frac{H_h(\varphi_L(X))-\varphi_L}{V^2}\right\|\le C e^{-\nu L},
 \qquad
 \left\|\frac{\varphi_L-\varphi_*}{V}\right\|\le C L |s|^{K_0}.
 \tag{A}
\]
All quotients are holomorphic. The same bounds hold on slightly larger nested disks after adjusting the constants. Uniform bounds for the first three \(s\)-derivatives of the charts hold there, with \(\varphi_L'\to f_1(0)\).

**Construction.** Take \(b_1>0\) sufficiently small for the coefficient and residual bounds in Part IV of Identity-review105 on \(|h|\le b_1/L,\ |s|\le 2\sqrt{b_1/L}\). In particular the ratio of successive positive majorants there is at most \(1/2\), and the radius is strictly inside the residual circle. Derivative bounds through any fixed order follow by summing the differentiated majorant from that order on. The degree \(L\) derivative at \(s=q,h=-q^2\), denoted \(J_L(q)\), is uniformly bounded on \(|q|\le\sqrt{b_1/L}\). Let \(\Pi(q)\) be the analytic projection of Section 1. Instead of truncating the scalar unit, use the compatible tangent
\[
 j_L(q)=\tfrac12\left(\Pi(q)J_L(q)+B(q)\Pi(-q)J_L(-q)\right).
\]
Indeed \(B(q)B(-q)\Pi(q)=\Pi(q)\) gives \(B(q)j_L(-q)=j_L(q)\). The formal tangent is fixed under this operation. Thus the derivative discrepancy starts at order \(q^L\), and \(j_L\) is uniformly bounded. The value discrepancy starts at order \(q^{L+1}\). Solving the constant interpolation system of Chart110 for degrees \(L-3,\ldots,L\) gives coefficients \(A_i\), with \(q^i A_i(-q^2)=O_L(q^{L+1})\) and uniformly bounded modulus on \(|q|=\sqrt{b_1/L}\). The maximum principle after division gives
\[
             |A_i(h)|\le C(L/b_1)^{i/2}\quad (|h|\le b_1/L).
\]
In particular the four correction terms and each fixed number of derivatives are exponentially small for \(|s|\le a''/\sqrt L\) with \(a''<\sqrt{b_1}\). Retain slack
\[
          \sqrt{b_0}<a<a'<a''<\sqrt{b_1}.
\]
On \(|s|\le a'/\sqrt L,\ |h|\le b_1/L\), one has \(|X(s)|\le(1+C/L)|s|\). The uncorrected residual bound and local invertibility of the current block give exponential smallness of \(H_h(f_{\le L}(X))-f_{\le L}\). Replacing the chart by its corrected version preserves that estimate. The double division by \(V\) is legitimate by the exact interpolation. On the distinguished boundary \(|s|=a'/\sqrt L,\ |h|=b_1/L\), one has \(|V|\ge c L^{-3/2}\). Thus the division costs at most \(CL^3\) there, absorbed by a smaller exponential rate. Apply the maximum principle twice. The fixed prefix and the geometric tail bound give \(\varphi_L-\varphi_*=O(|s|^{K_0+1})\) on these same disks. The difference vanishes at both cycle points and at zero. Applying the same arguments to \((\varphi_L-\varphi_*)/(V s^{K_0})\) costs \(CL\). This proves (A).

**Uniform pullbacks.** Use the same transverse vector function \(e_*(s,h)\) for every \(L\) and the same scaling by \(V\). At the cycle this is a fast line with the required transfer factor because both charts have identical cycle **values**. More quantitatively, the fixed-column mismatch
\[
       D H_h(\varphi_L(X))e_*(X)-rX'e_*(s)
\]
is \(O(|V(s)|)\). For the fixed chart this follows from Chart110 Part 3. The additional term is bounded by (A) at \(X\), using \(V(X)=X'V\) and the bounded derivatives of \(H_h\). Uniformity of normalized current inverses on fixed small correction polydisks follows from the integral expression in Chart110 Part 4, uniform first and second chart derivative bounds, and the limiting invertible matrix \([f_1(0),e_*(0,0)]\). More explicitly, the divided current map at \((d,b)\) is
\[
 \int_0^d\varphi_L'(\Phi_v s)\Phi_v'(s)\,dv
        + e_*(\Phi_d s)\Phi_d'(s)b.
\]
Its derivative tends uniformly to the limiting matrix on any fixed sufficiently small correction bidisk, since \(\Phi_v s=s(1+O(1/L))\), \(\Phi_v'(s)=1+O(1/L)\), and the \(v\)-derivative of \(\Phi_v'\) is \(O(1/L)\). Uniform inverse neighborhoods follow by contraction with the inverse limiting matrix. Use the slack in (A) to include these shifts. With \((d,b)\) delayed corrections and \((d',b')\) their backward image, one obtains uniformly
\[
 |d'-d|+|b'-r X'(\Phi_d s)^2 b|
       \le C |V(s)|\big(e^{-\nu L}+|b|\big).
 \tag{B}
\]
This follows by subtracting the exact inverse value on the fast column, as in Section 1. In particular \(|b'|\le\frac12|b|+C|V|e^{-\nu L}\) for large \(L\). On smaller bidisks the first derivative row sum is at most \(1+C|V|\), the second below \(1/2\), by Cauchy and the uniform smallness of the \(d\)-derivative of \(X'(\Phi_d s)^2\). These estimates apply also on unbounded tracks contained in the stated small chart disks if \(\sum |V|\) is small.

## 5. Exact change of time at the two-cycle

To compare fixed and high coordinates subtract \(\varphi_*(s)\) and divide by \(V(s)\) on both sides, using the normalized current maps above. The difference at the same corrections is exactly
\[
   \Phi_d'(s)\,[(\varphi_L-\varphi_*)/V](\Phi_d s).
\]
Thus the change and inverse change are analytic with bounded derivatives and differ from the identity by \(O(L|s|^{K_0})\). This argument applies across the three zeros. At zero the change is the identity. At \(q\ne0\), write \(\lambda_L\) for the scalar satisfying \(\varphi_L'(q)=\lambda_L\varphi_*'(q)\). It is the same at \(-q\) by the one-step tangent identity and simplicity. With \(a_c=h/(1+h\sigma)\), the change from high terminal \((D,0)\) to fixed \((d,0)\) is
\[
                       e^{a_c d}=\lambda_L e^{a_c D}.
\]
Indeed the divided difference of the references at the root is \((\lambda_L-1)\varphi_*'(q)/a_c\). The integral for time in the high current map is \(\lambda_L\varphi_*'(q)(e^{a_cD}-1)/a_c\), and the fixed one is \(\varphi_*'(q)(e^{a_cd}-1)/a_c\). The time correction is therefore independent of the sign. The small determination is forced by the uniform inverse just proved, including the bound on the change as \(a_c\to0\).

Use the interior connection of Negative110 Part 2 for fixed left-ray parameter \(p\). Write \(y=1/|h|\) and choose \(L\) proportional to \(y\) with a sufficiently small positive constant that \(|h|L<b_0\) and \(\sqrt L\,|s|\) is strictly below \(a\) along the entire interior track, including bounded enlargements. This is possible by (N5). Its selected fixed terminal data have small time and zero fast correction, so in the high frame the terminal time \(D\) is small, common to both signs, and the fast correction is still zero. Equation (B) and (N5) imply throughout the track
\[
             |d_{\rm high}-D|+|b_{\rm high}|
                         \le C e^{-\nu L}\sum |V|.
\]
To justify use on the whole track, first impose the terminal data at finite right endpoints in the high frame. The displayed bounds close by induction. The derivative product bound gives the infinite limit and identifies it in the fixed frame by the terminal-time change. At left infinity the change of frame tends to the identity. The actual zero mean condition there now gives \(D=O(e^{-\nu L})\). Thus **the normalized incoming time is exponentially small in the growing corrected frame**, even though the fixed-frame time need only be algebraically small. This conclusion uses the zero mean at the far left. A condition imposed at an intermediate probe would not imply it.


## 6. Analytic central maps on disks of radius proportional to \(1/n\)

Take \(H\) fixed and sufficiently large. Use \(w=x\pm iH\), \(-4\le x\le 8\), with a fixed small open enlargement. Let \(W=w+j\), \(-n\le j\le n\), and assign sign \(\chi(-1)^j\). We consider the central passage in the translated coordinate \(W\) without either long period. Use a small \(b>0\), and \(|h|\le b/n\). All constants in this paragraph are uniform for large \(n\).

Write \(a_c=h/(1+h\sigma)\). Solve
\[
                  u=(\exp(a_c(W+\sigma\log u))-1)/h.
\]
Its seed \(u_0=(\exp(a_c W)-1)/h\) has \(u_0/W=1+O(b+|h|)\), since \(|hW|\le2b\) for large \(n\). Use \(\log W\) on the prescribed half-plane and add the small log of \(u/W\). For \(|u-u_0|\le C\log(2+|W|)\) the ratio is uniformly near one by taking \(b\) small and \(H\) large. The map sends the disk inside itself since the correction is \(O(\log(2+|W|))\), and its input derivative is \(O(1/|W|)\). The resulting root is holomorphic also at zero mesh. Use the specified log to take \(s=\chi(-1)^j e^{-(\log u)/2}\). Differentiation in \(W\) gives the exact signed shift, and
\[
       |s|\asymp |W|^{-1/2},\qquad |V|\asymp |W|^{-3/2}.
\]
Indeed \(1+hu=1+O(b)\) here. Thus \(\sum |V|\le C H^{-1/2}\). These bounds also hold for bounded shifts of \(W\) inside the enlargement. For the given physical ray, the lower central formula agrees with the frame using \(U\) via \(\log u=hW+\log U\). Its \(P=(1-e^{-hW})/h\) and \(W\) are both in the lower half-plane with ratio near one, so their principal log difference is the small log of the ratio. Continuing from \(P\) to \(U\) adds another small log. For the upper frame use the same comparison with the upper-half-plane seed \((e^{a_c W}-1)/a_c\). This is the regime \(|hW|\le 2b\) on the prescribed horizontal lines of the passage proofs. The positive shift by \(\tau\) changes the character once. The return via \(Q'\) keeps the character. The central maps themselves have no such additional signs.

Choose \(L_n=\lfloor\delta n\rfloor\), \(0<\delta<1\) so small that the chart of Section 4 applies with fixed slack throughout \(n/2-3\le |j|\le n+3\). For this it suffices to have \(b\delta<b_0\), \(\sqrt{L_n}|s|<a/2\) there. Further decreases of \(\delta\) are allowed. Start at \(j=n\) with zero high-chart corrections. Propagate the actual backward step from \(j=n\) down to \(j=-n\), and read the time in the same high chart at \(-n\). Denote this time by \(T_{n,\chi}(w,h)\).

To see this map is bounded and holomorphic, change at the endpoints to the fixed corrected coordinates of Section 5. On the whole path, the time derivative row and fast derivative row give product bound \(\exp(C\sum|V|)\) in max norm. The inhomogeneous terms cost at most \(C\sum|V|\), which can be made arbitrarily small by choosing \(H\) large. The starting coordinate change tends to zero. Thus all inverses stay strictly in their domains, with a uniform Lipschitz bound for the entire passage including the endpoint changes. On the last half of the negative block, from \(j=-\lceil n/2\rceil\) to the outgoing endpoint, also read the same data in the high chart. Its initial fast correction is bounded. Iterating (B) gives an exponentially small fast correction at and within a fixed number of sites of the outgoing endpoint, since there are at least \(n/2-O(1)\) steps. In particular the change in time in one more outgoing step is exponentially small. Here and below the positive rate may depend on \(\delta\).

At sites with \(|j|=n+O(1)\) the charts of degrees \(L_n,L_{n+1}\) differ by \(O(e^{-\nu n})\), including a fixed small time shift. This follows from (A) and the common Taylor coefficients with geometric tail on the smaller disks. Division by \(V\) costs \(O(n^{3/2})\), absorbed by decreasing the rate. They have the same transverse column function. The two normalized inverses therefore differ exponentially little there. The additional initial step from \(n+1\) to \(n\) has exponentially small output by (B). Compare through all common steps via the fixed chart. At the other end use the small additional outgoing time change and the change of degree just proved. Consequently
\[
     T_{n+1,\chi}-T_{n,\chi}=O(e^{-\nu n})
                   \quad (|h|\le b/(n+1)).
 \tag{C}
\]
For the same \(n\), shifting \(w\) by one and reversing \(\chi\) shifts the index set by one with the same signed sites on the overlap. The extra incoming and deleted outgoing steps are covered by the same estimates. Hence
\[
     T_{n,-\chi}(w+1,h)-T_{n,\chi}(w,h)=O(e^{-\nu n})
                    \quad (|h|\le b/n)
 \tag{D}
\]
where both arguments are in range. This also gives period two to that accuracy.

Define the two projections, each with positive horizontal orientation,
\[
 U_n(h)=\frac12\int_{iH}^{2+iH} T_{n,+}(w,h)e^{-i\pi w}\,dw,\qquad
 L^-_n(h)=\frac12\int_{-iH}^{2-iH} T_{n,+}(w,h)e^{i\pi w}\,dw .
\]
These functions are bounded, holomorphic on the disks above and have exponentially small increments by (C). On any translated interval in the prescribed range of length two, the same projection changes by \(O(e^{-\nu n})\). Integrate the endpoint difference using (D) twice, and note that \(e^{\pm\pi H}\) are fixed constants. For input sign \(\chi=-1\) the answer changes sign to the same precision, by (D) once and the factor \(-1\) of either harmonic under translation by one.

## 7. Comparing the two harmonic projections with the actual boundaries

Fix either admissible ray parameter \(p\). Select \(0<c_0<b/4\) also sufficiently small compared with the fixed separation of the probe and the critical passage, and let \(n=\lfloor c_0y\rfloor\). Decrease \(\delta>0\) further depending on \(p,c_0\). The same \(L=L_n\) corrected chart then applies with strict slack to the entire interior of Section 5 and to all discarded tails from the central windows in the applications below. Indeed beyond the cuts \(|\Re W|\ge n-O(1)\), the applicable strip bounds give \(|s|\le C_{p,c_0}/\sqrt y\) and \(\sum |V|\le C_{p,c_0}/\sqrt y\). For the positive passage these bounds follow directly from Passage109 Part 1, with \(s\) exponentially decreasing at far right. For the two negative passages they follow from Negative110 Part 4. Only the relevant portion of each strip at height \(H\) from the return is used. Terms up to distance \(2y\) are summed by \(|W|^{-3/2}\), and farther ones by the decaying exponential in the scaled distance. For the upper return the factor \(1+hu\) decays exponentially even as \(s\) tends to its nonzero cycle point. Decreasing \(\delta\) does not require changing \(c_0\).

At each **probe** in the appropriate slab one has \(|V|\asymp_p y^{-3/2}\). With bounded small time displacements, the original proposal \(f_{m,h}\) of Section 479 and our \(\varphi_L\) differ by \(O_p(e^{-\nu y})\) there. To see this, the strict inner ratio of Passage109 Part 4 or Negative110 Part 5 permits a larger \(\xi\) circle with a fixed margin on which \(f_{m,h}\) is bounded by the Section 479 majorant. Its Taylor coefficients through \(L\) are the same exact \(f_j(h)\), since \(L\le m\). Apply the Cauchy geometric tail bound from order \(L+1\), then (A). This comparison requires no large-\(m\) estimate at the two-cycle itself. Conversion of that small state difference to time at a probe costs only \(O_p(y^{3/2})\). More explicitly, a state in the corrected chart with small time \(d\) and exponentially small fast correction lies exponentially close to \(f_{m,h}(\Phi_d s)\). Project along the fixed transverse column of the original high chart. Its translated derivative divided by \(V(s)\) is bounded away from zero by the limiting slow tangent and bounded second derivative on a fixed small translation disk. The unique small original time is therefore within \(O_p(e^{-\nu' y})\) of \(d\). Conversely, starting exactly at \(f_{m,h}(s)\) gives exponentially small corrected coordinates.

Apply these observations to the following three tracks.

1. **Positive passage, upper boundary.** Set \(W=Y-\tau\) at height \(-H\), character \(-\chi\) at the probe. The incoming high time and fast correction vanish at \(+\infty\) for fixed mesh by the common slope at zero. Indeed the physical state and \(f_{\le L}\) agree in linear order, and \(|V|\asymp_h|s|\) there. By (B) the incoming corrections at the right cut are exponentially small. Passage through the central window gives the time \(T_{n,-\chi}\) to this accuracy after reindexing by an even integer. The fast correction is exponentially small at the left cut by Section 6. Equation (B) on the remaining segment to the probe preserves this accuracy in time and fast size. Project there to the original \(f_{m,h}\) chart.
2. **Negative passage, right strip lower boundary.** Set \(W=Y-Q'\) at height \(+H\), character \(\chi\). The incoming terminal time in the growing frame is exponentially small by Section 5. The rest of the comparison is the same with the upper central map and the appropriate outgoing segment to the probe.
3. **Negative passage, left strip upper boundary.** Set \(W=Y\) at height \(-H\), character \(\chi\). The short probe supplying \(S_\chi\) provides exponentially small initial high corrections. Propagate to the right cut, through the center and on to \(-\infty\), now using (B) on both exterior pieces. Time at the left end is unchanged on transferring back to the fixed chart by Section 5.

The finite and infinite comparisons used here can all be made first on finite segments. The bounded derivative products from (B) and from the fixed chart preserve exponentially small incoming errors across the central block. The summable bound \(\sum |V|\) controls the change of time on the discarded tails once the fast correction is exponentially small. To take a limit at a prescribed end, use the exact change of frame and uniqueness from the product bound as in Section 5.

On an interval of length two on each boundary, add a single even integer to the translated coordinate \(W\) so its initial real part is in \([0,2)\). This places the whole interval within the central phase range while retaining the character and Fourier exponential. The integer is constant for that interval and may vary with \(y\). By the projection identities following (D), the three **first Fourier coefficients in the translated variable** are respectively
\[
         -\chi L^-_n(h),\qquad \chi U_n(h),\qquad \chi L^-_n(h),
 \tag{E}
\]
up to \(O_p(e^{-\nu y})\). This is an absolute error before the long spatial exponential is restored by the Fourier kernel. No inequality \(\nu>Ap\) is needed for (E). By comparison with the respective critical passages, \(L^-_n(0)\to c_1\) and \(U_n(0)\to\overline{c_1}\). This follows also directly from (C), which supplies a common limit for \(h\to0,\ n=\lfloor c_0 y\rfloor\) by splitting the increment sum, and the established \(o(1)\) matching along the corresponding ray.


## 8. Input to a local transfer argument

Retain the original exponentially accurate slab estimates with rate \(\kappa>Ap\) for the vertical sides, small bottom and transverse mismatch, and use (E) only on the horizontal critical boundaries. The positive passage then replaces \(c_1\) by \(L^-_n(h)\) with exponentially small error in the normalized jump. On the negative side put \(\varepsilon=e^{-\pi W/2}\) as in Negative110 Part 6. The two middle-line first harmonics have amplitudes \(U_n,L^-_n\) with error \(O_p(\varepsilon e^{-\nu y}+\varepsilon^2)\) after removal of the appropriate means, also for the first two spatial derivatives by the same kernel bounds. Their product gives
\[
       \mu_\chi=i\pi L^-_n(h)U_n(h)e^{-i\pi Q'}
                              + O_p(\varepsilon^2 e^{-\nu' y})
\]
by (N12) and the mean calculation, since \(\varepsilon\) itself decays exponentially and the original side and transverse errors are exponentially smaller than \(\varepsilon^2\). The phase at the actual stationary location can be replaced by the short stationary location \(\Omega_m\) with exponentially small error by the translation comparison. Let \(\Omega_n\) be the same short stationary proposal at index \(n\). The increments of Section 480 are exponentially small on disks of radius \(c'/(n+1)\) with \(c<c'<D\) as in Jump109 Part 1, and the stationary position shares this bound by the exact gauge formula and the maximum principle after division by \(h\). Take \(b<c'\) and \(c_0<c\). Telescoping from \(n\) through \(m\) costs \(O_p(e^{-\nu' y})\) for the position along either ray.

Consequently with \(h=z/y,\ n=\lfloor c_0y\rfloor,\ a=\pm A\), the input for transfer is
\[
 e^{a/h}\frac{F_{\rm side}(h)-P_m(h)}h
       =C_{a,n}(h)+O_p(e^{-\nu' y}),
\]
\[
 C_{A,n}(h)=-\tfrac12 L^-_n(h)e^{-i\pi\Omega_n(h)},\qquad
 C_{-A,n}(h)=\tfrac12 e^{A\sigma(h)}U_n(h)
              \big(e^{i\pi\Omega_n(h)}+i\pi L^-_n(h)\big).
\]
These approximants are bounded and holomorphic on \(|h|\le b/n\), with exponentially small successive differences on the smaller disks, by (C) and the stationary increment estimate. The constants \(c_0,b,\nu'\) may be chosen separately on the two rays. The negative formula uses the selected zero mean at the far left, both strip matchings and the original exponentially accurate comparison of Negative110. This result is a research argument subject to independent review of those assumptions and the new growing-chart construction.

