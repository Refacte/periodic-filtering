# Domains for trees of tilted shifts and primitives

This lemma controls the complex parameter domain during iteration of the inverse of the signed coordinate shift. The spatial variable in the step is \(s=\xi\), and \(u=s^{-2}\). Keep the exact analytic \(\sigma(h)\) from Section 420. All constants here can depend on the strict margins, the fixed analytic germ, and any **fixed** norm exponents. They are independent of the number of vertices and total path length.

## 1. Choice of the obstacles

Fix \(0<\kappa<2\pi\) and \(0<\eta<\delta\le1\). Label the edges of a finite rooted tree by complex times \(d\) with \(\Re d\ge\delta|d|\), allowing zero. For any vertex take the subtree below it and let \(L\) be the sum of all its edge lengths \(|d|\). For each descendant, including that vertex itself, let \(T\) be the cumulative complex time from the vertex and \(\ell(T)\) the sum of lengths on this path. Retain separate entries for different paths with equal \(T\). For a fixed large \(R\) use the compact convex set
\[
 K=\operatorname{conv}\bigcup_T (T+\overline D_{R+\eta\ell(T)}),\qquad
 \overline D_b=\{w:|w|\le b\}.
\]
Then
\[
 \overline D_R\subset K,\quad \min_K\Re w\ge -R,\quad
 \operatorname{diam}K\le B:=2R+(1+2\eta)L .
\]
The last inequality uses the unique path between any two vertices. Its length is at most \(L\), even if the individual paths from the root share an initial segment. Taking the convex hull does not increase diameter. Along an edge \(d\) of length \(l\) to a child with obstacle \(K_1\), the parent satisfies
\[
                  d+K_1+\overline D_{\eta l}\subset K .                 \tag{1}
\]
At a product all child obstacles for unshifted inputs are therefore contained in the parent. The same applies at a primitive node with no extra time. More generally one can start with \(R'>R\) throughout any one subtree if that entire enlarged obstacle occurs in the parent's hypotheses. Constants below need only the common lower bound \(R\).

Take
\[
 |h|B\le 2\pi-\kappa,\qquad E_h(w)=\frac{e^{hw}-1}{h},\qquad E_0(w)=w .
\]
Use \(\mathcal O_h(K)=E_h(-K)\) and take the spatial domain
\[
             \mathcal D_h(K)=\{0\}\cup\{s\ne0:s^{-2}\notin\mathcal O_h(K)\}.
\]
Uniformly on \(-K\),
\[
 c|w_1-w_2|\le |E_h(w_1)-E_h(w_2)|\le C |w_1-w_2|.
                                                                    \tag{2}
\]
In fact the quotient for two distinct points is \(e^{hw_2}Q(h(w_1-w_2))\), \(Q(v)=(e^v-1)/v\) with \(Q(0)=1\). Its arguments in \(Q\) are in the closed radius \(2\pi-\kappa\) disk, and \(|hw_2|\le2\pi\) since the set contains zero. This proves (2), and the same proof works on a slightly enlarged set with a smaller margin. The exponential maps this convex body homeomorphically onto a closed Jordan region, with interior mapped onto interior. In particular \(\mathcal O_h(K)\) contains the closed disk of radius \(cR\) about zero, by (2) on the circle of radius \(R\). The same inclusion holds with center \(E_h(w)\) and radius \(cb\) for any disk \(w+\overline D_b\subset -K\). Thus \(|s|\le(cR)^{-1/2}\) in the spatial domain.

The domain in \(s\) is simply connected. Invert \(\mathcal O_h(K)\)'s exterior on the sphere by \(u\mapsto 1/u\). This gives a Jordan domain \(V\) containing zero. Its inverse image by \(s\mapsto s^2\) is also simply connected. For example a conformal map \(\psi\) from the unit disk onto \(V\) with \(\psi(0)=0\) gives the univalent parametrization \(z\sqrt{\psi(z^2)/z^2}\), with removable nonzero quotient at zero. Equality after squaring forces equality or opposite parameters, and the opposite parameters have opposite outputs. This parametrization covers both square roots. The union of the indicated open fibers over the open mesh disk is open in \((s,h)\), by continuity of the compact obstacle, also at \(s=0\) for each finite tree.

## 2. Genuine shifts preserve the nested domains

Let \(\Phi_d\) be the flow, without the alternating character, of
\[
 \dot s=-\frac{s(h+s^2)}{2(1-\sigma s^2)},\qquad
 \dot u=\frac{(1+hu)u}{u-\sigma}
       =1+hu+\frac{\sigma(1+hu)}{u-\sigma}.
\]
These formulas follow by differentiating Section 421's coordinate. The signed unit shift is \(-\Phi_1\). The coordinate equation of [Chart102](Chart102.md) gives the same germ, so uniqueness of the analytic local flow fixes the branch. Either sign of each evaluation is allowed as far as the domains are concerned.

For \(0\le v\le1\) put
\[
 K_v=\operatorname{conv}\big(\overline D_R,\ (1-v)d+K_1+\overline D_{\eta(1-v)l}\big).
\]
Then \(K_0\subset K\), \(K_1\) at the end is the given child, and
\[
                    vd+K_v+\overline D_{\eta v l}\subset K .            \tag{3}
\]
Indeed the assertion for the second set in the convex hull follows from (1). For the first set, interpolate \(\overline D_R\) and \(d+\overline D_R+\overline D_{\eta l}\) inside the parent. The diameter bound on \(K_v\) is also \(B\).

Start with \(s\ne0\) in the parent domain and move a time \(vd\) along the segment. Up to a first contact with \(\mathcal O_h(K_v)\), one has \(|u|\ge cR\). With \(R\) large this allows continuation of the flow up to any such contact. The vector field grows at most linearly there, so escape to infinity in finite time cannot occur. In the variation of constants formula the correction to the affine flow, pulled back to time zero, is bounded by
\[
 \left|u(0)-e^{-hvd}\big(u(vd)-E_h(vd)\big)\right|
 \le C_1 (|h|+1/R) v l .                                               \tag{4}
\]
Here \(|h|l\le2\pi\) and the last fraction in the equation for \(\dot u\) has modulus at most a fixed multiple of \(|h|+1/R\). At contact write \(u(vd)=E_h(-w)\) with \(w\in K_v\). The affine preimage in (4) is exactly \(E_h(-w-vd)\). By (3) and (2) its distance to the parent exterior is at least \(c\eta v l\). Since \(|h|\le\pi/R\), taking \(R\) sufficiently large contradicts (4) for \(v l>0\). Initial contact is impossible by hypothesis, and zero-length edges require no proof.

Thus both \(\pm\Phi_d(s)\) belong to \(\mathcal D_h(K_1)\). Continuous dependence and analytic ODE continuation along the fixed segment give joint holomorphy on the open parent domain, with the equilibrium \(s=0\) treated there directly by the analytic vector field. In addition (4) and \(|E_h(vd)|\le e^{2\pi}vl\) give
\[
  |u(0)|\le C_2(|u(d)|+l),\qquad
  |\Phi_d(s)|\le C_3(1+l/R)^{1/2}|s| .                                \tag{5}
\]
The first-contact proof applies along the entire edge, without assuming that the straight-segment preimage lies on a globally selected logarithm sheet. A small fixed positive real tilt for **both** imaginary arms is essential to this simple construction. It permits (1) without losing the right starting ray to an accumulation of collar charges.


## 3. An escape path and pointwise primitive bounds

For every exterior \(u_0=s^{-2}\) there is a piecewise rectifiable path \(\gamma\) in that exterior from \(u_0\) to infinity, eventually radial, such that for each fixed \(m>0\)
\[
        \int_\gamma \frac{|du|}{|u|^{m+1}}
          \le C_m |u_0|^{-m}\le C_m(cR)^{-m}.                           \tag{6}
\]
In particular one may use \(m=1\) in an unweighted majorant. The pointwise version does not claim that the path is radial in the original coordinate.

To prove (6) use \(b=\kappa B/(8\pi)\) and the enlarged convex body \(J=-K+\overline D_b\). Then \(|h|\operatorname{diam}J\le 2\pi-\kappa/2\). Thus (2) holds throughout \(J\) with constants depending on \(\kappa\). Its image contains a disk about zero of radius \(c' B\), is contained in a disk of radius \(C'B\), and its boundary has length \(O(B)\). For the last claim the convex body has perimeter at most a constant times its diameter. This follows, for example, by bounding length by the sum of variations in two orthogonal projections, each twice its width. Apply the derivative bound on the image.

If \(u_0\) lies in the enlarged image, write \(u_0=E_h(w_0)\), \(w_0\in J\setminus(-K)\). Take a nearest point \(w_*\in -K\) and the outward unit vector \(n=(w_0-w_*)/|w_0-w_*|\). By the nearest-point inequality the line \(w_0+tn\), \(t\ge0\), has distance \(|w_0-w_*|+t\) from \(-K\). Also its scalar product \(\langle w_0,n\rangle\) is nonnegative, by using \(0\in-K\). Follow that line to the outer boundary of \(J\). The image stays exterior to the original obstacle and has speed at most \(C\). Its modulus is bounded below by a fixed multiple of \((|w_0|+t)\) since \(|w_0+tn|^2\ge |w_0|^2+t^2\). The integral here is \(O_m(|w_0|^{-m})=O_m(|u_0|^{-m})\). From the outer boundary use any simple boundary arc to a point of maximal modulus and then the outward radial ray. Their cost is \(O_m(B^{-m})\), sufficient since \(|u_0|\le C' B\).

If \(u_0\) lies outside the enlarged image, follow its outward radial ray. This alone suffices unless it first meets the enlarged boundary. In that case finish along the same boundary and maximal radial ray as above. Contact implies \(|u_0|\le C' B\). The boundary of the enlarged image never meets the original obstacle. This proves (6) in all cases.

For a holomorphic \(g(s,h)\) on these fibers with \(|g|\le M |s|^k\) for fixed \(k>0\), the holomorphic primitive vanishing at zero satisfies
\[
 \left|\int_0^s g(v,h)\frac{dv}{v}\right|
 \le \frac{C_{k/2}}2 M |s|^k .                                         \tag{7}
\]
Indeed lift \(\gamma\) to \(v\) with the sign fixed at \(s\), then reverse. Use \(|dv/v|=|du/u|/2\) and (6). Both zero and the path are in the spatial domain. Path independence follows by simple connectivity. Joint holomorphy follows by keeping a fixed finite \(v\)-path locally in \(h\), adding a short segment to a nearby endpoint, and using removability at zero. The path in \(v\) is compact including the endpoint at zero, so it has a common parameter neighborhood. No holomorphic dependence of the chosen majorizing path itself is needed.

For delayed factors inside this primitive, (5) applies at every point of the path. For more distant factors, if no intermediate primitive is being taken, (4) holds with the cumulative time \(T\) and total length \(\ell(T)\) in the right-hand bound. Indeed integrate the same equation along the concatenated segments, using the lower radius at each site and \(|h|\ell(T)\le2\pi\). Hence (5) holds with \(l\) replaced by \(\ell(T)\) and the same constant. With intermediate primitives it is preferable to apply (7) at each node using a fixed exponent, bounding excess powers by \((cR)^{-1/2}\) per power. This avoids any need for uniformity of \(C_m\) as \(m\to\infty\).

## 4. A common starting chart

At \(h=0\) take any fixed bounded spatial disk far enough to the right that the large branch \(u_0(Y)=Y+\sigma(0)\log u_0(Y)\) has \(\Re u_0(Y)>R+2\). For sufficiently small \(|h|\), the analytic continuation of the Section 421 coordinate is \(u_h(Y)=E_h(w_h(Y))\) with \(w_h(Y)\) close to \(u_0(Y)\), by the local inverse of \(E_h\). Increase the denominator \(B\) of the mesh bound to \(B+B_0\) with a fixed sufficiently large \(B_0\), without changing \(K\). Then \(|h|\) is small enough on every disk. Also \(E_h\) is injective on the union of \(-K\) and the chosen \(w_h(Y)\)'s, since the diameter of that union is at most \(B+B_0\). Their real parts exceed \(R+1\), whereas \(\max_{-K}\Re w\le R\). Consequently every term of this tree is defined there. The additive constant \(B_0\) does not affect the limiting rate as \(L\to\infty\).

For weighted path measures the loss of \(1+2\eta\) in the coefficient of \(L\) can approach one from above by taking fixed small \(\eta<\delta\) and then choosing \(R,B_0\) large. The constants need not be uniform in that limit. In particular if a previous subtree starts after traveled length \(l\), all estimates can use the enlarged base \(R+\eta l\) whenever this enlargement is included in that subtree and all its descendants from the outset. Alternatively the uniform base \(R\) with (1) at each edge already suffices for (5)–(7).

