# Sharp lower bound by a finite inversion of the signed shift

This proof uses [the local coordinates](Chart110.md) and [the spatial domains](Geometry110.md). It does not need a nonzero return coefficient. The upper bound in Theorem 125 is used only at the last step to conclude equality.

## 1. Target and conventions

Use the exact gauge of §420. Write $s=\xi$, $V(s)=-s(h+s^2)/(2(1-\sigma(h)s^2))$, $\Phi_w$ for its time-$w$ flow, and $X=-\Phi_1$. Let $H_h$ be the analytic backward step on the pair near equilibrium. The corrected analytic reference chart $\phi$ and transverse direction $e$ of Chart110 give the parametrization
\[
 \mathcal Z(s,d,b)=\phi(\Phi_d s)+e(\Phi_d s)V(\Phi_d s)b .
\]
Here $d$ is time and $b$ a scaled transverse scalar. Suppress $h$ in the notation. The backward step on corrections is exactly
\[
 \begin{aligned}
 d(s)-d(X(s))&=V(s)\,G(s,d(X(s)),b(X(s))),\\
 b(s)&=r_0 b(X(s))+J(s,d(X(s)),b(X(s))),                    \tag{1}
 \end{aligned}
\]
where $r_0=\exp(-4\alpha_0)$, $4\alpha_0>\pi$. Both $G,J$ are holomorphic in fixed neighborhoods including $h=0$. The function $J$ and its derivatives in the two corrections vanish at $s=h=0$ for all small corrections. At $s=0$ the fast output is proportional to the input $b$, for small $h$. These weaker consequences of Chart110 suffice. A different nonzero analytic scaling of $e$ is immaterial if the leading factor is kept. The factor $V$ in (1) will cancel a denominator in a primitive.

Fix $\theta\in(0,\pi/2)$ close to $\pi/2$, $\delta=\cos\theta$, $0<\eta<\delta$, $0<\kappa<2\pi$ and
\[
  0<\lambda<\pi\sin\theta,\qquad D_*=\frac{2\pi-\kappa}{1+2\eta}.
\]
Keep all margins fixed throughout a construction. Constants may depend on them. We prove the derivative Borel disk of the physical scalar contains $|t|<\lambda D_*$. The product can approach $2\pi^2$. The mechanism uses two distinct bounds. A vertical contour carries decay close to $\pi$ per unit length and the spatial domain permits disks in $h$ with radius close to $2\pi$ divided by total length. All integrals used to construct the analytic approximants have **finite** shift lengths. No analytic solution of the shift equation on an unbounded complex mesh disk is assumed.

## 2. A finite identity for the slow row

Let $g=V G_0$ be one source term already formed from smaller terms. Its domains are symmetric in $s$. Use the parity index $\chi=\pm1$ and put
\[
 g_\chi(s)=(g(s)+\chi g(-s))/2,\qquad f_\chi(w)=g_\chi(\Phi_w s).
\]
Use $a=1/2$, $w_\pm(t)=a+t e^{\pm i\theta}$, $0\le t\le T$. Set
\[
 K_+(w)=\pi\cot(\pi w),\quad K_-(w)=\pi\csc(\pi w),\qquad
 H_\chi^\pm(w)=K_\chi(w)\pm i\pi\,{\bf1}_{\chi=+1}.
\]
The superscripts are for the upper and lower rays. The residues of $K_\chi$ at $n$ are $\chi^n$, and $H_\chi^\pm(w+1)=\chi H_\chi^\pm(w)$. On the indicated ray and on the horizontal segment from its endpoint to its translate by one, for $T\ge1$ at the endpoint,
\[
 |H_\chi^\pm|\le C_\theta e^{-\pi t\sin\theta}
\]
using $t=T$ on the segment. This follows from the exponential formulas, with bounded initial pieces of the rays since they start at a half integer. For the plus parity the decay is twice as fast.

Define the local term $g(s)$, the primitive term
\[
 P[g](s)=\int_{\Phi_a s}^{0}g_+(v)\frac{dv}{V(v)}
\]
and the two-ray integral
\[
 I_T[g](s)=\sum_{\chi=\pm1}\frac{1}{2\pi i}
 \left(\int_{w_+(T)}^{a} H_\chi^+(w) f_\chi(w)\,dw
       +\int_a^{w_-(T)} H_\chi^-(w) f_\chi(w)\,dw\right).           \tag{2}
\]
The paths in (2) are straight. Since $V$ is odd, $g_+/V$ is holomorphic, including at all three equilibria. The integration to zero is in the child domain of Geometry110. The primitive exists without requiring any trajectory to tend to zero on a complex mesh. For $A_T[g]=g+P[g]+I_T[g]$, put $\Delta d(s)=d(s)-d(X(s))$. Then
\[
                  \Delta A_T[g]=g-\mathrm{caps}_T[g].                \tag{3}
\]
Here the caps are the two horizontal end segments, oriented from right to left above and from left to right below, integrated against the corresponding $H_\chi^\pm f_\chi/(2\pi i)$ and summed over parities. To check (3), form the region between the rays and their unit translates. The left edge runs down, giving $I_T[g]$, and the right edge runs up, giving $-I_T[g](X(s))$ by parity. The plus-parity constant added to the kernels gives an extra interior segment $\int_a^{a+1} f_+(v)\,dv$ when one sums the two half-contours. The sole pole at one contributes $\sum_\chi\chi f_\chi(1)=g(X(s))$ using the unsplit $K_\chi$ on the outer boundary, so no pole is assigned to a half-contour. Equivalently integrate the added constants alone across each half, where they have no pole. Thus the edge difference equals $g(X(s))$ minus the segment and the caps. The primitive difference restores the segment by the flow equation. Adding the local term proves (3). In particular there is no free homogeneous constant.

For $0\le T<1$ we will only use a crude bound on the expression $\Delta A_T[g]-g$, directly from the three defining terms, since a cap at small height can pass close to the pole. The same convention applies when a term is omitted for lack of length. The uniform cost in these cases is $O(1)$ times a bound on $G_0$, sufficient because the unused length is then bounded.

## 3. Length, domains and absolute summability

Use the Taylor series in the two corrections in (1), without expanding $s$ or $h$. A source is a coefficient of a monomial times the product of the indicated child terms at $X(s)$. For the slow row include the factor $V$. For each such source there are three choices of output in Section 2. The fast row just uses its local source, including the separate unary term $r_0 b(X(s))$. Use ordered slots for each power of $d$ and $b$. This gives labeled finite trees. Each ray term has its own continuous integration variable $t\ge0$ and choice of ray and parity. A parity projection uses evaluations at both signs without changing length.

Charge the sum of the child lengths plus **one per child** for evaluation at $X$. Add zero for a local output, $a$ for a primitive, and $a+t$ for a ray density. Let the total charge be $l$. The displacement of a ray evaluation is $w_\pm(t)$, of modulus at most $a+t$. A primitive involves a shift $a$ followed by integration inside the source domain. Regard the output shift as one edge above a vertex joining all the children. Thus the total actual edge lengths are at most $l$ and all edges are tilted as in Geometry110. The primitive itself adds no geometric displacement to this count. It is bounded by path independence on the domain determined by **all** the subtree's delays, before estimating its shifted endpoint. Use both signs on the same domain.

For each individual tree take the domain of Geometry110 with base $R$ large. On the mesh disk determined there by the total charge, each evaluation has $|s|\le C_\kappa/\sqrt R$, $|h|\le C/R$. Every source is jointly holomorphic in these domains. The proof is induction from the leaves, using the nested domains for the signed unit shift and the output edge, and the primitive lemma on each entire source fiber. For an integral depending on edge lengths, local continuity follows by choosing the primitive path locally fixed up to its endpoint. A compact path in an open fiber stays admissible for nearby tree parameters by continuity of the finite convex hulls. Equivalently the primitive is determined by analytic continuation from its germ at zero.

A norm bound here means a bound valid on the whole domain of an individual tree with its lengths fixed. Sum these bounds with weight $e^{\lambda l}$, integrating the ray labels with Lebesgue measure. In the following bounds the constants are independent of large $R$. On a fixed correction bidisk Cauchy gives bounds $M B^{i+j}$ for the coefficients $G_{ij}$ and $\varepsilon_R B^{i+j}$ for $J_{ij}$ with $\varepsilon_R\to0$, uniformly on the spatial domains. The latter follows from $J(0,0,d,b)=0$ using both zero spatial coordinate and zero mesh. With the factor $V$ a local slow term gains $O(R^{-3/2})$. The primitive costs at most $O(R^{-1/2})$ times the bound without $V$, by Geometry110 (7) with $k=1$. A ray term gains $O(R^{-3/2})$ times a fixed constant after integrating
\[
             e^{\lambda a}\int_0^\infty e^{-(\pi\sin\theta-\lambda)t}\,dt .
\]
The ordinary fast row pays $r_0 e^\lambda<1$ for its separated unary term. In particular if $M_n$ bounds the sum of both weighted norms through height $n$, with $M_0=0$ for the empty collection, one can take
\[
 M_{n+1}=r_0 e^\lambda M_n+
       \frac{\epsilon_R}{(1-B e^\lambda M_n)^2},
                     \qquad \epsilon_R\longrightarrow0 .                 \tag{4}
\]
Increase $B$ or $\epsilon_R$ to cover both rows. Fix any sufficiently small positive majorant $M_*$ inside the coordinate polydisks and $B e^\lambda M_*<1/2$, then take $R$ large. Equation (4) keeps every $M_n\le M_*$. Monotone summation bounds all finite trees. The same argument with the root output omitted shows that the sum of weighted slow sources, **after removing $V$**, and of fast sources is bounded. This uses the summed child bounds and does not require a gain at the source. Branching cannot spend the same length twice in the estimates, since lengths are added across all slots.

At $s=0$ all output terms vanish. This holds for slow outputs by the local factor, the equilibrium flow and the normalized primitive. For fast outputs use $J(0,d,0)=0$ at each mesh and induction on the children. This assertion concerns the evaluated terms including any parity projection. All trees of charge $\le m$ have bounded height and finitely many combinatorial shapes, since the number of child edges is at most $m$.

## 4. Truncation and the genuine step residual

Let $D_m=(d_m,b_m)$ be the sum of output terms of total charge at most $m$, integrated over their allowed lengths. For any fixed seed disk sufficiently far to the right in Section 421, its evaluation at $s=\xi_{\pm,h}(Y)$ is holomorphic on
\[
                  |h|\le D_* /(m+C_0)                                \tag{5}
\]
with one fixed additive $C_0$ sufficiently large, by the common starting chart in Geometry110. We can decrease the numerator by an arbitrarily small amount to give open neighborhoods. For consecutive truncations the difference on the disk for $m+1$ is $O(e^{-\lambda m})$ by (4). This already supplies the sharp rate for a formal germ. We must identify the germ with the physical one.

For small **positive** $h$ in (5), all real-forward sites $Y=Y_0+j$, $j\ge0$, are allowed simultaneously for every seed $Y_0$ in that fixed complex disk. Indeed $s^{-2}=E_h(w)$ with $w=Y+\sigma\log U/(1+h\sigma)$ from §421, $\Re w>R+1$ and $|\Im w|=O(1)$. Every other preimage has the same real part because $h$ is real positive. Equivalently $|1+h s^{-2}|>e^{hR}$ whereas $|1+h u|\le e^{hR}$ on the obstacle. These assertions follow from the positive-axis contraction of Regular105, with $|U|\asymp (1-e^{-h\Re Y})/h$ far out. Enlarge $C_0$ once for fixed extra lengths up to five.

At any such site the residual of (1) with $D_m$ inserted is $O(e^{-\lambda m})$. Here are details concerning the cutoff in the nonlinear equation. Group the trees by their root source with its children and their lengths fixed. Write $l_0$ for the charge of those children including their unit shifts. On the right, expanding $G,J$ with $D_m$ in each slot includes all sources with children individually cut off. Those with $l_0>m$ cost $O(e^{-\lambda m})$ by the weighted source sum. For these terms use the separate domains of the individual children at the common forward site. Their joint tree could exceed the mesh budget and is never needed. For $l_0\le m$ the fast terms match exactly. For a slow source set $L=m-l_0$. If $L\ge a+1$ its contribution on the left is exactly $\Delta A_{L-a}[g]$, with the same cutoff in both evaluations. The caps in (3) cost at most
\[
              C e^{-\pi\sin\theta(L-a)}\|G_0\|.
\]
If $L<a+1$ the local term is included and the other terms are present according to their charges. Direct bounds give $C e^{-\lambda L}\|G_0\|$ also in this case. Summing proves the claim.

For clarity, every point $w$ of the region used for (3) is a time of positive tilt and length at most $a+T+1$. For a fixed tree the source domain is shared by the two edges, both caps and the intervening region in the following sense. Use Geometry110 at each evaluation, adding an edge of time $w$ above the source, costing at most the extra unit just reserved. The common starting point works for all these domains by the preimage test. The resulting analytic flow is single valued across the region by continuous dependence along straight segments from zero time, with the same local differential equation. Concatenating a unit segment before the straight ray gives the identical value by deforming the polygonal path to the straight one. Indeed the intermediate path with first segment of length $v\in[0,1]$ followed by the remaining time $w+1-v$ has the same tilt and total length at most $1+|w|$. Every such continuation exists by the same domain test, so local uniqueness and continuation along a homotopy give equality. The unit segment for the primitive difference is covered as well.

A decaying version of this residual will be useful at infinity:
\[
              O\!\left(e^{-\lambda m}
                       \min(1,C\sqrt{m+C_0}\,|s|)\right).              \tag{6}
\]
For each retained individual term and each cap the small disk $|s|<c/\sqrt{m+C_0}$ lies in the corresponding domain since the obstacle has modulus $O(m+C_0)$. On this disk the same estimates hold even for the separately evaluated high-charge products, using the domains of their individual children with one extra shift. No single enlarged tree is needed. Thus the residual is analytic, bounded by the preceding estimate and zero at the origin. Schwarz on this disk gives (6), using the unweighted bound outside.


## 5. Identification at the physical end

We spell out the infinite comparison because a solution of the step equation up to a small uniform error need not have the required time at infinity. Fix $h>0$ real and take $Y_j=Y_0+j$ on a fixed disk of seeds with sufficiently large real part as above. With initial sign $\varsigma=\pm1$ put $s_j=\xi_{\varsigma(-1)^j,h}(Y_j)$, so $s_{j+1}=X(s_j)$. On this bounded-height tube write $x=\Re Y_j$, $\varrho=(1-e^{-hx})/h$. Uniformly,
\[
 |s_j|\asymp e^{-hx/2}\varrho^{-1/2},\quad
 |V(s_j)|\le C e^{-hx/2}\varrho^{-3/2}\le C'x^{-3/2},
 \qquad \sum_{j\ge0}|s_j|\le C h^{-1/2}.                          \tag{7}
\]
Use the $U$ comparison in §421 and split at $hx=1$. At $h=0$ use $\varrho=x$ for the first two bounds. In particular the sum of the generator sizes can be made as small as desired uniformly by moving the initial disk out.

On a small fixed max-norm bidisk the derivative in the delayed corrections of the right-hand step $(d+VG,r_0 b+J)$ has first row sum at most $1+C|V|$ and second row sum strictly less than one. The inhomogeneous term costs $O(|V|)$ by Chart110 (1). Hence every return product is bounded by $\exp(C\sum|V|)$ and the total variation bound obtained by starting at a finite end with zero corrections stays strictly inside the bidisk. Increasing the end to infinity gives a solution with both corrections tending to zero, by the summable tail estimate. The same product bound proves uniqueness among such small solutions. For fixed positive $h$ it agrees at the far right with the physical solution of Regular105. Indeed that solution differs from $\phi$ by $O_h(|s|^2)$ there by the linear coefficient and right-end tube. Since $|V|\asymp_h |s|$, its coordinates are small and tend to zero, by the normalized inverse of Chart110. Backward uniqueness in the equilibrium chart gives agreement down to the starting disk. At $h=0$ the critical solution also has vanishing coordinates, using the critical fixed-chart error $O(x^{-4})$ from the distant strip, $|V|\asymp x^{-3/2}$ and the shared prefix through at least degree four. This identifies the limiting critical data. The argument holds throughout the seed disk, and the exact response there tends to the critical one by finite comparison and the uniform tail.

Choose $m=\lfloor c/h\rfloor$ for any fixed $0<c<D_*$ sufficiently inside (5). For fixed $m,h$ the tree data vanish at the right end, by their analytic value zero at $s=0$. They stay in the same small bidisk by (4). Comparing to the exact solution from a finite endpoint and letting it go to infinity, (6)–(7) give
\[
       \|D_m(s_0)-D_{\rm actual}(s_0)\|
                  \le C e^{-\lambda m}\sqrt{m+C_0}\,h^{-1/2}.
                                                                    \tag{8}
\]
This factor is harmless. In particular the error is smaller than every fixed positive power of $h$. The identification uses the exact linear gauge and the vanishing time at the right, not just the formal step residual.

## 6. The Taylor coefficients on shrinking disks

On the seed disk use $\mathcal Z(s,D_m(s))$ with the correct initial character and transport through the remaining fixed number of regular steps to the stationary collar. Solve the same simultaneous stationary system of §420 with the delayed data, and form the scalar $F_m$ by the exact analytic terms and the coefficient $-h/2$ multiplying the stationary position. All these operations are holomorphic and locally Lipschitz in the seed data on a slightly smaller spatial disk. To justify a common neighborhood, (6) and the generator estimates at zero, or the following elementary limit, give the correct critical seed at $h=0$. For the latter argument, the increments at zero are summably small, and on the shrinking disks the sums converge uniformly to that same limit as $m\to\infty$. Split the series of increments at a fixed large index. The tail is uniformly small and the finite part is continuous at zero. Along $h>0$, $m=\lfloor c/h\rfloor$, (8) identifies that limit as the critical data. This avoids summing the Schwarz tail at zero. The fixed regular inverses and nonzero limiting stationary Jacobian therefore apply on all the disks for large $m$, by the same Cauchy and implicit-function argument as in Regular105 Part 5. More explicitly use uniform norms on a disk strictly larger than the disk of possible stationary positions so Cauchy bounds the relevant derivatives. We obtain
\[
 \sup_{|h|\le D'/(m+1+C_0)}|F_{m+1}-F_m|\le C e^{-\lambda m},
                       \qquad 0<D'<D_* .                            \tag{9}
\]
The estimates of (8) at the positive mesh carry through to $F_m$ as well, taking $0<c<D'$.

Every fixed Taylor coefficient of $F_m$ has a limit by (9) and Cauchy. This is the expansion of the selected $F$. Indeed at $m=\lfloor c/h\rfloor$ the degree-$N$ Taylor tail (starting at degree $N$) of all earlier increments is bounded by
\[
 C_N h^N \sum_{j\ge j_0} e^{-\lambda j}(j+1+C_0)^N .
\]
Here the radius ratios are uniformly below one for small $h$, using $c<D'$. The fixed initial approximant has the same order of remainder. The missing increments' coefficients at orders below $N$ cost only an exponentially small tail times a polynomial. Use (8) and uniqueness of asymptotic coefficients. The known exact-gauge expansion in $\epsilon$ is transported to $h$ by finite substitution to each order.

For the physical coordinate $h=-\log(1-\epsilon)$ and every $D''<D'$ positive, (9) thus holds on $|\epsilon|\le D''/(m+1+C_0)$ for large $m$, with the same rate and corresponding physical coefficient limits. On the circle of this radius integrate an increment against $e^{t/\epsilon}\,d\epsilon/(2\pi i\epsilon^2)$. The bound is
\[
 C(m+1+C_0)\exp\left(-\lambda m+
                           |t|(m+1+C_0)/D''\right).
\]
Normal convergence on $|t|<\lambda D''$ identifies the derivative Borel germ by telescoping. Let $D'',D'$ approach $D_*$ and then take $\theta$ close to $\pi/2$, $0<\eta<\cos\theta$ small, $\kappa$ small and $\lambda$ close to $\pi\sin\theta$. The disks exhaust $|t|<2\pi^2$. Theorem 125 gives the opposite inequality by its nonzero positive-axis logarithm. Consequently
\[
                 \boxed{\mathfrak b(\mathcal H)=2\pi^2.}
\]
The same conclusion holds in $h$ by the same proof and the coefficient $\lambda_h$ in §513. None of the constants in this construction needs to be uniform in the strict margins. We make no assertion of convergence on the boundary.

## 7. What a disk without directional information gives

The equality implies $\limsup (|B_n|/n!)^{1/n}=1/(2\pi^2)$. The signed subsequence in Theorem 125 remains valid, and the omitted array in §514 now has radius exactly $\min(2\pi b,2\pi^2)$ for every positive exponential weight and each fixed nonzero row. Its tie is at $b=\pi$, with only $0$ and $1/\pi$ as limiting locations. The absence of nearer singularities alone would not justify a full coefficient asymptotic. For events on the boundary away from the real line see [the directional refinement](Directions110.md).

