# A rectangle of continuation for the physical Borel transform

Use [Trees110](Trees110.md), [Geometry110](Geometry110.md) and [Chart110](Chart110.md). We prove single-valued continuation in both mesh conventions to the open rectangle
\[
       |\Re t|<2\pi^2,\qquad |\Im t|<2\pi a_0,\qquad
       a_0=4\alpha_0>\pi.
\]
Since the imaginary half-width exceeds the real one, every point of the circle of convergence except possibly the two real points is regular. The positive point is singular. Nothing here decides the negative point.

## 1. Directional length

For a unit complex number $\nu$ fix a target $T>0$ with $T\nu$ inside the rectangle. Choose $1<\gamma<a_0/\pi$ sufficiently close to $a_0/\pi$ that
\[
 q=\max(|\Re\nu|,|\Im\nu|/\gamma),\qquad Tq<2\pi^2 .
\]
Use the norm $N(w)=|\Im w|+\gamma|\Re w|$. Then $|\Im(\nu w)|\le q N(w)$ and $|w|\le N(w)$. Choose $\beta>q/(2\pi)$ with $T\beta<\pi$. Take $\theta<\pi/2$ sufficiently close to $\pi/2$ and $0<\eta<\cos\theta$ sufficiently small so that
\[
 q+2\eta<2\pi\beta,\quad
 T\beta<\lambda<\min\left(\frac{\pi\sin\theta}{\sin\theta+\gamma\cos\theta},
                          \frac{a_0}{\gamma}\right)
\]
for some $\lambda$. In the tree construction charge real unit shifts $\gamma$, a half-step $\gamma/2$ and the two rays the common charge $\gamma/2+t(\sin\theta+\gamma\cos\theta)$. Each charge dominates the $N$ norm of the displacement. The primitive still costs only the shift to its endpoint. Replace $e^\lambda$ by $e^{\gamma\lambda}$ on the child edges in (4) of Trees110. The kernel integrals and unary fast term still give the same strict estimates. In the cutoff argument both caps are at the same parameter $t=(m-l_0-\gamma/2)/(\sin\theta+\gamma\cos\theta)$ when it is at least one. They cost $O(e^{-\lambda(m-l_0)})$ after absorbing a fixed constant. For smaller budgets the same finite initial estimates as before apply.

## 2. Deforming the mesh disk

For $v=(m+C_0)h$ take the compact set
\[
 \mathcal K=\{v:\Re(\nu/v)\ge\beta\}\cup\{|v|\le b\}
\]
where the first set includes zero by closure and $b>0$ is small. The first set is the disk of center $\nu/(2\beta)$ and radius $1/(2\beta)$. The union is star shaped about zero, bounded and has piecewise circular boundary a positive distance from zero. On its boundary $\Re(\nu/v)\le\beta$. All estimates below hold on a slight enlargement by decreasing $\beta$ and increasing $b$ with strict margins kept. We spell out why the geometry works on this larger family of meshes.

Use the same convex hull $K$ of Geometry110, with the actual Euclidean lengths in the small enlargements by $\eta$ along the paths. When total charge is at most $m$ plus bounded extra charges, any difference $w$ of two points of $-K$ satisfies
\[
 |w|\le 2R+(1+2\eta)(m+O(1)),\qquad
 |\Im(\nu w)|\le2R+(q+2\eta)(m+O(1)).
\]
The path between two vertices is charged at most the total sum, and the bounds persist under convex combinations. Increase $C_0$ to allow the bounded seed preimages in Geometry110 §4 and the extra shifts in the residual proof. Then, with $M=m+C_0$, even on the convex body enlarged by a disk of radius $\tau M$ for small fixed $\tau>0$,
\[
        |w|\le K_1 M,\qquad |\Im(\nu w)|\le(2\pi\beta-\sigma_1)M
\]
with fixed $\sigma_1>0$, for all differences. Here $K_1$ can be chosen independent of $R$ by taking $C_0$ sufficiently large. For $|h| M\le b$ choose $K_1 b<\pi$. Otherwise $\Re(\nu/h)\ge\beta M$ on the original mesh set. For any nonzero integer $n$,
\[
 |h w-2\pi i n|
 \ \ge\ |h|\left(2\pi |n|\Re(\nu/h)-|\Im(\nu w)|\right)
 \ \ge\ b\sigma_1 .
\]
This proof also works with the slightly enlarged mesh set using the decreased $\beta$ throughout the separation test. Thus $Q(hw)=(e^{hw}-1)/(hw)$ is bounded above and away from zero, since $|hw|$ is bounded. So is the prefactor $e^{hw_2}$ of the difference quotient in Geometry110 (2). The full bi-Lipschitz estimate follows with new constants. The time-variation estimate uses only a uniform bound on $|h|$ times the total path length and the lower bound on $|u|$, which remain valid. The choice of $R$ for the first-contact argument can be made after these constants have been fixed, then $C_0$ increased as needed. In the primitive proof use the enlarged collar $\tau M$. Its boundary has length $O(M)$, stays at least $c M$ from zero in the $u$ plane, and all the path estimates there follow verbatim with this scale. The seed preimages are excluded as before. For the positive real meshes used in identification one can use the small disk alone.

## 3. Contour for a fixed target

Therefore the scalar approximants in Trees110 are holomorphic on $\mathcal K/(m+C_0)$ for large $m$, with increments on $\mathcal K/(m+1+C_0)$ bounded by $K_2 e^{-\lambda m}$. The domains nest by star-shapedness. The fixed-collar argument remains valid on these domains since their diameters still tend to zero. Their coefficientwise limit is the physical expansion, as follows by taking $m=\lfloor c/h\rfloor$ on the positive ray with $c$ sufficiently small to stay in the small disk. No equality of the individual truncations for different directions is needed.

In the $h$ convention use the standard derivative Borel contour on the boundary of the smaller domain. In the $\epsilon$ convention integrate the $h$ increments against
\[
      E'(h)e^{t/E(h)}\,dh/(2\pi i E(h)^2),\qquad E(h)=1-e^{-h}.
\]
The analytic factor relative to the first kernel is bounded on compact $t$ sets. By Cauchy and the analytic change of variable this gives the correct coefficients. On $0\le u\le T$ and $v\in\partial\mathcal K$ one has $\Re(u\nu/v)\le T\beta<\lambda$. This inequality has a uniform strict margin on an open convex neighborhood of the entire segment $[0,T\nu]$. The increment integrals are normally summable there since the remaining cost is $O(m+1)$. These neighborhoods can all be taken convex containing zero, so their germs agree on overlaps by uniqueness. They cover the stated rectangle.

The rectangle supplies no control of growth as its real edges are approached. In particular this argument does not justify moving a coefficient contour through the negative real endpoint.

