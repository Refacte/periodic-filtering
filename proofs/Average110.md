# A positive average of the signed physical coefficients

Use the Borel disk of radius \(A=2\pi^2\) and the sectorial logarithmic estimate of [Jump109.md](Jump109.md), (11), in the physical parameter. In particular \(p\) is a fixed positive junction parameter permitted by [Passage109.md](Passage109.md), and \(\lambda_\epsilon=e^{\pi^2}\Im C/\pi\). Choose
\[
                  0<\beta<\frac{2}{\pi}\arcsin p .
\]
The range is nonempty. The proof need not supply a large admissible exponent or constants uniform as \(\beta\) varies.

For \(1\le k\le n\) set
\[
 W_{n,k}=\frac{n}{\beta k}[z^n]\big(1-(1-z)^\beta\big)^k,\qquad
 a_k=\frac{k A^k B_{k+1}}{k!}.
\]
Then each \(W_{n,k}\) is positive, the row sums are one, and
\[
 \boxed{\displaystyle
  \sum_{k=1}^n W_{n,k}a_k=-\lambda_\epsilon+O_\beta(n^{-\beta/2}) .}
\]
Here \(241<-\lambda_\epsilon<242\). Every fixed finite block of weights has mass tending to zero. This gives a signed asymptotic for explicit averages at all large orders. It does not entail eventual positivity or convergence for \(a_k\) itself.

## 1. Composition and the weights

Use the branch at zero of \(w(z)=1-(1-z)^\beta\), with the principal logarithm on the cut plane \(\mathbb C\setminus[1,\infty)\). Its coefficients at orders \(j\ge1\) are
\[
          [z^j]w(z)=\frac{\beta}{j!}\prod_{l=1}^{j-1}(l-\beta)>0.
\]
These sum to one by increasing the real argument to one and using monotone convergence. Thus \(|w(z)|<1\) for \(|z|<1\), and on the unit circle away from one the inequality remains strict. Indeed the series converges absolutely there and the positive coefficients in degrees one and two have different phases at each such point. Every coefficient of \(w^k\) in degree \(n\ge k\) is positive, and coefficients below \(k\) vanish. The row identity follows as a formal power series identity
\[
 \sum_{k=1}^n W_{n,k}
  =\frac{n}{\beta}[z^n]\big(-\log(1-w(z))\big)
  =n[z^n]\big(-\log(1-z)\big)=1 .
\]

Write \(f(x)=B_\epsilon(Ax)=\sum_{k\ge0} b_k x^k\), where \(b_k=A^k B_{k+1}/k!\). It is holomorphic in the unit disk by the Borel radius assertion. For \(n\ge1\),
\[
 \sum_{k=1}^n W_{n,k}a_k=\frac{n}{\beta}[z^n] f(w(z)).                \tag{1}
\]
The factor \(1/k\) in the weights cancels the signed normalization \(a_k=k b_k\). No asymptotic or sign assumption on the individual coefficients is used.

## 2. The sector after the change of variables

Choose \(\phi,\theta\) such that
\[
 \frac{\pi}{2}<\phi<\pi,\qquad
                        \beta\phi<\theta<\arcsin p .
\]
For \(z\) close to one with \(|\arg(1-z)|\le\phi\), the quantity \(A(1-w(z))=A(1-z)^\beta\) lies strictly in the sector of Jump109 (11). Consequently
\[
 f(w(z))=\lambda_\epsilon\beta\log(1-z)
       +\big(\ell_\epsilon+\lambda_\epsilon\log A\big)
       +O_\beta(|1-z|^{\beta/2}),                                     \tag{2}
\]
where \(\ell_\epsilon\) is the physical radial finite part before rescaling. The coefficient of the logarithm has no phase correction because \(\beta\phi<\pi\). The required sectorial germ agrees with the disk function on their overlap. In particular the intersection of a small wedge in the \(d=A(1-x)\) variable with \(|1-d/A|<1\) is connected and contains the positive radial interval.

In fact each term of (2) is holomorphic on an open neighborhood of the following region, excluding the point one, for sufficiently small \(\rho>0\):
\[
 \{\,|z|\le1+\rho,\quad z\ne1,\quad |\arg(1-z)|\le\phi\,\}.
\]
Near one this follows from the preceding strict sector margins. Away from a fixed small neighborhood of one use compactness and \(|w|<1\) on the closed unit disk there. The cut of \(w\) is excluded by the angular constraint. This argument avoids any need for regularity of \(B_\epsilon\) near the negative boundary point \(-A\).

## 3. Coefficients of the error by a direct contour

Write \(R(z)\) for the difference between \(f(w(z))\) and the two explicit terms of (2). More generally take a function holomorphic on the region just described with \(|R(z)|\le C|1-z|^\gamma\) near one for a fixed \(\gamma>0\). We show
\[
                        [z^n]R(z)=O(n^{-1-\gamma}).                   \tag{3}
\]
Integrate \(R(z)z^{-n-1}\,dz/(2\pi i)\) on the positive boundary with \(|1-z|\ge1/n\). For large \(n\) it surrounds zero once. The outer circle runs counterclockwise along the long arc from the upper intersection to the lower one. Follow the lower ray \(1-z=r e^{i\phi}\) inward, the indentation \(\arg(1-z):\phi\to-\phi\) clockwise, then the upper ray outward. The outer integral is \(O((1+\rho)^{-n-1})\). The small arc has length at most \(2\pi/n\), \(|z|\ge1-1/n\), and \((1-1/n)^{-n-1}\le8\) for \(n\ge2\), giving \(O(n^{-1-\gamma})\).

On the two rays,
\[
          |z|^2=1-2r\cos\phi+r^2\ge(1+r|\cos\phi|)^2.
\]
The outer intersection is at a fixed finite \(r=r_*>0\). The growth bound for \(R\) extends to \(r_*\) on each ray by enlarging \(C\) on a compact part. For some \(c>0\), \(\log(1+r|\cos\phi|)\ge c r\) throughout this interval. Thus each integral is bounded by a constant times
\[
          \int_0^{r_*} r^\gamma e^{-c n r}\,dr=O(n^{-1-\gamma})
\]
by rescaling. This proves (3).

Apply (3) with \(\gamma=\beta/2\). The constant in (2) has zero coefficients at \(n\ge1\), and \([z^n]\log(1-z)=-1/n\), so (1) gives the claimed sign, size and rate. Finally for fixed \(k\), \(w(z)^k-1=O_k(|1-z|^\beta)\). Applying (3) again gives \(W_{n,k}=O_{\beta,k}(n^{-\beta})\), proving escape from every fixed finite block.

