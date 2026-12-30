# Only one coefficient can be negative in the examples

Here is a sharper consequence of the moment test. Use \(m_j,R_j\) as in Section 5. If a normalized finite bank satisfies
\[
 R_1\le 10^{10},\qquad R_2\le 10 ,
\]
then at **every** noise level all the optimal unrestricted taps except possibly \(\beta_2\) are nonnegative. Consequently
\[
 V'(D)=(-\beta_2(D))_+,\qquad
 \beta_2(D)<0\ \Longleftrightarrow\ 0\le D<D_p .
\]
For all the explicit examples of Sections 1, 2 and 4 this conclusion holds. For the equal-mass example in Section 4, in particular, the only negative tap is at lag two for every \(0\le D\le27/40000\), and none is negative for \(D\ge28/40000\).

## Keeping the fourth power in the left propagation

Work first on any finite untapered restriction. If \(i\ge3\) is depressed, put \(r=i-1\), so \(r\ge2\). We have \(x_r>.91m_r\). Use \(H=(1-a)^2<.0025\) and the terminal arc length \(\delta\le H\) on the preceding cell. If \(x_{r-1}\ge0\) the first left step of the moment proof gives \(x_r/m_r\le.51 H R_r<.013\), since every \(R_j\) for \(j\ge2\) is at most ten.

Otherwise the same step gives \(r\ge3,\ x_{r-2}>0\) and
\[
 x_r\le .51H m_{r-1}+1.02H^3 x_{r-2}.
\]
Crucially the new sign deficit satisfies
\[
 B_{r-3}+1/2\le (1-t)^2\le\delta^4\le H^4 ,
\]
since the initial length \(t\) on cell \(r-2\) satisfies \(t^2\ge1-\delta^2\). The left induction of the exhaustion supplement, lines 63 through 77 of Drop.md, applies with its parameter replaced by \(H^4\). That induction uses only the upper bound on the sign deficit, a parameter at most .0025 and the smallness of its product with the largest preceding ratio. Here
\[
 H^4 R_1< .0025^4\,10^{10}<7/4.
\]
Thus \(x_{r-2}\le.52 H^4 m_{r-3}\le .91 m_{r-2}\). Substitution yields
\[
 \frac{x_r}{m_r}\le .51 H R_r+1.02 H^3 R_rR_{r-1}\cdot .91< .013 .
\]
Both cases contradict the lower bound. Knots zero and one are already excluded. Section 5 now gives the tap assertion by finite limits, complementarity and continuity at zero width. Its derivative formula proves the equivalence, including at the boundary of the plateau.

## Checking the examples and varying the masses

With the unnormalized convention \(p(x)=e^{-\varepsilon x}+A e^{-\lambda x}\), one has
\[
 m_0\le1/2+A/\lambda^2,\quad
 m_1\le1/2+A e^{-\lambda}/\lambda^2,\quad
 m_j\ge(1-3\varepsilon)/2\quad(j=1,2).
\]
These imply both ratio tests for all six banks by the exact checks in convextail.py. Multiplying the density by a constant preserves each ratio.

For any prescribed fast mass \(0<\theta<1\) an alternative family gives the same one-coordinate conclusion and strict lower threshold \(D_p>27/40000\). Take
\[
 A=10^8\lambda^2,\qquad
 \varepsilon=\frac{1-\theta}{10^8\theta\lambda}.
\]
The fast mass before normalization is \(10^8\lambda\), giving the claimed split. The two displayed ratio bounds hold for all sufficiently large \(\lambda\) by the estimates above. The lower example in Section 4 uses only strict scalar bounds on the spike. Here \(R,P,m\to1\) and the parameter \(\delta\) in the spike estimate of Section 2 tends to
\[
 (1+1/4+.001)/(.995\cdot10^8)<10^{-7}.
\]
Thus all those strict tests, including the post-spike density comparison through knot ten, hold eventually. The same openness and repricing argument proves strict increase through a width slightly larger than \(27/40000\). No positive lower bound on the size of the normalized gap uniformly over this family is asserted.
