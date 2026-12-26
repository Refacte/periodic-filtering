# A second enclosure of the first singularity

This check uses a change of variable that resolves the critical point. The method is independent of the six-series system of [Section 261](../paper/Sheet95.tex). It verifies the asymptotic scale and singularity type near the exact tie. The all-index signs and the identification from site zero use the integer certificate in the paper. To repeat this supplementary check run [fold95.py](../computations/fold95.py) in Python 3 with python-flint 0.9.0. Its only input beyond the equations is a terminating decimal scale T in the source. The proof below explains why the scale itself need not be the singularity.

## Equations and result

Use the three equations of §241 in order \(u=u_-, v=u_+\), then the hat equation. Denote their left sides by \(G(X,Z)\) at current normalized height displacement and switch displacements \(X=(x,U,V)\), delayed triple \(Z=(y,b,e)\). At the tie take \(H(t)\) with first coordinate \(\phi(-ATt)/A\). Thus
\[
 G(H(t),H(zt))=0,\qquad H(0)=0,\quad H_1'(0)=-T.
\]
With \(p=u+U,q=v+V\) let \(k=1-r-x+ry-\lambda L_u e^{-\lambda U}\), and define \(l\) by replacing \((u,U)\) with \((v,V)\). The current Jacobian is
\[
 J=\begin{pmatrix}1-p&k&0\\1-q&0&l\\0&-p&q\end{pmatrix},
 \quad D=\det J=(1-p)lp-(1-q)kq.
\]
The first row of the adjugate is \((lp,-kq,kl)\). See [Fold95.lean](../lean/Fold95.lean) for finite identities. We prove that the first-coordinate radius in t is \(1+\tau\) with \(|\tau|\le10^{-24}\). There is a unique dominant singularity and its nonanalytic leading power is \(1/2\). In the notation of §263 this identifies \(T(1+\tau)=.103\rho\) by uniqueness of the radius.

## Jet computation and error bounds

Use maximum component supremum norm on functions continuous on the closed disk and analytic inside. Put \(c=3/4\) and
\[
 h(w)=1-\frac{(1-w)^2}{1-cw}=\frac{w(2-c-w)}{1-cw}.
\]
Write X now for the degree-800 Taylor polynomial of H and \(Y_0=[X(h)]_{\le800}\). Form G, J and D at the following points. Let \(Q=[a/D]_{\le800}\).

| Disk | b | B | current | delay | a |
|---|---:|---:|---|---|---|
| inner | .86 | 1 | X(t) | X(zt) | 1 |
| outer | 1.02 | 1.16 | \(Y_0(w)\) | \(H(zh(w))\) | \(1-w\) |

The outer row uses the true inner solution once validated. Its jets through 800 use only X since \(h(0)=0\). For \(d=1.02,1.16\), the maximum of \(|zh|\) on the circle of radius d is \(|z|d(2-c+d)/(1+cd)\), respectively below .73 and .83. The squared quotient decreases with the cosine of the angle since \(cd^2<2-c\).

The program brackets the zero of §198 by opposite signs, then uses the radical for z at this tie. The exponential jet is obtained by differentiating and the new height coefficient at each step after degree one by the linear hat equation. The divisors are nonzero by the two characteristic roots. Degree one holds by the exact characteristic identity. Thus the equation jets through degree 800 vanish identically in both rows. This exact fact is needed in the inner correction space.

Arb bounds the sums of absolute coefficients times the indicated powers. In both rows each current polynomial has sum below .8 at B. Q has sum below 200 at b and 1000 at B. The checker also bounds the equation and reciprocal defect jets at b by \(10^{-55}\) and \(10^{-45}\). At B with delay components of modulus at most one, substitution gives bounds \(100,10^4,1000\) for G, D and the adjugate in the induced row norm. Multiply by \((b/B)^{801}/(1-b/B)\) to bound the omitted tails, using \(10^7+3\) for the product defect. These factors are below \(3\cdot10^{-52}\) and \(2\cdot10^{-44}\). Hence
\[
 \|QD-a\|_b<10^{-30},\qquad
 \|G\|_b<4\cdot10^{-50}\ \text{(inner)},\qquad
 \|G\|_b<3\cdot10^{-42}\ \text{(outer)}.
\]

## Inner disk

Here \(\|J^{-1}\|_b<10^6\). Freeze this multiplication operator at X and subtract it times the nonlinear residual from the iterate. On radius \(10^{-32}\) about X with fixed jets through degree 800 the map preserves these jets. Corrections evaluated at zt cost at most \(.55^{801}\) times their norm by Schwarz's lemma. The delayed derivative has norm below 100 and the change of current derivative has norm below \(10^6\cdot10^{-32}\) by the entries. Thus the contraction factor is below one half and the center motion below \(4\cdot10^{-44}\). This constructs H on the inner disk with the prescribed germ by successive coefficient uniqueness.

## Outer disk and the scalar obstruction

Impose \(G(Y(w),H((1+\tau)t))=0\) with \(t=zh(w)\). At \((Y_0,0)\) its derivative sends \((E,\alpha)\) to \(JE+f\alpha\), where \(f=G_Z\,tH'(t)\). Its scalar column has norm below 100 by Cauchy on the inner disk and the entries \(rp,rq,-(1-u-b),1-v-e\) of the delayed derivative, with b here the lower delayed displacement.

Rouché applied to QD on radius 1.02 counts just one zero. The last tests give
\[
 \mp D(1\pm10^{-6})>4\cdot10^{-7},\qquad
 (\operatorname{adj}J\, f)_1>.02\quad (|w-1|\le10^{-6},\ w\text{ real}).
\]
The enclosing errors on H and its derivative are \(10^{-32},10^{-30}\) at \(|t|<.6\) by the inner argument. Thus D has one simple real zero \(\omega\) in this interval. For any right side g set
\[
 \alpha=\frac{(\operatorname{adj}J\,g)_1(\omega)}
 {(\operatorname{adj}J\,f)_1(\omega)},\qquad E=J^{-1}(g-f\alpha).
\]
The adjugate has rank one at the simple zero, so every numerator vanishes there. This is the unique analytic solution with \(|\alpha|\le5\cdot10^4\|g\|_b\). On the boundary the matrix inverse norm is below \(1.1\cdot10^7\) since \(|1-w|\ge.02\). The maximum principle gives inverse norm below \(10^{15}\) in the product maximum norm.

On the ball of radius .001 the derivative is Lipschitz with constant \(10^6\). Indeed \(|(1+\tau)t|<.74\) gives derivative bounds 10 and 200 for H by Cauchy. Scalar first and second partials of G are bounded by 10. The chain rule costs at most \(36\cdot10\cdot10^2+3\cdot10\cdot200\). On radius \(10^{-24}\) the frozen inverse iteration therefore has contraction factor at most .001 and center motion below \(3\cdot10^{-27}\). Its solution is real by conjugation.

## The singularity

At zero the same current inverse bound as at inner zero and the derivative variation force \(Y(0)=0\). The ordinary implicit function theorem gives \(Y(w)=H((1+\tau)h(w))\) as germs. Invert \(a=h(w)\) by the branch through zero,
\[
 w(a)=\tfrac12\left(2-c+ca-\sqrt{(1-a)((2-c)^2-c^2a)}\right).
\]
The minimum modulus of h on the unit circle is one. Thus the inverse stays inside for \(|a|<1\). By the formula and compactness it has modulus below 1.02 on a slightly larger disk slit along the positive real ray from 1. Consequently \(Y_1(w(a))\) gives continuation, with first nonanalytic term \(-\sqrt{1-c}\,Y'_1(1)\sqrt{1-a}\). The slope is negative since the verified center slope is below -.45 and its change costs at most \(50\cdot10^{-24}\). The square root is genuine. The coefficient of \(\sqrt{1-a}\) is asymptotic to \(-n^{-3/2}/(2\sqrt\pi)\) by the binomial formula. Subtracting that term leaves a jump \(O(x^{3/2})\) on \(a=1+x\), so contour deformation to the slit costs \(O(\int_0^\epsilon x^{3/2}(1+x)^{-n-1}\,dx)=O(n^{-5/2})\) plus an exponentially small term. The same strict inequalities persist for nearby rates using their actual characteristic root.
