# A finite spatial chart bound on two complex mesh disks

[Verifier](../computations/radius117.py) · [Transcript](../computations/radius117.log) · [Parameter estimates](Gauge117.md) · [Parameter transcript](../computations/gauge117.log)

## Statement and dependencies

Let \(f_j=(A^{\rm reg}_j,T^{\rm reg}_j)\) be the degree-\(j\) coefficients of the regular chart at the exact scale of Sections 420–421. The two components are width excess and center. Write \(M=641\), and set
\[
 B(D,s)=\sum_{j=1}^M s^j\left(
 \sup_{|\epsilon|\le D}|A^{\rm reg}_j|+
 \sup_{|\epsilon|\le D}|T^{\rm reg}_j|
 \right).
\]
Then
\[
 \boxed{B(.002,.010)<.050,\qquad B(.005,.014)<.068.}
\]
These are bounds for the specified finite chart. They do not assert convergence of the full spatial series on either disk. The proof uses the analytic parameters from Section 5 of [Gauge117](Gauge117.md) and removability of the regular coefficients at zero from Section 420, including its earlier exact matching argument. The raw chart generally has poles at zero.

## 1. Parameter bounds and invertibility

For each row let \(D\) be the stated mesh radius, \(a=\alpha\), \(c=\tanh a\), \(r=e^{-4a}\), \(h=-\log(1-\epsilon)\), \(z=-\sqrt{1-\epsilon}\), \(x=z^n\), \(g=\cosh a\), \(b=\sinh a\), and \(d=ag-b\). At mesh radius .01 the absolute coefficient norm of \(\alpha-\alpha_c\) is below .012443. At \(D\) this scales down by at least \(D/.01\) since the constant vanishes. Also \(|\alpha_c-.957504|<10^{-7}\) by the critical bracket. Thus the two rectangular input boxes centered at .957504 of halfwidths .00251 and .00625 contain all rates on their respective disks. The same .01 calculation gives \(|\ell_*|<1.60\), \(|\beta|<1\), and \(|\epsilon T^{\rm raw}_3|<.20524847+.003306<.209\). The last estimate is on the scaled cubic center in the chart whose raw linear center equals one.

The equilibrium pencil at \(x=z^n\) has rows \((p,q),(U,V)\), where
\[
 p=2+c+(2-c)x,\quad q=x-1,\qquad
 U=(1-rx)(ab+(2+c)d)-4d,\quad
 V=(1-rx)(d+(2+c)ab)-4ab .
\]
Write subscripts 0 and 1 for the coefficients in \(x\). Its determinant \(\Delta=pV-qU\) vanishes at \(z\), by the defining rate identity. The linear and quadratic coefficients are
\[
 d_1=p_0V_1+p_1V_0+U_1-U_0,\qquad d_2=p_1V_1-U_1 .
\]
Define \(X_n=(1+D)^{\lceil n/2\rceil}\). Then \(|x|\le X_n\) and \(|x-(-1)^n|\le X_n-1\), using \(|z+1|\le 1-\sqrt{1-D}\le D\) from the binomial expansion. The script verifies \(|d_1|-|d_2|(1+D+X_n)>0\) for every \(2\le n\le641\). Consequently
\[
 |\Delta(x)|\ge (|d_1|-|d_2|(1+D+X_n))\,|x-z|.
\]
On the entire punctured disk \(x\ne z\), since \(x/z=(-1)^{n-1}e^v\), \(v=-(n-1)h/2\) and \(0<|v|\le t_n=(n-1)L/2<\pi\), \(L=-\log(1-D)\). This excludes other singularities of every successive raw solve. The initial denominator \(p(z)\) has modulus at least \(|2c|-|2-c|D>0\).

For lower bounds on the boundary circle use \(2D-L\le |h|\le L\), obtained by separating the linear term. For odd \(n\) the identity \(e^v-1=e^{v/2}v\,\sinh(v/2)/(v/2)\) gives
\[
 |x-z|\ge(1-D)\frac{n-1}{2}(2D-L)e^{-t_n/2}
 \left(2-\frac{\sinh(t_n/2)}{t_n/2}\right)
\]
by bounding the absolute sum of the nonconstant terms. For even \(n\) use \(e^v+1=2e^{v/2}\cosh(v/2)\), and \(|\cosh(v/2)|^2=\sinh^2(\Re v/2)+\cos^2(\Im v/2)\), giving
\[
 |x-z|\ge 2(1-D)e^{-t_n/2}\cos(t_n/2).
\]
Every lower bound used is tested positive. In the code the scalar named x is the upper bound \(X_n\), and h is the lower bound on \(|x-z|\).

## 2. Nonlinear terms in the raw spatial chart

Write \(A,T\) for raw width excess and center as series in the raw spatial variable, with zero constant. Set
\[
 F(A)=\frac{\sinh(a(1+A))}{1+A},\qquad G(A)=\cosh(a(1+A)),\quad
 R_\pm(A,T)=e^{aT}\{G(A)+(c\pm2-T)F(A)\}.
\]
In the two spatial equations at degree \(n\), after separating the above pencil, the known residuals are
\[
 d_* = q[AT]_n,\qquad
 h_*=[R_--rx R_+]_{n,\ {\rm nonlinear}}.
\]
Here nonlinear means total degree at least two in the fields \(A,T\). In particular taking out the linear part leaves only previously computed positive degrees. This form combines the current \(J-4F\) and the delayed \(-rJ\) before taking absolute values.

For \(i+j=2,3\) the exact coefficients of the two fields are
\[
 [A^i T^j]R_\pm=\frac{a^j}{j!}\{G_i+(c\pm2-j/a) F_i\},
\]
where
\[
 (F_0,F_1,F_2,F_3)=(b,d,ba^2/2-d,ga^3/6-F_2),\qquad
 (G_0,G_1,G_2,G_3)=(g,ab,ga^2/2,ba^3/6).
\]
The listed monomials in the script are \(T^2,AT,A^2,T^3,AT^2,A^2T,A^3\) in that order. The coefficient of each monomial in the second residual is bounded by the absolute value of the minus coefficient plus \(|r| X_n\) times the absolute value of the plus coefficient. Convolution with previous component bounds therefore covers these two homogeneous degrees.

For higher degrees use
\[
 F(A)=a\int_0^1\cosh(av(1+A))\,dv .
\]
Since \(|a|<1\), the coefficient bounds \(|F_i|\le\sinh(1)/i!<1.18/i!\) and \(|G_i|\le\cosh(1)/i!<1.55/i!\) hold for every \(i\). In particular the removable quotient in \(F\) creates no large coefficient loss. Write \(A,T\) now for the nonnegative component majorants, \(Y=A+T\), \(W_j=e^Y-\sum_{i<j}Y^i/i!\), \(R=|r|X_n\). A bound for total degrees at least four at spatial order \(n\) is
\[
 \bigl(1.55(1+R)+1.18(|c-2|+R|c+2|)\bigr)[W_4]_n
  +1.18(1+R)[Y W_3]_n .
\]
The last term charges the explicit factor \(-T\). The verifier computes these coefficients without subtracting nearly equal numbers. From \(W_j'=Y'W_{j-1}\) one gets \([W_j]_n=\sum_{i=1}^{n-1} iY_i[W_{j-1}]_{n-i}/n\) for \(j\ge2\), with \(W_1=Y+W_2\). Omitting \(i=n\) here uses \(W_{j-1}(0)=0\).

## 3. The triangular solve and the exceptional first degrees

The initial bounds are \(T_1=1\) and \(|A_1|\le(2+D)/(|2c|-|2-c|D)<1.42\). At all later degrees Cramer's rule gives
\[
 |A_n|\le\frac{|q||h_*|+|V||d_*|}{|\Delta|},\qquad
 |T_n|\le\frac{|U||d_*|+|p||h_*|}{|\Delta|}.
\]
In the even case use \(|q|\le X_n-1\) and \(|p|\le4+|2-c|(X_n-1)\). In the odd case use \(|q|\le1+X_n\), \(|p|\le |2c|+|2-c|(X_n-1)\). The bound on \(|U|\) or \(|V|\) sums the absolute constant term and \(X_n\) times the absolute linear term.

There are two refinements. At \(n=2\) we retain the complex signs through the full quadratic polynomial and the two Cramer numerators. Rectangles of halfwidth \(D\) about \(-1,1\) enclose \(z,x=z^2\) respectively. At \(n=3\) use \(|T_3|\le .209/D\) on the boundary directly from the analytic scaled cubic. The first row then bounds \(|A_3|\) by \((1+X_3)(.209/D+[AT]_3)/(|2c|-|2-c|(X_3-1))\). This denominator is positively separated. The two refined estimates replace the conservative generic ones in those slots. Each subsequent coefficient is stored by its upper endpoint.

## 4. Removing the poles and bounding the regular chart

The raw substitution at fixed nonzero mesh, read off from prefix114.py lines 47–61 or the time map, is
\[
 \xi\longmapsto \ell_*\,\xi\,(1+\xi^2/h)^{-\beta}.
\]
Indeed a raw degree \(i\) entering order \(i+2k\) has factor \(\ell_*^i\binom{-i\beta}k h^{-k}\). The stripped raw scaling and the final stripping in the code supply exactly the required powers of \(\epsilon^{-1}\). For \(|\beta|\le1\), \(|\binom{-\beta}k|\le1\). Thus on the mesh circle the series of absolute coefficients of the inner substitution at radius \(s\) is bounded by
\[
 X=\frac{1.60\,s}{1-s^2/(2D-L)} .
\]
The denominator is positive in both tests. The coefficientwise bounds are uniform on that circle. The outer chart has zero constant, so terms after degree 641 cannot enter the asserted projection. The final check is \(\sum_{i=1}^{641}Y_i X^i\), with the two results below .050 and .068. Every regular chart coefficient has a removable singularity at zero by Section 420. The pencil estimate in Part 1 excludes all other singularities on these disks. Applying the maximum principle to each regular coefficient separately now gives the claimed sum of suprema. No maximum principle was applied to a raw pole.
