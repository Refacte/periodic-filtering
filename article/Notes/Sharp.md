# A sharp constant approached at one phase

Write \(T=t2^{-J}\), \(1\le t\le2\), \(v=G^{-1}(T)\), \(\lambda=2\pi/\sqrt v\). We retain \(C,B,\mathcal E,H\) from Theorem 39. To separate the polynomial approximation from the analytic normalization write \(C_j=[v^j]C\) only when referring to scalar coefficients below, and use \(C_{[k]}(v)\) for its Taylor polynomial through degree \(k\). Thus \(C_{[2]}=1+v/12-19v^2/720\) is the quadratic denoted by \(C_2\) in Theorem 41. The function \(\Xi\) is the first parameter coefficient in (3) of the preceding supplement. Put
\[
 F(\alpha)=\Xi_2(2^\alpha),\qquad
 R(J,t)=\frac{\lambda C_{[2]}(v)-J-\Phi(t)-v\Xi(t)}{v^2}.
\]
Here \(\alpha=\log_2 t\), and \(F\) extends periodically by Theorem 39.

**Theorem 43 (optimal uniform constant).** For all \(J\ge20\) and every normalized significand,
\[
       1/20<R(J,t)<F(\log_2t),\qquad
       \sup_{J,t}|R(J,t)|=\max_{0\le\alpha\le1} F(\alpha).      \tag{1}
\]
The least constant in (7) of Theorem 41 lies strictly between
\[
        0.08632388210440019213348380
        \quad\text{and}\quad
        0.08632388210440019213348381.
\]
It is never attained for finite \(J\). There is a unique maximizing phase modulo one in the limit. In particular one may replace 11000 by 0.086324 even at \(J=20\).

The proof is computer-assisted. We first locate the extrema using a second derivative at the critical parameter and certified Fourier bounds. A separate estimate keeps the finite orbit strictly below its limiting profile. The original bound of Theorem 41 remains available with an elementary rational calculation. The final section gives a seventh-order inverse enclosure.

# Computing and separating the limiting extrema

**Theorem 44 (limiting extremizers).** On a period, \(F\) has just one maximum and one minimum. They are nondegenerate. The maximizing and minimizing arguments in \([0,1)\) lie within \(10^{-22}\) of \(0.4122784348037659938953\) and \(0.9122768413178611640099\), respectively, and
\[
\begin{split}
 .08632388210440019213348380 &<\max F<.08632388210440019213348381,\\
 .08632387768291833438425810 &<\min F<.08632387768291833438425811 .
\end{split}
\]
Consequently every valid constant in (7) of Theorem 41 is at least \(\max F\). For all sufficiently large \(J\) that constant suffices, strictly, for every \(t\).

**Proof.** First suppose the stated extrema have been established. In fact \(C(v)-C_2(v)=c_3v^3+O(v^4)\), where \(c_3=863/60480>0\) by multiplication with the logarithm. Theorem 39 at order three gives, uniformly,
\[
  \frac{\lambda C_2(v)-J-\Phi(t)-v\Xi(t)}{v^2}
    =F(\log_2t)-2\pi c_3\sqrt v+O(v).
\]
Since \(\min F>0\), the absolute value is eventually strictly below \(\max F\), with equality approached along the maximizing significand. Section 3 supplies a uniform signed estimate down to the first admissible index.

## A second derivative on two short chains

Use the polynomial subtraction of Theorem 39 through weight \(m=32\) in \(P_v\), retaining its first three layers \(P_0+vP_1+v^2P_2\). Write \(p_{ij}=[x^i]P_j\). Use the recurrence implemented in phasepoly.py. For each \(j=0,1,2\) in that order and \(i=1,\ldots,m-2j\), take the coefficient of \(x^{i+1}v^j\) in \(\mathcal E_v-P_v(F_v)+P_v(x)\) using already chosen monomials, and multiply by \(2/i\). This is triangular since the new term contributes \(-ip_{ij}/2\) at this slot. For exact computation use \(a_0=1\), \(a_n=-\sum_{r=1}^n(-1)^ra_{n-r}/(r+1)\) for the coefficients of \(u/\log(1+u)\). Thus \(C_j=(-1)^ja_{2j}\) and \(B_j=(-1)^ja_{2j+1}\). The coefficients of \(v^j\) in \(T_v,L_v\) are
\[
 \frac{2(-1)^j}{(2j+1)(2+x)^{2j+1}},
 \qquad
 \begin{cases}2\log(1+x/2),&j=0,\\
 (-1)^{j+1}/(j(2+x)^{2j}),&j>0.
 \end{cases}
\]
For clarity, a term \(p_{hk}(F_v(x))^h v^k\) contributes at \(x^iv^j\) with multiplier
\(\binom{h}{a}\binom{h-a}{b}2^{-a-b}\), where \(a=j-k,\ b=i-h+a\). Use zero for out-of-range indices. The same rule defines the higher layers used in Section 3. In the remainder of this proof \(a_i\) denotes the negative critical chain again.

Let \(U_j=[v^j]\big(\mathcal E_v-P_v(F_v)+P_v\big)\). The three \(U_j\) start in degrees at least \(34-2j\), also checked by exact rational arithmetic. Each has absolute coefficient norm below 32 at radius \(1/2\). Indeed the displayed series bound each layer of \(\mathcal E\) there by four. Direct rational summation gives
\[
 \sum_{j=0}^2\sum_i i^2 |p_{ij}|(5/8)^i<5 .
\]
At radius \(1/2\) the norm of \(F_0\) is \(5/8\). The three contributions beyond \(\mathcal E\) cost at most \(10+(8/5)5/2+(8/5)^2 5/8\) from the unshifted evaluations and the first two derivatives in the composition.

For a critical site \(x\ne0\), let \(h,k\) be its first and second derivatives in \(v\), with \(t\) fixed. Define
\[
\begin{aligned}
 D_0(x)&=2/x-\log|x|,\\
 D_1(x)&=-2/(3x^3)-1/(2x^2)+1/(6x)+\log|x|/12,\\
 D_2(x)&=2/(5x^5)+1/(4x^4)-1/(18x^3)+1/(24x^2)-19/(360x)
          -3\log|x|/80,\\
 I_2(x,h,k)&=(D_2+P_2)(x)+h(D_1+P_1)'(x)\\
   &\hspace{12pt}+\tfrac12 h^2(D_0+P_0)''(x)+\tfrac12 k(D_0+P_0)'(x).
\end{aligned}
\]
These \(D_j\) are the coefficients of \(H_v\) in Theorem 39. Telescoping exactly as in Theorem 40 leaves
\[
 \Xi_2(t)=I_2(b_N,\dot b_N,\ddot b_N)-I_2(a_N,\dot a_N,\ddot a_N)
                 +\text{two residual tails}.
\]
The negative tail starts at \(N\), the positive one at \(N+1\). Each summand is \(U_2+hU_1'+h^2 U_0''/2+kU_0'/2\). If \(q=2|x|\le1/4\), the norm estimates bound its magnitude by
\[
 32 q^{30}\left(1+4\cdot34|hx|+
          8\cdot34^2|hx|^2+8\cdot34|kx^3|\right).
\]
Indeed each differentiation of the first nonzero power contributes a degree factor and a factor two. Higher powers only decrease the resulting weighted factor, since \(q\le1/4\).

Take \(N=512\). On the real tails \(q\le 8/N=1/64\). The estimates in Theorem 41 give \(|hx|\le3\) and \(|kx^3|\le54\), using \(c_i=5/8+i/2,\ (i+1)/c_i\le2\). In fact \(|kx^3|\le36\) since \(c_i |x|\le 9/4\) for \(i\ge1\) from \(|x|\le4/(i+1)\). Thus the multiplier on \(q^{30}\) is below \(3\cdot10^6\). Summing squares gives a total absolute tail error at most
\[
  3\cdot10^6\cdot 4\cdot (12/N)\,64^{-28}<8\cdot10^{-46}.
\]
In phase2.py the negative sites and derivatives start at \((-1,0,0)\) and step to
\[
   (F_0(x),(1+x)h+1/2,(1+x)k+h^2).
\]
For the positive side start in \(y=1+x\) at level 12 above the escape endpoint with
\(y\in 2\exp(1024t)+[-2,0]\) and \(h,k\in[-1,1]\) by Theorem 39. Reverse \(12+N\) times, updating in order,
\[
   y\gets\sqrt{2y-1},\qquad h\gets(h-1/2)/y,\qquad k\gets(k-h^2)/y .
\]
Evaluate the two \(I_2\)'s and add the tail allowance.

## A uniform complex neighborhood

For Fourier control we give an explicit holomorphic extension. Take
\[
  -1/20\le\Re\alpha\le 1+1/20,\qquad |\Im\alpha|\le1/2,\qquad t=2^\alpha .
\]
Then \(\Re t>.90,\ |t|<2.08,\ |\Im t|<.72\). To continue the positive endpoint, allow \(|v|\le.01\). In the descending construction of Theorem 39 put \(y_i=2\exp(2^it/4)u_i\). Use terminal \(u_K=1\) and the principal roots
\[
   u_i=\sqrt{u_{i+1}-(1+v)\exp(-2^{i+1}t/4)/4}.
\]
The disk \(|u_i-1|\le.24\) is invariant. The radicand differs from one by at most \(.24+1.01e^{-.45}/4<1-.76^2\), hence \(\Re u_i\ge.76\) and division of \(u_i^2-1\) by \(u_i+1\) gives the desired radius. Distances contract by a factor of at most \(1/(2\cdot.76)<1\). The uniform limit is holomorphic on a neighborhood of the rectangle, with derivative convergence at \(v=0\). It agrees with the real endpoint by Theorem 39. Moreover \(|y_i|\ge2e^{.225}\cdot.76>9/5\), so the bounds on its two parameter derivatives from Theorem 39 still hold. For \(b_0=y_0-1\) we have \(\Re b_0\ge2e^{.225}(\cos(.18)-.24)-1>.8\) and \(|b_0|<6\).

At \(v=0\), the reverse recursion preserves the open right half-plane since the principal square root of \(1+2b_i\) has real part greater than one. The magnitudes decrease by \(b_{i-1}=b_i(1+b_i/2)\). From \(1/b_i-1/b_{i-1}=1/(2+b_i)\), the real part of each increment is at least \(2/8^2\) while its magnitude is at most \(1/2\). Therefore, for \(i\ge1\),
\[
  \frac1{i+2}\le |b_i|\le\frac{32}{i},\quad
  |\dot b_i|\le1+i/2,\quad |\ddot b_i|\le(i+1)(1+i/2)^2.
\]
The last two estimates follow by the same descending derivative recursions since \(|1+b_i|>1\). Thus \(|hx|\le48,\ |kx^3|\le 147456\) and the preceding bound for each positive tail term is at most \(4\cdot10^9(64/i)^{30}\) from \(i>N\). This convergent majorant gives a holomorphic extension from the finite formula with its residual series. The negative side remains constant. The bounds \(|x|^{-1}\le514,\ |x|\le1/8,\ |h|\le257,\ |k|\le4\cdot10^7\) at the two terminal sites give \(|I_2|<10^{17}\) by direct substitution using the principal logarithm on the positive side and \(\log|a_N|\) on the real negative side. The tails cost less than one. In particular \(|F|\le10^{18}\).

This continuation is periodic on the overlap. For real \(t\) sufficiently close to one, \(z(v,2t)=F_v(z(v,t))\) locally at \(v=0\), from doubling the escape rate and strict monotonicity. The continuation agrees there with the real inverse by the same descending construction, which is valid on both sides of each endpoint. Alternatively take a local real inverse near the endpoints by the positive derivative bound of Theorem 34. Then \(b_{i+1}(v,2t)=b_i(v,t)\), so the limiting endpoint jets coincide. The identity theorem gives periodic gluing on the full overlap.

## Locating the extrema

By contour shifting to either horizontal boundary, each Fourier coefficient of index \(j\) has magnitude at most \(10^{18}e^{-\pi|j|}\). Set \(n=128\). Evaluate at \(\alpha=i/n\) for \(0\le i<n\), form the real discrete Fourier polynomial \(S\) with frequencies zero through 63, and discard the unpaired frequency 64. The signed discrete coefficient of frequency \(|j|<64\) is the sum of the exact coefficients congruent to \(j\) modulo 128, by absolute convergence. For \(0\le q\le2\) the error in the function or its derivative of order \(q\), even before dividing by \((2\pi)^q\), is bounded by
\[
  4\cdot10^{18}\sum_{j\ge64}(7j)^3\,22^{-j}
        \le8\cdot10^{18}(7\cdot64)^3\,22^{-64}<10^{-55}.
\]
Here \(e^\pi>22\), and the folded frequencies are no larger in magnitude than the omitted ones.

Write the first harmonic of \(S\) as \(R\cos(2\pi\alpha-\beta)\). The calculation in phasewave.py gives \(2.2107\cdot10^{-9}<R<2.2108\cdot10^{-9}\). For each \(q=1,2\), the sum of the absolute sine and cosine coefficients of the higher harmonics weighted by \(j^q\), plus \(10^{-55}\), is less than \(R/100\). Thus every critical point of \(F\) lies in one of the two arcs where \(|\sin(2\pi\alpha-\beta)|\le1/100\). On each arc the second derivative has the strict sign of \(-\cos(2\pi\alpha-\beta)\). There can be at most two critical points. The certified signs of \(F'\) are positive then negative at \(1/4,1/2\) and negative then positive at \(3/4,1\), proving existence and uniqueness in both arcs. Bisecting each bracket 108 times with interval signs and evaluating the function on the resulting intervals gives the stated enclosures. The computations in phasepoly.py, phase2.py and phasewave.py use exact rational coefficients and 384-bit ball arithmetic with the explicit real tail and Fourier errors above. \(\square\)

# The finite orbit stays below its limit

**Theorem 45 (signed remainder).** For all the parameters of Theorem 43,
\[
  -0.069<
  \frac{\lambda C(v)-J-\Phi(t)-v\Xi(t)-v^2 F(\log_2t)}{v^3}
  <-0.057.                                                   \tag{2}
\]

**Proof.** Use the polynomial \(P_v\) of Theorem 39 through weight 20, with all parameter layers, and put
\[
 Z_v=H_v+P_v,\qquad U_v=\mathcal E_v-P_v\circ F_v+P_v.
\]
Here \(F_v(x)=x+(x^2+v)/2\) denotes the map as before. Write \(a_i(\tau), b_i(\tau)\) for the two interpolating chains of Theorem 39 and use \(r=b_0(0)\). Keep the first six forward edges and first eight reverse edges together with the endpoint terms. Their contribution to \(\lambda C(v)-J\), evaluated at parameter \(\tau\), is
\[
\begin{split}
 S(\tau,r)={}&H_\tau(b_0(\tau))-H_\tau(-1)-2
             +P_\tau(b_8(\tau))-P_\tau(a_6(\tau))\\
 &+\sum_{i=0}^5 \mathcal E_\tau(a_i(\tau))
   +\sum_{i=1}^8 \mathcal E_\tau(b_i(\tau)).                    
\end{split}\tag{3}
\]
On a neighborhood of zero this equals
\(Z_\tau(b_8(\tau))-Z_\tau(a_6(\tau))-16\). We evaluate coefficients with this short identity, but bound the analytic continuation by (3), which avoids any singularity of the two final primitives. The remaining physical terms are sums of \(U_v\).

## Domains of the central sums

By Theorem 33, \(0<v<1/10\). At \(\tau=1/10\) the sixth iterate from \(-1\) is negative. Eight reverse steps from \(4/5\) at this parameter also leave a positive site. Rational lower bounds for the latter sequence, in thousandths, are
\[
             575,\ 431,\ 327,\ 246,\ 179,\ 121,\ 68,\ 17 .
\]
Consequently, for the physical cut \(m,\ell\) of Theorem 39, \(m\ge7,\ \ell\ge8\). The starting indices left over in (3) are \(6\le i<m\) forward and \(9\le i\le\ell\) backward. These sets still partition the remaining starts if a site hits zero. Hold the index sets fixed throughout \(0\le\tau\le v\).

Write \(X_i=X_i(\tau)\) for either chain, \(u_i=|X_i(0)|\), \(c_i=5/8+i/2\). Then
\[
 |X_i|\le u_i\le d=13/50,\quad
 \sum u_i^2\le 2(|a_6(0)|+b_8(0))<1,\qquad u_i c_i\le f=9/4.   \tag{4}
\]
The sum may include the infinite critical tails. In fact \(|a_6(0)|<.201\), and upper bounds for the first nine positive critical sites from \(23/10\), in thousandths, are
\(1367,933,693,545,446,376,324,284,253\). Use the reciprocal estimate \(u_i\le4/(i+1)\) for the last inequality. The omitted starts \(i\ge m\) and \(i\ge\ell+1\) satisfy \(u_i^2\le3v\). On the negative side this follows from Theorem 34. On the positive side
\[
  b_\ell(0)^2/v\le(9/8+\ell/2)4/(\ell+1)<3.
\]

The chain recursions give
\[
 |X_i'|\le c_i,\qquad |X_i''|\le2c_i^3,\qquad
 |X_i'''|\le12c_i^5 .
\]
For the second derivative sum at most \(i\) contributions bounded by \(c_i^2\), plus at most \(125/256=2c_0^3\) initially. Equivalently bound the sum by \(125/256+i c_i^2\le2c_i^3\). The third derivative has additional term bounded by \(3|X_i'X_i''|\) per step with the appropriate old or new index. At the escape endpoint the third derivative costs at most \(3(5/8)(125/256)/(4/5)=12c_0^5\) by the same descending contraction as in Theorem 39. Thus \(12c_0^5+6i c_i^4\le12c_i^5\). These bounds use the fixed real chains only. They give \(u_i^3|X_i''|\le g=2f^3\) and \(u_i^5|X_i'''|\le h=12f^5\).

## Bounding the central error by exact arithmetic

Write \(U_\tau(x)=\sum e_{ij} x^i\tau^j=\sum U_j(x)\tau^j\). All weights below 22 vanish. For \(0\le j\le2,\ 0\le k\le3-j\), use
\[
 D_{jk}=\sum_{i+2j\le52}|e_{ij}|\,k!\binom ik d^{i+2j-8}+10^{-11}.
\]
For the terms \(j\ge3,\ i+2j\le52\) use two sums
\[
 A=\sum_{i\ge2}|e_{ij}|d^{i-2}10^{3-j}+10^{-11},\qquad
 B=\sum_{i<2}|e_{ij}|d^i10^{4-j}+10^{-11},
\]
where both sums include the indicated range of \(j\). Then
\[
 |U_j^{(k)}(x)|\le D_{jk}|x|^{8-2j-k},\qquad
 \left|U_\tau(x)-\sum_{j=0}^2 U_j(x)\tau^j\right|
 \le(Ax^2+B\tau)\tau^3.                                    \tag{5}
\]
Indeed the polynomial difference has weight at most 40. To bound higher weights use the absolute series norm of \(\mathcal E\) at radii \(3/4,(3/4)^2\). This norm is below 12. For \(C,B\) of Theorem 39 the norms are at most \(16/7\) each, since the coefficients of \(u/\log(1+u)=\int_0^1(1+u)^s\,ds\) have magnitude at most one. For the arctangent and logarithm terms the norms are at most \(5/2\) and 2 by geometric summation. The omitted contributions for \(D_{jk}\), then for \(A,B\), are bounded respectively by
\[
 12\cdot53^3 d^{-8}(4d/3)^{53},\qquad
 12\cdot3^8(4/9)^{53},
\]
both below \(10^{-11}\). Use \(|x|\le d<1/3,\ \tau\le1/10<1/9\) in the latter estimate. Past weight 52 the geometric decay dominates the degree factors.

Define
\[
\begin{aligned}
 R_2 &=D_{20}+fD_{11}+(gD_{01}+f^2D_{02})/2,\\
 R_3 &=fD_{21}+(gD_{11}+f^2D_{12})/2
       +(f^3D_{03}+3fgD_{02}+hD_{01})/6,\\
 R_c &=27D_{00}+9(D_{10}+fD_{01})+3R_2 .
\end{aligned}
\]
Taylor expand \(U_j(X_i(\tau))\) through degree \(2-j\) on the retained sites. The third-order loss at each site is at most
\(\big[(A+R_3)u_i^2+Bv\big]v^3\) by (5) and the chain rule. For the omitted critical sites the absolute constant, linear and quadratic terms together cost at most
\[
 D_{00}u_i^8+v(D_{10}+fD_{01})u_i^6+v^2 R_2u_i^4
 \le R_c u_i^2 v^3 .
\]
The total loss in the central part is therefore less than \(v^3/20000\). Indeed (4), \((J-2)v\le2\) and the exact sums in phaseguard.py give
\[
                A+2B+R_3+R_c<1/20000 .
\]
Only this central estimate takes absolute values of individual orbit errors.

## A complex neighborhood for the outer terms

For (3) extend the critical starting point \(r\) to the closed ellipse with foci \(4/5,23/10\), parametrized on its boundary by
\[
 r=31/20+(3/8)(\zeta+\zeta^{-1}),\qquad |\zeta|=\rho=6/5.
\]
Independently take \(|\tau|\le R=4/25\). Put \(y_0=1+r,\ y_{j+1}=(1+y_j^2)/2\). Then \(\Re y_0\ge1.7875,\ |\Im y_0|\le.1375\). Consequently \(\Re y_1>2.08,\ |\Im y_1|<.46,\ \Re y_2>2.55\). The moduli thereafter increase since \((|y|^2-1)/2>|y|\) for \(|y|>1+\sqrt2\).

To continue the endpoint at fixed escape rate, start with \(d_L=0\) and go down by
\[
 d_j=y_j\left(\sqrt{1+(2d_{j+1}-\tau)/y_j^2}-1\right).
\]
Take the root near one. This choice avoids changing sheets when \(y_j\) winds. The disk \(|d_j|\le.14\) is invariant since
\[
 \frac{.44}{1.7875+\sqrt{1.7875^2-.44}}<.14 .
\]
The derivative with respect to \(d_{j+1}\) has magnitude at most \(1/\sqrt{1.7875^2-.44}<1\). Uniform contraction gives a holomorphic limit. For real parameters in our range \(y_j+d_j\) satisfies the forward orbit identity, remains positive, and differs from \(y_j\) by a bounded amount. Its scaled logarithm has the same limit. Thus \(b_0(\tau)=r+d_0\) is the desired moving endpoint whenever \(r=r(t)\).

Here \(\Re b_0>.64,\ |b_0|<2.5\). For eight more reverse steps take principal roots. Lower bounds on their real parts after subtracting one, in thousandths, are
\[
 456,\ 323,\ 218,\ 129,\ 47,\ -34,\ -122,\ -228 .
\]
Each follows by real lower comparison at \(\tau=.16\), using \(\Re\sqrt w\ge\sqrt{\Re w}\) in the right half-plane. The moduli of the \(b_i\) stay below three, by \(|1+b_i|^2\le1+2|b_{i-1}|+.16\) and \(\Re b_i>-.23\). For the forward sites the positive-degree Taylor coefficients of \(a_i(\tau)\) are nonnegative by the recursion, since \(1+a_i(0)\ge0\). Thus \(|a_i(\tau)|\le2|a_i(0)|+a_i(.16)\le1.12\) for \(1\le i\le6\), by direct iteration.

All terms of (3) now have single-valued analytic branches. In \(H_\tau(b_0)\) write the logarithm as \(2\log b_0+\log(1+\tau/b_0^2)\), in \(H_\tau(-1)\) as \(\log(1+\tau)\), and split the remaining logarithms similarly at \(2+x\). The arctangent series converge since the smaller denominator magnitude is at least .64. Using \(|C|,|B|\le1/(1-.16)\), geometric sums give a bound of 100 for each \(H\) and \(\mathcal E\) in (3). Direct rational summation gives \(\sum |p_{ij}|3^i R^j<2\cdot10^7\). Therefore
\[
                         |S|\le M=10^8 .
\]

## Certifying the outer Taylor coefficients

Let \(S_j(r)=[\tau^j]S(\tau,r)\). Cauchy's estimate gives \(|S_j|\le M/R^j\) on the ellipse. At \(n=256\) nodes \(r_i=31/20+(3/4)\cos((2i+1)\pi/(2n))\) compute \(S_j\) for \(3\le j\le90\). The finite calculation starts at height 14 with the exact critical ordinate \(y_{14}\) and coefficient balls of radius \(7^j\) centered at zero for all positive degrees. These enclose all coefficients of \(d_{14}\) by \(.14R^{-j}\). Descend by square roots, compute the two terminal sites and use the short identity following (3). For an endpoint series \(x\), the arctangent part \(T=2\arctan(\sqrt\tau/x)/\sqrt\tau\) is obtained by
\[
           T+2\tau T'=\frac{2x-4\tau x'}{x^2+\tau}.
\]
Compute \(\tau x'\) by multiplying coefficient \(j\) by \(j\) through degree 90 inclusive. This retains the last coefficient. All divisions in this calculation are of germs with invertible denominators.

For each \(j\), form the discrete cosine coefficients \(d_{hj}\) of the interpolant by weights \(1/n\) for the mean and \(2\cos(h(2i+1)\pi/(2n))/n\) otherwise. The uniform interpolation error is at most
\(4M R^{-j}\rho^{1-n}/(\rho-1)\). Indeed the Laurent expansion on the ellipse bounds a cosine coefficient of index \(k>0\) by \(2M R^{-j}\rho^{-k}\). Omitted cosines at the nodes either vanish or fold to a signed lower frequency, giving at most twice their magnitude in error. For \(u=1/10,\ q=u/R\) the combined interpolation allowance and the Taylor tail allowance in units of \(\tau^3\) are
\[
 \frac{4M\rho^{1-n}}{(\rho-1)R^3(1-q)}<9\cdot10^{-9},\qquad
 \frac{Mq^{91}}{u^3(1-q)}<8\cdot10^{-8}.
\]
Using the mean plus or minus the sum of the nonconstant absolute coefficients for \(j=3\), and the absolute coefficient sums for all higher \(j\), including these allowances, phaseguard.py establishes
\[
       -.0633<S_3(r)<-.0632,\qquad
       \sum_{j\ge4}|S_j(r)|u^{j-3}<.0054 .
\]
The node expansions use 950-bit real ball arithmetic and the cosine transform uses at least 180 bits. The result applies to the whole real interval by the interpolation proof.

Add the central allowance \(1/20000\). By Theorem 39 the coefficients through degree two of the combined expression are exactly \(\Phi,\Xi,\Xi_2\), since the omitted central terms were included in those coefficients. The resulting bounds imply (2). \(\square\)

**Proof of Theorem 43.** Integrating the binomial series of \((1+u)^s\) from \(s=0\) to 1 gives the coefficients of \(u/\log(1+u)\). After the constant, their signs alternate and the magnitudes decrease by the product formula. Thus
\[
 0<C(v)-C_{[2]}(v)\le(863/60480)v^3,\qquad
 0<C(v)-C_{[4]}(v)<v^5/100 .
\]
For the second bound the next coefficient is \(3250433/479001600\). Since \(\lambda v=2\pi\sqrt v<2\), (2) gives
\[
 F(\alpha)-.069v-2(863/60480)<R(J,t)<F(\alpha).
\]
The left side exceeds \(1/20\) by Theorem 44. Along the fixed maximizing significand \(v\to0\) and the actual loss in the quadratic normalization is bounded by \(2\pi\sqrt v(863/60480)\), tending to zero. This proves sharpness, strictness and the asserted location of the supremum. \(\square\)


# A seventh-order window with exact rational arithmetic

**Theorem 46.** For normalized rational \(t\) and integer \(J\ge20\), the routine window in phaseorder.py encloses \(G^{-1}(t2^{-J})\) with relative width \(O(J^{-7})\) uniformly in \(t\), at polynomial cost in the two input bit lengths. The fifth-order option uses (1) and needs no evaluation of \(\Xi_2\). The constants have been established by the computer-assisted proof above. Individual calls use rational and integer arithmetic.

**Proof.** The second bound for \(C-C_{[4]}\) and \(\lambda v<2\) turn (2) into the interval relation
\[
 \lambda\in J+\Phi+v\Xi+v^2\Xi_2+
             [-.071,-.057]v^3-\lambda(C_{[4]}(v)-1).           \tag{6}
\]
For order five use \(C_{[2]}\) and replace \(v^2\Xi_2+[-.071,-.057]v^3\) by \(v^2[1/20,.08632388210440019213348381]\). The two variants can be used independently of any direct orbit tests.

Let \(n=\operatorname{bits}(J)\). For order seven take \(d=8n+16\) for \(\pi\) and \(\Phi\), and degree \(2n+20\) in Theorem 40 with its grid precision four times the degree plus 96. The proof of Theorem 42 gives width \(O(J^{-4})\) for \(\Xi\). Compute \(\Xi_2\) with width \(O(J^{-2})\) as described below. Start from \([J,J+3]\). At each update compute the interval for \(v=(2\pi/\lambda)^2\), evaluate (6), round outwards to spacing \(2^{-d}\), and intersect with the preceding interval. If the old width is \(w\), then the width for \(v\) is \(O(wJ^{-3}+2^{-d}J^{-2})\). Thus the new phase width is
\[
             O(wJ^{-2}+J^{-6}).
\]
The fixed interval multiplying \(v^3\) accounts for the last term. Three updates give \(O(J^{-6})\) and inversion gives the stated relative width. At order five take \(d=6n+16\) and first coefficient degree \(n+16\). Two steps with \(O(wJ^{-2}+J^{-4})\) suffice.

## Variable precision for the second coefficient

Use the second derivative formula from Section 2 with \(m=n+22,\ N=32m,\ P_*=4m+96\), and the first three layers of the degree \(m\) subtraction. Set \(r_*=1/m,\ y=r_*+r_*^2/2\) and
\[
 L=4+\sum_{j=0}^2\sum_{i=1}^{m-2j}|p_{ij}|
          \big(2y^2+iy/2+i(i-1)/8\big)y^{i-2}.
\]
This bounds each of the three residual norms at \(r_*\) by expanding \(P_\tau(F_0+\tau/2)\) through degree two. Their vanishing degrees are \(m+2-2j\). Consequently for \(q=m|x|\le1/8\) and \(0\le k\le2\),
\[
 |U_j^{(k)}(x)|\le L\,m^k(m+2)^k q^{m+2-2j-k}.
\]
Higher powers give decreasing weighted factors. With \(a=m+2\), using \(|hx|\le3,\ |kx^3|\le54\) for the first and second site derivatives \(h,k\), the total omitted cost is bounded by
\[
 L\left[1+3am^2+\left(\tfrac92a^2+27a\right)m^4\right]
             \frac{12m^2}{N}8^{4-m}.
\]
Indeed the combined term costs the bracket times \(Lq^{m-2}\), and the remaining squares sum to at most \(12/N\).

The coefficient norm is polynomial in \(m\). To see this, use the scaled coefficient argument of Theorem 42 for each successive layer. Once the coefficients divided by \(m^i\) in earlier layers have polynomial size, the norms of the first two derivatives at \(y\) also have polynomial size, since \((my)^m<2\). Thus the new forcing has polynomial norm at \(r_*\), and the same off-diagonal multiplier sum below \(1/3\) gives the next layer. The error is \(O(\operatorname{poly}(m)8^{-m})=O(J^{-2})\).

For a bit-size argument, the three layers together form a triangular linear recurrence of \(O(m)\) entries. All rational edge weights and source terms have polynomial bit size by the binomial formulas in Section 2. The product of their denominators clears the path expansion, since no path in a triangular recurrence visits an edge twice. There are only polynomially many edges. The magnitude bounds control the numerators. This also bounds intermediate reduced fractions.

## Outward propagation and final evaluation

Start the two real chains as for Theorem 40, including derivative intervals. The second derivative starts at zero on the negative chain and in \([-1,1]\) at the positive terminal ordinate. Use the two recursions of Section 2 with grid rounding outwards. In reverse compute the new first derivative before the second. The first derivative is negative, and a second-derivative numerator of uncertain sign requires both positive denominator endpoints. The code takes the smaller lower quotient and larger upper quotient. On the forward chain both derivative coordinates are nonnegative.

For completeness, put \(\epsilon=2^{-P_*}\). Theorem 42 bounds the height errors and the first derivative errors at the endpoints by polynomials in \(m\) times \(\epsilon\). To handle the initial reverse uncertainty for the second derivative, write \(Y_j\) for the new lower ordinate at reverse step \(j\), \(H_j=\prod_{i=1}^j Y_i\). Widths of the first derivative are bounded by \(H_j^{-1}+\operatorname{poly}(m)\epsilon\) at every step, by log-height contraction. All derivative magnitudes have polynomial bounds by the recursions. The second derivative width obeys
\[
 e_j\le \frac{e_{j-1}+\operatorname{poly}(m)(H_j^{-1}
                        +\operatorname{poly}(m)\epsilon)}{Y_j}
                   +\operatorname{poly}(m)\epsilon.
\]
Here the denominator uncertainty uses the relative height width. The old error propagates with factor at most \(1/Y_j\), and the difference of squares costs at most twice the first derivative magnitude times its width. Iteration gives \(e_j\le\operatorname{poly}(m)(H_j^{-1}+\epsilon)\). The first two divisors already have product exceeding \(1/\epsilon\) by Theorem 42. Forward propagation has multiplier at most one and no terminal uncertainty, so it has the same final polynomial error bound.

The endpoint magnitudes belong to \([1/(2N),5/N]\). On these intervals the rational terms have polynomial sensitivity. For the polynomial terms even interval Horner evaluation has polynomial width amplification because \(5m/N=5/32<1\) and the scaled coefficients and their differentiated versions have polynomial size. Enclose each log by monotonicity and the series of Theorem 35. Add the tail bound and round outwards once. This completes the precision and bit-size proof. \(\square\)

\clearpage
## Reproduction and interpretation

Run phaseguard.py, phasewave.py and phaseorder.py with assertions enabled. The checks use Python 3.10 or later and python-flint. The first two scripts verify the uniform constants. The last script compares the integer and rational implementation with independent ball enclosures and direct inversion. The runtime functions themselves need only the standard library. The following relative widths are rounded upwards at \(t=1\).

|Exponent \(J\)|Original (7)|New fifth order|Seventh order|
|---|---|---|---|
|20|0.323|\(1.71\cdot10^{-4}\)|\(4.12\cdot10^{-6}\)|
|100|0.00394|\(6.52\cdot10^{-8}\)|\(6.78\cdot10^{-11}\)|
|\(10^4\)|\(6.86\cdot10^{-13}\)|\(6.98\cdot10^{-18}\)|\(7.49\cdot10^{-25}\)|
|\(10^6\)|\(6.87\cdot10^{-23}\)|\(6.98\cdot10^{-28}\)|\(7.50\cdot10^{-39}\)|

The order-five comparison changes both the constant and the initial update procedure. These widths concern the inverse of the escape rate, before any separate modelling error in recovery. They measure enclosure quality. Execution time at matched accuracy remains a separate question. The finite computations trust Python, FLINT and the arithmetic implementation. The Lean supplement covers the earlier critical phase evaluation and does not certify the new extrema or these interval calculations.
