# The sign after the cubic term

Put \(T=t2^{-J}\), \(1\le t\le2\), \(J\ge20\) integral, \(v=G^{-1}(T)\), \(\lambda=2\pi/\sqrt v\). Use the analytic normalization and the coefficients of Theorem 39,
\[
 C(v)+i\sqrt v B(v)=\frac{i\sqrt v}{\log(1+i\sqrt v)},\qquad
 H_*(v,t)=J+\Phi(t)+v\Xi(t)+v^2\Xi_2(t)+v^3\Xi_3(t).
\]
Write \(C_j=[v^j]C\), \(C_{[k]}=\sum_{j=0}^k C_jv^j\). In the proof of Theorem 44 both occurrences of \(C_2(v)\) denote \(C_{[2]}(v)\), as in Theorem 41. The distinction will matter for the sign.

**Theorem 47 (uniform fourth-order residual).** Throughout this range,
\[
        .04519<\frac{\lambda C(v)-H_*(v,t)}{v^4}<.04972.          \tag{1}
\]
In particular the finite cubic residual in Theorem 45 lies strictly above its limiting profile. We will identify its sharp absolute bound, extract the next three inverse powers including a new oscillation, and obtain a rational inverse enclosure of relative width \(O(J^{-9})\).

## A weighted estimate for the middle of the orbit

**Proof.** Use exactly the splitting of Theorem 45. Recall that \(F_\tau(x)=x+(x^2+\tau)/2\). Take all layers of the weight 20 polynomial \(P_\tau\) there and put \(U_\tau=\mathcal E_\tau-P_\tau\circ F_\tau+P_\tau\). Let \(S(\tau,r)\) be (3) of that proof, with \(r=r(t)\) fixed. It contains six initial and eight final edges. The central sums of \(U_v\) complete \(S(v,r)\) to \(\lambda C(v)-J\). Taylor coefficients for the central part include the two infinite critical tails, by Theorem 39. Hold the physical index sets fixed while varying \(0\le\tau\le v\).

Use \(X_i=a_i\) forward from \(-1\), \(X_i=b_i\) in reverse from the moving escape endpoint. The central critical sites start at indices 6 and 9 respectively. Set
\[
 u_i=|X_i(0)|,\quad c_i=5/8+i/2,\quad d=.253,\quad f=1.3 .
\]
Then \(u_i\le d,\ u_i c_i\le f\). Indeed \(|a_6(0)|<.201,\ b_9(0)<d\) by Theorem 45, and the reciprocal increments are at least \(1/2\) on the negative chain and \(1/(2+d)\) on the positive chain. Both exceed \(1/(2f)\). On retained sites \(|X_i(\tau)|\le u_i\), and on omitted critical sites \(u_i^2\le3v\). This includes the convention of assigning a zero start to the reverse chain.

The real parameter derivative bounds of Theorem 45 extend to
\[
 |X'_i|\le c_i,\quad |X''_i|\le 2c_i^3,\quad
 |X'''_i|\le12c_i^5,\quad |X_i^{(4)}|\le120c_i^7 .
\]
The fourth derivative costs an additional \(4X'X'''+3(X'')^2\) in the forward recursion and its negative in the reverse numerator. This is at most \(60c_i^6\) in absolute value using the larger index on each edge. Above the escape endpoint the inverse division is by at least \(9/5\), hence the initial cost there is at most \(60c_0^6/(4/5)=120c_0^7\). Use finite descents and take limits as in Theorem 39. Finally \(120c_0^7+60i c_i^6\le120c_i^7\). Write \(g=2f^3,\ h=12f^5,\ z=120f^7\) for the resulting bounds after multiplication by \(u_i^3,u_i^5,u_i^7\).

Write \(e_{ij}=[x^i\tau^j]U_\tau(x)\). For the following sums take \(i+2j\le64\), and add \(\delta=10^{-12}\) to each sum. Define
\[
\begin{aligned}
 D_{jk}&=\delta+\sum_i |e_{ij}| k!\binom ik d^{i+2j-10}
         &&(0\le j\le3,\ 0\le k\le4-j),\\
 A_*&=\delta+\sum_{j\ge4,\ i\ge2}|e_{ij}|d^{i-2}10^{4-j},&
 B_*&=\delta+\sum_{j\ge4,\ i<2}|e_{ij}|d^i10^{5-j}.
\end{aligned}
\]
The polynomial difference has weight at most 40. As in Theorem 45 the absolute norm of \(\mathcal E\) at radii \(3/4,9/16\) is below 12. The omitted weights cost at most \(12\cdot65^4d^{-10}(4d/3)^{65}\) for the derivative sums and \(12\cdot3^{10}(4/9)^{65}\) for either higher-layer sum. Both are below \(\delta\). For the latter comparison use \(d<1/3,\ v<1/9\), and note that \(i<2\) requires \(j\ge 11\) for a nonzero entry with weight at least 22.

The low layers have twelve spare powers, since the first possible weight is 22. Thus for \(|x|\le u\le d\), \(U_j=[\tau^j]U_\tau\),
\[
\begin{split}
 |U_j^{(k)}(x)| &\le D_{jk}\,u^{10-2j-k}(u/d)^{12},\\
 \left|\sum_{j\ge4} U_j(x)v^j\right|&\le (A_*u^2+B_*v)v^4 .
\end{split}
\]
Define the chain-rule constants
\[
\begin{aligned}
 R_2&=D_{20}+fD_{11}+(gD_{01}+f^2D_{02})/2,\\
 R_3&=D_{30}+fD_{21}+(gD_{11}+f^2D_{12})/2\\
    &\quad+(hD_{01}+3fgD_{02}+f^3D_{03})/6,\\
 R_4&=fD_{31}+(gD_{21}+f^2D_{22})/2
       +(hD_{11}+3fgD_{12}+f^3D_{13})/6\\
    &\quad+\big(zD_{01}+(4fh+3g^2)D_{02}+6f^2gD_{03}+f^4D_{04}\big)/24,\\
 R_c&=81D_{00}+27(D_{10}+fD_{01})+9R_2+3R_3 .
\end{aligned}
\]
On retained starts Taylor's theorem through degree \(3-j\) for the composed \(U_j\) gives total low-layer loss at most \(v^4R_4 u_i^2(u_i/d)^{12}\) per start, using \(0\le\tau\le v\). For example the term with \(X^{(4)}\) costs \(D_{01}u_i^9(u_i/d)^{12} z u_i^{-7}/24\) in units of \(v^4\). On omitted starts use \(u_i^2\le3v\) on the four critical terms, replacing \(R_4\) by \(R_c\). The two sets are disjoint.

The sum of \(u_i^2\) over both critical tails is below one. A stronger estimate follows by separating the first reverse term. Since \(b_{10}(0)<.228\), telescoping squares gives
\[
 \sum u_i^2(u_i/d)^{12}
 \le .402(.201/d)^{12}+d^2+2d(.228/d)^{12}=:D_*<.235 .
\]
The number of retained starts times \(v\) is below two. The exact sums in fourth.py now give
\[
 A_*+2B_*+\max(R_4,R_c)D_*<.00015 .                       \tag{2}
\]

## The first six and final eight edges

Apply the analytic bound of Theorem 45 to the long expression for \(S\) on the product of its ellipse \(\rho=6/5\) and \(|\tau|\le R=4/25\), with \(M=10^8\). This bound only concerns the outer terms. Real restrictions on the central sites play no role in this continuation. Use the short identity at the origin to compute \(S_j=[\tau^j]S\) through degree 96 at \(n=272\) cosine nodes. For \(u=1/10,\ q=u/R\), the two allowances in units of \(v^4\) are
\[
 \frac{Mq^{97}}{u^4(1-q)}<4.3\cdot10^{-8},\qquad
 \frac{4M\rho^{1-n}}{(\rho-1)R^4(1-q)}<3\cdot10^{-9}.
\]
In the first expression the worst value is at \(u\) because every remaining power after division is positive. In the second we sum the interpolation errors starting at degree four, including the constant power after division.

For each degree take the cosine mean plus or minus the absolute sum of all nonconstant coefficients, as intervals. Starting from zero, multiply the interval by \([0,u]\) and add the next coefficient interval, working from degree 96 down to four. This retains the negative sign of the fifth coefficient. Add both allowances symmetrically at the end. With 1100-bit node expansions and a 180-bit transform, fourth.py gives
\[
               .04534<\sum_{j\ge4} S_j(r)v^{j-4}<.04957 .
\]
Combining this with (2) proves (1), since the coefficients of the combined infinite critical sums and \(S\) agree with Theorem 39 through degree three. \(\square\)

# The extrema of the third coefficient

Put \(G_3(\alpha)=\Xi_3(2^\alpha)\), with period one. Here \(\Xi_3\) is the coefficient of \(v^3\) in Theorem 39. Its oscillation is smaller than that of the preceding coefficient and reaches its extrema at different phases.

**Theorem 48 (third coefficient).** On one period \(G_3\) has a unique maximum and a unique minimum. Both are nondegenerate. The maximizing and minimizing phases in \([0,1)\) are within \(10^{-22}\) of \(0.7271028392242058769687\) and \(0.2271039265341822839058\), respectively, and
\[
\begin{aligned}
 -.06321610343907608261304171 &<\max G_3<-.06321610343907608261304170,\\
 -.06321610372965002347520991 &<\min G_3<-.06321610372965002347520990 .
\end{aligned}
\]
The five functions \(1,\ \Phi(t)+\log_2 t,\ \Xi(t),\ \Xi_2(t),\ \Xi_3(t)\) are linearly independent on \(1\le t\le2\).

## The cubic coefficient on a moving site

**Proof.** Use the chains and the subtraction polynomial of Theorem 44, now retaining four layers \(P_j\) through weight \(m=32\). Write \(C_j,B_j\) for the scalar Taylor coefficients of \(C,B\), and \(U_j\) for the coefficients of the residual. For \(0\le j\le3\) set
\[
\begin{split}
 D_j(x)&=2\sum_{a=0}^j\frac{(-1)^a C_{j-a}}{(2a+1)x^{2a+1}}
    -2B_j\log|x|+\sum_{a=1}^j\frac{(-1)^a B_{j-a}}{a x^{2a}},\\
 Z_j(x)&=D_j(x)+P_j(x).
\end{split}
\]
Here \(D_j=[v^j]H_v\) by the series for the arctangent and logarithm. Use the holomorphic logarithm in the right half-plane for positive sites continued to complex arguments. At a moving site \(x\ne0\), denote the first three ordinary derivatives in \(v\) at zero by \(h,k,l\). For any four layers \(V_j\) define
\[
\begin{split}
 I_3[V](x,h,k,l)={}&V_3(x)+hV_2'(x)
           +\tfrac12\big(h^2V_1''(x)+kV_1'(x)\big)\\
       &+\tfrac16\big(h^3V_0'''(x)+3hkV_0''(x)+lV_0'(x)\big).
\end{split}
\]
This extracts the cubic Taylor coefficient of the composition. As in Theorem 40, the two finite chains telescope before taking the parameter coefficient. With the derivative arguments understood,
\[
 \Xi_3(t)=I_3[Z](b_N)-I_3[Z](a_N)
       +\sum_{i\ge N} I_3[U](a_i)+\sum_{i>N} I_3[U](b_i).
\]
In particular the negative tail includes its terminal site, whereas the positive tail begins one index later.

On the negative chain start at \((-1,0,0,0)\) and use
\[
 \big(F_0(x),\ (1+x)h+1/2,\ (1+x)k+h^2,\ (1+x)l+3hk\big).
\]
On the positive chain start twelve levels above the escape endpoint with
\(y\in 2\exp(1024t)+[-2,0]\), \(h,k\in[-1,1]\), \(l\in[-2,2]\) in the \(y=1+x\) coordinate. These bounds follow from Theorems 39 and 45. In particular the third derivative bound above the endpoint is \(3(5/8)(125/256)/(4/5)<2\). Reverse \(12+N\) steps, updating in order,
\[
 y\gets\sqrt{2y-1},\qquad h\gets(h-1/2)/y,\qquad
 k\gets(k-h^2)/y,\qquad l\gets(l-3hk)/y .
\]
These formulas follow by differentiating \(2y_{\rm next}=1+y^2+v\) prior to evaluating at zero.

## Absolute tail bounds

Take \(N=1024\). The exact calculation in phase3.py uses phasepoly.py. It verifies that \(U_j\) starts in degree \(34-2j\) or higher, and, writing \(p_{ij}=[x^i]P_j,\ y_*=5/8\), that
\[
  4+\sum_{j=0}^3\sum_{i=1}^{32-2j}|p_{ij}|\,y_*^i
    \left(1+\sum_{a=0}^3\binom ia (2y_*)^{-a}\right)<100 .
\]
This bounds the absolute coefficient norm of every \(U_j\) at radius \(1/2\). Indeed the series of Theorem 44 give a bound of four for each of the first four layers of \(\mathcal E_v\) at that radius. The two polynomial terms are bounded by substituting \(x\) and \(F_0(x)+v/2\), using the norm \(y_*\) of \(F_0\). For \(q=2|x|\le1/4\), it follows that
\[
 |U_j^{(d)}(x)|\le100\cdot68^d q^{34-2j-d},
 \qquad 0\le d\le3-j .
\]
Indeed the falling factorial of the degree times the remaining geometric power decreases from the first allowed degree. Put \(A=|hx|,\ D=|kx^3|,\ E=|lx^5|\). Then
\[
\begin{split}
 |I_3[U]|&\le M(A,D,E) q^{28},\\
 M(A,D,E)&=100\big(1+136A+2\cdot68^2 A^2+4\cdot68D\\
 &\hspace{42pt}+\tfrac43\,68^3 A^3+8\cdot68^2 AD+\tfrac{16}3\,68E\big).
\end{split}
\]

With \(c_i=1+i/2\), the recursions give \(|h_i|\le c_i,\ |k_i|\le(i+1)c_i^2,\ |l_i|\le3(i+1)^2c_i^3\). For the last bound, the additional cost at step \(i\) is at most \(3(i+1)c_i^3\), since the reverse denominator has magnitude at least one and the forward multiplier is at most one. The real critical heights satisfy \(|x_i|\le4/(i+1)\), so \(M\le M(4,64,3072)<10^{10}\). The tails have \(q\le 1/128\), and the sum of the squared heights is at most \(12/N\) by telescoping. Thus the total absolute error is bounded by
\[
             10^{10}\cdot(48/N)\,128^{-26}<8\cdot10^{-47}.
\]

## Complex continuation and the Fourier certificate

Use the holomorphic endpoint construction of Theorem 44 on \(-1/20\le\Re\alpha\le1+1/20,\ |\Im\alpha|\le1/2\). The same bound for the third derivative at the escape endpoint holds by the descending recurrence and \(|y_i|\ge9/5\) above that endpoint. Each subsequent reverse step at \(v=0\) remains in the open right half-plane in \(x\) and \(|1+x|>1\). Thus the bounds with \(c_i\) still hold. In this rectangle \(1/(i+2)\le|b_i|\le32/i\) for \(i\ge1\). Hence
\[
 M\le M(48,147456,3\cdot64^2\cdot48^3)<10^{14}.
\]
The positive residual series converges uniformly, since its terms are bounded by \(10^{14}(64/i)^{28}\) for \(i>N\). Its tail costs less than one. The negative series is constant in \(\alpha\).

At either terminal site \(|x|^{-1}\le1026,\ |x|\le1/8,\ |h|\le513,\ |k|<3\cdot10^8,\ |l|<5\cdot10^{14}\). For instance, the displayed formula for \(D_j\) gives
\[
     |Z_j^{(d)}(x)|\le 10^4\cdot2000^{2j+1+d},\qquad 0\le d\le3-j .
\]
Here \(|\log x|<10\) on the continued positive sites and the same bound holds for \(\log|x|\) on the negative chain. For the polynomial part one can use \(100\,d!\,2^d\) by the norm estimate at radius \(5/8\). Substitution in \(I_3[Z]\) gives \(|G_3|\le10^{28}\) on the rectangle. The extension glues periodically by the same shift as in Theorem 44. Indeed \(b_{i+1}(v,2t)=b_i(v,t)\) near the real overlap, so the limiting endpoint coefficients agree there. The identity theorem gives periodicity on the complex overlap.

Use the real Fourier polynomial with frequencies zero through 63 obtained from 128 equally spaced samples, as in Theorem 44. For the function and its first two derivatives the error, including folded frequencies, is bounded by
\[
       8\cdot10^{28}(7\cdot64)^3\,22^{-64}<10^{-48}.
\]
The check thirdwave.py uses 384-bit ball arithmetic for the samples, the transform, and all signs. The amplitude of the first harmonic lies between \(1.4528\cdot10^{-10}\) and \(1.4529\cdot10^{-10}\). For derivative orders \(d=0,1,2\), the sum of the absolute sine and cosine coefficients at frequencies \(j\ge2\), weighted by \(j^d\), plus the Fourier allowance, is below \(2.38\cdot10^{-15}\). This uses derivatives divided by \((2\pi)^d\). Thus the two arcs in the proof of Theorem 44 each contain at most one critical point, with strict curvature there. The derivative has signs negative, positive and negative at \(0,1/2,1\). Bisecting the two brackets 94 times and evaluating on the final intervals gives the stated bounds.

## Separating the periodic corrections

Evaluate the five functions in the order of the theorem at
\[
                     1,\quad 9/8,\quad 5/4,\quad 3/2,\quad 7/4.
\]
Use Theorem 35 at 150 bits for \(\Phi\), Theorem 40 with degree 60 and grid precision 360 for \(\Xi\), Theorem 44 for \(\Xi_2\) and the present bound for \(\Xi_3\). Subtract the first row from each later row. The signed sum of the 24 products in the remaining determinant of size four, with interval evaluation of the logarithms and all arithmetic, gives
\[
                   -2.050\cdot10^{-47}<\det<-2.049\cdot10^{-47}.
\]
The strict separation from zero proves linear independence. \(\square\)

# Sharpness and the inverse expansion

Define the cubic analogue of Theorem 43 by
\[
 R_3^*(J,t)=
 \frac{\lambda C_{[3]}(v)-J-\Phi(t)-v\Xi(t)-v^2\Xi_2(t)}{v^3}.
\]

**Theorem 49.** For \(J\ge20\),
\[
 \Xi_3(t)<R_3^*(J,t)<-.039,\qquad
 \sup_{J,t}|R_3^*(J,t)|=-\min G_3 .
\]
The same supremum holds with \(C\) in place of \(C_{[3]}\). Neither supremum is attained at a finite index. There is just one limiting worst phase modulo one.

Put \(H=J+\Phi(t)\), \(p=4\pi^2\), \(a_j=p^j C_j\), \(b_j=p^j\Xi_j(t)\), where \(\Xi_1=\Xi\). Then, uniformly,
\[
\begin{aligned}
 \lambda={}&H-a_1H^{-1}+b_1H^{-2}-(a_1^2+a_2)H^{-3}\\
 &+(3a_1b_1+b_2)H^{-4}
   -(2a_1^3+4a_1a_2+2b_1^2+a_3)H^{-5}\\
 &+\big((10a_1^2+5a_2)b_1+5a_1 b_2+b_3\big)H^{-6}
   +O(H^{-7}).
\end{aligned}\tag{3}
\]
The coefficient of \(H^{-6}\) lies outside the real linear span of all preceding inverse-power coefficients, even after adjoining one and \(\Phi(t)+\log_2 t\).

**Proof.** The integral argument of Theorem 43 gives
\[
 0<C_{[3]}-C<\tfrac{33953}{3628800}v^4,\qquad
 0<C-C_{[6]}<v^7/200 .
\]
Indeed \(C_4=-33953/3628800\) and \(C_7=132282840127/31384184832000\). In \(R_3^*\) the excess over \(\Xi_3\) is positive by (1) and at most
\[
          .04972v+\tfrac{33953}{3628800}\lambda v
          < .004972+2\cdot\tfrac{33953}{3628800}.
\]
Use Theorem 48 for the strict upper bound. The excess with analytic normalization is smaller and still positive. Both tend to zero uniformly as \(J\to\infty\) since \(\lambda v=2\pi\sqrt v\). Compactness and the unique minimum in Theorem 48 give the assertion about the worst phase.

For the expansion, (1) and \(v=p/\lambda^2\) imply
\[
 H=\lambda+\sum_{j=1}^3
      \left(a_j\lambda^{1-2j}-b_j\lambda^{-2j}\right)+O(\lambda^{-7}).
\]
Set \(x=1/H,\ D=\lambda/H\). Multiply by \(xD^6\) to obtain, up to \(O(x^8)\),
\[
 D^7-D^6+a_1x^2D^5-b_1x^3D^4+a_2x^4D^3-b_2x^5D^2
                  +a_3x^6D-b_3x^7=0 .
\]
Starting at \(D=1\), the coefficient of each new degree enters with multiplier one. Equating degrees two through seven gives (3). Both the exact ratio and this polynomial tend uniformly to one. The derivative in \(D\) of the last display tends uniformly to one between them, so the coefficient comparison gives an actual \(O(x^8)\) error in \(D\).

There is a potential dependence through \(b_1^2\) in the term of order five. Append the column \(\Xi^2\) and the point \(15/8\) to the determinant of Theorem 48. Equivalently replace the last column by \((\Xi-\Xi(1))^2\) before deleting the constant column and differencing from the first row. With these six rows in order the full determinant satisfies
\[
                    -2.472\cdot10^{-67}<\det<-2.471\cdot10^{-67}.
\]
This calculation uses the rational intervals below. Specifically ninth.py uses 160 bits for the profile, 268 for the logarithms, degree 58 and precision 340 for \(\Xi\), and degrees 64 and 66 for the next two coefficients. It bounds the signed sums over all 24 and 120 permutations, checking both determinants. Since the coefficient of \(\Xi_3\) in (3) at order six is \(p^3\ne0\), this proves the claim. This is linear independence. No assertion about algebraic independence is needed. \(\square\)

# A rational ninth-order inverse window

**Theorem 50.** On normalized rational input \(1\le t\le2\), \(J\ge20\), the routine ninth in ninth.py returns a positive rational enclosure of \(G^{-1}(t2^{-J})\) of relative width \(O(J^{-9})\), uniformly in \(t\). Its bit cost is polynomial in the input bit lengths.

## Computing the third coefficient to variable precision

**Proof.** For any integer \(m\ge24\), take \(N=32m,\ d=4m+96\), and grid spacing \(\epsilon=2^{-d}\). Use the first four layers of the weight \(m\) subtraction polynomial. Set \(r=1/m,\ y=r+r^2/2,\ a=m+2\) and
\[
 L=4+\sum_{j=0}^3\sum_{i=1}^{m-2j}|p_{ij}|
       \left(2y^i+\sum_{k=1}^{\min(i,3)}\binom ik y^{i-k}2^{-k}\right).
\]
This bounds each residual layer at radius \(r\) by the same absolute norm calculation as in Section 2. Each starts in degree at least \(m+2-2j\), by the weighted cancellation of Theorem 39. For \(q=m|x|\le1/8\),
\[
 |U_j^{(k)}(x)|\le L (ma)^k q^{m+2-2j-k},\qquad 0\le k\le3-j.
\]
Here the falling factorial times the remaining geometric power decreases with the degree. On real critical tails the bounds from Theorem 45 give \(|hx|\le3,\ |kx^3|\le54,\ |lx^5|\le12\cdot3^5\), where \(h,k,l\) again denote site derivatives. Substitution into \(I_3[U]\) bounds each term by \(Lq^{m-4}\) times
\[
 K=1+3am^2+(\tfrac92a^2+27a)m^4
                 +(\tfrac92a^3+81a^2+486a)m^6 .
\]
For instance \(hk\,U_0''/2\) costs at most \(81a^2m^6Lq^{m-4}\). Summing squares gives a two-tail allowance
\[
                LK\,\frac{12m^2}{N}8^{6-m}.                       \tag{4}
\]

The scaled coefficient argument of Theorems 42 and 46 iterates once more. To be explicit, on solving at \(x^{i+1}\) for a given layer, the influence of \(p_{i-s,j}/m^{i-s}\) on \(p_{ij}/m^i\) is bounded by
\[
 \frac{2}{i\,m^s}\binom{i-s}{s+1}2^{-s-1}
        \le\frac{1}{2^s(s+1)!}\qquad (s\ge1).
\]
The sum is below \(1/3\). If earlier scaled layers are polynomially bounded, each derivative of order at most three has polynomial norm at \(y\) because \((my)^m<2\). Thus the inhomogeneous term at \(r\) is polynomially bounded, including the factor at most \(2m\) for solving the next slot. Induction over the four layers gives polynomial \(L\). The triangular recurrence has polynomially many edges of polynomial bit size, and a path uses each edge at most once. The denominator argument of Theorem 46 applies unchanged.

Round the real chain recursions of Section 2 outwards as in Theorem 46, starting at height level \(2+\lceil\log_2 d\rceil\) with the exponential bounds there. Initially \(l=0\) on the left and \(l\in[-2,2]\) on the right. In reverse the code uses all four products of the new \(h,k\) endpoints for \(hk\) and both positive divisor endpoints for each end of the numerator. In the forward direction all three derivative intervals are nonnegative.

For completeness let \(Y_j\) be the new lower reverse ordinate and \(H_j=\prod_{i=1}^jY_i\). The height and first two derivative intervals coincide with those in Theorem 46. They have relative ordinate width at most a polynomial times \(\epsilon\), and derivative widths at most a polynomial times \(H_j^{-1}+\epsilon\). The new third derivative is polynomially bounded by accumulating \(3|hk|\) over \(O(m)\) steps with divisors above one and adding at most \(2\epsilon\) per rounding. Its width \(e_j\) therefore satisfies, for some polynomial \(P\),
\[
 e_j\le e_{j-1}/Y_j + P(m)(H_j^{-1}+\epsilon).
\]
The product uncertainty uses the newly computed derivatives. Transport from step \(i\) to \(j\) multiplies by \(H_i/H_j\le1\), turning \(H_i^{-1}\) into \(H_j^{-1}\). The first two divisors already have product greater than \(1/\epsilon\). Hence the terminal width is polynomial times \(\epsilon\), as on the forward side by nonexpansion. Terminal magnitudes of the site lie in \([1/(2N),5/N]\). Inverse powers through seven have polynomial sensitivity there. Use monotonicity and the logarithm bounds of Theorem 35. For the polynomial derivatives, the scaled coefficient bounds and \(5m/N<1\) bound the absolute Horner sums and sensitivity by polynomials. Each rational endpoint evaluation has polynomial bit cost by the same denominator bounds and \(O(m)\) Horner operations with a fixed dyadic input. Adding (4) and rounding out gives width \(O(\operatorname{poly}(m)8^{-m})\).

## Four updates

Since \(\lambda v<2,\ v<1/10\), replacing \(C\) in (1) by \(C_{[6]}\) subtracts less than \(0.0001\) in units of \(v^4\). Thus
\[
 \lambda\in H+v\Xi+v^2\Xi_2+v^3\Xi_3+[.045,.050]v^4
                      -\lambda(C_{[6]}(v)-1).
\]
Take \(n=\operatorname{bits}(J)\) and \(d_0=10n+16\) for the profile and \(\pi\). For the three coefficients take respectively
\[
                  m=3n+18,\quad 2n+22,\quad n+26
\]
with grid precisions \(4m+96\). By Theorems 42, 46 and (4), the widths are \(O(J^{-6}), O(J^{-4}), O(J^{-2})\). Start with \([J,J+3]\) and compute \(v=(2\pi/\lambda)^2\) from the current interval at each step. Evaluate the right side by interval operations, round out to spacing \(2^{-d_0}\) and intersect with the current interval. The true value is retained. A width \(w\) gives width \(O(wJ^{-3}+2^{-d_0}J^{-2})\) for \(v\). The explicit factor \(\lambda\) multiplying terms starting at degree one costs \(O(wJ^{-2})\), and the four coefficient intervals each cost \(O(J^{-8})\) or less. Thus the new width is \(O(wJ^{-2}+J^{-8})\). Four updates give \(O(J^{-8})\), and final inversion gives the claimed relative width. \(\square\)

\clearpage
## Reproducing the bounds

The four scripts have different jobs. To audit the proof in order, use the following checks.

* In fourth.py, verify the weighted middle estimate (2) and the outer computation with independent interval coefficients. The central upper bound is below \(0.000139\). The two outer allowances are below \(4.3\cdot10^{-8}\) and \(3\cdot10^{-9}\). The program imports phaseguard.py for the finite chains and phasepoly.py for rational coefficients.
* In phase3.py, first verify the four exact cancellations, then the two-derivative and three-derivative products used in the tail bounds. The printed endpoint intervals at \(t=1,2\) must overlap. Periodicity itself uses the analytic identity in Section 2.
* In thirdwave.py, the finite coefficients include the errors from evaluation at all 128 nodes. The \(10^{-48}\) allowance controls the difference between exact interpolation and the analytic function, including the derivatives. The program checks the two derivative signs in each bracket before bisection. The determinant at the end includes the logarithmic adjustment in the second column.
* In ninth.py, the variable-precision calculation uses separate rational intervals for all four site coordinates. The program checks both determinants, compares 28 windows against direct inversion at 128 bits, and checks six examples against the previous window. Direct inversion is only used in these tests.

For example, from the Notes directory,
\begin{verbatim}
    from fractions import Fraction
    from ninth import ninth
    low, high = ninth(Fraction(4, 3), 10000)
    relative_width = high / low - 1
\end{verbatim}
The input exponent here is \(J\), so the target escape rate is \((4/3)2^{-10000}\). There is no need to construct that fraction.


Run the scripts with assertions enabled from the Notes directory. The first three checks use python-flint. The last uses only the Python standard library and also checks the two determinants. The relative widths below are rounded upwards at \(t=1\).

|Exponent \(J\)|Seventh order|Ninth order|
|---|---|---|
|20|\(4.12\cdot10^{-6}\)|\(9.87\cdot10^{-8}\)|
|100|\(6.78\cdot10^{-11}\)|\(7.11\cdot10^{-14}\)|
|\(10^4\)|\(7.49\cdot10^{-25}\)|\(8.12\cdot10^{-32}\)|
|\(10^6\)|\(7.50\cdot10^{-39}\)|\(8.13\cdot10^{-50}\)|

The comparison measures interval width for the inverse problem alone. It gives no timing comparison. The finite certificates rely on the arithmetic implementations. The accompanying Lean development concerns earlier parts of the phase analysis.
