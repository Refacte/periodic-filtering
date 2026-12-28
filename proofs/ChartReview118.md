# Theorem 164, an audit and larger certified chart domains

[Original statement](Stationary117.tex) · [Original proof](Radius117.md) · [Original program](../computations/radius117.py) · [New verifier](../computations/chart118.py) · [New transcript](../computations/chart118.log)

The theorem survives. This review retains the analytic identification of the physical parameter germs and exact pole removal of Section 420. The calculation below uses a second factorization of the pencil, a different bound on its inverse, a positive rational majorant for the exponential remainder and fixed-denominator integer convolution. The original and new proofs share the analytic inputs, the raw chart equations and the FLINT library.

## 1. Audit against the original files

Line numbers include blanks. Put \(a=\alpha,\ c=\tanh a,\ r=e^{-4a},\ b=\sinh a,\ g=\cosh a,\ d=ag-b,\ z=-\sqrt{1-\epsilon},\ x=z^n,\ h=-\log(1-\epsilon)\). In this note \(b\) is the hyperbolic sine, \(\beta\) is the analytic time exponent, and \(r\) is the block multiplier. The two raw unknowns are excess width \(A\) and center \(T\), in the normalization \(T_1=1\). We reserve \(D\) for the mesh radius, \(s\) for the spatial radius and \(M\) for spatial degree.

**Statement, Stationary117 lines 146–161, Radius117 lines 7–22 and radius117.py lines 7–31.** The sum uses two separate suprema at each spatial degree. It is stronger than taking a supremum after summing. The two sign boundaries are motivational and do not enter the proof. The parameter estimates at .01 are bounds on sums of absolute coefficients including the powers of .01, by the last section of [Gauge117](Gauge117.md). After removing the exact constant, restriction from .01 to \(D\) multiplies the bound by at most \(100D\). The coefficient norm bound .012443 for \(a-a_c\) and \(|a_c-.957504|<10^{-7}\) indeed fit the two original boxes. The positive critical root is isolated by strict concavity of \(\tanh(2a)-a\) on \(a>0\) and the indicated sign change. The bounds on \(\ell_*,\beta\) and \(\epsilon T_3\) apply to the analytic scale, time exponent and scaled raw cubic. The latter is distinct from the cubic center of the regular chart. Some of the original comparisons upstream are printed values rather than explicit assertions. The new checker tests those recorded enclosures as inequalities. It still uses the analytic proof of the enclosures.

**Stationary117 lines 163–168, Radius117 lines 24–49 and radius117.py lines 23–28, 46–62.** Define \(p_0=2+c,\ p_1=2-c,\ P=p_0+p_1x,\ Q=x-1\). The second row is \(U=u_0+u_1x,\ V=v_0+v_1x\) with
\[
 (u_0,u_1)=(ab-p_1d,-r(ab+p_0d)),\qquad
 (v_0,v_1)=(d-p_1ab,-r(d+p_0ab)).
\]
These are the derivatives at equilibrium of the second row described below. The determinant \(PV-QU\) has linear coefficient \(p_0v_1+p_1v_0+u_1-u_0\) and quadratic coefficient \(p_1v_1-u_1\). Its zero at \(x=z\) follows from the physical rate equation, continued analytically in the mesh disk. The lower bound on the remaining factor uses \(X_n=(1+D)^{\lceil n/2\rceil}\). For odd \(n\) write \(z^n=z(1-\epsilon)^{(n-1)/2}\) and use \(|z+1|\le1-\sqrt{1-D}\le D\) to get \(|x-(-1)^n|\le X_n-1\). For even \(n\) the binomial theorem suffices. The original \(d_1,d_2\) test is on the entire disk.

For the first factor \(x-z=z((-1)^{n-1}e^v-1)\), \(v=-(n-1)h/2\), one must include \(|z|\ge1-D\), as in radius117.py. The power series for \(h\) gives \(2D-L\le |h|\le L\) on the circle, \(L=-\log(1-D)\). The lower estimate is not asserted throughout the disk. Inside the punctured disk \(h\ne0\) and \(|v|<\pi\) exclude every further resonance. On the boundary the odd estimate uses the exponential half power and \(2-\sinh(t)/t\) with \(t=(n-1)L/4\), obtained by subtracting the nonconstant absolute sum. The even estimate follows from \(|\cosh(a_1+i a_2)|^2=\sinh^2 a_1+\cos^2 a_2\). Both are positive for the claimed finite range. The degree-one row denominator is controlled separately.

**Radius117 lines 51–85 and radius117.py lines 32–45, 63–73 and 93–99.** Before taking absolute values the nonlinear contribution of the first row is \(Q[AT]_n\). Indeed its two local products have opposite signs and the delayed product at spatial order \(n\) carries \(z^n\). For the second row set
\[
 G(A)=\cosh(a(1+A)),\quad F(A)=\frac{\sinh(a(1+A))}{1+A},\qquad
 R_\pm=e^{aT}\big(G+(c\pm2-T)F\big).
\]
The residual in this row is the part of \(R_- -rx R_+\) of total field degree at least two, evaluated at spatial order \(n\). Multiplying the expansion of \(F\) by \(1+A\) gives
\(F_0=b,\ F_1=d,\ F_2=ba^2/2-d,\ F_3=ga^3/6-F_2\).
The coefficient of \(A^iT^j\) in \(R_\pm\) equals
\[
 (G_i+(c\pm2)F_i)a^j/j!-
 \boldsymbol{1}_{j\ge1} F_i a^{j-1}/(j-1)!.
\]
This confirms the factor \(j/a\) in the old implementation. The list of mixed tensors there has orders \(T^2, AT,A^2,T^3,AT^2,A^2T,A^3\). Both convolutions involving a square use the appropriate square from earlier slots. The reuse of the variable d for a first-row residual in the loop is harmless because the tensors have already been formed.

Integration of \(a\cosh(au(1+A))\) from \(u=0\) to 1 gives the removable \(F\). For \(|a|<1\) its coefficients cost at most \(\sinh(1)/i!\) and those of \(G\) cost at most \(\cosh(1)/i!\). For \(Y=A+T\) using nonnegative bounds in place of the fields and \(W_j=\sum_{k\ge j}Y^k/k!\), the contribution of the factor \(-T\) is bounded using \(YW_3\). The remaining factors contribute \(W_4\). The recurrence \(W_j'=Y'W_{j-1}\) implements the required degree shift. In particular \(W_{j-1}(0)=0\) for each differentiated remainder used in the code. Thus omitting the current order of \(Y\) in the sums is valid.

**Radius117 lines 87–96 and radius117.py lines 74–94.** At the first order the denominator \(2c+p_1(z+1)\) is a unit. For later orders let \(d_*=Q[AT]_n\) and \(h_*\) be the nonlinear second-row term. The right sides of the two-row linear system are \(-d_*,-h_*\), hence
\[
 A_n=(Qh_*-Vd_*)/\Delta,\qquad T_n=(Ud_*-P h_*)/\Delta.
\]
At order two \([AT]_2=A_1\), and the three quadratic monomials become \(1,A_1,A_1^2\). Both signed numerators in the old routine match these identities. Every occurrence of a shared rectangle may range independently in interval evaluation. In particular \(z+1\) and \(x-1\) at degree two need only belong to the prescribed rectangle. At degree three one uses the bound on the analytic \(\epsilon T_3\) only on \(|\epsilon|=D\), then the first row to control \(A_3\). The factor \(1/D\) is essential.

**Stationary117 lines 170–174, Radius117 lines 98–108 and radius117.py lines 100–107.** On the nonzero circle the regular chart is the raw series composed with \(\ell_*\xi(1+\xi^2/h)^{-\beta}\) degree by degree. The factor at degree \(i+2k\) is \(\ell_*^i\binom{-i\beta}{k} h^{-k}\), exactly the raw substitution in prefix114.py with the earlier powers of \(\epsilon\) restored. The bound \(|\binom{-\beta}{k}|\le1\) applies to a single inner series. Raising its majorant to the power \(i\) supplies the coefficient bounds for the full composition. Directly bounding \(|\binom{-i\beta}{k}|\) by one would be incorrect. Positive summation before truncating bounds the separate coefficient suprema, since all the majorizing series coefficients are independent of the point on the circle. Only after composition does one use the removable singularity from [Section 420](../paper/Regular105.tex) and [the exact matching argument](Identity-review105.md). The maximum principle then applies separately to each regular coefficient. This argument does not require a common radius of convergence of the full spatial chart.

## 2. An independent recurrence and enlarged domains

Write
\[
 B_M(D,s)=\sum_{i=1}^M s^i\left(\sup_{|\epsilon|\le D}|A_i^{\rm reg}|+
                         \sup_{|\epsilon|\le D}|T_i^{\rm reg}|\right).
\]
Under the same analytic inputs as Theorem 164 the following strict bounds hold. Every bound also holds at smaller positive radii and smaller spatial degrees by monotonicity.

| Mesh \(D\) | Spatial \(s\) | \(M\) | Upper bound on \(B_M\) |
|---:|---:|---:|---:|
|.002|.010|641|.042|
|.003|.012|1651|.051|
|.004|.012|1251|.048|
|.005|.014|1051|.057|
|.006|.017|951|.075|
|.006|.018|999|.084|
|.006|.019|951|.098|
|.008|.018|641|.076|
|.008|.020|641|.092|
|.009|.021|641|.098|
|.009|.022|641|.111|

**Analytic inputs and spatial scaling, chart118.py lines 9–41.** Let \(\gamma=100D\). The bounds at .01 of [the parameter calculation](../computations/gauge117.log) and the exact constants at zero give
\[
 |a-.957504|\le 10^{-7}+.012443\gamma,\quad
 |\ell_*|\le E=1.5608+.03205\gamma,\quad
 |\beta|\le B=.5+.00962\gamma,\quad
 |\epsilon T_3|\le C_3=.205249+.003306\gamma.
\]
In particular \((2\cdot.20524846)^{-1/2}<1.5608\) and \(\beta(0)=1/2\). The comparison \(D/.01\) uses the nonconstant Wiener norms exactly as in Part 1. The checker tests the digest and reads the actual interval endpoints of the recorded analytic inputs. The digest controls the identity of the table only.

Since \(|\binom{-\beta}{k}|\le (B)_k/k!\) with the rising product \((B)_k\), the tighter inner majorant is
\[
 X=E s\left(1-\frac{s^2}{2D-L}\right)^{-B}.
\]
Compute the nonnegative raw bounds already scaled by \(X^n\) at order \(n\). This commutes with convolution. For the parameter bounds, enclose the rate disk by its square and subdivide that square into 64 closed congruent squares with outward rounding.

**Reciprocal factors, lines 42–81 and 91–104.** Direct multiplication gives
\[
 \Delta_0=p_0v_0+u_0=2cd+(c^2-3)ab,\qquad p_1v_1-u_1=r\Delta_0 .
\]
Using the exact zero at \(z\), the polynomial factors as
\[
 \Delta(x)=\Delta_0(1-x/z)(1-rzx).
\]
The checker bounds \(|\Delta_0|\) from below over the 64 rate squares. Put \(v=-(n-1)h/2,\ w=(n-1)L/2,\ m=(n-1)(2D-L)/2,\ y=x/z\) and \(X_n=e^{nL/2}\) in this new proof. We have \(|x|\le X_n\), \(|x-(-1)^n|\le X_n-1\) by the exponential series, and
\[
 |1-rzx|\ge 1-|r|e^{(n+1)L/2}=D_2.
\]
The program uses the uniform upper bound on \(|r|\) here. In all tested cases \(w<\pi\) and \(D_2>.54\). The proof in Part 1 therefore excludes any additional poles.

For odd \(n\), \(y=e^v\). On the mesh circle, \(m\le |v|\le w\). One has
\[
 \frac{\max(1,|y|)}{|1-y|}\le\frac{1}{1-e^{-m}} .
\]
In fact if \(|1-e^v|<1\) then \(|v|=|\log(e^v)|\le -\log(1-|1-e^v|)\) by the absolutely converging logarithm and \(|\Im v|<\pi\). Otherwise the lower bound for \(|1-e^v|\) is immediate. Apply the same argument to \(-v\) for the term containing \(|y|\). Hence the quantities \(F_Q=|Q|/|1-y|\), \(F_P=|P|/|1-y|\) obey
\[
 F_Q\le \frac{2+D}{1-e^{-m}},\qquad
 F_P\le\frac{2|c|+|p_1|D}{1-e^{-m}}+|p_1|(1+D).
\]
The last estimate follows from \(P=2c+p_1(z+1)+p_1z(y-1)\).

For even \(n\), \(y=-e^v\). The angle of \(e^v\) has magnitude at most \(w\). Projection along the bisector gives \(|1-y|\ge(1+|y|)\cos(w/2)\). Also
\[
 \frac{|1+y|}{|1-y|}=|\tanh(v/2)|\le\tan(w/2)
\]
since \(\tanh z=-i\tan(iz)\) and the Taylor coefficients of \(\tan\) are nonnegative by its differential equation \(T'=1+T^2,\ T(0)=0\), converging for \(|z|<\pi/2\). Therefore
\[
 F_Q\le\tan(w/2)+D/\cos(w/2),\qquad
 F_P\le\frac{|p_0|+|p_1|(1+D)}{(1+e^{-w})\cos(w/2)}.
\]
The first uses \(Q=-(1+y)+(z+1)y\), and the second uses \(e^{-w}\le |y|\le e^w\). These divided estimates charge the first determinant factor together with its numerators. The first factor alone is bounded below by \(1-e^{-m}\) for odd degrees and \((1+e^{-w})\cos(w/2)\) for even degrees. All the determinant moduli on the mesh circles exceed .004.

**Positive recurrence, lines 49–89 and 105–135.** For degrees 1 to 3 use the identities in Part 1, keeping \(A_1\) and the signed quadratic solve inside each rate square before taking the largest upper bound. At degree two, \(z+1\) and \(1-x\) both lie in the interval square of halfwidth \(D\) centered at zero. In degree three the first-row bound uses \(2|c|-|p_1|(X_3-1)>0\) as the lower bound for \(|P|\).

Use scaled nonnegative bounds \(A,T\) and \(Y=A+T\) as series in a bookkeeping variable. Keep the explicit mixed coefficients of degrees two and three from Part 1. For higher terms define the formal rational majorant
\[
 J=\frac{Y^4}{24(1-Y/4)} .
\]
Since consecutive factorial denominators beyond degree three grow by at least a factor of four, \(W_4\preceq J\) and \(YW_3\preceq4J\) coefficientwise. Thus with \(\mathcal R=|r|X_n\), the higher terms in the second row at degree \(n\) cost at most
\[
 \{1.55(1+\mathcal R)+1.18(|p_1|+\mathcal R|p_0|+4(1+\mathcal R))\}J_n.
\]
Let \(H_n\) be this quantity plus the majorized quadratic and cubic contributions. With \(C_n=[AT]_n\), the resulting upper bounds on the two slots at degree \(n\ge4\) are
\[
 \begin{aligned}
 A_n&\le\frac{F_Q}{|\Delta_0|D_2}\left(H_n+(|v_0|+X_n|v_1|)C_n\right),\\
 T_n&\le\frac{F_P H_n+F_Q(|u_0|+X_n|u_1|)C_n}{|\Delta_0|D_2}.
 \end{aligned}
\]
Here the inequalities describe the bound before rounding. The checker takes ceilings in units of \(2^{-256}\). Each nonnegative convolution uses integers. In the update \(24J=Y^2Y^2+6YJ\), only earlier coefficients are needed. With \(S=2^{256}\), the new integer is the ceiling of the sum of the two integer convolutions with multiplier six on the second, divided by \(24S\). Upward rounding is preserved by monotonicity. The unused constant slots vanish. There is no hidden infinite-tail truncation in a fixed spatial coefficient. Summing the first \(M\) positive slots of \(Y\) and applying the composition argument in Part 1 proves the table.

**Checks and limitations.** Run python -B chart118.py from the [computations directory](../computations/README.md). The numerical inputs from gauge117.py must also be verified in the ordinary regression suite. An extra replay changing 224 bits to 320 bits and the fixed denominator from \(2^{256}\) to \(2^{320}\) passed all eleven bounds. The two original bounds from radius117.py also replayed. The larger domains extend a finite algebra estimate. They provide no independent proof of actual branch selection, or of the coefficient signs at orders 229 and 230.

