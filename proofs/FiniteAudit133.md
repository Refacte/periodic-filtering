# Finite signed response for a projected trial

This independent derivation uses the weaker .64 sum and .7 remote prefactor on the short chart. The final manuscript uses .333 and .2 and rounds the frame and row product up to 9 for both charts. The short-chart enclosures in this note remain valid. See [finite133.py](../computations/finite133.py) for the constants used in the paper. The longer chart uses .2 in both arguments.

This is a proof audit and extension of Sections 867–873, with the numerical and analytic hypotheses of Sections 839, 855, 858 and 863. It concerns the solo paper. The existing finite grid is needed to evaluate signs. It is unnecessary for the first-block position estimate below. The last section records a stronger bound subject to its explicit additional spatial chart test.

## Conclusion and qualification

For a deliberately chosen trial all the signed input tails can be made small. In this trial the finite part has been moved into the fold scalar $C_k$. Small input tails by themselves say nothing about the sign of $C_k$. In particular a grid estimate $|X|<100$ is an ample position bound but is insufficient for the sign argument. To obtain zero debit one can instead check a lower bound on the *centered difference* with both variables and the parity factor in place.

Throughout $J=2450$, $j_0=2454$, $M=21000$, $r=1/4096$, $a_j=rJ/j$, $272\le k\le543$. Write $Z=-\epsilon$. Use the norm of [Orbit118](Orbit118.md) through the requested order, with the site-dependent radii $a_j$. We write $b=L-K,\ A=2\pi^2,\ W_k=A^k/(b(k-1)!)$ and retain $c_k,r_k,G_k,z_k,\Delta_k$ from Sections 839, 855 and 872. Thus
$$
 G_k=W_k[Z^k]U=\frac{226\cdot227}{(k-1)(k-2)}X_{k+1},\qquad
 c_k\Delta_k=G_k-r_kG_{k-2}-(1-r_k)c_k .
$$
Here $1\le c_k<1.000001,\ c_k=c_{k-2},\ 4503063779<b<4503063781$ by the endpoint data. There is no factor $h_e/2$ to insert in a terminal **state** error once the row $L_j$ is used. The row includes $H_0$. The factor $226\cdot227/((k-1)(k-2))$ is necessary if observations are in $X$ units.

## Uniform remote construction without using a sign

Use the chart $F_{2001}$ at the prescribed position for every $j\ge J$ in this paragraph. The position $y$ is any polynomial with $\|y\|_r<3$ on the selected branch. Multiplication and substitution take place in the quotient at degree $k$, including in the arguments of the chart. Write $s_j=s_j(Z,y)$ for these arguments and $P(s_j)=P_0(I+s_j S)$. Let $x_j(Z,y)$ be the exact selected orbit. Then
$$
 \left\|P(s_j)^{-1}\big(F_{2001}(s_j,h)-x_j(Z,y)\big)\right\|_{a_j}
 \le R_j,\qquad
 R_j=\begin{cases}
 6j(1.187/(.03248\sqrt j))^{2002},& J\le j<M,\\
 .7j(1.155/(.03248\sqrt j))^{2002},&j\ge M.
 \end{cases}                                                     \tag{1}
$$
The bound applies as well to the return from any later finite terminal of the same chart. The estimates below construct this tube directly. The old $O(j^{-320})$ comparison would not vanish after multiplication by $j^{k+33}$ at these orders.

1. Use the time and shift estimates of [Orbit118](Orbit118.md) and the sharper time ball in [ReachReview124](ReachReview124.md), Part 3.3. The current arguments are bounded by the respective numerators in (1) divided by $\sqrt j$. For the delayed argument in the *current* norm include the factor $(1-2.02/j)^{-1/2}$. Both are bounded by $.024\sqrt{J/j}$. The old proof uses absolutely convergent power series in the quotient, with no need for a cutoff at 229 in these estimates.
2. The computation in [sector133.py](../computations/sector133.py) bounds the **sum** of both chart components' absolute coefficients at radius .03251 by .64 on the mesh circle .003. At each angle the same group of arcs is used in every induction row. To pass to a mesh coefficient, use Cauchy on the entire weighted vector of spatial coefficients. The sum of the absolute values of the integrals is bounded by the integral of their sum. This avoids summing unrelated suprema over different angles. Hence the mesh sum at all sites costs at most $.64/(1-r/.003)<.70$. Original interior determinant and pole tests and removability are needed as in [RadiiReview132](RadiiReview132.md).
3. Take independent spatial radius $d=.03248$ and shift ball $|w-1|\le.0015$. With $H=r/(1-r),\ D=(1-2\log(1-.0015))/(1-2H)$, the displacement $(d^2+H)D e^{HD}$ is below .001305 and the gain $(d^2+H)2e^{HD}/((1-.0015)(1-2H))$ below .002605. The delayed spatial radius is less than .03251. The normalized first residual is bounded by $2(2.8\cdot.70+1.70\cdot.70)<100$. The exponential integral and $\|\alpha^{-1}\|<1.06,\ \|e^{-4\alpha}\|<.03$ give the bound $1.06^2e^{2.40}(1+2+.8+.70)1.03<100$ on the second row including division by $\alpha^2$. Vanishing through 2001 followed by spatial Cauchy in the mesh algebra therefore costs $100 q_j/(1-\rho)$ at the actual argument. Here $q_j$ is the power in (1) and $\rho=.739$ on the first interval, $\rho=.25$ on the second.
4. For the derivative use only the actual small arguments. Through spatial degree 641 the old comparisons are unchanged, including the geometric mesh tail beyond 62. The higher spatial terms cost at most $.70(.024\sqrt{J/j}/.03251)^{642}<10^{-80}/j$. By Part 3 of [Orbit118](Orbit118.md) the current inverse costs at most two, and the transfer costs at most $1+33/j$ before changing the norm. These estimates allow the tiny added chart tail and the tube under the existing $.001/j$ reserve. For example $R_J<3\cdot10^{-260}$, $jR_j$ decreases, the physical frame costs at most three, and the delayed perturbation uses at most $(1+1/j)^k<1.25$ times its site norm.
5. The change of radius costs $(1+1/j)^k$. Since $R_j$ scales like $j^{-1000}$ with a downward jump at $M$, the homogeneous ratio is bounded by
$$
 (1+1/j)^{-424}\le(1+424/j)^{-1}
 \le\begin{cases}1-360/j,&j\ge J,\\1-400/j,&j\ge M.\end{cases}
$$
The spare terms $6\cdot360\,q_j,\ .7\cdot400\,q_j$ dominate $200q_j/(1-\rho)$ in their respective ranges. The jump only helps at $M-1$. Starting at a later terminal with zero deviation, interpolate the normalized force and delayed perturbation as in Part 4 of [Orbit118](Orbit118.md). Integration excludes first exit. The inverse bound permits continuation at an endpoint. The same transfer bound controls two solutions inside the tube by averaging the current and delayed derivatives on their segment and using the same Neumann estimates about the critical matrices. Dependence on the later terminal vanishes since $n^{k+33}R_n\to0$. This proves existence, local holomorphy and (1) in the limit.
6. For identification one may use [TrialReview132](TrialReview132.md), Part 1, now with $L=2001,\ p=1001$ since $L\ge2k+40$. The finite descending jets have the same constant branch and invertible triangular equations. On the smaller disks in that proof the consecutive cutoff comparison sums since $7+k-p<-1$. The moving terminal at the common argument has the same limiting coefficients. Equivalently the Part 4 dyadic comparison of [Orbit118](Orbit118.md) has $1000-8-k>0$. The comparison is at a common prescribed position throughout.

## The first-block position input is available

For $M=21000$ let the finite comparison use the original $F_{2001}$ at $M$. On $\|y\|_r<3$ the upper return difference in the constant finite frame at $J$ is bounded by $9\eta$ with
$$
 \eta=(M/J)^{543+33} R_M <1.255\cdot10^{-680}.
$$
This follows by homogeneous transfer of the difference inside (1), the mesh radius change and the Section 660 frame conversion. Equality of the finite return with the Taylor substitution in the finite scalar branch follows from the zero-mesh identification in Section 660 and invertibility at every site. Only the original finite chart at $M$ is used for this stationary comparison.

Apply Sections 660–661 with the whole quotient through 543. For the two forcing columns on the $10^{-56}$ ball the Lipschitz multiplier $2(544)(1.5\cdot10^{10})/.81$ is below $2.1\cdot10^{13}$. Thus the substituted position costs at most $1.83+544\cdot10^{-36}+2.1\cdot10^{13}10^{-56}<2$. The return difference maps the forcing ball inside itself with gain at most $18\eta(2.1\cdot10^{13})<5\cdot10^{-666}$ by Cauchy on position lines of radius $1/2$. Its fixed point gives the physical solution by the constant-branch and invertible-Jacobian argument in Section 661. In particular $\|Y_{\le543}\|_r<2$ needs no assumption on the grid readings.

For the single-slot predictor let $V=U-\mathcal G/Z=h_eY/2$. Its norm through 543 is below 1.001. The prescribed $V^0=U^0-\mathcal G/Z$ agrees below $k$. At slot $k$ its weighted absolute coefficient is at most
$$
 (1-r_k)c_k\,r^k/W_k+
 r_k\,r^2\frac{(k-1)(k-2)}{A^2}
    \big(\|V\|_r+r^{k-2}|q_{k-1}^{\rm gauge}|\big)
 +r^k|q_{k+1}^{\rm gauge}|.
$$
Here $q_n^{\rm gauge}=[Z^n]\mathcal G$ is distinct from the spatial power $q_j$. The ratio multiplying the parentheses is below .000045. For $230\le i\le543$, $r^i/W_i<10^{-675}$ and $r^i|q_{i+1}^{\rm gauge}|<10^{-669}$ by Section 569 and the decreasing geometric bounds starting at $i=230$. In the first estimate the successive ratio is $ri/A<.007$, and in the second use $.155(r/.2)^i/.2$. It follows that $\|V^0\|_r<1.00105$. Since $\|a\|_r\le2/(1-1/4095)$, the polynomial through degree $k$ of $Y^0=aV^0$ costs below 2.01. In particular (1) applies to it.

## Projection, frame and normalization

Set $W_k[Z^k]U^0=(1-r_k)c_k+r_kG_{k-2}$. Use $t^0$ through $\lfloor k/2\rfloor$ as in Section 872 and the prescribed $Y^0$ above. Let $\widehat x_j=x_j(Z,Y^0)$ be the exact orbit at that position. Choose $N\ge M$. At all $j\ge N$ take the exact coefficients of $\widehat x_j$ below degree $k$ and use only the slot of degree $k$ from $F_{2001}(s_j(Z,Y^0),h)$. For $j_0\le j<N$ take the exact backward map applied to the trial at $j+1$. It is well-defined since the constant state is unchanged. Its lower jet is the true one, so $q_{j,k}=0$ on this interval. The construction uses no unknown physical coefficient at order $k$.

The error in (1) has *all* coefficients, including nonzero lower entries. For the projected trial the order-$k$ coefficient must therefore be taken **after** multiplying the frame error by $P(s_j(Z,Y^0))$. In the notation of Section 872 one obtains
$$
 h_j=W_k[Z^k]\left\{
 P(s_j(0))^{-1}P(s_j(Z,Y^0))\,
 P(s_j(Z,Y^0))^{-1}(F_{2001}-\widehat x_j)\right\}.
$$
By [jet102.py](../computations/jet102.py), $\|S\|<.49$. At $j\ge N$, $\|s_j\|_{a_j}\le1.155/\sqrt j<.008$. The first product has norm at most $(1+.49\cdot.008)/(1-.49\cdot.008)<1.01$. Thus $\|h_j\|\le1.01W_k a_j^{-k} R_j$. The same prescription on both sides is essential. Using the physical order-$k$ position on one side alone leaves the tangent term of Section 873.

To make the row constant explicit, Section 867 and [TangentReview132](TangentReview132.md) give $A_J<3.939\cdot14771(1.347+.0205\cdot.148)$. From $v|\beta|\le50$, Section 869 gives $U_j\le1+(1.5+(1.22+50\cdot.164).0205)/J<1.001$ for the four starting steps. Hence
$$
 \ell=\lambda_{j_0} d_{j_0}/A_{j_0}>
 \frac{.997839(2454^{3/2}-.51)}
 {3.939\cdot14771(1.347+.0205\cdot.148)1.001^4}>1.53.
$$
The row orientation is $L_j=\varepsilon_j\lambda_j d_j(1,\beta_j)/\ell$. We have $d_j<1.032j^{3/2}$, $|\beta_j|<.016,\ \lambda_j\le1$. Therefore, writing $D_j=L_jh_j$,
$$
 \frac{|D_j|}{c_k}\le V_{j,k}:=
 \frac{.72j^{3/2} W_k}{c_k}
       \left(\frac{4096j}{J}\right)^k R_j\qquad(j\ge N).          \tag{2}
$$
Indeed $1.032\cdot1.016\cdot1.01/1.5<.72$. The proposed factor 9 with $2j$ in place of $.7j$ is also safe. The bound in (2) decreases as $j^{k-998.5}$, so it implies the vanishing boundary condition of Theorem 328 and even absolute summability. At earlier sites $D_j=D_N$ by $q_{j,k}=0$ and telescoping.

## Recovering every signed tail

The scalar tail in Section 871 is **not** $D_m$. The exact differences are $L_jq_{j,k}=D_j-D_{j+1}=\lambda_j t_j/\ell$. With $n=\max(m,N)$, put $\alpha_j=1/\lambda_j$. The positive sequence $\alpha_j$ decreases to one. Therefore
$$
 \frac{S_{m,k}}{\ell}=\alpha_nD_n+
                  \sum_{j>n}(\alpha_j-\alpha_{j-1})D_j .
$$
The sign of the second term matters. Its absolute sum is bounded by $(\alpha_n-1)c_k V_{n,k}$. In particular
$$
 \frac{|S_{m,k}|}{\ell c_k}\le(2\alpha_n-1)V_{n,k},\qquad
 \frac{|S_{m,k}/\ell-D_n|}{c_k}\le2(\alpha_n-1)V_{n,k}.
$$
From Section 873, $c_k\Delta_k=C_k-D_N$, while $c_k B_{m,k}=C_k-S_{m,k}/\ell$. Hence
$$
 |\Delta_k-C_k/c_k|\le V_{N,k},\qquad
 |B_{m,k}-\Delta_k|\le
 \begin{cases}
  2(\alpha_N-1)V_{N,k},&m\le N,\\
  2\alpha_N V_{N,k},&m>N .
 \end{cases}                                                       \tag{3}
$$
Theorem 326 gives $1-\lambda_N\le5.3/(N-1)$, so the factors in (3) are below .000505 and 2.000505. This also bounds the absolute signed response for each starting site, not just the average. For any set of slots, the square root of the parity debit of $B_m$ is bounded by that of $\Delta$ plus the weighted Euclidean norm of the corresponding errors in (3), by the 1-Lipschitz property of the negative part.

For $N=21000$ the original proposed bound with 9 and $2j$ has maximum below $6.122\cdot10^{-6}$ through $k=322$. Formula (2) instead gives $V_{N,k}<1.714\cdot10^{-7}$, hence (3) costs less than $3.43\cdot10^{-7}$ for all $m$, and below $8.7\cdot10^{-11}$ for $m\le N$. For $N=800000$ the same construction gives $V_{N,k}<3.78\cdot10^{-18}$ through 543. These maxima use $c_k\ge1,\ b>4503063779$ and the increasing majorant with successive ratio $4096NA/(Jk)>1$. A rigorous lower bound on the centered difference larger than the corresponding error makes every $B_{m,k}$ positive for that slot. For an unobserved slot the finite scalar $C_k$ remains to be bounded.

## Optional deeper chart at the same site

The [reach133.py](../computations/reach133.py) calculation in the local transcript [reach133.log](../computations/reach133.log) gives a degree-6751 chart sum below .085 at mesh .000885 and spatial radius .01554. It needs only the weaker .25 here. The original interior determinant test is strictly positive throughout, with the former .005 slack no longer required. The same result holds with $N=M$ through $k=543$ and
$$
 R_j^{\rm deep}=.2j(1.155/(.015536\sqrt j))^{6752}\quad(j\ge M).
$$
The position comparison still uses (1) and the original finite scalar solution. Use the deeper chart **only** at $j\ge M$ for the projected trial. It is unnecessary to estimate derivatives of a deeper scalar terminal on a thick mesh disk at $M$.

For the new independent radius .015536 use $H=a_M/(1-a_M)$ and shift ball .0004 in the earlier displacement and gain formulas. They give .000271 and .000541 as strict upper bounds, with delayed radius below .01554. The mesh sum is at most $.25/(1-a_M/.000885)<.26$ and the residual cap is 100. At the actual arguments the higher terms beyond 641 cost at most
$$
 .26\left(\frac{1.187}{.01554\sqrt j\sqrt{1-2.02/j}}\right)^{642}
 <2\cdot10^{-175}/j .
$$
The quotient of the actual current argument by the independent radius is below .514. The barrier scales as $j^{-3375}$ and the spare exponent after transfer is at least $3375-543-33=2799$. This gives a gap $2400/j$ on $j\ge M$, with $.2\cdot2400>200/(1-.514)$. The same continuation and fixed-degree identification apply, now with $p=3376$. In (2) use $R_j^{\rm deep}$, with $F_{6751}$ in the projected coefficient. This yields
$$
 V_{M,k}<2.796\cdot10^{-34},\qquad
 |B_{m,k}-\Delta_k|<5.60\cdot10^{-34}\quad(\text{all }m),\qquad
 |B_{m,k}-\Delta_k|<1.42\cdot10^{-37}\quad(m\le M).
$$
The fold scalar here belongs to the deeper trial. It cannot be equated to the scalar solved with a full $F_{2001}$ terminal. A certificate for that scalar or for $\Delta_k$ is still required. No proof of permanent onset follows from a finite number of these estimates alone.

## A finite stationary procedure for the entire first block

There is a further use of the deep estimate. One need not supply exact lower jets to evaluate the *physical centered differences*. Solve the finite stationary problem with the **whole** terminal $F_{6751}$ at $M$, in the quotient through 543, on the branch identified below. Let $U^d$ denote the resulting transformed position, $G_k^d=W_k[Z^k]U^d$ and $X_{k+1}^d=(k-1)(k-2)G_k^d/(226\cdot227)$. Under the assumptions above one has, for $270\le k\le543$,
$$
 |G_k-G_k^d|<3.332\cdot10^{-8},\qquad
 |X_{k+1}-X_{k+1}^d|<1.905\cdot10^{-7}.                         \tag{4}
$$
Under the sharper signed transfer estimate of Sections 678 and 884 these two bounds improve to $1.155\cdot10^{-29}$ and $6.60\cdot10^{-29}$. The first pair needs only the unsigned norm estimates, with no use of the signed linear subtraction for the gain.

For proof, let the ordinary comparison problem be the scalar return from $F_{2001}$ at $M$ used in Sections 638–641 and 660. Keep that problem as the holomorphic reference. At prescribed $y$ with $\|y\|_r<3$, denote by $E_\infty(y)$ and $E_d(y)$ the differences at $J$ of the selected return and the full deep return, respectively, from this ordinary comparison, expressed in the constant finite frame. At $M$, the deep terminal lies within $R_M^{\rm deep}$ of the selected trajectory and thus within $R_M+R_M^{\rm deep}<2R_M$ of the ordinary terminal in the moving frame. This step uses both residual estimates. A geometric sum of the discarded spatial coefficients alone is much weaker.

Allow the doubled radii $2R_j$ on $J\le j\le M$ in (1). The same proof works since the tube displacements still fit the local reserve. Each of the three returns is defined there and stays in the tube. The Section 858 bound holds for the averaged transfer between any two solutions at a common position. Indeed the excess over one times $j$ is at most
$$
 \frac{5(1.187)^2+1.1(3\cdot.6+.01+28\cdot.6+.04)}
 {1-1.1(28\cdot.6+.04)/2450}<27.77 .
$$
Put $d=28$, or $d=5$ using the averaged signed estimate of [RadiiReview132](RadiiReview132.md) at the actual small arguments only. In the latter estimate the coefficient inputs, common rate perturbation and the derivative boxes are unchanged. Thus before the radius penalty the gain is at most $1+d/j$. With $P=(M/J)^{543+d}$, both full returns satisfy
$$
 \|E_\infty\|,\ \|E_d\|\le18P R_M=:D,\qquad
 \|E_\infty-E_d\|\le9P R_M^{\rm deep}=:D_* .
$$
Use the same scalar reference solution $Y(T)$ as in Section 661, with a pair of forcing jets at $J$. On its ball of radius $10^{-56}$, each of $T\mapsto E_\infty(Y(T)),\ T\mapsto E_d(Y(T))$ has norm at most $D$ and gain at most $g=2D(2.1\cdot10^{13})$. For $d=28$, $D<4.879\cdot10^{-684}$ and $g<2.05\cdot10^{-670}$, so both are contractions. Their fixed points differ by at most $D_* /(1-g)$. At the second fixed point the finite equations impose the full $F_{6751}$ terminal by substitution. The constant root is the unique one in the indicated forcing neighborhood. Its Jacobian is invertible by the same inverse perturbation as Section 661. Thus the rest is an ordinary triangular solve in the finite quotient. No common mesh disk of radius $r$ for the deep terminal at $M$ is asserted.

For one output coefficient in the normalized mesh variable, the Section 789 argument bounds the difference in the stripped position by
$$
 \frac{2\cdot88008}{.81}\frac{D_*}{1-g}.
$$
Indeed a given output power selects only one mesh coefficient for each monomial of the substituted forces, whose absolute sums are controlled on the $10^{-56}$ ball. The gauge cancels in the difference. Multiply by $W_k4096^k$ and then, for $X$, by the stated polynomial factor. These increase through 543. At $d=28$ one has $D_*<1.479\cdot10^{-1420}$, and evaluating the formula with its unrounded inputs gives (4). At $d=5$, $D_*<5.123\cdot10^{-1442}$ gives the sharper results. These figures and the ones in (1)–(3) use the same interval inputs. In particular the measured sign grid at the shallower terminal is not evidence for any uncomputed deeper scalar.

Finally, form $\Delta^d$ with the same exact $c_k,r_k$ and both preceding slots from the same solve. For $272\le k\le543$, $|\Delta_k-\Delta_k^d|$ is at most twice the error in $G$. The square root of each parity debit differs by at most $2\sqrt{136}\max|G_k-G_k^d|/\sqrt{1-r_{543}^2}$, below $2.651\cdot10^{-6}$ (or $9.20\cdot10^{-28}$). This is a finite analytic reduction with an explicit tolerance. It does not account for numerical solution and rounding errors, and it does not certify the debit until the resulting finite coefficients are enclosed.
