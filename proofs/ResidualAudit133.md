# A residual certificate for the whole first stationary block

[Upper jets and their identification](FiniteAudit133.md) · [Reference inverse](../paper/Transfer121.tex) · [Forcing equations](../paper/Window122.tex) · [Upper derivative bounds](Orbit118.md) · [Full terminal chart](../computations/reach133.py)

This is an a posteriori test. No run of a 543-jet solver is asserted here. The numerical tolerances are sufficient residual sizes in explicitly specified norms, not a bound on the working precision of a proposed solver. Retain the branch identifications, selected charts and analytic hypotheses of the linked estimates. An independent check of the outward bounds on the physical equations would be needed for an application.

## What to measure

Use the quotient through degree $K=543$ in $Z=-\epsilon$. For a vector jet use the maximum over components of their coefficient sum norms, weighted at the stated radius. Write $J=2450,\ M=21000,\ r=1/4096,\ a_j=rJ/j$. All ordinary sites below $J$ and the two raw fold rows are at radius $r$. Keep the held polynomials and constant finite frame of Sections 638–641. The proposal below and including $J$ and at the fold is of the form
$$
 x_i+P_{\rm fin}\hat e_i,\quad \widehat Y=y+\hat\delta,\quad
 T+\hat\nu,\qquad
 \|\hat z\|_r\le10^{-34},\qquad \hat z=((\hat e_i),\hat\delta,\hat\nu).
$$
Proposals need not carry the exact coefficients below the order under test. Use this same state at $J$ in the upper rows, where all states are now in physical coordinates. Require the following.

* Let $o$ be the maximum norm of the regular residuals at sites $1,\ldots,J-1$ after applying the **degree-229 polynomial representatives** $Q_i$ of Section 639. Use the untruncated rate through $K$ in the residuals. Let $f$ bound the two unscaled fold residuals of that section, including width elimination. The preconditioner belongs only on ordinary rows.
* For $J\le j<M$, let $u_j$ bound the two upper residuals at the current radius $a_j$, with the second divided by $\alpha^2$ as in [Orbit118](Orbit118.md). Let $u_M$ bound the difference in physical coordinates of the proposed state at $M$ from $F_{6751}(s_M,h)$ at $a_M$, using the *proposed* position $\widehat Y$. All time and mesh parameters in these tests are exact jets or enclosed with their errors included.
* At each upper step $j<M$ use its own argument $s=s_j(Z,\widehat Y)$. In the current norm $a_j$ check that both proposed states at $j,j+1$ have components below .054 in norm and are within $.052a_j+.0015/j$, respectively, of $f_c(s), f_c(X_0(s))$. Here $f_c$ is the critical degree-60 polynomial and $X_0$ is the **critical** shift at the common argument. Testing the delayed state only at $a_{j+1}$ would require a separate conversion. The guard concerns the choice of branch and derivative boxes, and is much looser than the residual tolerances.

Set
$$
 p_j=(j/J)^{571},\quad
 R_M^d=.2 M(1.155/(.015536\sqrt M))^{6752},\quad
 D_*=9(M/J)^{543+d}R_M^d,
$$
where $d=28$ uses unsigned transfer throughout, or $d=5$ uses the signed transfer estimate of Sections 678 and 884 **only** for the comparison of the exact selected and finite deep returns at a common position. Define
$$
 t=9\left(4p_Mu_M+2\sum_{j=J}^{M-1}p_ju_j\right)+D_*,
 \qquad E=\max(o,f,t).
$$
With $W_k=(2\pi^2)^k/(b(k-1)!)$, put $\widehat G_k=W_k[Z^k]\bigl(\mathcal G/Z+h_e\widehat Y/2\bigr)$, $h_e=\log(1+Z)/Z$. Then
$$
 \boxed{\displaystyle
 |G_k-\widehat G_k|
 \le W_k4096^k\big(7.7\cdot10^7o+88000t+4.008f+221E\big)
 }\qquad (270\le k\le543).                                      \tag{1}
$$
Gauge and output rounding are separate if the expression for $\widehat G_k$ is itself evaluated inexactly.

## Step 1. The upper residuals at a common position

The position norm is below two by $\|y\|_r<1.83$. Use the deep finite solution at this *same* position in the upper comparison. By the doubled tube in [FiniteAudit133](FiniteAudit133.md) it satisfies the same derivative guards as the proposal. In particular the critical polynomial has component norm at most $.6(.024/.27)<.05334$, and the higher chart terms and tube displacements are within the extra $.0005/j$ allowance of the guards. The segment between the two pairs of states at each step therefore lies in those boxes.

Subtract the normalized equations and average the two derivatives on that segment. In the moving frames $P(s),P(X_h(s))$ the estimates for the averaged matrices are
$$
 \|\bar Q-Q_c\|\le28a_j+.04/j,\qquad
 \|\bar V-V_c\|\le3a_j+.01/j .
$$
Indeed, using Part 3 of [Orbit118](Orbit118.md), the current coefficients are bounded by $20.9(1.24)+22.5(.052)<28$, $22.5(.0015)<.04$. The delayed coefficients are bounded by $1.9(1.24)+4.6(.052)+1.4(.013)<3$, $4.6(.0015)+1.4(.0001)<.01$. These are estimates about the same critical matrices for the entire segment. The rate increment is below .00031 since $1.24r<.00031$. The current inverse costs less than two. By Section 858 the transfer costs at most $1+28/j$, since the excess over one times $j$ is below 27.77. This uses the inverse of the averaged current matrix, without interchanging averaging and inversion.

Write $D_j$ for the difference in the moving frame at $a_j$. Since $X_h(s_j)=s_{j+1}$ as jets, the sole delayed norm penalty is the change of mesh radius. Thus
$$
 D_M\le4u_M,\qquad
 D_j\le2u_j+(1+28/j)(1+1/j)^{543}D_{j+1}.
$$
The product between $J$ and $j$ is bounded by $p_j$. Multiplication by $P_{\rm fin}^{-1}P(s_J)$ costs at most nine. Finally the difference between the selected and the full deep return in that same constant frame costs at most $D_*$ by [FiniteAudit133](FiniteAudit133.md). This proves the terminal defect bound $t$ relative to the **physical** return at $\widehat Y$. The uncertain order-$k$ position has not been replaced by the true one.

## Step 2. Why a larger proposal ball is admissible

Write $\mathcal F$ for the ordinary finite scalar equations from Section 639, with the original degree-2001 terminal at $M$, and $B$ for the polynomial inverse in Section 640. This reference remains holomorphic on the scalar mesh disk $r$. Increase the derivative comparison radius of Section 641 to $\tau=10^{-34}$, still within the $.001$ reference domain. The same argument gives
$$
 \|D_z\mathcal F(z)B-I\|
 \le1.4\cdot10^{10}\big(10^{-76}+2^{-229}10^{12}
                         +10^{-57}+1.6\cdot10^{16}\tau\big)
 <3\cdot10^{-8}.
$$
This bound persists for the averaged derivative between any two such points at fixed mesh. Its inverse has norm at most $1.5\cdot10^{10}$. In the stripped output $h_e\delta/2$, the inverse applied to inputs $v$ has the bound
$$
 7.7\cdot10^7\|v_O\|+88000\|v_J\|+4.008\|v_F\|+220\|v\|,
$$
where the subscripts denote ordinary, terminal and fold inputs in the reference equations. The larger correction follows from
$$
 .501(1.4\cdot10^{10})\left(2^{-229}+
                   \frac{3\cdot10^{-8}}{1-3\cdot10^{-8}}\right)<220 .
$$
The first three bounds are exactly the low coefficients of the stripped row as in Section 641. The estimated matrix correction is a bound on any input vector, so no separate sum over its dimension is needed.

The physical solution in this quotient has a representative inside the enlarged ball. To see this, take the polynomial representative $T_\infty$ of its fixed forcing jet from Sections 660–661 and [FiniteAudit133](FiniteAudit133.md). Its supremum on $|\epsilon|\le r$ is at most $10^{-56}$. The scalar reference solve with that forcing takes values of norm at most $1.5\cdot10^{10}(4\cdot10^{-48}+10^{-55})$, by comparison with the point zero using the averaged inverse. Its projection gives precisely $z_\infty$ through order 543. Cauchy yields
$$
 \|z_\infty\|_r\le544(1.5\cdot10^{10})(4\cdot10^{-48}+10^{-55})
 <3.27\cdot10^{-35}.
$$
The same observation applies to the deep finite solution. These arguments do not require the infinite mesh series or the full deeper terminal substitution to be analytic on the reference disk.

## Step 3. Lift the inverse to jets and absorb position feedback

Use the polynomial representatives of $\hat z,z_\infty$. Each takes values of norm below or equal to $\tau$ on $|\epsilon|\le r$. Average $D_z\mathcal F$ on their segment at each mesh point and invert. This matrix function is holomorphic on the reference disk with the bounds of Step 2. Acting on the polynomial representative of any residual jet $v$, its output has the correct jet through 543 by triangular multiplication. Its scalar supremum is at most $1.5\cdot10^{10}\|v\|_r$. Thus the inverse on the **whole** quotient costs at most $L=544(1.5\cdot10^{10})$, whereas for **one** coefficient of the stripped output the estimate of Step 2 has no factor 544. Both statements apply Cauchy to the full vector product before taking coefficients. They do not evaluate a truncated product as if it were multiplicative.

Let $E_\infty(Y)$ be the selected return minus the original finite return in the constant frame at $J$, and let $\iota$ insert a pair into the terminal row. Write
$$
 v=\mathcal F(\hat z)-\mathcal F(z_\infty)
 =\big(\mathcal F(\hat z)-\iota E_\infty(\widehat Y)\big)
       +\iota\big(E_\infty(\widehat Y)-E_\infty(Y)\big).
$$
The first parenthesis has row bounds $(o,t,f)$ by Step 1. On the position ball of norm below three, $\|E_\infty\|_r\le D=4.879\cdot10^{-684}$ using the unsigned comparison in [FiniteAudit133](FiniteAudit133.md). Both positions have norm below two, hence Cauchy on position lines of radius $1/2$ bounds the second term by $2D\|\hat z-z_\infty\|_r$. Since $2DL<8\cdot10^{-671}$, the full inverse gives
$$
 \|v\|_r\le E/(1-2DL),\qquad
 \|v_J\|_r\le t+\frac{2DL}{1-2DL}E .
$$
Use the single coefficient version of Step 2 and
$220+(88000+220)2DL/(1-2DL)<221$.
The analytic gauge cancels in the output difference. Restoring the factor $W_k4096^k$ proves (1).

## Explicit sufficient tests

The maximum $W_k4096^k$ is below $1.03713\cdot10^{1407}$ at 543, using $b>4503063779$. Take $o,f\le e$ and $p_j u_j\le e$ for every $J\le j\le M$. Then $t\le333936 e +D_*$. With the unrounded inputs of (1) the following strict upper bounds result.

| $d$ for the exact remote comparison | $e$ | largest $G$ error | largest $X$ error | error in the square root of each parity debit |
|---:|---:|---:|---:|---:|
| 28 | $10^{-1427}$ | $1.384\cdot10^{-8}$ | $7.91\cdot10^{-8}$ | $1.101\cdot10^{-6}$ |
| 5 | $10^{-1448}$ | $5\cdot10^{-30}$ | $2.86\cdot10^{-29}$ | $4\cdot10^{-28}$ |

Here $p_M<5.935\cdot10^{532}$. For example a uniform $u_j\le10^{-1960}$ is sufficient in the first line and $10^{-1981}$ in the second. These are norm tolerances and are demanding. The $X$ conversion uses $(k-1)(k-2)/(226\cdot227)$. The parity calculation uses both preceding slots from the same proposal, the 1-Lipschitz negative part and $2\sqrt{136}/\sqrt{1-r_{543}^2}$ times the maximum error in $G$. The test would certify a complete first-block estimate with sufficient measured margin. It does not certify any subsequent block.
