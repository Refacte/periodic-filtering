# Arbitrary order in the physical radius

This is the full proof of Theorem 95. It uses the previously established physical germ, critical triangular equations and simple real fold. It also gives a direct finite procedure for the logarithmic coefficients. The proof uses increments of finite iterates. [Cutoff-review103.md](Cutoff-review103.md), Part III, gives an alternative by solving the Taylor recurrences separately.

## 1. Statement

Put \(L=\log(1/\epsilon),\ h=-\log(1-\epsilon)\) and \(l=(2W)^{-1/2}\) with the scalar \(W\) of §348. For each integer \(J\ge1\) the physical radius satisfies
\[
 \log\frac{R_\epsilon}{l\sqrt\epsilon}
  =\sum_{n=1}^J \epsilon^n(A_n L+B_n)
      +O_J(\epsilon^{J+1}L).                                      \tag{1}
\]
The coefficients agree across truncations. In particular the log of the normalized radius involves at most one power of the logarithm at every order. The normalized radius itself has an expansion in polynomials of degree **exactly** \(n\) in \(L\) at order \(n\), with leading coefficient \((-\rho/2)^n/n!\), and error \(O_J(\epsilon^{J+1}L^{J+1})\). Each \(A_n\) is determined by a finite calculation on the physical center series through degree \(2n+3\). The constants \(B_n\) generally involve the moving fold.

This is a Poincaré expansion, valid as a real positive parameter tends to zero. Nothing in the proof gives a convergent series in the order index. The polynomial degree of the auxiliary coordinate and all constants may depend on \(J\). The original \(\omega_\epsilon\) can be recovered by the exact radius identity of §379.

## 2. Polynomial coordinates of arbitrary finite degree

Fix \(m\ge\max(30,J+10)\). Use [Chart102.md](Chart102.md) with degree \(2m\), allowing its shift parameter to vary as \(\sigma_m(h)\) and its linear center coordinate as \(l_m(h)>0\). Put the center cubic coefficient equal to zero and hold the last odd center coefficient fixed at its critical value obtained by continuing the formal recurrence through the next odd row. No formal series is assumed to converge. Preserve the first equation in degree one and omit the redundant second equation. All other rows through degree \(2m\) are kept.

There is a holomorphic finite solution near \(h=0\). Indeed at zero use §§355–356. The odd first row eliminates the width and \(M(1)\) eliminates each even pair. For the remaining projection onto the odd left kernel, the cubic row fixes the positive \(l\), since the derivative of \(T/2-WT^3\) there is \(-1\) and the other factors are nonzero. The degree-five row fixes \(\sigma_m(0)=\rho\). Its slope is nonzero by the explicit degree-five identity in §355, or by varying the quintic shift in the simple characteristic direction. To see the latter directly, \(X=-\xi+\xi^3/2+(\sigma/2-3/8)\xi^5+O(\xi^7)\). At order five the only new \(\sigma\) contribution is the delayed linear matrix applied to the leading kernel vector times \(1/2\). Its projection is nonzero by simplicity of the root of \(\det M\) at \(-1\). At each subsequent odd output \(n+2\) the pivot on the odd coefficient \(T_n\), \(n\ge5\), is \(-M_{21}(-1)D_-(n-3)/2\). The computation only uses lower weights and thus holds at arbitrary degree. These pivots are nonzero. This eliminates every unfrozen coefficient and proves invertibility, including at the top pair. The implicit function theorem gives the solution. The missing degree-one row follows identically on the physical analytic branch.

Use the moving frame \(P_h(\xi)=P_{0,h}(I+\xi S_0)\) in Chart102. The analytic one-step map \(\Psi_h(\xi,w)\) sends the next correction \(w\) to the current correction. It solves the physical equations with current input \(f_{m,h}(\xi)+P_h(\xi)e\) and delayed input \(f_{m,h}(X)+P_h(X)w\). It is holomorphic near zero in \((h,\xi,w)\) since the current derivative is invertible. The following estimates hold there after shrinking the neighborhoods:
\[
 \begin{split}
 \|\Psi_h(\xi,0)\|&\le C_m|\xi|^{2m+1},\\
 \|\partial_w\Psi_h(\xi,w)\|
 &\le 1+\tfrac{19}4|\xi|^2+
 C_m(|\xi|^3+|h|+|w|).                                         \tag{2}
 \end{split}
\]
For real \(h\ge0\), one may replace the \(C_m|h|\) contribution by \(.51h+C_m h|\xi|\). Indeed at \(w=\xi=0\) the derivative is the negative diagonal matrix with entries \(e^{h/2},r e^{-h/2}\). Its difference from its critical value costs at most \(.51h\) for small real \(h\). The mixed difference at fixed \(\xi\) costs \(O_m(h|\xi|)\) by holomorphy. At \(h=w=0\) the derivative as a function of \(\xi\) agrees through order two with the negative critical quotient in Infinity100. The finite polynomials agree through those degrees, and solving a single step from zero changes the current point only by the order of the defect. The determinant bound there gives \(1+(19/4)|\xi|^2\) for that quotient. The defect bound in (2) follows from low-degree cancellation and local analytic inversion.

## 3. The true solution on a distant right half-plane

Use (5) of Chart102 with \(\sigma_m(h)\) in place of \(\rho_h\), now only on \(x=\Re y\ge X_m\), for sufficiently large fixed \(X_m\) and sufficiently small positive \(h\). Put \(d=e^{-hx}\), \(\phi=(1-d)/h\), \(T=d/\phi\). Here \(T\) is a weight. The shift is exactly the one used in (2). For precision, \(p=(1-e^{-hy})/h\) has \(\Re p\ge\phi\ge X_m/2\) and \(|p|\le2/h\). The contraction on \(|U-p|\le3\log(2|p|)\) in Chart102 applies since \(\sigma_m\to\rho\). Take \(X_m\) large to ensure \(|U|\ge |p|/1.01\), hence \(|\xi|^2\le1.01 T\). The small logarithm in the ratio at two consecutive points follows from the same derivative estimate as in Chart102. The construction uses the full imaginary period. At \(h=0\) take \(d=1,\ \phi=x,\ T=1/x\).

Set \(\nu=m-1,\ E=d\phi^{-\nu}\). For \(|w|\le E(x+1)\) the real-mesh version of (2) gives a derivative bound \(1+.6h+6T\) uniformly on this half-plane. Indeed \(E/T=\phi^{1-\nu}\). The gain in separate radii is therefore at most
\[
 (1+.6h+6T)e^{-h}(1+T\phi_h(1))^{-\nu}\le1-.2h-2T ,
 \quad \phi_h(1)=(1-e^{-h})/h .
\]
The two partial derivatives of the expression on the left at zero are \(-.4\) and \(6-\nu\), so the inequality holds for sufficiently small nonnegative arguments. The free term divided by \(ET\) is \(O_m(d^{m-3/2}\phi^{-1/2})<1\) after increasing \(X_m\). Thus there is an analytic correction bounded by \(E\). At \(h>0\) use contraction for each individual mesh. At zero use iteration and the vanishing product of \(1-2/(x+j)\) on a ray to compare any two later iterates locally uniformly. There is no assertion of a uniform contraction gap at zero mesh.

At zero mesh the original critical solution in this frame has correction \(O_m(x^{-20})\) by Infinity100 and agreement of the lower jets. For comparison with the new correction use the segment derivative bound \(1+6/x\) on both corrections and their joining segment. Iterating to infinity kills the terminal error and identifies the critical solution even when \(E\) is much smaller than \(x^{-20}\).

For \(h>0\), translation by \(2\pi i/h\) exchanges the solutions. The right germ in \(e^{-hy/2}\) is bounded at zero and its linear coefficient in the center is \(\tau_m=l_m(h)h^{(1+h\sigma_m(h))/2}\), since \(E=O_h(e^{-hx})\). Triangular uniqueness identifies it with the original physical series at this scale. In that germ the polynomial coefficients in \(\xi\) are exact through \(2m\) by the same uniqueness, using invertibility in all degrees two and higher. In particular
\[
 [w^3]t(w)=\frac{1+h\sigma_m(h)}{2h l_m(h)^2}.
\]
The physical coefficient on the left does not depend on \(m\). Since all shift parameters agree at zero the logarithm of \(l_m/l_{30}\) is \(O_m(h^2)\). The translation between the two exact solutions is therefore
\[
 F_{m,h}(y)=F_{30,h}(y-\delta_m),\quad
 \delta_m=\frac2h\log(l_m/l_{30})+
     (\sigma_m-\sigma_{30})\log h=O_m(h|\log h|).
\]
This tends to zero and suffices to identify the branches on regular compact sets and the correct stationary zero in the collar. One must not assume this translation has a convergent Taylor series.

## 4. A proof using finite iterates on shrinking disks

The following argument separates the real infinite orbit from analytic calculations on **finite** chains. Consider a fixed compact right seed disk at sufficiently large real part, with bounded imaginary heights, and its translates by nonnegative integers. We give a uniform polynomial expansion through degree \(J\) with \(O_m(h^{J+1})\) error at that seed.

For the \(j\)-th point use \(x_j=\Re y+j\). There is a fixed \(\kappa>0\) so small that for \(|\tau|\le\kappa/x_j\) the coordinate at that point is analytic and \(|\xi_\tau|^2\le1.02/x_j\). Indeed in the equation
\[
 y+j=\frac{\log(1+\tau u)}{\tau}-\sigma_m(\tau)\log u+
               \sigma_m(\tau)\log(1+\tau u)
\]
divide by \(x_j\) and compare with \(u/x_j-1\) on \(|u/x_j-1|=.01\). The error is \(O(\kappa)+O_m((1+\log x_j)/x_j)\), uniformly for the bounded imaginary parts. Shrink \(\kappa\) and increase the fixed seed location. Rouché gives the unique simple root there and the square root is selected consistently. For real mesh this is the right coordinate of Part 3 by (5) of Chart102, since \(p/x_j=1+O(\kappa)+O(1/x_j)\) and the correction is \(O_m(\log x_j)\). The shift identity on overlapping disks follows by analytic continuation. In a uniform disk argument across the seed one may use the largest real part in every parameter radius and the smallest in power majorants.

In these disks let \(\Phi_j(\tau,w)=\Psi_\tau(\xi_\tau(y+j),w)\), including the alternating character. For \(\|w\|\le2^\nu(x_j+1)^{-\nu}\), (2) gives
\[
 \|\partial_w\Phi_j\|\le1+7/x_j,\qquad
 \|\Phi_j(\tau,0)\|\le C_m x_j^{-m-1/2}.
\]
The cost \(C_m|\tau|\) is absorbed by choosing \(\kappa\) small enough. These maps send the indicated balls into the corresponding current balls \(2^\nu x_j^{-\nu}\). Indeed \((1+7/x_j)(1+1/x_j)^{-\nu}\le1-2/(x_j+9)\) by Bernoulli for \(\nu\ge9\), and the relative free term is \(O_m(x_j^{-3/2})\). The same balls contain the true real corrections whenever \(hx_j\le\kappa\), since \(\phi_h(x_j)\ge x_j/2\).

Take \(D_0=0\) and \(D_j(\tau)=\Phi_0\circ\cdots\circ\Phi_{j-1}(\tau,0)\), with the same parameter in each factor. Put \(\Delta_j=D_{j+1}-D_j\). The increment changes just the terminal input of a chain of length \(j\). The last step uses the local substitution \(X(\xi_j)\), with no separately chosen coordinate at \(j+1\) required on the edge of the parameter disk. Transport its bound by
\[
 \prod_{k<j}(1+7/x_k)\le (x_j/x_0)^7 .
\]
It follows that \(\Delta_j\) is analytic for \(|\tau|\le\kappa/x_j\) with bound \(C_m x_j^{7-m-1/2}\), uniformly on the original seed. For \(0\le i\le J\), Cauchy bounds the \(i\)-th coefficient by \(C_{m,i} x_j^{7-m-1/2+i}\). These bounds are summable. Let \(d_i\) be the infinite sum of those coefficients. The sum is locally uniform and holomorphic in the seed variable.

For the real comparison use \(N=\lfloor\kappa/(4h)\rfloor\), so \(hx_N\le\kappa/2\) at sufficiently small \(h\). Three errors remain.

1. Transport of the exact terminal correction instead of zero costs \(O_m(x_N^{7-\nu})=O_m(h^{m-8})\).
2. For \(j<N\) each increment can be Taylor expanded through order \(J\) on half of its own disk. The sum of the remainder bounds is at most
\[
 C_{m,J}h^{J+1}\sum_{j<N} x_j^{7-m-1/2+J+1}=O_{m,J}(h^{J+1}).
\]
3. For a coefficient of degree \(i\le J\) the missing infinite tail costs \(O_m(h^i x_N^{7-m+1/2+i})=O_m(h^{m-15/2})\).

The choice \(m\ge J+10\) suffices for all three bounds. This proves that the exact correction at the seed is \(\sum_{i=0}^J d_i h^i+O_m(h^{J+1})\). The argument requires no infinite-step holomorphy on a fixed complex mesh disk. In particular, arbitrarily high orders are obtained by choosing sufficiently long polynomials before taking the real limit.

## 5. Transport and the physical expansion

The frame, finite polynomial and coordinate at a fixed right point are analytic near zero mesh. Apply the preceding result on disks and continue the polynomial expansions along the finite regular path to the **delayed** collar disk. At each step the limiting current derivative is invertible by the frame bounds and the compact continuation of Contour100. Part 3 identifies the relevant perturbed germ with the translated physical one, which is close on each fixed disk by Theorem 93 and the regular continuation argument there. A finite cover and local implicit Taylor expansion preserve the error order. Cauchy retains it for spatial derivatives on smaller disks. The same argument uses the degree-60 chart on the right between the distant seed and the original network.

In the collar use the stationary system \((F,F_T)=0\), whose Jacobian at zero mesh has determinant \(F_y F_{TT}\ne0\). Solve a polynomial trial pair to degree \(J\) by that constant inverse. The residual is \(O_m(h^{J+1})\), as is the distance to the physical solution by the uniformly invertible local system. This proves a Taylor expansion for the fold \(\Omega_{m,h}\) to the required order in this coordinate. Its translation relative to the degree-60 fold has already been included through the choice of scale. No regular expansion of the square root at the *old* crossing is used.

The identity for the same physical radius is
\[
 \log\frac{R_\epsilon}{l\sqrt\epsilon}
 =\log(l_m(h)/l)+\tfrac12\log(h/\epsilon)
    +\tfrac12 h\sigma_m(h)\log h-\tfrac12 h\Omega_{m,h}.            \tag{3}
\]
Writing \(\log h=-L+\log(h/\epsilon)\) and using \(h=\epsilon+O(\epsilon^2)\) proves (1). Each first differing pair of coefficients in two candidate expansions would, upon division by that power of \(\epsilon\), force a nonzero affine polynomial of \(L\) to tend to zero. Thus the coefficients are intrinsic. Exponentiate to obtain the stated polynomial expansion of the normalized radius. The top power of \(L\) at order \(n\) comes only from the \(n\)-fold product of the leading \(-\rho\epsilon L/2\). This is nonzero.

## 6. A finite recurrence for each logarithmic coefficient

There is a shortcut if only \(A_n\) is wanted. Use the odd part of the original center, with coefficients \(t_j=[w^j]t(w),\ t_1=1\), and put
\[
 U_k(\epsilon)=t_{2k+1}/t_3^k,\quad
 G_\epsilon(w)=\sum_{k\ge0} U_k(\epsilon)w^{2k+1},\qquad
 \beta=(1+h\sigma_m(h))/2,\quad
 W_\beta(z)=z(1+z^2/\beta)^{-\beta}.
\]
Only finite truncations are used. The scaled coefficients \(\epsilon^{\lfloor(j-1)/2\rfloor} t_j\) and the analogous widths are analytic in \(\epsilon\) for fixed degree by the triangular recurrence. At each odd degree above one both forcing rows have a factor \(\epsilon\), and the determinant has one simple zero. At even degrees it is a unit. Also \(\epsilon t_3\to W>0\). Thus the \(U_k\) are analytic.

In the chart set \(z=\sqrt{\beta/h}\,\xi\). The input argument in the physical normalization is \(W_\beta(z)/\sqrt{t_3}\) by the cubic identity. Multiplying the odd center by \(\sqrt{t_3}\) gives, for \(2\le j<m\),
\[
 Q_j(\epsilon,\beta):=[z^{2j+1}]G_\epsilon(W_\beta(z))
 = (h/\beta)^j\,\frac{[\xi^{2j+1}]t_{m,h}(\xi)}{l_m(h)}.          \tag{4}
\]
Here \(t_{m,h}\) is the polynomial center in this coordinate. In particular the right side is \(O_m(\epsilon^j)\). Its linear term in \(z\) before extraction is \(z\) and its cubic term vanishes. At zero mesh \(G_0\) therefore inverts \(W_{1/2}\) through the retained degree. Differentiating the left side at fixed \(G_0\) gives
\[
 \partial_\beta Q_j(0,1/2)
 =[z^{2j+1}]\frac{\partial_\beta W_{1/2}(z)}{W_{1/2}'(z)}
 =[z^{2j+1}]z\bigl(2z^2-(1+2z^2)\log(1+2z^2)\bigr)
 =\frac{(-1)^{j+1}2^j}{j(j-1)}\ne0 .
\]
Choose \(j=n+1\). Given coefficients of \(\beta\) below order \(n\), set its next coefficient to zero in the trial polynomial. Divide the negative of the order-\(n\) coefficient of \(Q_j\) by the last displayed pivot to obtain the true next coefficient. The right side of (4) contributes zero at this order. By (3), \(A_n=-[\epsilon^n]\beta\). Induction uses physical degrees only through \(2n+3\), and does not require \(B_j\) or any new continuation. One may instead choose a common \(j=J+1\) for all \(n\le J\). The two calculations have the same answer by (4). See also the alternative using the critical coefficient at \(j=n\) in Cutoff-review103, Part IV.

## 7. The interval program

[rawlog103.py](../computations/rawlog103.py) uses Python 3.12 and python-flint 0.9.0. The [output](../computations/rawlog103.log) certifies \((-1)^n A_n>0\) for \(1\le n\le24\) and prints intervals. This last sign pattern is a finite observation with rigorous enclosures. Its persistence is open.

The code solves the physical scalar equation by the determinant itself in the variable \(\epsilon\). It then uses the two uneliminated equations at each degree with their second row multiplied by \(\alpha^2\). The raw exponential coefficients follow by differentiating in the argument variable. Division by \(1+a\) gives the sinh quotient. For a binary product of positive degrees the rescaling contributes one \(\epsilon\) unless both children have odd degree. A constant slot has no rescaling cost. At the odd outputs the two exact zero constants of the forcing rows and that of the determinant are stripped before division. Each such step loses at most one series order. Starting with \(2J+4\) coefficients leaves at least \(J+1\) for the last scaled inputs, as tested. The simple odd determinant follows also from the two characteristic roots \(-\mu,-1/(r\mu)\) and the nonzero slope of \((-\mu)^{2k+1}+\mu\) for \(k>0\).

For each \(k\le j\), test multiplies \(U_k\) by
\[
 \prod_{s=0}^{j-k-1}\frac{-(2k+1)-s/\beta}{s+1},
\]
the exact coefficient from \(W_\beta^{2k+1}\). The pivot comes from the analytic identity, not a numerical estimate of a small derivative. Both the growing-row and common-row recursions are run through 24 using degrees through 51. They share the same raw coefficient algorithm. The cubic log coefficient is also checked from a different parameterization in psecond103. In the original order variable it belongs to \((-2.501673,-2.501672)\).
