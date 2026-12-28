# A three-term bound for the aliases of the stationary grid

The radius restriction on the longest trajectory can be separated from the radius needed to control its aliases. Terminate a second problem at site 18000 and a third one immediately at site 2450. The latter has no upper steps, so the restriction \(.024\) on the arguments of the transfer matrices drops out of its proof. The changes in the stationary position between problems then admit much smaller bounds than the individual positions.

The accompanying check is [alias130.py](../computations/alias130.py). Run `python -B alias130.py` in the supplement root with the pinned python-flint environment and assertions enabled. It reads the existing parameter and chart enclosures, checks both preliminary sources by hash, repeats the six derivative tests, and verifies the new scalar inequalities. It uses no numerical trajectory or sign data.

## Result

Keep the analytic, chart and branch assumptions of Sections 605–608, 625–627, 638–643, 659 and 790–792. Use their bounds on the reference polynomials, inverse, analytic inputs and critical derivatives. Take \(r=1/4096,\ w=\epsilon/r,\ \rho=6381510/10^{12},\ a=\rho/r\), and
\[
 J=2450,\qquad N=18000,\qquad M=21000.
\]
Let \(P_L(w)=h(Y_L-y)/(2\epsilon)\), with the same held position \(y\) and the same ordinary and fold equations below \(J\) as in Section 638. Use the degree-2001 chart at \(M\) in the original problem \(P_M\). Use the exact degree-641 chart at \(N\) or \(J\) in \(P_N,P_J\), respectively. In each case the position is solved in the stationary system. All three functions are regular at zero. Each term in
\[
 P_M=P_J+(P_N-P_J)+(P_M-P_N)
\]
is holomorphic and bounded as follows in the variable \(w\).

| Function | Disk radius \(g\) | Upper bound \(U\) |
|---|---:|---:|
| \(P_J\) | 1.51 | \(10^{-48}\) |
| \(P_N-P_J\) | 1.22 | \(7\cdot10^{-120}\) |
| \(P_M-P_N\) | .977 | \(6\cdot10^{-187}\) |

For \(0\le k<429\) the finite alias price for the coefficient of \(w^k\) is at most
\[
 \sum_{(g,U)}\frac{U}{g^k((g/a)^{429}-1)}.
\]
Indeed the unshifted 429-point discrete Fourier coefficient divided by \(a^k\) sums the exact coefficients at \(k+429l\), with multipliers \(a^{429l}\), \(l\ge0\). Apply Cauchy to the three summands separately and sum for \(l\ge1\).

For \(k\ge228\) multiply by \(W_k=(4096\cdot 2\pi^2)^k/((k-3)!\,226\cdot227 b)\) to read this charge in units of \(X_{k+1}\) as in Section 793. It is below \(4.87\cdot10^{-71}\) at \(k=272\), below \(1.44\cdot10^{-59}\) throughout \(228\le k\le277\), and below \(.0171\) throughout \(228\le k\le302\). The last upper bound evaluated at \(k=303\) exceeds three. These are **alias bounds only**. The separate costs of stationarity at the sample nodes, finite replacement of the selected infinite orbit, the held-polynomial convention and the analytic addition must still be handled for any physical sign claim.

## Time and spatial arguments

At each radius \(g\) put \(x=gr,\ h_0=x/(1-x)\). Use the time equation of Section 592 on \(|v-j|\le32,\ |Y|\le3\). On the small disk take \(J\le j\le M\), on the middle one \(J\le j\le N\), and on the large one only \(j=J\). Write \(t_j=(j+32)h_0\) and
\[
 C_j=-\log(1-32/J)+t_j/2-\log\frac{\sin(t_j/2)}{t_j/2}.
\]
All \(t_j<2\pi\). By the logarithmic sum in Section 621, the analytic logarithm of \(vE(-hv)\) differs from \(\log j\) by at most \(C_j\). The retained series and tails at .01 give \(|\sigma|<1.89,\ |\sigma-\sigma(0)|<.001,\ \sigma(0)>1.88\). The displacement \(3+1.89(\log j+C_j)\) is strictly below 32 at each last site and increases in \(j\).

Here is a useful form of the two-arc estimate of Section 676. With \(D=.988,.78,1\) on the small, middle, large disks in that order, if \(|v|\ge m>0\), then
\[
 |s_j|^2\le L_g(m):=\max\left\{\frac{h_0}{1-e^{-h_0m}},\frac{h_0}{D}\right\}.
\]
For \(\zeta=hv,\ |\Im\zeta|\le\pi\) apply the first-arc proof at the actual radius \(|\zeta|\), giving \(|e^\zeta-1|\ge1-e^{-|\zeta|}\). Divide \(|h|\) by this bound. The ratio increases in \(|h|\) and decreases in \(|v|\), with removable value at \(h=0\). For \(|\Im\zeta|>\pi\) the large disk is irrelevant. On the middle disk use \(-\sin t_N>.78\).

For the small disk a sharper lower bound is needed on this second arc. Set \(T=t_M,\ u=|\Re\zeta|\). At the given imaginary part the smaller modulus occurs at real part \(-u\). If \(u\ge2\), then \(\pi<|\Im\zeta|\le\sqrt{T^2-4}<3\pi/2\), giving modulus at least one. Otherwise partition \(0\le u\le2\) in fortieths of that interval. On \([p,p+.05]\) write \(c=\cos\sqrt{T^2-p^2},\ d=e^{-(p+.05)}\). The cosine at the actual imaginary part is at most \(c\), since cosine increases from \(\pi\) to \(2\pi\). Minimize \(1+q^2-2cq\) over \(q\ge d\). The minimum, at \(\max(c,d)\), exceeds \(.988^2\) in each of the 40 tests.

The initial derivative bound \(2L_g(J-32)<.0015\) gives contraction and a joint holomorphic time. Its fixed point satisfies
\[
 \Re v-j\ge1.88\log J-.001\log M-1.89 C_j-3.
\]
The right side is positive in all cases and greater than 10 on the middle disk through site 3000. In particular \(L_g(j)\) applies throughout and \(L_{1.22}(j+10)\) applies through that early interval. On the large disk \(|s_J|<.0252\). On the middle disk \(|s_j|<.02395\) everywhere. On the small disk \(|s_j|<.0236\) everywhere and \(|s_j|<.015554\) from \(N\) onward. The logarithms, square roots and the delayed shift identity continue from the common branches at zero by uniqueness.

## Transport on the two smaller disks

Use the bounds of Sections 625–626 with the following adjustments. Both disks allow current input .02397 in the shift test, shift displacement \(2.16/J\), gain \(4.34/J\) and delayed input below .024. In the two-part comparison of [ReachReview124, Part 3.1](ReachReview124.md), replace \(12/J^2\) by \(13/J^2\). The first cost stays below \(1.02x\). The square-root derivative still gives \(.013x+.0001/J\) for the change in spatial argument. The test uses the larger \(x\) for the coefficients in these two estimates, retaining the factor \(x\) of the actual disk in the first term.

On the middle and small disks the rate increments are below \(.00037,.00031\), respectively. The six derivative boxes of Section 593 pass at .00037 using the same state and frame radii. The mesh change of the chart on .024 through spatial degree 269 is below \(.02x\) from the 63 retained slots and the tail from .007. Together the higher spatial terms and the omitted critical terms beyond 60 still cost less than \(10^{-40}/J\). The state and delayed-argument reserves of Section 626 cover the \(10^{-11}\) tube. The signed derivative estimate, inverse perturbation and two remaining charges in that section yield the transfer bound
\[
 1+2.4\,|s_j|^2+1.75x+.05/J.
\]
This applies also to averaged blocks at the same position. The inverse current block costs less than two. The same calculations give the independent residual disk .038 and shifted input below .040.

For a scalar mesh the normalized residual on that independent spatial disk costs less than 100, as detailed in [Orbit118](Orbit118.md). In fact chart components have modulus below .22 and width below 1.22. Both hyperbolic factors including the exponential, with the removable integral for the sinh quotient, cost less than five. Use \(|\alpha^{-1}|<1.06,\ |\chi|<.8,\ |e^{-4\alpha}|<.03\) in the two rows. Exact vanishing through spatial degree 641 and the maximum principle after division by the spatial power give at most \(100(|s_j|/.038)^{642}\) on evaluation. This argument uses a scalar input, so no series norm of the remaining quotient is required.

For each interval \([j,k)\) in a partition, let \(v_j=L_g(j)\), using \(L_g(j+10)\) on the middle disk if \(j<3000\). The partition there has a breakpoint at 3000. Starting at \(G=1,\ I=0\), update in order of increasing \(j\)
\[
 G\gets G(1+2.4v_j+1.75x+.05/J)^{k-j},\qquad
 I\gets I+G(k-j)(v_j/.038^2)^{321}.
\]
Every majorizing factor exceeds one. Thus the updated \(G\) controls every product from the current interval down to \(J\), and also from any earlier starting site in the partition up to that interval. This includes the transport of every local charge through its actual intervening steps, even when the endpoint is strictly above \(J\).

Use the middle partition \(2450,2460,2470,2500,2550,2700,3000,18000\). The product is below \(7.01\cdot10^{11}\). In the terminal problem at \(N\) start on the degree-641 chart and remove the ordinary defects as in Section 627. The boundary defect there is zero. The physical discrepancy from that chart at \(J\), for fixed \(Y\), is bounded by
\[
 H=3\cdot2\cdot100 I <2.352\cdot10^{-125}.
\]
The factors three and two cover conversion from the moving frame and the current inverse. The bound on each partial transport proves strict continuation inside the tube by the same first-exit argument. The triangular inverse gives joint holomorphy.

On the small disk take \(2450,3000,4000,5000,6000,7000,8000,9000,10000,12000,14000,16000,18000,21000\). Here \(G<1.384\cdot10^9\). With \(s_*=.015554\), the terminal difference at \(J\) **in the constant frame**, between the problems starting at \(M,N\) and at the same position, costs at most
\[
 D_*=9G\left\{.7(s_*/.032)^{642}+.6(s_*/.026)^{952}
       +2(M-N)2\cdot10^5(s_*/.038)^{642}\right\}
 <6.263\cdot10^{-192}.
\]
This is the comparison in Section 792. At \(M\) the switch uses spatial degrees 642 through 951 on .032 and 952 through 2001 on .026, at costs .175 and .15 before the moving-frame factor four. The additional ordinary charges above \(N\) may retain the older \(2\cdot10^5\) coefficient. Below \(N\) transport only the difference, since both trajectories there satisfy the same equations. At \(J\) pay three for the moving frame and three for the constant inverse. Both returns are already in the common tube on this disk by Sections 625–627 and the preceding middle-disk construction. The argument on \([N,M]\) also has the displayed strict continuation margin.

## Solving for the two auxiliary positions

The stationary reference problem is unchanged. On the large disk the terminal input is simply \(F_{641}(s_J)\). No derivative estimate for a regular upper step at \(.0252\) is used. On the middle disk the terminal input from \(N\) is within \(H\) of \(F_{641}(s_J)\). On both disks let \(s_0\) bound \(|s_J|\), taking .0252 and .02395 respectively. Use \(H=0\) in the large-disk case. On the additional variable ball of radius .001 the held position plus correction has modulus below three. Put
\[
 z=x/.007,\quad T=2(100x)^{63}/(1-100x),\quad
 c_\alpha=10^6 T/(.001-T),\quad
 c_J=3\left\{H+.22(s_0/.04)^{270}+.207 z^{63}/(1-z)\right\}.
\]
The two changes from the reference equations are bounded by \(c_\alpha,c_J\) by Sections 639 and 643. Indeed the extra rate disk .001 still fits the analytic estimates, and the full chart costs below \(.207/(1-z)<.22\) on .040. The spatial and mesh truncations are charged independently.

For the residual at the held point apply [Part 3.2 of ReachReview124](ReachReview124.md) to the identical reference polynomials. With \(p=\log(g)/\log2,\ Q(u,v)=u^{1-p}v^p\), the three bounds are
\[
\begin{aligned}
 d_O&=Q(1.8\cdot10^{-67},1.2\cdot10^{-49})+c_\alpha\\
 &\quad +3000\left\{3000(3.5\cdot10^{-48})(g/2)^{230}
                   +1000(g/4)^{230}/(1-g/4)\right\},\\
 d_J&=Q(4\cdot10^{-66},3.5\cdot10^{-48})+c_J+
                10(g/3)^{230}/(1-g/3),\\
 d_F&=4\cdot10^{-80}+c_\alpha+10^6(g/4)^{230}/(1-g/4).
\end{aligned}
\]
The powers \(g/2,g/3,g/4\) refer to estimates on the held data and preconditioner. They require no continuation of the unknown root to those outer radii. The two values in \(Q\) bound the same low coefficient sums at \(r,2r\), so Hölder applies. In particular the high ordinary term retains the separation of the preconditioner product tail from the raw row tail.

For \(L=1.4\cdot10^{10},\ V=(g/2)^{230}/(1-g/2)\) the right defect in Section 641 on the solution ball of radius \(10^{-36}\) costs at most
\[
 L(10^{-76}+10^{12}V+1000\max(c_\alpha,c_J)+1.6\cdot10^{-20}).
\]
This uses the full product bound of Section 640 and Cauchy on the additional variable ball .001. The uniform \(10^9\) bound on the equations there still holds by the direct row estimates of Sections 639 and 643, including the tiny changes above. For a defect bound \(\delta\), the inverse costs at most \(L/(1-\delta)<1.5\cdot10^{10}\), and the extra projected cost per unit maximum residual is at most
\[
 .501 L \{V+\delta/(1-\delta)\}.
\]
The larger defect on the large disk requires paying a larger correction here.

| \(g\) | \(d_O\) below | \(d_J\) below | \(d_F\) below | \(\delta\) | Projected correction factor |
|---:|---:|---:|---:|---:|---:|
| 1.51 | \(7.12\cdot10^{-57}\) | \(6.24\cdot10^{-55}\) | \(4.11\cdot10^{-80}\) | \(10^{-5}\) | 80000 |
| 1.22 | \(2.34\cdot10^{-62}\) | \(1.04\cdot10^{-60}\) | \(4.01\cdot10^{-80}\) | \(10^{-9}\) | 8 |

Thus the initial steps cost less than \(10^{-37}\). Derivative variation times the inverse costs below \(10^{-9}\) by \(1.5\cdot10^{10}(1.6\cdot10^{-20})\). The frozen Newton maps contract on the original solution ball. This gives unique holomorphic roots there and the same averaged inverse estimates. For \(P_J\), the ordinary, terminal and fold projected coefficients \(77000000,88000,4.008\) plus the correction on the maximum residual give a total below \(10^{-48}\).

Finally use the system for \(P_N\) at the stationary solution of \(P_J\) on the middle disk. The sole residual is the terminal difference at this common position, at most \(3H\) after the constant frame conversion. The projected inverse costs \(88008\), giving \(88008(3H)<7\cdot10^{-120}\). On the small disk use the original system for \(P_M\) at the solution of \(P_N\). Section 641 gives \(88008D_*<6\cdot10^{-187}\) there. Only the longest problem is sampled. Both other problems serve exclusively to bound alias terms.
