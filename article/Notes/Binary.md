# The bounded binary location experiment

The fair case of Theorem 14 admits a statistical interpretation. Here we solve the experiment for every fixed bias and derive a full expansion. A separate positive series then proves that the fifth-order error in the earlier fair expansion is sharp. All asymptotic constants may depend on the bias. No limit in which a probability vanishes is taken.

## The finite rule and its uniqueness

**Theorem 20.** Let \(Y=J+B\), \(1\le J\le n-1\) an unknown integer, \(n\ge2\), and \(P(B=1\mid J=j)=p\in(0,1)\), \(q=1-p\) for every admissible input. Under squared loss there is a unique constant \(t_n\in[0,pq)\) giving
\[
 b_1=0,\quad b_{j+1}=1-\sqrt{(t_n-qb_j^2)/p},\qquad b_n=1 .
\]
Interior values belong to \((0,1)\). The estimator \(Y-b_Y\) is minimax with risk \(t_n\). Its unique least favorable prior satisfies
\[
 \frac{a_j}{a_{j-1}}=\frac{p(1-b_j)}{q b_j},\qquad 2\le j<n .
\]

**Proof.** At \(t=pq\) the forward map is increasing on \([0,p]\), fixes \(p\) and takes 0 strictly above 0. At \(n=2\) use \(t_2=0\). If the old last value \(b_n\) equals one at \(t_n\), then on \([t_n,pq]\) it is continuous and strictly decreasing in \(t\) by induction. It ends below \(p\). Thus \(q b_n^2=t\) has exactly one solution on that interval, strictly inside, giving \(b_{n+1}=1\). For \(0\le t<t_n\) a square root has already failed in the construction through \(b_n\), by the same induction. In fact on \([t_n,t_{n+1})\) the next radicand is negative. For \(t>t_{n+1}\) up to \(pq\) the new value stays in \((0,1)\) and decreases strictly. This also proves the inductive domain assertion. The risk at each parameter is \(qb_j^2+p(1-b_{j+1})^2\). At each observation with positive probability the prescribed correction is precisely the posterior probability of \(B=1\) under the ratio prior. The common risk is Bayes and minimax. Squared risk exceeds Bayes risk by the average squared difference from the posterior mean. The constructed prior has full support, making the estimator unique on all possible observations. For any other maximizing prior this same rule must be Bayes. A single positive mass forces both available neighbors to be positive, since at each shared observation \(0<b_j<1\). Induction fixes the ratios, proving uniqueness. When \(n=2\) there is just one parameter, and \(t_2=0\).

An exact real-valued observation with \(J\) in a closed real interval of length \(L\) has minimax risk \(t_{\lfloor L\rfloor+2}\). The fractional part reveals the coset. Solve each finite chain by translation. The longest chain gives both a lower bound and a matching uniform upper bound because the risks increase in length. The estimator is measurable by the floor and ceiling formulas for the feasible endpoints. At noninteger \(L\) there are multiple longest chains, yielding multiple least favorable priors. At integer \(L\) there is only one longest chain. A least favorable prior must be concentrated on it, by integrating the risks of the chain rules, and is then unique. This uses exact real observations.

## Distribution and first asymptotic

Extend the prior by \(a_0=a_n=0\), and interpret \(0/0=0\). The conditional variance formula and \(qx+py-xy/(px+qy)=pq(x-y)^2/(px+qy)\) give
\[
 pq-t_n=(pq)^2\min_{\sum a_j=1,\ a_j\ge0}
             \sum_{j=1}^n\frac{(a_j-a_{j-1})^2}{p a_{j-1}+q a_j}.
\]
Thus \(n^2(pq-t_n)\to 4\pi^2 p^2q^2\), and \(n a_j=2\sin^2(\pi j/n)+o(1)\) uniformly. To verify this, interpolate \(\sqrt{n a_j}\) as in Theorem 14. Each scaled difference energy is multiplied by \((x+y)^2/(p x^2+q y^2)\) with \(x,y\) the consecutive square-root heights. It lies in \([1,1/(pq)]\) off the zero pair and converges locally uniformly to four on the positive set of the limiting function. For the sine test the derivative is bounded, so the discarded end intervals cost arbitrarily little. The same compactness, lower semicontinuity and normalized first eigenfunction argument applies.

## Shift of effective length

**Theorem 21.** Set \(c=2pq\). For an edge \(x,y\) let
\[
 \Delta=y-x,\quad z=x+y,\quad
 A=c+(q-p)z/2-\Delta/2,\qquad
 R(x,y)=c/A-1+\tfrac{q-p}{2}\log\frac{c+qz}{c-pz}.
\]
Define the left critical chain by \(x_0=-p\), \(x_{i+1}=q-\sqrt{q-(q/p)(p+x_i)^2}\). It increases to zero, by the critical forward iteration and its unique fixed point in this interval. Write \(R_p\) for the sum of \(R(x_i,x_{i+1})\) over all \(i\ge0\) and \(R_q\) for the same object with probabilities interchanged. For each fixed \(p\in(0,1)\) we obtain
\[
 t_n=pq-\frac{\pi^2c^2}{(n+\gamma_p)^2}+o(n^{-3}),
 \qquad \gamma_p=1+R_p+R_q-(q-p)\log(q/p).
\]
The fair case gives \(\gamma_{1/2}=1+d\).

**Proof.** Set \(h_j=b_j-p,\ s=\sqrt{pq-t_n}\). On a finite edge \(x=h_j,\ y=h_{j+1}\), direct expansion gives
\[
 c\Delta=s^2+qx^2+py^2,\quad s^2+xy=A\Delta,\qquad
 s^2+x^2=(c-pz)\Delta,\quad s^2+y^2=(c+qz)\Delta.
\]
All increments are strictly positive. In particular the log terms telescope exactly. For large \(n\), \(A,c-pz,c+qz\) are bounded away from zero uniformly on the finite edges, with bounds allowed to depend on \(p\). To see this take a subsequential edge limit as \(s\to0\). A nontrivial crossing \(x\le0\le y\) is impossible since \(qx^2+py^2\le pq\Delta\) there. If the limiting increment is positive the endpoints have the same strict sign, so all three identities after the first give positive factors. For zero increment the limiting endpoints are zero and all factors equal \(c\).

The increase of \(\arctan(h_j/s)\) on each edge is therefore \(\arctan(s/A)\). Taylor expansion has uniform remainder \(O_p(s^3)\). Summing and using the two endpoint angles yields
\[
 \pi c/s=n+1+\sum(c/A-1)+O_p(ns^2).
\]
Here the two missing endpoint angles contribute \(c(1/p+1/q)=2\). The remainder tends to zero by the first asymptotic. In \(R\) the linear terms in \(z\) cancel. Hence \(|R|\le C_p(\Delta+z^2)\le C'_p\Delta\) by Taylor expansion near zero and the first identity. Away from zero compactness gives the same estimate. The same argument applies at criticality on either half. In particular the critical sums converge absolutely.

For any fixed number of steps at the left end the finite edges converge to the left critical chain. At the right end reflect by \((x,y)\mapsto(-y,-x)\) and interchange \(p,q\), which preserves \(R\). After removing any fixed number of terms at both ends, bound the remaining sum of absolute values by a constant times the remaining total height variation. Its upper limit tends to zero as the number removed increases, since the two critical chains approach zero. It follows that \(\sum R\to R_p+R_q\). The log sum is \(\log((s^2+q^2)/(s^2+p^2))\to2\log(q/p)\). This proves the shift and remainder. At \(p=q\) one has \(R=\Delta/(1-\Delta)\) on the critical edges, so the identification with the constant of Theorem 14 follows.



# A log-free expansion for arbitrary fixed bias

**Theorem 22.** Put \(N=n+\gamma_p,\ z=s^2=pq-t_n,\ c=2pq\). There is a real analytic function \(C\) near zero and a sequence of real numbers \(g_j\) such that, for every fixed integer \(M\ge1\),
\[
 \frac{\pi C(z)}{s}=N+\sum_{j=1}^{M-1}g_j z^j+O_p(z^M),
 \qquad C(z)=c+\frac{z}{3c}+O_p(z^2).
\]
The implied constant can also depend on \(M\). The coefficients can be computed successively from absolutely convergent sums over the two critical chains. Consequently the risk has a full expansion in integer powers of \(N^{-1}\), without logarithms or a dependence on the parity of \(n\). In particular,
\[
 \begin{split}
 pq-t_n={}&c^2\tan^2(\pi/N)-2\pi^4 c^4g_1/N^5\\
 &-\tfrac23 (q-p)^2\pi^6 c^2/N^6+O_p(N^{-7}).
 \end{split}
\]
This is an asymptotic expansion to arbitrary fixed order. Convergence of the infinite formal series is not asserted.

## A compensated cell increment

Write \(m=(x+y)/2\) for the midpoint of a consecutive pair. From now on \(z=s^2\) replaces the temporary edge sum in Theorem 21. The implicit step is
\[
 (c+(q-p)m)\Delta-\Delta^2/4=m^2+z.
\]
It has a unique small analytic solution near \((m,z)=(0,0)\). Put
\[
 A=c+(q-p)m-\Delta/2,\quad
 T(m,z)=\frac{\arctan(\sqrt z/A)}{\sqrt z},\qquad
 L(m)=\log\frac{c+2qm}{c-2pm}.
\]
Use their regular values at zero. On actual edges use the actual step. By Theorem 21 all denominators are positive and bounded away from zero for sufficiently long records. We seek an increment \(E=C(z)T+D(z)L-1\) divisible by \(\Delta\) near zero.

Here is an explicit choice. For \(u=i\sqrt z\), let
\[
 \ell(u)=\log(1+u/p)-\log(1-u/q),\quad
 C(z)=u\left(\frac1{\ell(u)}-\frac1{\ell(-u)}\right),\qquad
 D(z)=\tfrac12\left(\frac1{\ell(u)}+\frac1{\ell(-u)}\right).
\]
The removable singularities leave even analytic functions of \(u\), hence analytic functions of \(z\) with real coefficients. Indeed
\[
 1/\ell(u)=pq/u+(q-p)/2-u/(12pq)+O_p(u^2).
\]
On the complex curve \(z=-m^2\), the small solution has \(\Delta=0\), \(L=\ell(m)\) and \(T=\ell(m)/(2m)\) by the logarithm formula for the arctangent, using the branches at zero. Thus \(E=0\) there. Expanding in \(z+m^2\) proves divisibility by \(z+m^2\), equivalently by \(\Delta\).

The choice has a dynamical interpretation. The forward map has nearby fixed points at \(u,-u\), with multiplier \((1+u/p)/(1-u/q)\) at \(u\) by implicit differentiation. The reciprocal logarithms above are the familiar residues in near-parabolic dynamics. We use only the elementary division just proved.

## Removing finitely many Taylor terms

Give \(m\) weight one and \(z\) weight two. For any integer \(M\ge1\) there is a polynomial \(P_M(v,z)\) such that
\[
 R_M(x,y,z)=E-\int_x^y P_M(v,z)\,dv
\]
has weighted order at least \(2M+2\) near zero after substitution of the small step. To construct it, start from \(E/\Delta\). Subtract means over the edge of monomials \(v^k z^l\), killing terms in order of increasing weight up to \(2M-1\). The mean has leading term \(m^k z^l\). Every other term contains an even positive power of \(\Delta\) in place of that many factors \(m\), increasing weight because \(\Delta\) has order two. The triangular procedure terminates and multiplication by \(\Delta\) gives the assertion. Its advantage is that every subtracted integral sums exactly over \([-p,q]\).

## Uniform control until the crossing

On the left use \(x_0=-p\) and count successive steps on the nonpositive side. Let \(I\) be the number of such steps at the actual parameter \(z\). For \(0\le Z\le z\) follow the same number of steps by
\[
 x_{i+1}(Z)=F(x_i(Z),Z)
 =q-\sqrt{q-(q/p)(p+x_i(Z))^2-Z/p}.
\]
They exist, remain nonpositive and increase with \(Z\), by monotonicity. On this region the radicand is at least \(q^2\), and \(0\le F_x=q(p+x)/(p(q-F))\le1\). All derivatives of any fixed order are uniformly bounded. The critical heights obey
\[
 |x_i(0)|\asymp_p (i+1)^{-1}.
\]
Indeed their differences are comparable to \(x_i(0)^2\) by the step equation and monotonicity. Consecutive magnitudes have ratio tending to one, so the reciprocal increments are bounded above and below by positive constants. In particular \(|x_i(Z)|\le C_p/(i+1)\).

For every integer \(r\ge1\),
\[
 |\partial_Z^r x_i(Z)|\le C_{p,r}(i+1)^{2r-1}.
\]
For the first derivative use \(F_x\le1\). For higher derivatives the term involving \(\partial_Z^r x_i\) has coefficient \(F_x\). Terms with at least two height derivatives have size at most \(O((i+1)^{2r-2})\) by induction, since their derivative orders sum to at most \(r\). Terms involving an explicit \(Z\)-derivative have even lower growth. Sum the resulting one-step inequality.

Both \(I\) and its right-hand counterpart are comparable to \(n\). For the lower bound, the last nonpositive height has magnitude \(O_p(z)\), since a crossing step has size at most \(z/(pq)\) as in Theorem 21. This includes the case of an exact zero. Thus \(1/(I+1)\le C_p (I+1)z\) by the first derivative estimate and the critical lower bound. Use \(z\asymp_p n^{-2}\). Reflect and exchange \(p,q\) for the other end. When differentiating on the right, keep the polynomial and increment in their original orientation and substitute the reflected coordinates. All local order estimates are invariant under this substitution.

## Summing the remainder

For \(0\le r\le M\), on the left edge of index \(i<I\) the previous estimates give
\[
 |\partial_Z^r R_M(x_i(Z),x_{i+1}(Z),Z)|
       \le C_{p,M}(i+1)^{-2M-2+2r}.
\]
Indeed the midpoint is \(O((i+1)^{-1})\) and \(Z=O((i+1)^{-2})\). Differentiating a convergent weighted series in the midpoint removes at most one unit of vanishing order, and an explicit parameter derivative removes at most two. Each midpoint derivative of order \(k\) contributes at most \((i+1)^{2k-1}\). This proves the bound by the chain rule. The small-step representation applies uniformly from some fixed index on, since \(\Delta\) is then small by the step equation. A fixed initial segment is regular by the critical denominator bounds and continuity.

Taylor expansion to degree \(M-1\) on each side now has a total remainder \(O_p(z^M)\), since even the \(M\)-th derivative bound is summable. Extend each coefficient sum to its infinite critical chain. At order \(r<M\) the added tail times \(z^r\) is \(O_p(z^r n^{-2M-1+2r})=O_p(n^{-2M-1})\). A single strict crossing edge, if present, has midpoint \(O_p(z)\) and contributes \(O_p(z^{M+1})\). An exact zero needs no separate edge. This argument never differentiates a moving cutoff.

Hence \(\sum R_M\) is a polynomial in \(z\) through degree \(M-1\) up to \(O_p(z^M)\). The same holds for \(\sum E\) after replacing the subtracted integral. Finally the exact identity is
\[
 \frac{\pi C(z)}s=n-1+\sum E+
 C(z)\frac{\arctan(s/p)+\arctan(s/q)}s
 -D(z)\log\frac{z+q^2}{z+p^2}.
\]
The last two terms are analytic near zero and the constant term after subtracting \(n\) is \(\gamma_p\) by Theorem 21. The coefficients are independent of truncation order by uniqueness along \(z\downarrow0\). After multiplying by \(s/N\), successive substitution is valid to every fixed order because the leading equation has derivative one in \(s\) at \(N^{-1}=s=0\). More explicitly use the implicit function theorem on any finite truncation and the mean value theorem to transfer its remainder to the true solution. The first terms are
\[
 s=\pi c/N+\pi^3c/(3N^3)-\pi^3 c^3 g_1/N^4+O_p(N^{-5}).
\]
To identify the next term set \(a=q-p,\ v=u/(c+au)\). Then \(\ell(u)=2\operatorname{arctanh}v\) and
\[
 1/\ell(u)=1/(2v)-v/6-2v^3/45+O(v^5).
\]
Consequently
\[
 C(z)=c+\frac{z}{3c}-\left(\frac4{45}+\frac{a^2}{3}\right)\frac{z^2}{c^3}+O_p(z^3)
 =\frac{s}{\arctan(s/c)}-\frac{a^2 z^2}{3c^3}+O_p(z^3).
\]
Thus \(\pi/\arctan(s/c)=N+g_1s^2+\pi a^2 s^3/(3c^3)+O_p(s^4)\). Take the reciprocal, multiply by \(\pi\) and expand the tangent. This gives
\[
 s=c\tan(\pi/N)-\pi^3 c^3g_1/N^4-a^2\pi^5 c/(3N^5)+O_p(N^{-6}).
\]
Squaring proves Theorem 22. The sixth-order coefficient after subtraction of the squared tangent vanishes exactly at the fair coin.

# A positive coefficient and an expansion to every order

**Theorem 23.** Write
\[
 t=\sqrt{2(\lambda_n^D-1/2)},\quad z=t^2,\quad
 \alpha=\arctan t,\quad N=n+1+d .
\]
Use the critical orbit \(h_0=1/2,\ \delta_i=h_i-h_{i+1}=h_i^2+h_{i+1}^2\). Define
\[
 d_i=\frac{2\delta_i}{1-\delta_i},\qquad d=\sum_i d_i,\qquad
 s_0=0,\qquad (1+2h_{i+1})s_{i+1}=(1-2h_i)s_i+1 .
\]
Then
\[
 K=\sum_{i\ge0}\big[(1-\delta_i)^{-2}-1\big]
 \left[\frac{2}{3(1-\delta_i)}-(s_{i+1}-s_i)\right]>0,
\]
\[
 \lambda_n^D=\frac12+\frac12\tan^2\!\frac{\pi}{N}
       +\frac{K\pi^4}{N^5}+O(N^{-7}).
\]
More generally \(\pi/\alpha-N\) has a full asymptotic expansion in positive integer powers of \(z\), independent of parity. Implicit series inversion gives an expansion of \(\lambda_n^D\) in integer powers of \(1/N\). No convergence of those series is assumed.

## Exact phase and regularity of the increments

**Proof.** Set \(u_j=b_j-1/2\). The equalizer gives endpoints \(-1/2,1/2\) at \(1,n\), and
\[
 x=u_{j+1}-u_j=u_j^2+u_{j+1}^2+z/2,\qquad
 2(u_j u_{j+1}+z/4)=x(1-x).
\]
Take \(n\) large, so \(z\sim\pi^2/n^2\), \(0<x<3/4\). The second identity ensures the correct arctangent branch. Summing increments of \(\arctan(2u_j/t)\) gives
\[
 \frac{\pi}{\alpha}=n+1+\sum_{\rm steps} H(z,x),\qquad
 H(z,x)=\frac{\arctan(\sqrt z/(1-x))}{\arctan\sqrt z}-1 .
\]
The function extends analytically at \(z=0\), with \(H(z,0)=0\). By reflection there are \(m=\lfloor(n-1)/2\rfloor\) equal pairs starting at the two endpoints. An unpaired central increment satisfies \(x=x^2/2+z/2=O(z)\).

For \(0\le a\le z\), follow the nonnegative half from the right by
\[
 v_0(a)=1/2,\qquad
 x_i(a)=v_i(a)-v_{i+1}(a)=v_i(a)^2+v_{i+1}(a)^2+a/2,\qquad 0\le i<m .
\]
The nonnegative branch exists on this entire interval since \(v_i-v_i^2-a/2=v_{i+1}+v_{i+1}^2\) increases with \(v_i\) in this range and decreases with \(a\). Its endpoints are \(v_i(z)=u_{n-i}\) and \(v_i(0)=h_i\), so \(0\le v_i(a)\le h_i\le1/(2i+2)\). Also \(x_i(0)=\delta_i\). For each fixed \(r\ge0\), uniformly in \(i,n,a\),
\[
 |v_i^{(r)}(a)|=O_r((i+1)^{2r-1}),\qquad
 |x_i^{(r)}(a)|=O_r((i+1)^{2r-2}).
\]
For \(r=0\) use \(a=O(n^{-2})\). For \(r\ge1\), differentiating gives
\[
 (1+2v_{i+1})v_{i+1}^{(r)}
 =(1-2v_i)v_i^{(r)}+O_r((i+1)^{2r-2})
\]
by the lower derivative bounds in the two squared terms. The multiplier after division belongs to \([0,1]\). Summing from the fixed initial value proves the first estimate. Differentiate the sum of squares for \(x_i\) to get the second. At zero these estimates hold for every index by considering arbitrarily long records. In particular \(s_i=-2v_i'(0)\) and \(x_i'(0)=(s_{i+1}-s_i)/2\).

## Coefficient and strict sign

Subtract \(x\) from \(H\) in each cell. The sum of all \(x\) is exactly one. The residual \(G=H-x\) vanishes to second order in \((z,x)\). Its derivative along the \(i\)-th paired increment is \(O((i+1)^{-2})\) by the preceding estimates. Thus
\[
 \sum H(z,x)=1+2\sum_{i\ge0} G(0,\delta_i)
 +2z\sum_{i\ge0}\left.\frac{d}{da}G(a,x_i(a))\right|_{a=0}+o(z).
\]
Indeed the missing constant tail is \(O(m^{-3})\), the central residual is \(O(z^2)\), and the derivative series is dominated. The constant is \(d\) since \(2\sum\delta_i=1\). At \(a=0\),
\[
 G_x(0,x)=(1-x)^{-2}-1,\qquad
 G_a(0,x)=-\frac{(1-x)^{-2}-1}{3(1-x)} .
\]
This gives the coefficient \(-K\).

Put \(y_i=1/(6h_i)-s_i\). The reciprocal relation \(1/h_{i+1}-1/h_i=2+d_i\) yields
\[
 (1+2h_{i+1})y_{i+1}=(1-2h_i)y_i+d_i/6.
\]
Thus \(0\le y_i\le h_i\) by induction, since \(y_0=1/3\) and \(d_i/6\le\delta_i=(1+2h_{i+1})h_{i+1}-(1-2h_i)h_i\). Consequently
\[
 s_{i+1}-s_i=\tfrac13+2(h_i y_i+h_{i+1}y_{i+1})\in[1/3,1/3+2\delta_i].
\]
The bracket defining \(K\) is at least
\((1-2\delta_i)(1-3\delta_i)/(3(1-\delta_i))>0\), since the largest increment is \(\delta_0=1-1/\sqrt2<1/3\). The series converges absolutely.

## Higher orders

For a cell from \(u\) to \(u+x\) define
\[
 P_k(x,z)=\int_u^{u+x}(2s^2+z/2)^{k-1}\,ds,\qquad k\ge1.
\]
These are polynomials divisible by \(x\) with lowest homogeneous term \(x^k\). To see this, let \(c=u+x/2\). Substitute \(s=c+xr\) and integrate for \(-1/2\le r\le1/2\). The integrand base becomes
\[
 x-x^2/2+4cxr+2x^2r^2,\qquad 2c^2=x-x^2/2-z/2.
\]
Odd powers of \(c\) vanish and each pair of \(c\)'s raises the total degree by at least one. The sum over the entire record is exactly \(\int_{-1/2}^{1/2}(2s^2+z/2)^{k-1}ds\), a polynomial in \(z\).

Fix \(M\ge1\). Successively remove every Taylor monomial \(z^b x^k\) in \(H\) of total degree at most \(M\) by subtracting the same multiple of \(z^b P_k(x,z)\), working in increasing total degree. There are no pure \(z\) terms. The residual \(R\) vanishes to order \(M+1\). By the chain rule and the derivative estimates, for \(0\le r\le M\),
\[
 \left|\frac{d^r}{da^r} R(a,x_i(a))\right|
 \le C_M(i+1)^{-2(M+1-r)} .
\]
Indeed a partial derivative of order \(j\) costs \(j\) vanishing powers, and the \(j\) derivatives of the inner arguments of combined order \(r\) give a factor \(O((i+1)^{2r-2j})\). The finitely many small indices are harmless by smoothness for \(x\le3/4\).

Taylor-expand through order \(M-1\) at \(a=0\), then sum over the pairs. The remainder is \(O(z^M)\) since the \(M\)-th derivative bounds are summable. Extending the coefficient at order \(r<M\) to the infinite critical orbit costs \(O(z^r m^{1-2(M+1-r)})=O(n^{-2M-1})\) after multiplication by \(z^r\). The possible central residual is \(O(z^{M+1})\). Adding back the exact integral polynomials proves the claimed expansion. For \(M=2\) this uses only \(P_1=x,\ P_2=x^2-x^3/3\).

In particular \(\pi/\alpha=N-Kt^2+O(t^4)\). Hence
\(\alpha=\pi/N+K\pi^3/N^4+O(N^{-6})\), giving the displayed formula for \(\lambda_n^D=(1+\tan^2\alpha)/2\). At each higher order truncate the phase to a polynomial in \(t^2\), multiply through by \(\alpha/N\), and invert locally since the derivative in \(t\) tends to one. The mean value theorem transfers the truncation error to the actual solution.

## Arithmetic check

Write \(K_i\) for the summands of \(K\). For \(0\le x\le1/3\), \(D=(1-x)^{-2}-1\) satisfies \(0\le D\le4x\), \(0\le D-2x\le7x^2\). The second bracket in \(K_i\) differs from \(1/3\) by at most \(2\delta_i\). Thus \(|K_i-2\delta_i/3|\le11\delta_i^2\), giving
\[
 \left|\sum_{i\ge m}K_i-\frac23h_m\right|\le22 h_m^3 .
\]
The integer enclosures in fifth.py at \(m=65536\) give
\(0.3778459484164633<K<0.3778459484164829\).
The coefficient \(K\pi^4\) is approximately \(36.80563038613\). At \(n=1024\) the scaled residual \(N^5(\lambda_n^D-1/2-\tan^2(\pi/N)/2)\) lies in \((36.80613678,36.80613681)\). After subtracting the fifth-order term, the residual scaled by \(N^7\) lies in \((533.33,533.36)\). These are finite checks using the tangent certificate in endpoint.py, Machin's formula, and alternating series for sine and cosine.

## Further verification and prior work

Binary.py uses approximate shooting to choose candidate corrections and exact rational arithmetic to certify the resulting bounds. For any internal corrections strictly between zero and one, with the two endpoint values prescribed, the ratios construct a positive prior. The average risk is Bayes. Hence the smallest and largest individual risks bracket the minimax value even if the corrections are inaccurate. The 80 tests include reflections, 56 explicit posterior calculations and lengths through 2048. The printed effective shifts and the finite approximations to critical sums are diagnostics. The file phasecheck.py adds 120 rational brackets including extreme biases and odd lengths, and tests a more sensitive prediction. Fitting the phase \(\pi/\arctan(s/c)-n\) at six lengths using powers \(0,2,3,4,5,6\) of \(s/c\) gives the following diagnostic.

|Bias|Estimated cubic coefficient|Prediction \(\pi(q-p)^2/3\)|
|---|---|---|
|\(1/10\)|0.67020568|0.67020643|
|\(1/4\)|0.26179921|0.26179939|
|\(2/5\)|0.04188788|0.04188790|
|\(1/2\)|\(-1.8\cdot10^{-9}\)|0|

The fitted coefficients are decimal calculations and are independent of the proof. All scripts require assertions enabled. Run them from the Notes directory with endpoint.py available.

For the Gaussian location analogue, see P. J. Bickel, \emph{Minimax estimation of the mean of a normal distribution when the parameter space is restricted}, Annals of Statistics 9 (1981), 1301--1309. The sine-squared limit is consistent with the continuous Fisher information variational problem. For the dynamical ingredient, see C. L. Petersen and S. Zakeri, \emph{Buff forms and invariant curves of near-parabolic maps}, arXiv:2412.17125, Lemma 3.1. The residue of the Buff form at a simple fixed point involves the reciprocal logarithm of the multiplier. The compensation in Theorem 22 uses precisely this local quantity. Our proof is self-contained. Its target is the complete finite-chain risk expansion and the positive coefficient in Theorem 23.
