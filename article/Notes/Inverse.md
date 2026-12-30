# The inverse and a robust cutoff

The minimax gap in the preceding supplement can be extremely small. We enclose it on its own scale. An input of the form \(R2^{-N}\) may have an enormous binary exponent \(N\). Storing \(N\) in binary is enough even for the running time estimate.

Let \(f_v(y)=(1+v+y^2)/2\), \(y_1(v)=0\), \(y_{i+1}(v)=f_v(y_i(v))\) and \(G(v)=\lim 2^{1-i}\log y_i(v)\). Write \(y=y_{s+1}(v)\) after \(s\) applications. For \(s\ge1\), (7) of Theorem 25 gives
\[
 \frac y2\le\exp(2^sG(v))\le \frac y2+\frac{1+v}{2y}\le\frac y2+1. \tag{1}
\]
The last step uses \(y\ge y_2=(1+v)/2\). In particular
\[
 1+v\le 4\exp(2G(v))\le v+5.                                  \tag{2}
\]

**Theorem 28 (inverse conditioning).** For \(0<a\le b\),
\[
 G(b)-G(a)\ge\tfrac14\min\{G(a),1\}\log(b/a).                 \tag{3}
\]
If \(W>0\), \(P\ge1\), \(P G(W)=A\ge1\), \(0\le d\le1/128\), then
\[
 P G(v)\le A+12d \ \Longrightarrow\ v\le(1+96d)W,\qquad
 P G(v)\ge A-12d \ \Longrightarrow\ v\ge(1-96d)W              \tag{4}
\]
for \(v>0\).

**Proof.** Use \(u_i=v\partial_v y_i\). The recurrence \(u_{i+1}=y_i u_i+v/2\) gives \(u_i\ge\max(0,y_i-1)\). For \(y_i\le1\) use \(y_{i+1}-1\le v/2\), and for \(y_i\ge1\) the slack after substitution is \((y_i-1)^2/2\).

Fix the first \(k\) with \(y_{k+1}(a)\ge4\). Throughout \([a,b]\), \(y=y_{k+1}(v)\ge4\) and \(1+v\le2y\). Hence \(Y=f_v(y)\ge(1+v)+2\) and
\[
 u_{k+2}\ge y(y-1)+v/2\ge Y+1.
\]
For \(t\ge1+v+2\), \(t(t+1)\ge2(f_v(t)+1)\). Since the orbit increases, induction gives \(u_{s+1}\ge2^{s-k-1}(y_{s+1}+1)\) for \(s\ge k+1\). Integrate the derivative of \(2^{-s}\log y_{s+1}\) in \(\log v\), then take the limit. This gives slope at least \(2^{-k-1}\). For \(k=1\) this suffices. Otherwise \(y_k(a)<4\), \(1+a<8\), \(y_{k+1}(a)<12\), so \(2^kG(a)\le\log 7<2\) by (1). This proves (3).

If \(v>W\) in the first implication, then \(\log(v/W)\le48d\) by (3), implying \(W/v\ge1-48d\). Take reciprocals. In the other implication with \(v<W\), the smaller scaled minimum is at least \(1-12d\ge1/2\), giving \(\log(W/v)\le96d\). This proves (4). \(\square\)

## Reducing sensitivity to the last integer cutoff

Retain \(n,p,q,t_n,\xi=(pq-t_n)/p^2\) and \(A=\log(1/p)\) of Theorem 25. Here \(p\) is the smaller probability, \(q=1-p\), \(n\ge2\), and \(t_n\) is the minimax squared error for estimating a location in \(\{1,\ldots,n-1\}\) from that location plus one Bernoulli bit. We allow the harmless extension \(A\ge15.99\).

**Theorem 29 (overlapping cutoffs).** Choose any integer \(0\le h\le n-2\) with
\[
 A/2^h\ge4,\qquad h=n-2\quad\text{or}\quad A/2^h\le8.01 .
\]
Set \(r_1=\sqrt p,\ r_{j+1}=\sqrt{2p r_j}\), \(S=\sum_{j=1}^h 2^{j-1}r_j\), \(B=A-\log4-S\), \(Z=G^{-1}(2^{1-n}B)\). Then
\[
                  -80p\le\log(\xi/Z)\le 76p.                  \tag{5}
\]
In particular the original cutoff works. Inside the overlap, the two surrogates may differ. A certificate for the physical gap can use either one.

**Proof.** Use the notation \(x_i=b_i/p,\ e_j=b_{n-j},\ d=n-h-1\), where \(b_i\) are the physical equalizer corrections. The two recurrences we use are
\[
 2x_{i+1}-p x_{i+1}^2=1+\xi+q x_i^2,\qquad
 q e_j^2=2p e_{j-1}-p e_{j-1}^2-p^2(1+\xi).
\]
For \(n\ge3\) we still have \(h\ge1\), \(p<1/4000000\), \(50p\le r_j\le 2\sqrt p\) through \(h\). The argument for (11) of Theorem 25 uses only these inequalities, \(n-h\ge2\) and the two recurrences. In fact \(e_j\le r_j\). This holds first by \(e_1^2=p-p^2\xi/q\), then by \(r_j^2\le p\), since the subtraction of \(p^2(1+\xi)\) covers the loss \(p r_j^2\). Thus \(e_j\in[r_j-12p,r_j]\), \(e_h\ge38p\) and \(e_{j+1}/e_j<1/16\) for \(1\le j<h\).

If \(d>1\), the reverse relation and the upper cutoff give
\[
 b_d\le r_{h+1}/q\le 2e^{4.005}p/q<112p,\qquad
 b_{d-1}<16p,\qquad b_{d-2}<6p
\]
when the indices exist, using \(b_i\le\sqrt{2p b_{i+1}/q}\) twice. Also \(x_d>7\), since
\[
 2x_d+x_d^2\ge 1+\xi+q x_d^2=(2-e_h)e_h/p\ge(2-.001)38 .
\]
Here \(1+\xi\le 2x_2\le 2x_d\). If \(d-1\ge2\), then \(x_{d-1}>1\), since otherwise \(\xi\le1\) and \(x_d\le3\).

Stop the affine comparison one step earlier. Set \(C=(1-11p)^{-1}\). Through \(d-1\) one has \(C(2-b_i-b_{i+1})\ge2\). If \(d-1\ge2\), then \((1-b_2/2)^{-1}\le1+11p\), so \(V_i=1+C(x_i-1)\) starts with
\[
 0<V_2\le 1-C+C(1+11p)(1+\xi)/2\le(1+C^2\xi)/2.
\]
The identity \((x_{i+1}-x_i)(2-b_i-b_{i+1})=(x_i-1)^2+\xi\) gives \(V_{i+1}\le f_{C^2\xi}(V_i)\) up to \(d-1\). Hence \(y_{d-1}(C^2\xi)\ge x_{d-1}\), also true by equality if \(d=2\). One more step gives \(y_d(C^2\xi)\ge x_d(1-p x_d/2)\). The bound \(u_i\ge y_i-1\) implies that \((y_i(v)-1)/v\) is nondecreasing. Increasing the parameter by a factor \(1+57p\) covers the remaining loss, since
\[
  \frac{x^2}{2(x-px^2/2-1)}<57\qquad(7\le x\le112)
\]
by monotonicity and evaluation at 112. Therefore
\[
 y_d(\xi)\le x_d\le y_d(F\xi),\qquad F=(1+57p)C^2 .
\]
The lower inequality follows at each step from \(f_\xi(x_i)\le x_{i+1}\). At \(d=1\) both values are zero.

For the terminal estimates follow \(f_\xi\) starting at \(v_d=x_d\). Write \(D_j=\log(x_{n-j}/v_{n-j})\) and \(d_j^*=\log(x_{n-j}/f_\xi(x_{n-j-1}))\) as in Theorem 25. The proof through (13) there still gives \(|D_0-\log2-S|\le33\cdot 2^h p\). For the upper side one can discard every propagation deficit. In fact \(d_0^*\le\log2\) and
\[
 d_j^*\le-\log(1-e_j/2)\le r_j/2+p/7\qquad(1\le j\le h)
\]
by \(e_j\le r_j\), \(e_j^2\le p\). Since \(D_h=d_h^*\) and \(D_{j-1}\le2D_j+d_{j-1}^*\), this yields \(D_0-\log2-S\le (2/7)2^h p\).

The continued escape rate from \(v_n\) differs from \(\log(v_n/2)=A-\log2-D_0\) by a nonnegative amount at most \(9p\) as before. By comparison, writing \(P=2^{n-1}\),
\[
 P G(\xi)\le B+38\cdot2^h p,\qquad
 P G(F\xi)\ge B-(2/7)2^h p .
\]
Indeed \(33+9/2<38\) for \(h\ge1\). At \(n=2\), \(D_0=\log2\) and the same two bounds follow directly. In both inverse comparisons the scaled minimum in (3) is at least \(2^{h+1}\), since \(P\ge2^{h+1}\), \(S\le2\sqrt p\) and \(B-(2/7)2^h p\ge A/2\). Thus \(\log(\xi/Z)\le76p\) and \(\log(Z/\xi)\le(4/7)p+\log F<80p\), proving (5). \(\square\)

# Certified inversion with a binary exponent

**Theorem 30 (compressed input).** Let \(T=R2^{-N}>0\), where \(R\) is rational with total numerator and denominator length \(L\), and \(N\ge0\) is an integer supplied in binary. For \(b\ge1\), put \(H=b+L+\lceil\log_2(N+2)\rceil\). One can return positive rationals \(l,u\) and an integer \(e\) with
\[
       2^e l\le W=G^{-1}(T)\le2^e u,\qquad u/l\le1+2^{-b}
\]
using \(O(H^9)\) bit operations and \(O(H^3)\) working bits with elementary integer arithmetic. The bound is conservative. It applies to the accelerated and automatic modes of inverse.py. A direct mode uses ordinary iteration with the same accuracy guarantee. For \(T=0\) the inverse is zero and no relative test is needed.

## One terminal comparison suffices

**Proof.** Write \(D=b+16,\ d=2^{-D}\). We give the elementary routines for transcendental bounds below. Choose the least \(s\ge1\) such that \(\alpha=2^sT\ge D\). The bit lengths of numerator and denominator place \(s\) within a constant of
\[
 \max(1,N+\operatorname{bits}(D)+\operatorname{bits}(\operatorname{den} R)
                         -\operatorname{bits}(\operatorname{num} R)).
\]
Adjust by exact comparisons, shifting only by the difference of exponents. Thus \(|s-N|=O(L+\log D)\) and \(s\) uses \(O(H)\) bits. First take \(s>1\), so \(\alpha<2D\).

We have \(W>1/s^2\). Otherwise \(y_{i+1}(W)\le1+iW\) through \(s\) applications, since \(f_W(1+iW)\le1+(i+1)W\) when \(i^2W\le1\). Equation (1) would give \(\alpha\le\log 2\). Set
\[
 P=D+2\operatorname{bits}(s+2),\quad M=2^P,\quad
 \delta=1/M<d W,\qquad U=2\,\mathrm{Exp}_D(\alpha).
\]
The routine \(\mathrm{Exp}_D(a)\) lies between \(e^a\) and \((1+8d)e^a\), on the grid of spacing \(d\). Thus \(U\) is on the \(\delta\)-grid.

Bisect on that grid. Start at zero and an upper endpoint \(2^{2+2\lceil 2T\rceil}\), sufficient by (2). When \(s>\operatorname{bits}(D)+2\), use \(\lceil2T\rceil=1\) without constructing the tiny \(T\). Try a grid point \(v\). Put it on the lower side immediately if \(v\le6\delta\). Otherwise start at \(Y=0\) and perform \(s\) applications in blocks of positive lengths. A block of length \(j\) must return a number in
\[
             [f_v^{\,j}(Y)-3\delta,\ f_v^{\,j}(Y)].             \tag{6}
\]
The superscript denotes iteration. After any total of \(i\) applications,
\[
             y_{i+1}(v-6\delta)\le Y\le y_{i+1}(v).             \tag{7}
\]
Indeed all maps are increasing on nonnegative arguments. For the lower bound compare the first \(j-1\) exact steps with the smaller parameter. In the last step the parameter difference alone contributes \(3\delta\), paying for the whole block error. This proves (7) inductively, including nonnegativity. It avoids a product of derivatives over the long orbit.

If \(Y\ge U\), stop and assign the trial to the upper side. The exact orbit is increasing, so (1) gives \(G(v)\ge T\). If instead the last value is below \(U\), then (1) and (7) give
\[
 \exp(2^s G(v-6\delta))\le U/2+1\le (1+9d)e^\alpha
\]
because \(e^{-D}\le d\). Hence \(2^s G(v-6\delta)\le\alpha+12d\). By (4) the lower assignment always guarantees \(v-6\delta\le(1+128d)W\), including the immediate assignment. Decisions require just an integer comparison, with equality assigned to the upper side. Even if trial decisions overlap or fail to be monotone, their guarantees persist.

When the endpoints \(a,c\) are adjacent, return
\[
 l=(a-6\delta)/(1+128d),\qquad u=c,\qquad e=0 .
\]
Then \(l\le W\le u\) and \(l\ge u(1-7d)/(1+128d)>0\). Thus \(u/l\le1+256d\). The grid search takes \(O(H)\) trials and never applies an ordinary orbit step to a value above the stopping threshold.

## Skipping the slow part by integer interpolation

In coordinates \(x=Y-1\), use the auxiliary polynomial
\[
 F_t(x)=x+t(x^2+v)/2,\qquad c_i(j)=[t^i]F_t^{\,j}(x).
\]
Here \(c_0(j)=x\), and for \(i\ge1\)
\[
 c_i(j+1)-c_i(j)=\tfrac12\left(\sum_{r=0}^{i-1}c_r(j)c_{i-1-r}(j)
                  +{\bf1}_{i=1}v\right),\qquad c_i(0)=0.      \tag{8}
\]
Thus \(c_i(j)\) is a polynomial in the integer time \(j\) of degree at most \(i\). Induct on \(i\), summing a polynomial of degree at most \(i-1\) in the binomial basis. This is the reason a long block need use only a short table.

Let \(X=Mx,\ V=Mv,\ R_0=\max(|X|,\lceil\sqrt{VM}\rceil)\), \(\rho=R_0/M\). For a fixed \(k\ge1\) take a block of length
\[
 j=\min\{\text{remaining time},\lfloor(4\cdot2^k\rho)^{-1}\rfloor\}.
\]
For \(j<2\) use one ordinary step rounded down. Otherwise take \(m=\lceil\operatorname{bits}(R_0)/k\rceil\). Replacing \(x\) by \(|x|\) majorizes every coefficient in absolute value, by (8). At \(t=2^k\) the positive orbit stays below \(2\rho\) through \(j\) steps. Up to that barrier each increment is at most \(5\cdot2^k\rho^2/2\) and the cumulative increase at most \(5\rho/8\). Hence at \(t=1\) the absolute omitted tail is bounded by
\[
       2\rho\,2^{-k(m+1)}\le\delta .                           \tag{9}
\]
Evaluate \(\sum_{i=0}^m c_i(j)\) exactly, round down to the grid, then subtract one grid unit. This gives (6), even for negative \(x\) and signed coefficients.

For clarity, (8) operates on integers \(C_i=2^i M^{i+1}c_i\). The difference is the convolution of the \(C_r\)'s plus \(VM\) when \(i=1\). Update in descending order. At times \(r=0,\ldots,m\) form the integers
\[
        A_r=\sum_{i=0}^m C_i(r)(2M)^{m-i}.
\]
The numerator at time \(j\) is exactly \(\sum_{i=0}^m\binom ji\Delta^i A_0\), by forward differences. Divide by \((2M)^m\) with floor to get grid units. The majorant in (9) is needed only at the target time. The interpolation table can extend beyond it.

## Work and storage

For fixed \(k\) there are \(O(H)\) blocks per trial before the threshold, counting maximal admissible jumps and isolated steps when no jump fits. Here are details at the slow point. With \(r=\max(|x|,\sqrt v)\), \(r\le\rho\le2r\) since \(v>6\delta\). Every exact step from \(x\) increases by \((x^2+v)/2\). Thus each block advances at least \(jv/2-3\delta\), which is positive for \(v\ge7\delta\). Consider dyadic bands in \(|x|\) starting at \(\sqrt v\), separately on each side, and the single interval \(|x|\le\sqrt v\). Restrict first to \(-1\le x\le3\). With lower band scale \(r_0\) (use \(\sqrt v\) in the central interval), a full block starting there has length at least \(c_k/r_0\) for a fixed \(c_k>0\). If the block does not leave that band, its exact intermediate steps have squared height at least \(r_0^2/4\) outside the central interval whenever \(r_0\ge6\delta\). On the negative side the exact endpoint can overshoot the computed endpoint by at most \(3\delta\). In the central interval \(v=r_0^2\) suffices. The exact advance is at least \(jr_0^2/8\) and at least \(7j\delta/2\), so after rounding at least one seventh of the exact advance remains. Thus only a bounded number of full blocks can stay in each band. A block leaving a band is charged once, and there is at most one shortened final block. When \(Y\ge4\) ordinary rounded steps satisfy \(Y'/2\ge(Y/2)^2\), since the additive term exceeds the grid spacing. The logarithm of \(Y/2\) at least doubles, costing \(O(\log D)\) further steps. The number of bands is \(O(P)\).

Here the full-block count concerns maximal jumps with isolated single steps. The accelerated mode takes \(k=3\). The automatic mode takes \(k=5\) and uses one ordinary step whenever the proposed length is at most \(P^2\). Either at most \(P^2\) steps remain, or such a step starts in a band with \(1/r_0=O(P^2)\). The same advance estimate gives \(O(P^2)\) ordinary steps per such band. Ordinary steps need \(O(H^2)\) bit operations each. This extra work fits the stated bound.

Each jump uses \(O(m^3)\) integer operations. The entries use \(O(H^2)\) bits. To see this even beyond the target time, apply the positive majorant with \(t=1/(4(m+1))\) for the first \(m\) steps, where \(|x|,\sqrt v\le1\). It stays below two, hence \(|c_i(r)|\le 2(4(m+1))^i\) there. Scaling costs \(O(mP)\) bits. Differences add \(O(m)\) bits and binomial weights add \(O(m\log(s+1))\). Only a constant number of length \(O(H)\) arrays are needed. Schoolbook multiplication and division cost \(O(H^4)\) per operation on these integers. The product of \(O(H)\) trials, \(O(H)\) jumps per trial and \(O(H^7)\) work per jump gives the claimed bound. The direct mode instead costs \(O(s H^3)\) for its orbit steps.

## Elementary enclosures and large arguments

For \(0\le a\le 2D\) round \(a\) up to \(a'\) on the \(d\)-grid and let \(K=\max(D,8\lceil a'\rceil)\). Evaluate the exponential series through \(K\) by starting at 1 and replacing the accumulator \(z\) by \(1+a'z/j\) for \(j=K,\ldots,1\), rounding each result upwards to that grid. Finally add \(d\). The omitted tail is at most \(d\) since \(j!\ge(j/e)^j\) and \(e/8<1/2\). The sum of amplification factors of the rounding errors is at most \(e^{a'}\), by the same series. Consequently the result lies between \(e^a\) and \(e^a e^d(1+2d)\le e^a(1+8d)\). The intermediate accumulators use \(O(D)\) bits after rounding.

For \(s=1\), \(a=2T\ge D\) can be very large. Take \(p_0=D+\operatorname{bits}(\lceil a\rceil)+5\). Compute \(L_0\le\log2\le U_0\) by flooring the first \(p_0\) terms of \(2\sum_{i\ge0}(1/3)^{2i+1}/(2i+1)\) together to spacing \(2^{-p_0}\), then adding two units for the upper bound. The geometric tail is less than one unit. Set
\[
 e=\lfloor a/U_0\rfloor,\quad C=4\,\mathrm{Exp}_D(a-eL_0),\quad
 u=C,\quad l=C/(1+16d)-5d .
\]
Here \(1/2<L_0<U_0<1\), \(D\le e\le2a\), \(e(U_0-L_0)\le d/8\), and \(0\le a-eL_0<2\). Therefore \(C/(1+16d)\le4e^{a}2^{-e}\le C\), where the exponential uses the natural base. Equation (2) gives the bracket and \(C\ge4\) gives \(u/l\le1+32d\). No decision about an exact integer logarithm is required. The elementary sums, shifts, integer square roots and divisions fit the same bit bounds. For example a common denominator made from the largest power of three and the product of odd denominators costs \(O(H^2)\) bits. \(\square\)

## A short certificate for very small targets

**Corollary to Theorem 30 (explicit phase bound).** Let \(J\ge9\) be the integer satisfying \(1\le2^J T<2\). Then
\[
                 J-6 < \frac{2\pi}{\sqrt W} < J+7.            \tag{10}
\]
Thus when \(J\ge64\cdot2^b\) no orbit steps are necessary. The two accelerated modes take this shortcut before bisection.

**Proof.** Start \(x=y-1\) at \(-1\), now using the true parameter \(W=w^2\). Let \(j\) be the first number of applications giving \(x_j\ge1\), with starting index zero. First \(W<1\). At parameter one, increments are at least \(1/2\), so after four steps \(y\ge2\) and after two more \(y\ge29/8\). By (1), \(G(1)\ge2^{-6}\log(29/16)>1/128>T\). Thus \(1\le x_j\le2\). Again by (1), \(2^jT\le\log(5/2)<1\) while \(2^{j+2}T\ge\log(29/16)>1/2\), giving \(1\le J-j\le3\).

Write \(x'=x+(x^2+W)/2\), \(L=x^2+W\), \(\theta=\arctan(x/w)\). Since \(W+xx'=L(1+x/2)>0\), the angle increment is \(\arctan(w/(2+x))\). Also \(L'/L=(1+x/2)^2+W/4\). Therefore
\[
 E=\frac2w(\theta'-\theta)+\tfrac12\log(L'/L)-1,\qquad
 |E|\le x^2/2+2W/3\le\tfrac43(x'-x).
\]
Indeed with \(t=1+x/2\ge1/2\), the part \(1/t+\log t-1\) is between zero and \(2(t-1)^2\) by integration of \((t-1)/t^2\). The two remaining terms have opposite signs. The arctangent error has magnitude at most \(2W/(3(2+x)^3)\), and the extra logarithm at most \(W/(2(2+x)^2)\). Consequently \(|\sum E|\le4\). Summation gives
\[
 \frac{2\pi}{w}
 = j+\sum E-\tfrac12\log\frac{x_j^2+W}{1+W}
     +\frac2w\big(\arctan w+\arctan(w/x_j)\big).
\]
The logarithmic contribution is between \(-\log2\) and zero. The last term is greater than two and less than four. Indeed \(\arctan u\ge u-u^3/3\) gives a first contribution at least \(4/3\) and a second at least \(2/x_j-2/(3x_j^3)\ge11/12\). Substituting \(1\le J-j\le3\) proves (10), since \(-3-4-\log2+2>-6\). This strengthens the earlier lower bound \(J-8\), which by itself did not justify the implemented denominator \(J-7\). The sharper result in Theorem 33 is independent of this repair.

For implementation, obtain \(J\) by normalizing \(R\) and adding \(N\). Use \(D=b+16\) terms each of the alternating series in \(\pi=4(\arctan(1/2)+\arctan(1/3))\). The identity follows by addition of angles, and the combined error is less than \(d=2^{-D}\). Floor the sum to that grid and subtract one unit or add two units to get \(\pi_-,\pi_+\). Return
\[
           l=(2\pi_-/(J+8))^2,\qquad u=(2\pi_+/(J-7))^2 .
\]
Since \(\pi_->3\), the log width is at most \(2d+30/(J-7)\le0.51\cdot2^{-b}<\log(1+2^{-b})\). The last inequality uses \(b\ge1\). These rational computations fit the preceding complexity bounds. \(\square\)

# Returning to the minimax problem

**Theorem 31 (physical enclosure).** For rational \(0<p\le e^{-16}\), any binary integer \(n\ge2\), and \(b\ge1\), physical in inverse.py returns \(l,u,e,h\) with
\[
 2^e l\le (pq-t_n)/p^2\le2^e u,\qquad \log(u/l)\le160p+2^{-b}.
\]
For the automatic and accelerated modes the bit and storage bounds of Theorem 30 hold with \(H=b+\operatorname{bits}(p)+\operatorname{bits}(n)\), counting both integers of the fraction. This includes forming the surrogate. The term \(160p\) is approximation error. Theorem 30 alone has no such floor.

**Proof.** Let \(L\) be the denominator length and \(c=b+16+\operatorname{bits}(L)\), \(\epsilon=2^{-c}\). Factor \(1/p=2^a y\) with \(1\le y<2\). As in the large argument routine, use the first \(c\) terms for \(\log y\), replacing \(1/3\) by \((y-1)/(y+1)\), then floor the sum on this grid. Combining with the lower approximation to \(\log2\) gives a rational \(A_-\) with
\[
 0\le A-A_-\le(2a+2)\epsilon<.01 .
\]
Choose the original cutoff with \(A_-\) in place of \(A\). It automatically satisfies Theorem 29. The code accepts \(A_-\ge15.99\), which includes every promised input. Exact floor selection at the true logarithm is unnecessary.

Use the upper approximation to \(\log 2\) in the subtraction of \(\log4\). Round each radical \(r_i\) down to the same grid using an integer square root after flooring the scaled radicand. The error is less than \(2\epsilon\) at every retained term. Indeed the propagation factor from one root to the next is at most \(2p/r_{i+1}\le1/25\) by subtraction of squares, even if the rounded root vanishes. Thus the computed \(\widehat B\) obeys
\[
 |\widehat B-B|\le(2a+6+2^{h+1})\epsilon\le 6(L+1)\epsilon .
\]
Here \(2^h\le A/4\), \(A\le L\). Both \(B,\widehat B>1\). By (3) the absolute log error in the inverse is at most \(4|\widehat B-B|\le 2^{-b-8}\), independent of \(n\).

Call Theorem 30 on \(\widehat B\,2^{1-n}\) with \(b+4\) bits. Divide its lower mantissa and multiply its upper mantissa by the same upper bound \(\mathrm{Exp}_{b+16}(80p+2^{-b-8})\). By (5) this encloses the physical value. The logarithmic width is bounded by
\[
 2^{-b-4}+2(80p+2^{-b-8}+8\cdot2^{-b-16})\le160p+2^{-b}.
\]
The common dyadic denominator has \(O(H)\) bits. In the logarithm sums, the largest rational power and the product of odd denominators give a common denominator of \(O(H^2)\) bits. Reduced intermediate fractions fit that bound as well. Ordinary integer powering, fraction reduction by Euclidean division and the \(O(\log(L+1))\) radicals fit the stated budgets. \(\square\)

For example, with \(p=2^{-256}\) and \(n\) written using a thousand binary digits, the input to the inverse still consists of an ordinary rational and one binary exponent. The complexity result is asymptotic. In the reference implementation short blocks are usually faster by direct iteration. A large polynomial bound alone does not establish a speed advantage.

## A logarithmic displacement of the least favorable prior

**Theorem 32 (shifted sine profile).** Use \(m=n-k(p)\) from Theorem 24 and extend the least favorable masses \(a_j\) by zero as in Theorem 27. Put \(\sigma=(q-p)\log m\). Uniformly over \(0<p\le1/2\) as \(m\to\infty\),
\[
 \max_{0\le j\le m}\left|m a_j-2\sin^2\!\frac{\pi(j+\sigma)}{m}\right|
 =O(m^{-1}),\qquad
 a_{m-1}\asymp m^{-3},\qquad \sum_{j\ge m}a_j=O(m^{-3}).
\]
Consequently
\[
 \max_{0\le j\le m}\left|m a_j-2\sin^2(\pi j/m)\right|
 =\frac{2\pi(q-p)\log m}{m}+O(m^{-1}).
\]
The logarithm is necessary in the unshifted profile at any fixed bias with \(p<1/2\). The bound on the tail has sharp order along sequences with \(p\to0\) and \(m\to\infty\).

**Proof.** We use the core chain of Theorem 24 with \(X_1=-1/(2q)\), \(1/4\le X_m\le1\), \(z=w^2\), \(w\asymp m^{-1}\). Define
\[
 L_j=z+X_j^2,\quad \theta_j=\arctan(X_j/w),\quad
 v_j=(X_j+X_{j+1})/2,\quad
 R(s)=\frac{1+2qs}{1-2ps}.
\]
The symbol \(L_j\) denotes a positive number here. The logarithmic increment in Theorem 24 is \(\log(L_{j+1}/L_j)\). The cell identities and the prior ratios give
\[
 L_{j+1}/L_j=R(v_j)\quad(1\le j<m),\qquad
 a_j/a_{j-1}=1/R(X_j)\quad(2\le j<m).
\]
Since \(R\) increases on the interior of the chain, \(a_j L_j\) decreases and \(a_j L_{j+1}\) increases for \(1\le j<m\). Choose \(r\) with \(X_r\le0<X_{r+1}\). Then \(X_{r+1}-X_r\le2z\) by the crossing estimate of Theorem 24. With \(K=a_rL_r\), the two monotonicities place \(a_jL_j/K\) between \(1\) and \(R(v_r)/R(v_j)\), in either order.

Both factors \(1+2qv_j\) and \(1-2pv_j\) lie in \([1/4,3]\) by the denominator bounds in Theorem 24. If \(X_{j+1}\le0\), then \(|v_j|\le|X_j|\). Otherwise
\[
 X_{j+1}/2\le X_{j+1}-p X_{j+1}^2=X_j+qX_j^2+z\le2|X_j|+z.
\]
Thus \(a_jL_j/K\asymp1\) and \(a_jL_j/K=1+O(|X_j|+z)\). As \(z/L_j=\cos^2\theta_j\) and \(z|X_j|/L_j\le w/2\), we obtain
\[
 a_j/(K/z)=\cos^2\theta_j+O(m^{-1})\qquad (1\le j<m).
\]
Also \(X_{m-1}+qX_{m-1}^2=X_m-pX_m^2-z\ge1/8-z\), so \(X_{m-1}\ge1/16\) for large \(m\) by monotonicity on the physical interval. Hence \(a_{m-1}\asymp K\). Every subsequent ratio on the support is at most \(2/3\) by Theorem 27. If \(p\le1/4\) then \(m<n\) and \(a_m/a_{m-1}\ge(1-2p)/3\ge1/6\).

Sum the compensated increments \(E_i\) from Theorem 24 only up to \(j-1\). The estimate \(|E_i|\le C(X_{i+1}-X_i)\) gives
\[
 \frac{C_p(z)}w(\theta_j-\theta_1)
 =j-1+\sum_{i<j}E_i-D_p(z)\log(L_j/L_1)
 =j-D_p(z)\log L_j+O(1).
\]
Here \(L_1\asymp1\), \(\theta_1=-\pi/2+O(m^{-1})\), \(\pi C_p(z)/w=m+O(1)\), and \(D_p(z)=(q-p)/2+O(z)\) by the reciprocal logarithm expansion. Since \(L_j=z/\cos^2\theta_j\) and \(c_0/m\le\cos\theta_j\le1\) for an absolute \(c_0>0\), it follows that
\[
 \theta_j=\phi_j+\frac{\pi(q-p)}m\log\cos\theta_j+O(m^{-1}),
 \qquad \phi_j=-\frac{\pi}{2}+\frac{\pi(j+\sigma)}m.
\]
Taylor expansion of the squared cosine at \(\theta_j\) shows \(\cos^2\theta_j=\cos^2\phi_j+O(m^{-1})\). Indeed the linear term uses boundedness of \(u|\log u|\) on \(0<u\le1\) and the quadratic remainder is \(O(m^{-2}\log^2 m)\).

Sum over \(1\le j<m\), using \(\sum_{j=1}^m\cos^2\phi_j=m/2\) by the geometric series and \(\sum_{j\ge m}a_j=O(K)\). Normalization gives \(z/K=m/2+O(1)\), so \(K\asymp m^{-3}\) and the asserted profile holds at interior indices. At \(0,m\) the target is \(O(m^{-2}\log^2 m)\), while \(a_0=0\) and \(a_m=O(K)\). Finally the difference of the two sine profiles is \(2\sin(\pi\sigma/m)\sin(\pi(2j+\sigma)/m)\). The maximum absolute value of the second factor on the grid is \(1+O(m^{-2})\), which gives the stated sharp leading term. \(\square\)

# Reproduction and formal scope

In Notes, run \(\texttt{python -B invcheck.py}\) with python-flint installed and assertions enabled. The solver itself uses only the standard library. The examples below use input \(R=1\) and ten requested bits, with accelerated mode forced. Counts include all bisection trials. The last column is the integer part of \(10^{12}l\).

|Exponent \(N\)|Single steps|Jumps|Scaled lower endpoint|
|---|---|---|---|
|300|10874|101|432877941|
|400|14028|101|244295938|
|500|8156|4685|156659305|

Each bracket intersects its independently iterated direct counterpart. The test suite also checks 59 brackets by independent ball arithmetic using (7) of Theorem 25, including a 512-bit request and a target exceeding \(10^{64}\). It compares 72 jumps with finer directed iteration and exercises one isolated \(10^{100}\)-step jump against coarse bounds. That last test concerns a single block. The checker compares 12 inputs near the phase switch with direct iteration and exercises \(N=10^8\) at four bits and \(N=10^{100}\) at 256 bits with zero orbit steps. For 40 physical tests it verifies containment of the rational minimax intervals from Binary.py on both sides of \(A=16,32,64,128\), including examples where the integer cutoffs differ.

The new Lean modules prove the limit and continuity of \(G\), (1)--(4), inverse existence and uniqueness, the horizon bound, propagation of (6) to (7) for variable blocks, and the final bracket from terminal inequalities. The zero-based Lean orbit index counts applications. The additional Lean modules now cover polynomial interpolation, the tail in (9), the signed integer block, and the two trial decisions under assumptions on the exponential threshold. Theorem 29, production of all oracle premises by the program, the cost estimates and Theorems 31--32 retain written proofs. The Lean guide gives the exact dependency and replay scope.
