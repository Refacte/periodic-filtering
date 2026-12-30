# A uniform construction with error below two

Let \(P=\log_4\log_2(1/D)\), \(0<D\le1/2\). Then
\[
 \boxed{\quad
 \min\{2(N-1),\max(0,\lfloor P-1\rfloor)\}
 \ \le C_N(D)\le\min\{2(N-1),P\}.\quad}
\]
Thus the uniform additive error is strictly below two. In fact each integer \(k\ge1\) is attained at the smallest possible pole budget whenever
\(0\le D\le 2^{-4^{k+1}}\).
Here \(C_N(D)\) is the largest number of necessary lags with at most \(N\) poles. We use the local contact notation and inequalities (1) and (2) from Section 3 of the preceding supplement, \emph{The price of ordering selected lags on the half-line}. In particular \(m_j=\int_0^1 v p(j+v)\,dv\), \(x_j\) is the kernel height, \(d_j\) the plateau sample depth, and \(t_j,e_j\) the initial and final positive lengths on cell \(j\). Write
\[
 \alpha_j=2t_j-t_j^2+e_j^2,\quad \gamma_j=t_j^2+2e_j-e_j^2,
 \quad X_j=\gamma_j+d_j,\quad Z_j=X_{j-2}+d_j\ (j\ge2).
\]
Only \(Z_j\) needs \(j\ge2\). Balance reads
\(\gamma_{j-1}+\alpha_j=1+2d_j-d_{j-1}-d_{j+1}\).
The upper estimates are unchanged. This improves its uniform error of eleven.

## Prescribe the moments

Write \(n=\lceil k/2\rceil\) and \(r_i=4(i-1)+2\) for even \(k\), \(r_i=4(i-1)\) for odd \(k\). Start with
\[
 L_n=62,\quad E_n=14,\quad\theta_n=14/62,\qquad L_{n+1}=0.
\]
For \(i<n\) work backwards with
\[
 E_i=4L_{i+1}+6,\qquad L_i=4E_i+6=16L_{i+1}+30,\qquad
 \theta_i=\frac{E_i+(3+\theta_{i+1})L_{i+1}}{L_i}.
\]
Then \(1/5\le\theta_i\le1/2\) by induction, and \(L_i\theta_i\) is integral. Put \(s=1/(1024n)\), \(w(\lambda)=\int_0^1 v2^{-\lambda v}\,dv\). Before normalization take
\[
 p(t)=\frac{2^{-st}}{w(s)}
       +\sum_{i=1}^n \frac{2^{L_i(r_i+\theta_i-t)}}{w(L_i)}.
\]
Thus \(m_j=2^{-sj}+\sum_i2^{L_i(r_i+\theta_i-j)}\) exactly. Normalization changes no sample depths.

At each integer \(j\) from 0 through \(r_n+4\), use the first spike with \(j\le r_i\) and denote its exponent there by \(F_j\), taking \(F_j=0\) if none remains. Then
\[
                .99\,2^{F_j}\le m_j\le1.01\,2^{F_j}.
\]
Indeed the slow term lies between .99 and one since \(s(r_n+4)\le6/1024\). Earlier spikes have exponent at most \(-L_h/2\) and sum to less than .001, by comparison with the series over integer rates at least 62. The designated exponent, when present, is at least 14. Consecutive nonnegative spike exponents differ by at least 14, since at \(r_h\) their difference is \(E_h-L_{h+1}\), increasing to the left. The sum of all successors relative to the designated term is at most \(1/(2^{14}-1)\).

Put \(\delta_j=F_j-F_{j+1}\) through \(j=r_n+3\). The three drops at \(r_i-2,r_i,r_i+2\), omitting negative indices, are \(L_i,E_i,L_{i+1}\). Hence
\[
 \delta_{2k}=0,\qquad \delta_{2k-2}=14,\qquad
 \delta_{j-2}=4\delta_j+6\quad(j=2,4,\ldots,2k-2),
\]
\[
                 .97\,2^{-\delta_j}\le m_{j+1}/m_j
                 \le1.03\,2^{-\delta_j}.
\]
In particular \(\delta_0=4^{k+1}-2\).

## Elementary density estimates

At an even index \(j\) with \(\delta=\delta_j>0\), take \(L=L_i\) for the designated spike. It has \(j=r_i-2\) or \(r_i\), and \(L\le17\delta\). We will use
\[
 Q=p(j-1/L)\le 9L^2m_j\quad(j>0),\qquad
 \int_0^1p(j+v)\,dv\le9Lm_j.
\]
Indeed \(w(\lambda)\ge1/(4\lambda^2)\) for \(\lambda\ge1\) by short integration, and \(.49<w(s)<1/2\). Displacement increases all components with rates at most \(L\) by at most two. For the integral use \(\int_0^1 2^{-\lambda v}\,dv\le2/\lambda\). Earlier spikes decay over more than one unit even after the displacement. Their total contribution to either estimate is less than .01 by \(\sum_{a\ge62}4a^2 2^{-a}<.01\) over integer \(a\).

For \(\delta\ge62\), the same spike of rate \(l\ge62\) dominates both \(j+1\) and \(j+2\). Here \(l=L_i\) if \(j=r_i-2\) and \(l=L_{i+1}\) if \(j=r_i\). Thus
\[
 p(j+2)\le9l^2 m_{j+2},\qquad
 m_{j+2}/m_{j+1}\le1.03\cdot2^{-l},\qquad
 x_{j+1}\le1.001 m_{j+1}.
\]
For the density bound any faster components at \(j+2\) have decayed over more than one unit, so the preceding calculation applies. For the height use Section 2 of that supplement, retaining \(x_{j+1}\le m_{j+1}+p(j+2)/2\). Also
\[
            \int_0^{1/2}v p(j+1+v)\,dv\ge .98m_{j+1},
\]
since the fraction of the designated component lost is at most \(4l^2 2^{-l/2}<.001\).

## Three local observations

First, whenever \(x_j<0\), let \(t=t_{j-1}\) and \(v=1-t\). We have \(0<v\le\sqrt{Z_j}\) by the earlier Section 3. If \(Q\) bounds the density between \(j-v\) and \(j\), the root identity and the nonnegative tap give
\[
 m_{j-1}-vQ+(t/v)(-x_j)\le x_{j-1}
 \le m_{j-1}+Q/2+2x_j-x_{j+1}.
\]
Here the omitted moment on the left has length \(v\), and \(x_{j+1}>0\) since both signs occur on every cell. Retaining the displayed endpoint contribution yields \((-x_j)_+\le vQ\le\sqrt{Z_j}Q\).

Second, whenever \(x_{j+1}>0\), its entering root at \(1-e_j\) gives
\[
 \frac{e_j}{1-e_j}\big((1-e_j)^2 m_j-x_j\big)\le x_{j+1}
 \le \frac{e_j}{1-e_j}\big(m_j-x_j\big).
\]
For the lower inequality retain the integral up to the root and scale by monotonicity. When also \(x_j>0\), the initial root similarly gives
\(x_j\le t_j\int_0^1p(j+v)\,dv/(1-t_j)\), by bounding the Green function by \(t_j\).

Third, if \(X_j\le .0021\), then \(t_{j+1}>.827\) and \(e_{j+1}<.16\). To see this write \(t'=t_{j+1}, e'=e_{j+1}\), with double primes for the following cell. Balance gives
\((1-t')^2\le(e')^2+.004\). Suppose \(e'\ge.16\). Then \(1-t'-e'<.0125\), and \(x_{j+2}>0\). Since its sample is zero, balance gives
\[
 t''\le\alpha_{j+2}\le1-\gamma_{j+1}
      =(1-t'-e')(1+t'-e')<.025 .
\]
If \(x_{j+3}<0\), its neighbors have zero samples, forcing
\(1\le(t'')^2+e_{j+3}^2\), impossible. Thus both cells have nonnegative endpoints. Indeed \(t'>0\) by the first balance and \(e'\le.312\). Comparing the common height with quadratics of curvature \(p(j+2)\) gives
\(t''(1-e'')\ge e'(1-t')\ge(e')^2\ge.0256\), again impossible. This proves the claim.

## Induction through all positive drops

Write \(b=2^{-\delta_j}\). We will show at each even index with positive drop
\[
 X_j\le
 \begin{cases}
 2.2b&\delta_j\ge62,\\
 4.3b&\delta_j=14.
 \end{cases}
\]
At zero, \(x_0=t_0=d_0=0\) and \(x_1>0\). By the entering root bound,
\(e_0(1-e_0)^2 m_0\le x_1\le2m_1\), so \(e_0<.001\) by \(e_0\le.312\) and \(b\le2^{-14}\). Reapply this inequality with \(1-e_0>.999\), using \(x_1\le1.001m_1\) in the first case and \(X_0\le2e_0\) in both.

For a positive even \(j\) through \(2k-2\), the preceding estimate gives
\(X_{j-2}\le (2.2/64)b^4\). By (1) and (2) of the earlier Section 3,
\[
 Z_j\le2049b^4,\qquad X_j\le34b<.0021,\qquad
 t_j\le\alpha_j\le2\sqrt{Z_j}+2Z_j\le100b^2,\qquad e_j\le10b.
\]
Thus \(x_{j+1}>0\) by the third observation. If the left height is positive, the first-root upper bound of the second observation applies. If it is nonpositive, the same upper estimate is automatic. Thus
\[
 x_j\le 100b^2\cdot 9L m_j/(1-100b^2)<.002m_j,
\]
using \(L\le17\delta_j\) and \(\delta_j\ge14\). Consequently the entering root gives \(x_{j+1}\ge .99 e_j m_j\). Its upper bound is \(1.001m_{j+1}\) or \(2m_{j+1}\) according to the case. Since
\(X_j\le2e_j+10000b^4+2048b^4\), these bounds close the induction.

To bound the depth below, suppose \(Z_j<(3/64)b^4\). Then
\(e_j^2\le2\sqrt{Z_j}+2Z_j\), so \(e_j<.66b\).
If \(x_j<0\) the preceding root lies within \(\sqrt{Z_j}<b^2/4<1/L\). The first observation yields
\[
 (-x_j)_+\le (b^2/4)\,9L^2m_j < .002m_j .
\]
Hence the entering root gives \(x_{j+1}<.67 b m_j\). If \(\delta_j=14\), the next cell has curvature at least \(p(j+2)\ge1.98\) and \(m_j\le1.01/b\). The third observation and the curvature comparison of the earlier Section 3 give
\[
       x_{j+1}\ge1.98\cdot.827(1-.16)/2>.67 b m_j.
\]
If \(\delta_j\ge62\), positivity at the midpoint in cell \(j+1\) yields
\[
 x_{j+1}+x_{j+2}\ge\int_0^{1/2}v p(j+1+v)\,dv
 \ge .98m_{j+1},
\]
again impossible since \(x_{j+2}\le2m_{j+2}\). Therefore
\[
 d_j=Z_j-X_{j-2}\ge\frac{3-2.2}{64}b^4
      > 2^{-4\delta_j-7}.
\]
This lower bound is for positive even indices with positive drop. Here \(4\delta_j+7=\delta_{j-2}+1\le\delta_0+1<4^{k+1}\).

## The last lag

At \(j=2k\) assume \(Z_j<.0003\). Then
\[
 \alpha_j\le2\sqrt{Z_j}+2Z_j<.03525,\qquad
 e_j<.188,\qquad t_j<.018 .
\]
Thus \(X_j\le t_j^2+2e_j-e_j^2+d_j<.342\). It follows that
\((1-t_{j+1})^2\le X_j+.0017+.312^2\), giving \(t_{j+1}>.335\). Hence \(x_{j+1}\ge1.98\cdot.335(1-.312)/2>.22\). Yet \(p(j-.018)\le2.1\), since every spike has decayed over at least one unit. The first observation gives \((-x_j)_+\le.018\cdot2.1\). At the entering root, bound the Green integral by the integral with constant curvature \(2.1\). This gives
\[
 x_{j+1}\le.188\left(2.1/2+.018\cdot2.1/(1-.188)\right)<.21 ,
\]
a contradiction. Thus
\[
 d_{2k}\ge.0003-4.3\cdot2^{-14}>2^{-16}\ge2^{-4^{k+1}} .
\]
By isolation and \(R_{r_n+2}\le1.01/.99<2\) there are no other depressed indices. Taking \(k\) to be the smaller of the pole limit and \(\max(0,\lfloor P-1\rfloor)\) proves the uniform bound.

## Where the exact count is determined

Two is the smallest integer that works as a uniform additive error in the comparison with \(\min(2(N-1),P)\). For example, \(D=1/1024>d_c\) gives zero for every bank, whereas \(P=\log_4 10>1\) and \(N=2\) already allows two locations. This example does not determine the best real error constant.

There is a more informative description. Let \(v_j=2^{-4^{j+1}}\) for \(j\ge1\), \(v_0=1/2\), \(u_1=.000729\), and \(u_{j+1}=u_j^4/2\). Then \(v_j<u_j\) for \(j\ge1\), since
\[
      \log_2(1/u_j)=4^{j-1}\big(\log_2(1/u_1)+1/3\big)-1/3 .
\]
Also \(u_{j+1}<v_j\). By the hierarchy and the construction,
\[
 \boxed{\quad u_{j+1}\le D\le v_j
             \quad\Longrightarrow\quad
             C_N(D)=\min\{j,2(N-1)\} .\quad}
\]
In the open intervals \(v_j<D<u_j\) the only possibilities are \(j-1,j\), each capped by \(2(N-1)\). For \(j=1\) the exact threshold is known. The larger value is possible precisely for \(N\ge2\) and \(D<d_c\). At zero width the pole bound is attained for every finite budget.
