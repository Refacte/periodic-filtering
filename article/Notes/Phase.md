# An explicit bracket at every small target

Use \(f_v(y)=(1+v+y^2)/2\), \(y_0=0\), \(y_{i+1}=f_v(y_i)\) and
\[
 G(v)=\lim_{i\to\infty}2^{-i}\log y_i(v),\qquad W=G^{-1}(T).
\]
Subscripts in this supplement count applications, as in the Lean files. In Theorem 30 the same iterate was denoted by \(y_{i+1}\). Let \(T=t2^{-J}\), \(1\le t<2\). Here \(J\) can be very large. The old phase window gave a relative width of order \(1/J\). The new window has order \(1/J^3\) before rounding, and the coefficient at the first correction is a nonconstant function of the significand. Its small oscillation has a detectable effect on the asymptotics.

**Theorem 33 (elementary window).** For all \(J\ge9\),
\[
                         J<2\pi/\sqrt W<J+3.                 \tag{1}
\]

**Proof.** Use the escape bounds of Theorem 30,
\[
 y_i/2\le\exp(2^i G(v))\le y_i/2+(1+v)/(2y_i)\le y_i/2+1\quad(i\ge1).
\]
At \(v=1/2\), seven steps give \(y_7>4\) directly by the successive lower bounds 0.75, 1.03, 1.28, 1.569, 1.98, 2.71 and 4.42. Thus \(G(1/2)\ge2^{-7}\log2>1/256>T\), and \(W<1/2\).

Write \(w=\sqrt W,\ x_i=y_i(W)-1\). Let \(j\) be the first index with \(x_j\ge1\) and put \(z=x_j\), so \(1\le z\le7/4\). Since \(5/2\le y_{j+1}\le145/32\), the upper escape bound at \(j+1\) is at most \(145/64+3/10<e\). At \(j+2\) the lower bound is at least \(29/16>\sqrt e\). Thus \(J-j\) is two or three.

Use \(x'=x+(x^2+W)/2\). The arctangent increases by \(\arctan(w/(2+x))\), since \(W+xx'=(x^2+W)(1+x/2)>0\). The ratio of the new and old squared heights plus \(W\) is \(((2+x)^2+W)/4\). Hence
\[
 \begin{split}
 2\pi/w &= j+\sum_{i<j}E_W(x_i)+H_W(z),\\
 E_v(x)&=\frac2{\sqrt v}\arctan\frac{\sqrt v}{2+x}
        +\tfrac12\log\frac{(2+x)^2+v}{4}-1,\\
 H_v(z)&=\frac2{\sqrt v}(\arctan\sqrt v+\arctan(\sqrt v/z))
          -\tfrac12\log\frac{z^2+v}{1+v}.
 \end{split}
\]
The exact derivative \(E_v'(x)=x/((2+x)^2+v)\) is useful. At zero, with \(u=\sqrt v/2\), the derivative of \(u E_{4u^2}(0)\) is \(\tfrac12\log(1+u^2)\). Thus \(0\le E_v(0)\le v/24\). On the first edge \(E_W(-1)\le1-\log2+W/24\) by integrating the derivative. Conversely the integral formula
\[
 E_W(-1)=1-\log2+\tfrac12\log(1+W)-2W\int_0^1\frac{s^2}{1+Ws^2}\,ds
\]
gives \(E_W(-1)\ge1-\log2-\tfrac16\log(1+W)>.23\). Indeed differentiation in \(W\) uses
\(\int_0^1 s^2/(1+Ws^2)^2\,ds\le1/(3(1+W))\), by integrating the derivative of \(s^3/(1+Ws^2)\).

All subsequent starting heights are at least \(-1/2\), so \(E_W(x)\le W/24+2x^2/9\). Summing via the increments gives
\[
 .23<\sum_{i<j}E_W(x_i)\le .31+W/24+(4/9)(z+1/2-W/2)
 \le .31+(4/9)(z+1/2).
\]
Add \(H_W(z)\le2+2/z\). The upper expression decreases on \([1,7/4]\) and is below five at one.

For the other direction use
\[
 H_W(z)\ge 5/3+2/z-1/(3z^3)-\log z.
\]
This decreasing lower bound exceeds \(2.18\) at \(7/4\). If \(J-j=3\), then \(y_{j+2}<2e\), forcing \(z<1.3\) since \(f_0^2(2.3)>2e\). The same lower bound exceeds \(2.78\) at \(1.3\). Adding the first-edge contribution proves (1) in both cases. \(\square\)

# The phase through its first varying correction

Normalize \(T=t2^{-J}\), \(1\le t\le2\), and put \(W=G^{-1}(T)\), \(w=\sqrt W\). We allow both representations at a dyadic boundary. For \(J\ge20\) the coarser bracket above gives \(0<W<40/J^2\le1/10\). For \(t=2\) use continuity in \(t\).

Let \(F_v(x)=x+(x^2+v)/2\). For \(u\ge4/5,\ 0\le v\le1/10\), define
\[
 g_v(u)=\lim_{k\to\infty}2^{-k}\log(1+F_v^k(u)).
\]
The escape bound from Theorem 30 holds with \(y=1+F_v^k(u)\), including \(k=0\), by the same geometric sum. The limit is continuous by uniform convergence of the shifted logarithms. It increases strictly in \(u\). Indeed for \(y_i=1+F_v^i(u)\) the derivative of the scaled log is
\[
 \frac1{y_0}\prod_{i<k}\left(1+\frac{1+v}{y_i^2}\right)^{-1}.
\]
This is bounded below on compact starting intervals uniformly in \(k\), since \(y_i\) grows at least geometrically after reaching four and the orbit from \(4/5\) at \(v=0\) already reaches four in bounded time. Integrate and take limits.

There is a unique \(r=r(t)\in(4/5,23/10)\) with \(g_0(r)=t/4\). In fact \(1+F_{1/10}^2(4/5)<3\), so \(g_v(4/5)<1/4\) by the escape bound of Theorem 30 two steps later, whereas \(g_v(23/10)\ge\log(3.3/2)>1/2\). The continuous inverse gives continuous \(r(t)\).

Put \(a_0=-1,\ a_{i+1}=F_0(a_i)\), and \(b_0=r,\ b_{i+1}=\sqrt{1+2b_i}-1\). Define \(D(x)=2/x-\log|x|\) and
\[
 E_0(x)=\frac{2}{2+x}+\log(1+x/2)-1,\qquad
 \Phi(t)=D(r)+\sum_{i\ge0} E_0(a_i)+\sum_{i\ge1} E_0(b_i).
\]
Both series converge uniformly since \(E_0(x)=O(x^2)\) and the squared heights telescope. Indeed \(|a_i|\le2/(i+2)\) and \(1/b_i-1/b_{i-1}=1/(2+b_i)\ge1/4\) for \(i\ge1\).

**Theorem 34 (uniform phase expansion).** For \(J\ge20\), \(1\le t\le2\),
\[
 \left|\frac{2\pi}{\sqrt W}-J-\Phi(t)+\frac{J-2}{12}W\right|\le24W.
 \tag{2}
\]
Consequently
\[
 \left|\frac{2\pi}{\sqrt W}-J-\Phi(t)+\frac{\pi^2}{3J}\right|
 \le \frac{1000}{J^2}.                                         \tag{3}
\]

**Proof.** Follow the physical orbit \(x_0=-1,\ x_{i+1}=F_W(x_i)\) to \(s=J-2\). The rate from its endpoint \(z=x_s\) is \(2^s T=t/4\). Comparing subsequent iterates with the two endpoint orbits above first places \(z\) in \((4/5,23/10)\). Thus \(g_W(z)=t/4\). If a critical orbit starts \(5W/8\) above \(z\), then its lead over the \(W\)-orbit stays at least \(5W/8\). Indeed the difference \(d\) becomes at least \((1+z)d-W/2\). Thus \(0\le r-z\le5W/8\).

Use the functions
\[
 \begin{split}
 L_v(x)&=\log(((2+x)^2+v)/4),\\
 E_v(x)&=\frac{2}{\sqrt v}\arctan\frac{\sqrt v}{2+x}+\tfrac12 L_v(x)-1,\\
 B(x)&=x/4-x^2/12,\\
 R_v(x)&= E_v(x)-B(F_v(x))+B(x)+v/12-vL_v(x)/12,
 \end{split}
\]
with the continuous values at zero parameter. On \([-1,23/10]\) we claim
\[
 |R_v(x)-R_0(x)|\le v(x^2+v),\quad
 R_0'(x)=x^3\left(\frac{3+x}{4(2+x)^2}+\frac1{12}\right).
 \tag{4}
\]
Indeed \(\partial_x E_v=x/((2+x)^2+v)\). The alternating expansions at \(x=0\) give \(|E_v(0)-v/24|\le v^2/32\), and integration in \(x\) adds at most \(vx^2/2\) to the error in \(E_v-E_0-v/24\). Also \(|L_v(x)-x|\le x^2/2+v\). Expanding the quadratic difference leaves exactly
\[
 R_v-R_0=E_v-E_0-v/24+(2x^2v+v^2)/48-v(L_v-x)/12 .
\]
The two coefficients in the bound for the difference are at most \(1/2+1/24+1/24\) and \(1/32+1/48+1/12\), respectively. Differentiating the zero-parameter residual gives the other identity in (4). In particular \(|R_0'(x)|\le(7/12)|x|^3\), improved to \(13|x|^3/48\) for \(x\ge0\).

Let \(m\) be the first index with \(x_m\ge0\) and \(l=s-m\). For \(i<m\), comparison on the negative side gives \(0\le x_i-a_i\le iW/2\), also at \(m\) by the last step. In reverse, \(0\le b_i-x_{s-i}\le(5/8+i/2)W\) for \(0\le i\le l\), since \(F_0\) has slope at least one on the nonnegative side. Using \(i|a_i|/2\le1\) and \((5/8+i/2)b_i\le3\) for \(i\ge1\) (use \(b_1<1.4\) and \(ib_i\le4\)), we get
\[
 \begin{split}
 \sum_{i<m}|R_0(x_i)-R_0(a_i)|&\le(7/12)W\sum a_i^2<2W,\\
 \sum_{i=1}^l |R_0(x_{s-i})-R_0(b_i)|&\le(13/16)W\sum_{i\ge1}b_i^2<4W .
 \end{split}
\]
The negative tail starts at \(|a_m|\le mW/2\), hence \(a_m^2\le W\). Also \(x_m\le W/2\), so \(b_l\le(9/8+l/2)W\) and \(b_l^2\le5W\). Here \(l>0\) since \(x_m\le W/2<z\), and \(b_l^2\le(3+b_l/2)W\) follows from the reverse estimate. The negative tail starts at \(m\), whereas the positive one starts at \(l+1\). Thus the omitted absolute tails are at most
\[
 (7/24)|a_m|^3+(13/96)b_l^3<2W
\]
by integrating (4) and telescoping the squares. Finally \(\sum_{i<s}W(x_i^2+W)=2W(z+1)<7W\). The total difference between the physical sum of \(R_W\) and the two infinite critical sums of \(R_0\) is below \(15W\).

Write
\[
 H_v(u)=\frac2{\sqrt v}\big(\arctan\sqrt v+\arctan(\sqrt v/u)\big)
 -\tfrac12\log\frac{u^2+v}{1+v}.
\]
Summing the angles and logarithms through \(s\) gives
\[
 \frac{2\pi}{w}=s+H_W(z)+B(z)-B(-1)-sW/12+
 \frac{W}{12}\log\frac{z^2+W}{1+W}+\sum_{i<s}R_W(x_i).
\]
The critical sums of the subtracted differences telescope to \(B(r)-B(-1)\), and \(H_0(r)=2+D(r)\). The endpoint change in \(H\) costs less than \(7W\), since divided by \(W\) it is at most
\[
 \tfrac23(1+(5/4)^3)+\tfrac12(1+(5/4)^2)
        +\tfrac58(2(5/4)^2+5/4).
\]
The change of \(B\) and the final logarithm together cost less than \(W\). Combining proves (2). The coarse bracket gives \(J\le2\pi/w\le J+3\), whence \(0\le4\pi^2/J^2-W\le 6(4\pi^2)/J^3\). Substitution proves (3), since \(24\cdot40+8\cdot40/12<1000\). \(\square\)

# Computing the phase without a long orbit

**Theorem 35 (critical sums).** For rational \(1\le t\le2\) and \(d\ge4\) one can enclose \(\Phi(t)\) within a dyadic center plus or minus \(2^{-d}\), with \(O(d)\) forward and backward critical steps and polynomial bit cost. In particular the algorithm does not need an orbit of length \(J\).

## A short exact polynomial

**Proof.** At \(v=0\),
\[
 D(x)-D(F_0(x))=1+E_0(x).
\]
Choose \(m=\lceil(d+8)/2\rceil,\ M=32m\). To approximate the two series beyond \(M\), use \(P_m(x)=\sum_{i=1}^m p_i x^i\) determined by
\[
 p_{n-1}=\frac{2}{n-1}\left(
 \frac{(-1)^n(n-1)}{n2^n}
 -\sum_{i=\lceil n/2\rceil}^{n-2}p_i\binom i{n-i}2^{i-n}\right),\qquad 2\le n\le m+1 .
\]
Then \(E_0(x)-P_m(F_0(x))+P_m(x)\) vanishes through degree \(m+1\). This follows by expansion of \(1/(1+x/2)+\log(1+x/2)-1\). All coefficients are rational. Their denominators divide \(Q_i=2^{2i}i!(i+1)!\) at index \(i\), by induction. Indeed \(Q_{n-1}/Q_i\) contains the factor \((n-1)2^{n-i-1}\) on the indicated range. It also contains \(2^{n-i}\), so each shift of the already scaled integer in the code is exact.

We have \(|p_i|\le i!\). After division by \((n-1)!\) the contribution from \(i=n-j\) in the recurrence is at most \(2/(j!2^j)\) by induction, since \((n-j)!(n-j)^j\le (n-1)!(n-1)\). The sum from \(j=2\) is less than \(1/3\), and the free term contributes at most \(1/4\). At radius \(1/m\) the sum of absolute coefficients times powers of the radius is at most one for \(P_m\), since \(i!/m^i\le1/m\). For \(P_m(F_0)\) it is at most \((1+1/(2m))^m<2\), and for \(E_0\) it is below one. Thus the residual is bounded by \(4(m|x|)^{m+2}\) at \(|x|\le1/m\).

Since \(|a_M|,b_M\le4/M\), summation of this bound using the telescoping squares yields
\[
 \left|\Phi(t)-\big[(D+P_m)(b_M)-(D+P_m)(a_M)-2M-2\big]\right|
 \le 8m^2(1/8)^m(|a_M|+b_M)\le 2m\,8^{-m}.                  \tag{5}
\]
Indeed the residual is at most \(4m^2 8^{-m} x^2\) on either omitted tail. The squared sums are \(2|a_M|\) from \(M\) onward and \(2b_M\) from \(M+1\) onward. The final bound in (5) can even be reduced to \((3m/2)8^{-m}\) using \(|a_M|\le2/M\). Here the negative tail contributes \(-P_m(a_M)\), the positive one \(P_m(b_M)\). The extra minus two is \(D(-1)\). Using the same number of steps on the two sides avoids a separate normalization constant.

## Exact arithmetic with explicit precision

Put \(P=d+6\operatorname{bits}(M)+24,\ \epsilon=2^{-P}\). In particular \(P<M\). For \(a_M\) start at \(-1\) and take \(M\) steps of \(F_0\), flooring on the \(\epsilon\)-grid. On the negative interval the map is nonexpansive, so the error is at most \(M\epsilon\).

To find \(1+b_M\), put \(k=\lceil\log_2 P\rceil,\ A=2^k t\). At \(k+2\) applications from \(1+r\) in the original \(y\) coordinates, the true height lies in \([2e^A-2,2e^A]\). Start instead at \(2\,\mathrm{Exp}_P(A)\), where the exponential enclosure in Theorem 30 works unchanged for \(0\le A\le4P\) by the same series proof. The initial upward log error is at most \(10\epsilon\), by \(A\ge P\). Apply \(y\mapsto\sqrt{2y-1}\) exactly \(k+2+M\) times with upward grid rounding. Its logarithmic derivative \(y/(2y-1)\le1\) for \(y\ge1\), and each rounding adds at most \(\epsilon\) to the log error. The total log error is at most \((M+k+12)\epsilon\le 2M\epsilon\), and \(e^h-1\le2h\) for \(0\le h\le1\). Thus the computed \(b_M\) has absolute error at most \(12M\epsilon\), since \(1+b_M<2\).

The two absolute endpoint heights are at least \(1/(M+2)\) by taking reciprocals in their recursions. For \(a_i\) the reciprocal magnitude increases by \(1/(2-|a_i|)\le1\), and for \(b_i\) the increase is at most \(1/2\). Throughout the rounding intervals the absolute heights are in \([1/(2M),5/M]\). On these intervals \(|(D+P_m)'|\le20M^2\). For the polynomial part use \(i!\le m^{i-1}\) and sum the differentiated geometric series. Thus the propagated endpoint error in (5) is at most \(260M^3\epsilon\).

The code evaluates \(P_m\) by exact integer Horner evaluation. For the logarithm of the ratio of the two computed magnitudes, normalize the ratio to \([1,2)\) by a binary shift of magnitude at most four. Compute both logarithms by summing the first \(P\) terms of the positive series for \(2\operatorname{arctanh}((y-1)/(y+1))\), flooring each term separately at spacing \(\epsilon\). The total additional error is at most \(5(P+1)\epsilon\). Finally floor the estimate at spacing \(2^{-d-4}\). The sum of this last unit, the two numerical errors and \(2m\,8^{-m}\) is smaller than \(2^{-d}\). This proves the claimed certificate.

Let \(H\) be \(d\) plus the rational input length. The common coefficient denominator has \(O(m\log m)\) bits. The \(O(m^2)\) updates use integer shifts, additions and products of \(O(H^2)\)-bit integers, with binomials obtained by the elementary multiplicative recurrence in at most \(m\) steps each. The powers in the logarithms and exact polynomial evaluations have \(O(H^2)\) bits as well. Each square root operates on \(O(H)\) bits. Flooring the scaled exponential input costs one rational division. With schoolbook arithmetic and direct powering these operations fit \(O(H^7)\) bit operations and \(O(H^3)\) storage. The coefficient cache holds at most one table. \(\square\)

# Sharp limits and a small periodic term

**Theorem 36.** The function \(\Phi\) decreases strictly and \(\Phi(2)=\Phi(1)-1\). For the normalized choice \(1\le t<2\), the exact lower and upper limiting values of \(2\pi/\sqrt W-J\) as \(T\downarrow0\) are \(\Phi(1)-1\) and \(\Phi(1)\), respectively. Moreover
\[
 \begin{split}
 2.003842556361964177&<\Phi(1)<2.003842556361964178,\\
 4.050499615\cdot10^{-8}
 &<\Phi(3/2)-\Phi(1)+\log_2(3/2)<4.050499616\cdot10^{-8}.
 \end{split}                                                   \tag{6}
\]
In particular, there is no constant \(c\) with
\(2\pi/\sqrt{G^{-1}(T)}=\log_2(1/T)+c+o(1)\).

**Proof.** For fixed \(M\), telescoping \(E_0\) on the positive side gives \(D(r)+\sum_{i=1}^M E_0(b_i)=D(b_M)-M\). As a function of \(r\),
\[
 \frac{db_M}{dr}=\prod_{i=1}^M(1+b_i)^{-1}\ge (b_M/r)^2,
\]
since \(b_{i-1}=b_i(1+b_i/2)\). Thus the derivative of \(D(b_M)-M\) is at most \(-2/r^2\). Integrate before passing to the limit. The negative sum is independent of \(t\) and \(r(t)\) increases strictly. Using both representations of the same dyadic target in (3) proves the endpoint identity. Continuity, uniformity and the fixed-\(t\) subsequences give the sharp limits.

For reproducibility, the exact rational intervals from (5) with the rounding budget at \(d=64\) are given below. Divide the two endpoints in each row by the indicated denominator.
\[
\begin{array}{c|rrr}
 t&\text{lower}&\text{upper}&\text{denominator}\\ \hline
 1&295714966409736486879&295714966409736486895&2^{67}\\
 3/2&418779488078112825149&418779488078112825181&2^{68}
\end{array}
\]
Use the first 60 terms of \(2\sum_{i\ge0}u^{2i+1}/(2i+1)\) with \(u=1/5,1/3\) and append at most \(2u^{121}/(121(1-u^2))\) to each upper endpoint. Divide the first log interval by the second, then add the difference of the two rows. Integer comparisons give (6), as reproduced in phaseaudit.py.

Writing \(\alpha=\log_2 t\), the continuous function \(\Phi(2^\alpha)+\alpha\) on \([0,1]\) has equal endpoint values. Its periodic extension is the leading correction after subtracting \(\log_2(1/T)\), since this logarithm is \(J-\alpha\). The two distinct values in (6) exclude a constant correction. \(\square\)

# A narrower initial bracket

**Theorem 37 (phase certificate).** Given \(T=R2^{-N}>0\) and a positive integer precision \(b\), normalize to \(T=t2^{-J}\), \(1\le t<2\), using integer bit lengths. Then solve in phasefast.py has the output and cost guarantees of Theorem 30. At \(J\ge20\), the phase window has relative width \(O(J^{-3}+2^{-b})\) with the precision convention below. Whenever
\[
                         J^3\ge8192\cdot2^b,
\]
the window already suffices at \(b\) bits. In this range the automatic and accelerated modes use no trial orbits. The plain comparison mode retains direct iteration and only its accuracy guarantee. The evaluation of the phase itself uses short critical chains.

**Proof.** Use the dyadic interval \([\pi_-,\pi_+]\) of Theorem 30 with spacing \(\delta=2^{-b-16}\), hence width \(3\delta\). Below \(J=9\) use the old solver. Otherwise start with (1), forming \([(2\pi_-/(J+3))^2,(2\pi_+/J)^2]\). If sufficiently narrow return immediately. For \(J\ge20\), take
\[
 d=\min(b+8,\,2\operatorname{bits}(J)+2),\qquad
 [a,c]=\text{profile}(t,d).
\]
By (3) the phase \(2\pi/\sqrt W\) lies in
\[
 [L,U]=[J,J+3]\ \cap\
 \left[J+a-\frac{\pi_+^2}{3J}-\frac{1000}{J^2},\
       J+c-\frac{\pi_-^2}{3J}+\frac{1000}{J^2}\right].
\]
Use \([(2\pi_-/U)^2,(2\pi_+/L)^2]\), reversing endpoints on inversion. Its log width is bounded by
\[
 2\delta+\frac{2}{J}
  \left(\frac{2000}{J^2}+2^{1-d}+\frac{8\delta}{J}\right)
 \le\frac{4001}{J^3}+.002\cdot2^{-b}.
\]
This uses \(2^{-d}\le 2^{-b-8}+1/(4J^2)\). Under the indicated cubic condition this is below \(2^{-b}/2\), hence below \(\log(1+2^{-b})\). The earlier immediate return already has the requested width.

If refinement is needed, round the new window outwards to the parameter grid of Theorem 30 and apply its original decisions and final padding. Initially both endpoints bracket the true root. This is stronger than the two invariants required during the search. The grid spacing and terminal precision are unchanged. Indeed the horizon is \(J+k\) where \(k\) is least with \(2^k t\ge b+16\). The number of trials cannot exceed the original worst-case bound. The profile and window use only polynomial-length rational arithmetic within the costs of Theorem 30. The direct comparison mode deliberately bypasses all shortcuts. Replacing the inverse by solve in Theorem 31 gives the same physical certificate, implemented as risk. \(\square\)

## Checks and limitations

Run phaseaudit.py with Python 3.10 or later, python-flint and assertions enabled. The solver only needs the standard library. The checker verifies the displayed modulation interval by rational arithmetic. It also checks the difference using a separate positive-tail calculation, where the negative critical chain cancels. Use \(P_4=x/4-x^2/12+13x^3/288-113x^4/3840\). On \([0,1]\), the residual after (5)'s subtraction is at most \(2x^6\) in absolute value. Indeed the terms below degree six cancel, the remaining series from \(E_0\) has absolute coefficient sum below one, and \(\sum_{i=1}^4|p_i|(3/2)^i<1\). Hence the error after 900 reverse steps is at most \(4b_{900}^5\) on each side of the difference. Independent ball arithmetic gives a strictly positive enclosure.

The checks include 153 comparisons against the direct inverse at 80 bits, 72 cases near the sufficient cubic cutoff and 18 comparisons with independent rational minimax bounds. The table uses \(t=1\). Widths are upper bounds rounded outwards. Counts exclude the critical chains.

|Exponent \(J\)|Bits|Bisection trials|Relative width below|
|---|---|---|---|
|64|40|58|\(1.78\cdot10^{-15}\)|
|256|12|0|\(2.37\cdot10^{-4}\)|
|512|12|0|\(2.98\cdot10^{-5}\)|
|10000|20|0|\(4.03\cdot10^{-9}\)|
|\(10^{10}\)|64|0|\(1.59\cdot10^{-24}\)|

The Lean addendum includes integer extrapolation and block error from Theorem 30 and parts of the critical tail argument here. The full expansion, complete arithmetic certificate and work bounds have written proofs. Tests compare implementations and guard against transcription errors. The work estimates do not imply a speed advantage for all parameters.
