# Sharp clipping for nonincreasing densities, including two poles

This note uses the finite duality and unit-grid contact results of the article and [the general clipping argument](ClipDepth.md). It treats samples at every integer from 0 through $N$, $N\ge1$. Write $C_D(p)$ for the maximum of $\int_0^N p f$ under $-D\le f(j)\le0$ at the knots and $\operatorname{Lip}(f')\le1$. The density $p$ is continuous, positive in the open interval and nonincreasing. Values at the right endpoint may vanish.

## Result

For $0\le d\le 1/16$ put
\[
 u=\sqrt d,\qquad b_0=\sqrt{2u+u^2},\qquad q_0=(1+u)b_0,\qquad
 F(d)=2q_0-q_0^2-(1-b_0)^2+d.
\]
Let $d_*$ be the unique zero of $F$. Then
\[
 C_D(p)=C_{\min(D,d_*)}(p),\qquad
 0.001620292149266512762<d_*<0.001620292149266512763.
\]
Every depressed sample of the maximizing witness has depth strictly less than $d_*$. No smaller universal clipping width works. This is already sharp on $[0,4]$, even for restrictions of normalized mixtures of just **two positive exponential poles** with freely chosen rates. A specific terminal taper or a prescribed record length may allow further improvement. The sharpness statement does not address those subclasses.

Here $d$ is a sample depth. The corresponding zero in the variable $u$ is about $0.040252852684828596663$. The expression $F$ is strictly increasing on the displayed interval since $0\le b_0\le3/4$ and $0\le q_0\le15/16$. It changes sign there. Squaring comparisons entails no ambiguity because
\[
 F(d)=2(2+u)\sqrt{2u+u^2} - ((1+u)^4-u^2)
\]
has two nonnegative terms being compared. In particular its sign is that of
\[
 4(2+u)^2(2u+u^2)-((1+u)^4-u^2)^2.
\]
See monotone.py for exact rational tests of the endpoints, including $0.0016<d_*<0.0017$.

## Upper bound

Use a minimizing kernel $K$, $x_j=K(j)$, and a maximizing witness with $z_j=f(j)$ as in the finite duality lemma. The jump is $K'(j-)-K'(j+)=\beta_j$. Write
\[
 A_j=\int_0^1(1-t)\operatorname{sgn}K(j+t)\,dt,\qquad
 B_j=\int_0^1 t\operatorname{sgn}K(j+t)\,dt .
\]
At interior knots $B_{j-1}+A_j=z_{j-1}+z_{j+1}-2z_j$. In particular this sum is at least $-1/8$, and at most zero if $x_j\ge0$. Indeed the general proof gives $-1/16\le z_j\le0$ and $z_j<0\Rightarrow x_j<0$. The latter follows from strict negativity at the center of each isolated depressed block. Also $x_0=x_N=z_0=z_N=0$.

**Tail maximum.** At every interior $s$,
\[
 \max_{s\le j\le N}|x_j|\le\max\{|x_s|,p(s)/4\}.
\]
Otherwise the maximum $M$ occurs at an interior $m>s$. Use outward coordinates $t$ from $m$ on either adjacent cell. If $x_m=-M$, convexity gives $K(m\pm t)\le M(2t-1)$, so the sign is negative for $0<t<1/2$. Each adjacent half-hat contributes at most $-1/4$, contradicting the lower bound $-1/8$ on their sum.

If $x_m=M$, both neighboring cells have curvature at most $p(s)$, including the cell beginning at $s$ when $m=s+1$. The chord bound gives
\[
 K(m\pm t)\ge M(1-2t)-p(s)t(1-t)/2.
\]
For $0<t\le\tau=1-1/\sqrt2$ this is strictly positive, since $M>p(s)/4$ and $1-4t+2t^2\ge0$ there. It stays positive a little beyond $\tau$ by continuity. Each half-hat then contributes strictly more than
$2\tau-\tau^2-1/2=0$, contradicting $z_m=0$. This proves the maximum assertion.

A consequence used twice below is
\[
      B_{s-1}>0,\quad x_s>p(s)/4
      \quad\Longrightarrow\quad\text{contradiction}. \tag{1}
\]
Indeed the same right-cell lower bound with $M=x_s$ applies because $x_{s+1}\ge-x_s$ by the tail maximum. Therefore $A_s>0$ and $z_s=0$.

**The central block.** Let $i$ be a depressed knot of depth $d$. Write $r=i-1$, $s=i+1$ and $a,b$ for the lengths of the positive sign arcs measured inward from $r,s$. Both $r,s$ are interior upper contacts with positive kernel values. The general lemma gives
\[
 a^2+b^2=1+2d,\qquad a<1-\sqrt d,\qquad
 B_{s-1}=1/2-(1-b)^2 .
\]
The strict inequality follows from the strictly greater than $-1/2$ derivative at $r$ in the general proof. Consequently $b>b_0$. Since $K''\ge p(s)$ on the two cells and its derivative jumps upwards or stays continuous at $i$, the function
\[
 K(x)-\tfrac12 p(s)(x-r-a)(x-s+b)
\]
is convex on $[r,s]$ and vanishes at the two indicated roots. It is nonnegative beyond the larger root. Thus
\[
      x_s\ge p(s)b(2-a)/2. \tag{2}
\]
If $b\ge1/2$, (2) and $a<1$ give $x_s>p(s)/4$ and $B_{s-1}>0$, contrary to (1). Hence $b<1/2$.

**Excluding a negative next height.** We may assume $d\ge0.0016$, since smaller depths already satisfy the claim. Then $b>b_0\ge\sqrt{0.0816}>0.28$. Suppose $x_{s+1}<0$. This requires $s+1<N$. Let $w$ be the length of the initial positive interval on $[s,s+1]$. There is just one crossing by strict convexity and the opposite endpoint signs. Then
\[
 A_s=-1/2+2w-w^2,\qquad B_s=-1/2+w^2.
\]
Stationarity at $s$ gives $2w-w^2-(1-b)^2=-d+z_{s+1}<0$. Hence $w<1/2$ since $(1-b)^2<0.72^2<3/4$.

If $x_{s+2}\le0$ then $A_{s+1}=-1/2$, so $B_s+A_{s+1}<-3/4$, impossible. Otherwise $x_{s+2}>0$, forcing $s+2<N$ and $z_{s+2}=0$. On $[s+1,s+2]$ let $c$ be the length of the final positive arc. Thus
\[
 w^2+c^2-1=B_s+A_{s+1}=-2z_{s+1}\ge0.
\]
In particular $c^2>3/4$, $B_{s+1}=1/2-(1-c)^2>0$. At the crossing the derivative towards $s+2$ is nonnegative. Integrating $K''\ge p(s+2)$ from there yields $x_{s+2}\ge p(s+2)c^2/2>p(s+2)/4$. This contradicts (1) with $s+2$ in place of $s$, exhausting the possibilities. Therefore $x_{s+1}\ge0$.

**Final comparison.** Put $q=b(2-a)$. Here $0<q<1$ since $b<1/2$. On $[s,s+1]$ the chord estimate and (2) give
\[
 K(s+t)\ge(1-t)x_s+t x_{s+1}-p(s)t(1-t)/2
          \ge p(s)(1-t)(q-t)/2 .
\]
The cell has positive sign at least up to $q$. This remains true for $s=N-1$, when $x_{s+1}=0$. Stationarity at $s$ now yields
\[
 2q-q^2-(1-b)^2\le B_{s-1}+A_s=-d .
\]
Since $b>b_0$ and $q>q_0$, strict monotonicity gives $F(d)<0$, as required. Restricting the witness to the smaller sample box proves the value identity by nesting.

## Sharpness on four cells

Fix a candidate width $0\le D<d_*$. Choose $\max(D,0.0016)<d<d_*$. For $b\in[b_0,3/10]$ let
\[
  a=\sqrt{1+2d-b^2},\qquad q=b(2-a).
\]
Here $b_0<3/10$ since $d<0.0017$. The function $2q-q^2-(1-b)^2+d$ is negative at $b_0$, and positive at $3/10$ since $3/10<q<1$ there. It is strictly increasing since $a$ decreases and $q$ increases. Choose its unique zero. Then $0.95<a<1-\sqrt d$, and
\[
 a^2+b^2-1=2d,\qquad
 2q-q^2-(1-b)^2=-d.
\]
Take $\delta\in(0,1/32)$ satisfying
\[
 2\delta-\delta^2=(1-a)^2-d\in(0,0.05^2).
\]
Write $C=a(2-b)/2$, $r=1-\delta$, $A=C/\delta$ and $B=(A-1/2)/(1+\delta)>0$. Define
\[
 K(x)=\begin{cases}
 x(x-r)(A+B(1-x)),&0\le x\le1,\\
 (x-1-a)(x-3+b)/2,&1\le x\le3,\\
 (1-t)(q-t)/2,\quad t=x-3,&3\le x\le4.
 \end{cases}
\]
At $1,3$ the pieces agree, with heights $C,q/2$. Thus $p=K''$ on the cells is the continuous nonincreasing function equal to $1+6B(1-x)$ on $[0,1]$ and 1 thereafter. The taps are positive at 0, 1, 3, 4 and zero at 2. Indeed the first derivative starts negative, is positive at $1-$, negative at $1+$, positive at $3-$, negative at $3+$, and ends at $(1-q)/2>0$.

Let $g''=\operatorname{sgn}K$ a.e. and choose $g(0)=g(4)=0$. The three interior second differences of this signal are
\[
 2\delta-\delta^2-(1-a)^2=-d,\quad
 a^2+b^2-1=2d,\quad
 2q-q^2-(1-b)^2=-d .
\]
Hence the sample vector is $(0,0,-d,0,0)$ and integration by parts gives $\int pg=\int|K|=C_d(p)$. For any width-$D$ competitor $f$ the middle hat enforces
\[
 \int_1^3 |\operatorname{sgn}K-f''|\ge 2(d-D).
\]
On deleting the two neighborhoods of radius $\eta=(d-D)/8$ around $1+a,3-b$, at least $d-D$ of this integral remains. The larger distance to these two roots is at least $(2-a-b)/2$. Thus $|K|\ge \eta(2-a-b)/4$ on the remainder. All taps are nonnegative, so
\[
 C_d(p)-C_D(p)\ge (2-a-b)(d-D)^2/32=:\gamma>0. \tag{3}
\]
The gap is independent of the details of the first cell provided its endpoint values, sign change at $r$, positive curvature, and tap signs are maintained.

A stronger estimate follows from the central perturbation. Set $s=(d-D)/3$ and lower the central height by $\epsilon=(2-a-b)s/2$. Measured from the left contact, the central quadratic is $(t-a)(t-2+b)/2$. Up to $a-s$ it is at least $\epsilon$, and the perturbation subtracts $\epsilon t$. Measured from the right contact, interchange $a,b$. Hence the total cost change is at most
\[
 \epsilon[2D+1-(a-s)^2-(b-s)^2]\le-\epsilon(d-D),
\]
where $a+b\le 3/2$ by $a^2+b^2=1+2d$ and $d\le1/16$. Thus (3) holds even with denominator $6$ in place of $32$. The original smaller gap suffices for the approximation below.

## Passing to two positive exponential poles

Keep the central and right pieces unchanged. For a large rate $\lambda>0$ define
\[
 T=\frac{Cr-r\delta/2}{(\delta e^\lambda+r-e^{\lambda\delta})/\lambda^2-r\delta/2}.
\]
The numerator is positive and fixed. As $\lambda\to\infty$ the denominator tends to positive infinity because $0<\delta<1$. Thus $0<T<1$ eventually and $T\to0$. Replace the first cell by
\[
 K_\lambda(x)=Cx+(1-T)(x^2-x)/2+
 \frac T{\lambda^2}\big(e^{\lambda(1-x)}-(1-x)e^\lambda-x\big).
\]
The endpoint values are $0,C$ and $K_\lambda(r)=0$ by the choice of $T$. The density on $[0,1]$ is $p_\lambda(x)=1+T(e^{\lambda(1-x)}-1)$ and equals 1 on $[1,4]$. It is continuous and nonincreasing. Strict convexity gives exactly the original signs and a negative initial derivative and positive final derivative on that cell. Therefore (3) still holds with the same $\gamma$ for $p_\lambda$.

Now use the global two-exponential density
\[
 \widetilde p(x)=(1-T)e^{-\varepsilon x}+T e^\lambda e^{-\lambda x}.
\]
For $\lambda>\varepsilon>0$ sufficiently separated, $\|\widetilde p-p_\lambda\|_{\infty,[0,4]}\le4\varepsilon+T$. The possibly huge first-cell exponential cancels in this difference. The interpolation bound $|f|\le W+1/8$ at any width $W$ gives
\[
 |C_W(\widetilde p)-C_W(p_\lambda)|\le4(W+1/8)(4\varepsilon+T).
\]
Taking $\lambda$ large and $\varepsilon$ small makes the sum of the errors at $W=d,D$ less than $\gamma$. Hence $C_d(\widetilde p)>C_D(\widetilde p)$. Dividing by $(1-T)/\varepsilon + T e^\lambda/\lambda$ normalizes the bank on the whole half-line and preserves this strict inequality. Since this works for every $D<d_*$, the universal constant is sharp even on the two-pole restrictions.

The normalization can shrink the absolute gap arbitrarily. The argument concerns the exact smallest clipping width and gives no lower bound on a practically resolvable numerical gap across all normalized banks.
