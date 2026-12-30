# A smaller clipping certificate for the actual tapered prefixes

The sharp constant for arbitrary finite restrictions of two-pole banks need not be the sharp clipping constant for the finite solve performed by the algorithm. Here is a strict separation. See [the finite monotone proof](Monotone.md) for the common ingredients. This note is a paper argument, with the final arithmetic checked in taperdepth.py.

## Result

Let $k\ge1$ be an integer, $N=5k$, and
\[
 p(x)=w(x)\rho(x),\qquad
 w(x)=1-F((x-4k)/k),
\]
on $[0,N]$, where $F(v)=35v^4-84v^5+70v^6-20v^7$ on $[0,1]$ with constant extensions. This $F$ denotes the article taper throughout this section. A continuous nonincreasing convex $\rho$ positive on $[0,N)$ suffices. Every positive exponential mixture satisfies this condition. With unit samples,
\[
 C_D(p)=C_{\min(D,1/625)}(p).
\]
Every depression of the optimal witness has depth strictly less than $1/625$. This is **only a sufficient bound** for the tapered prefix class. The unrestricted nonincreasing class has a strictly larger sharp constant.

## Proof

Use $A_j,B_j,x_j,z_j$ as in the nonincreasing case. The letters $q,u$ below have local meanings. Suppose a depressed sample $i$ has depth $d\ge1/625$. Let $s=i+1$, let $a,b$ be the central positive arc lengths and put $q=p(s)>0$, $u=b(2-a)$ and $y=x_{s+1}$. The proof of the monotone bound, through its exclusion of a negative next height, gives
\[
 x_s\ge qu/2,\quad y\ge0,\qquad
 a<1-\sqrt d,\quad b>\sqrt{2\sqrt d+d},\qquad
 B_{s-1}=\tfrac12-(1-b)^2 .
\]
In particular $b>0.28565$ and $u>0.297075$. Since $y\ge0$, $z_{s+1}=0$. The identity $A_s+B_{s-1}=-d$ excludes an entirely nonnegative next cell. On this cell write $t$ for the length of the initial positive arc and $e\ge0$ for the terminal positive length, with negative sign in between. The case $y=0$ has $e=0$. Then
\[
 2t-t^2+e^2=(1-b)^2-d,\qquad
 B_s=-1/2+t^2+2e-e^2.
\]
Since $2t-t^2$ increases on $[0,1]$, $t<0.2991$.

At the first crossing the Green formula with $G(t,v)=\min(t,v)(1-\max(t,v))$ gives
\[
 (1-t)x_s+t y=\int_0^1G(t,v)p(s+v)\,dv.
\]
Define $E(v)=1-p(s+v)/q$. Subtract the last display from $qt(1-t)/2$ and use $E\ge0$. It follows that $t\ge u$ and
\[
 \frac{y}{q}+\int_t^1(1-v)E(v)\,dv
 \le \frac{(t-u)(1-t)}{2t}<0.0024. \tag{1}
\]

**Persistence of the density.** For $s\ge4k$, the quotient $E(v)/v^4$ is nonincreasing on $0<v\le N-s$. In fact the loss of the untapered density relative to its value at $s$ is concave and nonnegative, vanishing at zero, hence its ratio to $v$ decreases. For the relative taper loss $(w(s)-w(s+v))/w(s)$, integrate the derivative of the septic and set the integration variable equal to $v r$. Dividing by $v^4$ leaves, up to a positive constant independent of $v$, the integral over $0\le r\le1$ of
\[
 ((s-4k)/v+r)^3 (N-s-vr)^3 .
\]
Both factors are nonnegative and nonincreasing. To combine the losses, if $v\le V$ and $\gamma=(v/V)^4$, each of the two losses at $v$ is at least $\gamma$ times its value at $V$. On $[0,1]^2$ the product loss $H(l,m)=l+m-lm$ is nondecreasing in both arguments, and $H(\gamma l,\gamma m)\ge\gamma H(l,m)$.

By (1),
\[
 E(V)\int_{0.3}^1(1-v)v^4\,dv < 0.0024 V^4\qquad(1\le V\le N-s).
\]
Thus $E(V)<0.073 V^4$. In particular $s+1<N$, since $E(1)<1$ and $p(N)=0$. The case $s<4k$ already has $s+1<N$. Define
\[
 \mathcal L=\int_0^1(1-v)E(1+v)\,dv .
\]
For $s\ge4k$ we have $\mathcal L<0.073\cdot19/10<0.153$ by the preceding estimate.

For $s<4k$ the first cell has no taper. Its loss agrees with $E_0(v)=1-\rho(s+v)/\rho(s)$ up to $v=1$. By concavity, $E_0(v)\ge v E_0(V)/V$ for $0\le v\le1\le V\le2$. Equation (1) gives $E_0(V)<0.02V$ since $\int_{0.3}^1 (1-v)v\,dv>0.12$. In the next cell the taper loss is at most $F(v)$ because $s+1\le4k$ and $k\ge1$. Thus in this case
\[
 \mathcal L\le\int_0^1(1-v)(F(v)+0.02(1+v))\,dv
 =5/36+0.02\cdot2/3<0.153.
\]
In both cases $p(s+1)\ge0.927 q$.

**Contradiction at the next contact.** The two roots in cell $s$ are $t$ and $1-e$, including the possible root at its right endpoint. The lower curvature bound there gives
\[
 y\ge p(s+1)(1-t)e/2,
\]
by convexity after subtracting the quadratic through those roots. Hence (1) gives $e<0.008$. Since $z_{s+1}=z_s=0$ and $z_{s+2}\ge-1/16$,
\[
 A_{s+1}=z_{s+2}-B_s > 1/2-1/16-0.3^2-2(0.008)>0.33 . \tag{2}
\]

On the other hand, the tail maximum starting at $s+1$ gives $x_{s+2}\le\max(y,p(s+1)/4)\le q/4$. The Green formula on cell $s+1$, using $G(r,v)\le r(1-v)$, now gives
\[
 \frac{K(s+1+r)}q
 \le 0.0024 + \frac{r}{4}-\frac{r(1-r)}2+r\mathcal L
 \le 0.0024 + \frac r4-\frac{r(1-r)}2 +0.153r .
\]
The convex quadratic on the right is negative at $0.04$ and $0.16$, hence throughout that interval. Consequently
\[
 A_{s+1}\le 1/2-2\int_{0.04}^{0.16}(1-r)\,dr=0.284,
\]
contrary to (2). This proves the required depth bound. The witness clips by nesting, including $D=0$.

## Scope and limiting case

For an untapered nonincreasing convex positive density the same proof applies to any depression with $s+1<N$. Use only the untapered loss estimate, with no $F$ term. Thus in a finite untapered record only the last eligible depressed knot $i=N-2$ can obstruct the improved clipping threshold. For an integrable density on the half-line, assume the same finite exhaustion and local compactness as in the article. On every fixed finite set of knots the last exception eventually disappears. A limiting optimal witness then obeys the $1/625$ bound at every knot. This conclusion concerns the integer-grid signal comparison. It makes no claim for general nonuniform sampling.

The half-line argument does not follow by directly taking a limit of widths of finite minimizers. It uses the location of the possible exception, local subsequential convergence of witnesses and integrability for passage of their objective values to the limit.
