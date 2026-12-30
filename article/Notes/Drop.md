# When no negative taps are needed

**A necessary drop in adjacent moment ratios.** On a finite integer record of length \(N\ge1\), let \(p\) be continuous, nonincreasing and positive in the open interval. Use the normalization and notation of the sharp clipping supplement. In particular \(x_j=K(j)\) are minimizing kernel heights and \(z_j\) are maximizing signal samples. Define
\[
 M_j=\int_0^1 v p(j+v)\,dv\quad (0\le j<N),\qquad
 R_j=M_{j-1}/M_j\quad(1\le j<N).
\]
If \(z_i=-d<0\), then \(r=i-1\) and \(s=i+1\) are interior with strictly positive heights. Put
\[
 E=\max_{1\le j\le r}R_j,\qquad F=\min_{s\le j<N}R_j.
\]
Then \(E>800\) and \(E/F>100\). These are necessary tests, with no assertion of sharp constants or a converse.

**Consequences.** If no eligible knot passes both tests, \(C_D=C_0\) at every width. Indeed the stationary witness then has all samples zero. A minimizer taken at any positive width also minimizes at zero and its negative tap penalty must vanish, by comparison of the two equal minima. Conversely a nonnegative minimizer at width zero would give equality at all widths.

In particular, any nonincreasing log-concave density satisfies the zero-width identity. The ratio \(p(t+1)/p(t)\) is nonincreasing by concavity of the log on the positive interval. Its average on \([j-1,j]\) with weight \((t-j+1)p(t)\) equals \(1/R_j\). Ordered intervals give nondecreasing \(R_j\), also when \(p(N)=0\).

For an exponential mixture with positive weights the untapered test requires both \(\lambda_{\max}>\log 800\) and \(\lambda_{\max}-\lambda_{\min}>\log 100\), since each \(R_j\) lies between the extreme exponential factors. The spread test persists after multiplication by a common positive nonincreasing log-concave factor \(w\), possibly zero at \(N\). In fact for \(j\le r\) the ratio of successive density values on the earlier interval is bounded below by \(e^{-\lambda_{\max}} w(j+1)/w(j)\). On the later interval for \(h\ge s\) it is bounded above by \(e^{-\lambda_{\min}} w(j+1)/w(j)\). Averaging gives \(R_j/R_h\le e^{\lambda_{\max}-\lambda_{\min}}\).

This applies to the septic taper. In the transition coordinate \(0<u<1\), the taper is \(w(u)=140\int_u^1 v^3(1-v)^3\,dv\), and
\[
 \frac{w(u)}{-w'(u)}
 =\int_0^{1-u}(1+t/u)^3(1-t/(1-u))^3\,dt .
\]
Both factors decrease with \(u\) on their common domain and the interval shrinks, so the logarithmic derivative decreases. It starts at zero as on the preceding constant piece. Thus a single exponential never requires positive width, with or without this taper. Untapered zero-width value identities also pass to the integrable half-line problem by exhaustion.

**Two local estimates.** At any interior cell root \(t\) in local coordinates,
\[
 0\le (1-t)x_j+t x_{j+1}
 =\int_0^1 G(t,v)p(j+v)\,dv\le (1-t)M_j,
 \quad G(t,v)=\min(t,v)(1-\max(t,v)).
\]
The hat integrals satisfy \(B_{j-1}+A_j=z_{j-1}+z_{j+1}-2z_j\). The sum is nonpositive for \(x_j\ge0\), since then \(z_j=0\). Both neighbors of a strictly negative height have zero samples, since any depressed sample would force both neighboring heights to be strictly positive.

Let \(a,b\) be the inward positive lengths from \(r,s\). We have \(b<0.30\). Otherwise the nonincreasing proof first gives \(b<1/2\), then excludes \(x_{s+1}<0\) using just \(b>0.28\). With \(b<q=b(2-a)<1\) it gives \(2q-q^2-(1-b)^2\le-d\), impossible at \(b\ge0.30\). Hence
\[
 a^2=1+2d-b^2>0.91,\quad a>0.95,\quad
 H=(1-a)^2<0.0025,\qquad H<b^4/1.95^2 .
\]

**Propagation from the right.** Suppose \(Fb\ge2.3\), so \(F>7\). For \(s\le j<N\) with \(x_j>0\) and \(B_{j-1}=1/2-(1-c)^2,\ 0<c<1\), we claim
\[
 x_j\le M_j(1+2/(F^2c))\le 2M_j/c.
\]
Proceed by backward induction. Since \(z_j=0\), stationarity gives \(A_j\le-B_{j-1}<1/2\), so the cell contains a negative point. If \(x_{j+1}\ge0\), apply the root estimate at the first crossing. This covers \(j=N-1\). Otherwise denote the initial positive length by \(1-u\). Then \(A_j=1/2-u^2\) implies \(u^2\ge2c-c^2\ge c\). At \(j+1\), stationarity gives \(B_j+A_{j+1}=-2z_{j+1}\ge0\), forcing \(x_{j+2}>0\), as otherwise \(A_{j+1}=-1/2\) but \(B_j=-1/2+(1-u)^2<1/2\). Thus \(j+2<N\). Write \(v\) for the terminal positive length in cell \(j+1\). Then \(v^2\ge1-(1-u)^2\ge u\), and induction applies at \(j+2\) with parameter \(v\). At the two crossings the root estimate gives
\[
 x_j\le M_j+|x_{j+1}|/u
 \le M_j+x_{j+2}/(uv)
 \le M_j+2M_{j+2}/(uv^2).
\]
Now \(uv^2\ge c\) and \(M_{j+2}\le M_j/F^2\), proving the claim.

Apply it at \(s\) with \(c=b\). Between the two central roots the slope jump at \(i\) is nonnegative. Subtracting the zero secant slope from the derivative at \(s-b\) gives the integral of the curvature measure weighted by distance from the first root divided by the separation. Keep only the part on \([i,s-b]\). At \(i+v\) this weight is \((1-a+v)/(2-a-b)\ge v\) since \(a+b>1\). Hence
\[
 K'(s-b)\ge \int_0^{1-b}v p(i+v)\,dv\ge(1-b)^2 M_i
\]
by scaling and monotonicity. Convexity gives \(x_s\ge bK'(s-b)\), so
\[
 0.49Fb\le1+2/(F^2 b)\le1+0.60/2.3^2<0.49(2.3),
\]
a contradiction. Thus \(Fb<2.3\).

**Propagation from the left.** Suppose \(HE\le7/4\). For \(1\le j\le r\) with \(x_j>0\) and \(B_{j-1}+1/2\le H\), we claim
\[
 x_j\le0.52 H M_{j-1}.
\]
If \(\delta\) is the terminal positive length on the preceding cell, then \(2\delta-\delta^2\le H\), so \(\delta\le H\) and \(\delta/(1-\delta)\le0.51H\). The root estimate gives
\[
 x_j\le\frac{\delta}{1-\delta}\big(M_{j-1}+\max(0,-x_{j-1})\big).
\]
This suffices for \(x_{j-1}\ge0\), including \(j=1\). Otherwise \(z_{j-2}=0\), and \(A_{j-1}=-1/2+\delta^2\) forces \(B_{j-2}\ge1/2-\delta^2\). Thus \(x_{j-2}>0\), so \(j-2>0\). The initial positive length \(t\) there satisfies \(t^2\ge1-\delta^2\). As \(A_{j-2}=1/2-(1-t)^2\), stationarity gives \(B_{j-3}+1/2\le(1-t)^2\le H\). By the root estimate and induction from the left,
\[
 |x_{j-1}|\le(1-t)x_{j-2}/t
 \le 2\delta^2(0.52H) M_{j-3}
 \le 1.04H(HE)^2 M_{j-1}<0.008 M_{j-1}.
\]
Here \(1-t\le\delta^2\), \(t>1/2\) and \(M_{j-3}/M_{j-1}\le E^2\). Since \(0.51(1.008)<0.52\), this proves the claim.

At \(r\), stationarity and \(A_r=1/2-H\) give its hypothesis. But the derivative at \(r+a\) is nonpositive, so
\[
 x_r\ge\int_0^a v p(r+v)\,dv\ge a^2 M_r>0.91 M_r.
\]
This contradicts \(0.52HE\le0.91\). Finally \(HE>7/4\), \(H<b^4/1.95^2\), \(b<0.30\) and \(Fb<2.3\) imply both stated tests.
