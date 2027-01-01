# Local solve error of the capped septic construction

The [15 certificates](prefix.csv) bound the **absolute** parameter $\varepsilon$ in the one-solve theorem for the exact prices used in [the benchmark](README.md). They compare each mixed prefix cost with a feasible lower witness for the finite minimax problem, separately from the global relative risk calculation. Run

~~~sh
python -B local_excess.py --check
~~~

The checker uses python-flint 0.9.0 with 320-bit precision. A second command prints the full table.

~~~sh
python -B local_excess.py
~~~

The recorded states use binary64 values lifted exactly to rational numbers. Regenerating witnesses is optional and requires the LP dependencies described in the main instructions.

~~~sh
python -B local_propose.py other_witnesses
python -B local_excess.py other_witnesses standard
~~~

The second argument supplies the actual prices to certify. Even a different feasible witness tests those prices. The S entry in each proposal gives the common mixed prefix of C and the S diagnostic. The finite solve uses the density $b\rho$ on $[0,5k]$.

## Proof of the bounds

On $[j,j+1]$ let $p(t)=b(j+t)\rho(j+t)$ in unit coordinates, $0\le t\le1$. Before $4k$ the multiplier is one. Starting at $4k$ it is $F((5k-j-t)/k)$, where $F$ is the septic. The verifier expands this polynomial in exact fractions. Its basis moments are enclosed using

$$
 J_0(t)=1-e^{-\lambda t},\qquad
 J_r(t)=rJ_{r-1}(t)/\lambda-t^r e^{-\lambda t}.
$$

Thus $J_r(t)=\int_0^t \lambda e^{-\lambda s}s^r\,ds$. Compute $W,U,T$ as the zeroth, first and second moments of $p$ over this cell. The left slope of the kernel is $Q_{j+1}-Q_j-W+U$. The partial moments similarly enclose kernel values, slopes and antiderivatives. The chord and tangent method from the main experiment bounds $\int|K|$. The sum of negative parts of the slope drops includes both exterior taps, with slope zero outside the record. Multiplication by the true width $D$ gives the additional shifted noise charge.

Clamp the witness positions, contract all states by a common factor, then check the node box, terminal position and final velocity on each gap in rational arithmetic. The two switches $a,b$ give acceleration $+1,-1,+1$. With incoming position $z$ and speed $v$, the cell witness integral is

$$
 Wz+Uv+T/2-2(A(a)-A(b)),\qquad A(t)=\tfrac12\int_t^1 (s-t)^2p(s)\,ds .
$$

Summing gives a lower bound for the finite optimum. No boundary speed restriction is imposed at the two exterior endpoints of this finite witness. The last column rounds the difference between the feasible cost and this witness upward. It is computed before decimal rounding of the separate columns.

All 15 upper bounds are below $1.001\,10^{-10}$. For UCZ at $B=64$ one obtains $\varepsilon\le4.313\,10^{-11}$. Using the global lower endpoint for $R$ gives $\varepsilon/R<1.234\,10^{-9}$. These finite checks do not estimate the universal constant in the theorem or prove an error rate as $B$ grows.
