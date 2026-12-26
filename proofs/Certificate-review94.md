# A second audit of the two finite budgets

Review, 23 December 2026 UTC. Line numbers count blank lines in [Finite93.tex](../paper/Finite93.tex) and [finite93.py](../computations/finite93.py). The [data](../computations/proposals93.json) have SHA-256 `a0e7b47e57b66ed5e85806e434c808bd769ecaf6ddafe019da34a9122f255401`. The audit checks the printed numbers against the saved inputs, the mathematical reduction and the executable inequalities. I found no error invalidating Theorem 50. There is a reproducibility detail about the input identity, addressed below. The four uniqueness intervals are disjoint local tests. No claim about a complete finite phase diagram follows.

## Reading the proof against the code

* **TeX 1–27 and Python 208–253.** The sign is two minus one, so a positive difference selects one. The two budgets, split decisions, four interval centers and width \(10^{-35}\) agree digit for digit. In the root tests the bracket radius is \(10^{-85}\). The threshold function is \((1-s^2)(s^2+4s-1)-hs(s^2+3)\) with \(h=\lambda/2\) and \(s=e^{-h}\). The sign orientation agrees with [§198](../paper/Phase90.tex). Indeed \(sQ'/Q>1\) on \(Q>0\), whereas \(\coth h-1/h<1\), giving uniqueness by the logarithmic derivative. In split tests the checker covers an extra radius \(10^{-78}\) around the stated rational. All of these intervals lie within the prescribed open numerical band.
* **TeX 29–35.** For \(j\ge B\), the physical future polygon is \(\sum_{n\ge1}n\beta_{j+n}\). Every summand starts beyond \(B\), also when \(B=0\). Absolute moments justify the shift. Thus the polygon inherits the tap multiplier from \(B\) onward, and dividing by \(p_j\) gives the ratio \(v\) on \(X_j-c\). Use [§107 for this direction and §109 for its converse](../paper/Fixed87.tex). Zero tails remain covered. Removing the nonnegative noise penalty gives a lower bound. The factor \(\lambda\) is positive and common even in the free convention.
* **TeX 39–47, Python 123–137.** The affine test has moments \(1,0\) against \(1-t,t\) and sup norm \(4\). Hence \(\sum r^i|X_i-Y_i|\le 4(1+.77/.682)+1/.682<20\). This proves absolute convergence for regrouping the tangent sum, since the hat derivatives are bounded. In the code the second hat derivative is **already divided by \(r\)**. The normalized assembled gradient therefore adds the preceding right hat without another discount. The constant extension appends two copies to site 184. This evaluates cells 0 through 185 and all free rows 1 through 185. Row 185 repeats forever. The fixed row 0 and the artificially one-sided terminal row 186 must both be excluded from the residual supremum.
* **TeX 49–60, Python 111–137, 155–163.** Dropping a nonnegative tail from the reference **value** is legitimate after estimating the entire tangent sum. A pair has Hessian \(\sum_{t=u,v}2(1-t,rt)^{\mathsf T}(1-t,rt)/|f_t(t)|\). Signs at padded brackets and slope tests localize the switches throughout the box. The subtractions \(121/50,1/50\) on the diagonal and both principal-minor tests give the claimed matrix bound. At first exit from a pair box the tangent remainder is at least \(\rho^2/100\) in that cell. Along the rest of the segment convexity keeps it at least this large. Cell \(N+1\), including the other endpoint \(N+2\), is needed for this argument. Inside the boxes summing the \(6/5\) left-coordinate bounds gives \(D_0=5d/6\). The smaller radius check is separate and was reproduced.
* **TeX 63–72, Python 164–171.** At the two successive seeds, the same \(v\) multiplies \(X_j-c\) to give \(X_{j+K}-c\). Cross-multiply without dividing by any seed. The four indices are distinct for \(K\ge3\). The gradient of the determinant is the signed list of partner factors. Each partner stays within \(5\cdot10^{-7}\) of the reference, including the fixed origin. Omit the displacement of the origin, retain its appearance as a partner. Weighted Cauchy–Schwarz gives the contradictory inequality with the factor \(D_0\). The loop from \(B=0\) through \(N-3\) is inclusive. The closest obstruction in the alternate replay was \(N=25,\ B=22\) and the tested ratio was below 0.78.
* **TeX 74–81, Python 172–184.** Both surviving denominators have modulus greater than \(.75-.087001>.62\). Interval quotients then force \(|v-1|<10^{-4}\). The bound \(.13\) on sites up to \(N+1\) follows from the reference limits and one continuation step at the last seed, or the two steps for stride one. Using [§70](../paper/SharpSingle85.tex) the normalized interior taps are greater than \((.317+1/.318-2).75-.13(.318+1/.317)>.64\). The origin tap exceeds \(.75(.147+.317)-.318(.13)>.30\). Taking second differences restores the tap recurrence from \(B+1\), so signs through \(N\) suffice. A limit of a minimizing sequence has strict slack in the larger admissible region, since the closed localized bounds imply a positive multiplier \(r^Kv\) uniformly below one. Absolute moments, feasibility and continuity follow by geometric domination. A zero tail would force \(X_B=c\), excluded in the two surviving cases. Every feasible trial used for the common cap costs strictly less than the cap by the tail slack. An infimum at the cap for an excluded stride cannot change a decision. The positive realizations remove all dependence on \(D\).
* **TeX 84–87, Python 138–154 and 185–189.** For \(j<K\), \(|h_{M+j}-c|<1\). The recurrence gives \(|h_{M+j}-c|\le1.001^j\) for all \(j\ge0\). The omitted absolute tail divided by \(r^M\) is bounded above by \(2.088318/.681682<3.064\), leaving genuine slack in the factor 10. For \(x_i=X_i-h_i\), \(u=(x_N-v_0x_B)/(X_B-c)\). Both \(|x_N|\) and \(|x_B|\) are at most \(\sqrt{S_0/r^N}\), giving a factor \(2.001/.62<4\). The trial and every competitive pair are in the same reference boxes through cell \(N\). This uses the extra trial coordinate \(N+1\), which is verified explicitly. Cells through \(M-1\) beyond that range retain their supporting tangent inequalities.
* **TeX 89–94, Python 190–203.** For \(i=j+nK\) with \(B\le j<N\), the remainder is exactly \(x_j(v^n-v_0^n)+(h_j-c)(v^n-v_0^n-nv_0^{n-1}u)\). The two bounds give \(4nV^{n-1}\) and \(8n(n-1)V^{n-2}\) times \(S_0/r^N\), even for \(i=N\). The second contribution vanishes for \(n=1\). The array contains the one-sided partial at \(M\), since the last included cell ends there. The power in the projected ratio derivative is \(n-1\). The remainder is zero at prescribed ratio. The maximum checked free loss coefficient in the alternate replay was below \(1.234\cdot10^{-5}\), safely below \(1/5\).
* **TeX 96–101, Python 204–217.** The independent displacement vector has squared weighted norm \(\sum_{i=1}^{N-1}r^ix_i^2+r^Nu^2/16\le2S_0\). The dual squared norm is \(B_0\) in the paper. After the nonlinear loss the remaining margin is \(S_0\), so \(S_0-\sqrt{2B_0 S_0}\ge-B_0/2\). This bound applies to the localized minimizer even if a different local minimum produced the trial. Evaluating the four points with the common localization disabled in the inner calls is valid because the outer call already localized the entire hull for these same seeds and reference.
* **TeX 104–108.** Keep \(W_i=\lambda^2 X_i\) and \(v\) fixed along each touching branch. The recurrence for \(W_i-1\) is independent of \(\lambda\). The small scale change preserves the tap margins above, and a continuation away from the touching rate only has to be feasible. Changing the heights in the first \(N\) reference cells by \(5\cdot10^{-7}\) changes the midpoint test by less than \(10^{-6}\). Changing the rate by \(4\cdot10^{-35}\) is negligible under the elementary derivative bounds below. At later sites through 100, the maximal seed change from continuation is at most \(.77(1.0001^{100}-1)<.00774\). Including the seed uncertainty gives the stated \((.078,.095)\) interval. The worst midpoint is bounded by \(.095(1+.318)/2+.75(e^{-.5735}-.6585)<-.008\). The negative midpoint and strict convexity force every interior switch slope away from zero, by a secant from the midpoint. The fixed zero at the origin contributes no moving endpoint term.
* **TeX 110–119.** At fixed \(W\) the moving exponential in the kernel and its first two derivatives are bounded by one, and the affine part and its rate derivatives have the same bound through cell 99. In scaled variables the switch slopes only increase by the factor \(\lambda^2>1\). For \(c r^i\) the absolute prefactor derivatives of orders one and two are \(c r^i(i+2/\lambda)\) and \(c r^i(i^2+4i/\lambda+6/\lambda^2)\). Each moving switch costs at most \(2\cdot 2^2/.002\) in the second derivative. The sum of \([2(i+3)^2+4(i+2)+2+8000](.318)^i\) over nonnegative \(i\) is below 11785. For \(i\ge100\), the absolute-value inequality and \(|W_i-1|\le1.001^i\) give the stated Lipschitz majorant since \(.318\cdot1.001<.322\). Summing the tail gives less than \(4.62\cdot10^{-46}\). These bounds make the optimized values continuous by freezing at either endpoint. No differentiability of an optimizer selection is required.
* **TeX 122–130 and Python 242–251.** Subtract \(M_0\lambda^2/2\). At a touching point a left slope of the infimum is at least that of the supporting branch, whereas a right slope is at most that of the branch. Each Lipschitz tail contributes at most \(E_0\) in absolute slope. Bridge two separated secants with the secant over the intervening gap, costing \(4E_0\) per envelope. With no gap the single comparison costs only \(2E_0\). Restoring the quadratic contributions gives \(M_0(c_1+d-a-b)/2=3M_0w\). The signs and ordering of the four function values in the script agree. In the alternate replay the least negative upper endpoint of the outer difference was below \(-2.52006\cdot10^{-27}\), before adding the \(3\cdot10^{-30}+8\cdot10^{-40}\) slack. The stronger margin also covers the sufficient test in [Finite93.lean](../lean/Finite93.lean). Endpoint signs and continuity give existence, strict descent gives uniqueness. At that point all other strides remain excluded.
* **TeX 132–135, Python 10–110.** The integer floors and negated floors are in the correct directions, including reciprocal on a negative interval. Products involving repeated occurrences may widen but remain enclosing. In the nested degree-100 polynomial each floor costs less than one grid unit and is propagated by the initial segment of the factorial series, so padding by ten covers both rounding and the analytic remainder. The approximate Newton steps supply candidate brackets only. The sign tests and strict convexity locate both roots, with the origin handled by an exact identity. The primitive differentiates to the original kernel. The two hat integrals have the correct factors and the terminal derivative convention is consistent.

## Reproduction and attacks

The original checker reproduced all nine lines of [finite93.log](../computations/finite93.log). A second run replaced the exponential and the primitive and rearranged both hat integrals. The comparison logic, interval primitives and proposed ordinates remained shared. Thus the second run checks two sensitive parts independently and does not constitute a wholly independent verifier.

One data-integrity caveat concerns rate identity. The original program reports the 36-place rates read from the proposal file. I changed the first split rate by one unit of the 36th place in memory. The inequalities still certify the same winners at that **different** rate. An unattended process checking only exit status could miss this change. With the actual stored data all six printed rates match the theorem. The alternate replay below pins them explicitly. Keep either the exact log comparison or these identity checks when regenerating proposals.

In the alternate exponential calculation use \(G=10^{128}\), sum the positive series to degree 130 and then reciprocate. The sum of all propagated flooring errors is less than \(130e^2<1040\) units of \(G^{-1}\). The positive tail is less than one such unit by the factorial test. The integer reciprocal therefore needs less than two units of \(10^{-108}\) padding. For the alternate primitive, both switches satisfy \(ce^{-\lambda t}=-A-Bt\), including the exact root at zero. Thus the negative-interval integral is \((v-u)(A+B((u+v)/2+1/\lambda))\). The replay also checks the determinant ratio, nonlinear loss, \(D_0/r^{N+1}<6.102\cdot10^{-14}\) and the four secant margins using integers or exact fractions.

Run the following as standard input to Python with **-B -S** from the directory holding the original checker and data. Leave Python assertions enabled. The code changes the checked source only in memory.

```python
import json
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
src=Path('finite93.py').read_bytes()
assert sha256(src).hexdigest()=='ae7bcb5bc8af6c86c52b65c0c7f8d8adf2b5665cfa20ecbcbafdd295c2786809'
s=src.decode().replace('\r\n','\n')
centers={
 (24,'split'):1147480389338577334714376309349389898,
 (25,'split'):1147479469252663123396266877572245773,
 (24,'prescribed'):1147480582303981775309966302748744583,
 (24,'free'):1147480240094461954017219219541375982,
 (25,'prescribed'):1147479363590966375882967625779946981,
 (25,'free'):1147479550979231175399080042687545897}
s=s[:s.index('@lru_cache')]+'''
@lru_cache(maxsize=50000)
def em(x):
    need(0<=x<=2*S)
    G=S*10**20
    a=total=G
    for k in range(1,131):
        a=a*x//(k*S)
        total+=a
    need(2**132*G<factorial(131))
    return S*G//total
def expneg(x):
    return I(em(x.h)-2,em(x.l)+2)
'''+s[s.index('def threshold'):]
for old,new in [
 ('cost=F(R(1))-2*(F(v)-F(u))',
  'cost=self.A+self.B/2+self.c/self.L*(1-self.r)-(v-u)*(2*self.A+self.B*(u+v+2/self.L))'),
 ('left=R(1,2)-(v-u)*(2-v-u)','left=R(1,2)-(1-u)**2+(1-v)**2'),
 ('right=R(1,2)-(v-u)*(u+v)','right=R(1,2)-v**2+u**2'),
 ('lt(D*budget,defect**2','ds.append((Fraction((D*budget).h,(defect**2).l),N,B)); lt(D*budget,defect**2'),
 ('lt(loss,p[N]/5','ls.append(Fraction(loss.h,p[N].l)); lt(loss,p[N]/5'),
 ('lt(D,p[N+1]', 'rs.append(Fraction(D.h,p[N+1].l)); lt(D,p[N+1]'),
 ('lt(sec+3*', 'ss.append(sec.h); lt(sec+3*'),
 ("if k!='tie':l=", "if k!='tie':need(center==centers[n,k]);l=")]:
    assert s.count(old)==1
    s=s.replace(old,new)
ds=[];ls=[];rs=[];ss=[]
__file__=str(Path('finite93.py').resolve())
__name__='audit'
exec(compile(s,'audit','exec'))
main()
need(max(ds)[0]<Fraction(78,100) and max(ds)[1:]==(25,22))
need(max(ls)<Fraction(1234,10**8))
need(max(rs)<Fraction(6102,10**17))
need(max(ss)*10**32 < -252006*S)
print('PASS alternate arithmetic, rates, determinant, loss, radius, secants')
```
