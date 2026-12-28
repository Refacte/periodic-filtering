# Analytic continuation, stationarity and the first rotation

This audit concerns [Germ121](../paper/Germ121.tex) and [Solve121](../paper/Solve121.tex). All three statements stand with the cited selection and analytic hypotheses. The finite return, the continued germ at a common prescribed position, and the stationary root with its own position are different objects. The [new subarc proof](../paper/Phase122.tex) reaches every representative of the 429-point circle with positive real part.

Run python -B phasecheck122.py from the [computations directory](../computations/README.md) for the new inequalities, the seven earlier cap estimates and the printed displacement checks. See [transcript](../computations/phasecheck122.log). The block proof inherits the earlier spatial chart, derivative and selection inputs. It uses no sampled stationary data.

## 206, line by line

**Germ121 lines 4–16.** The logarithm remainder is at most \(.00015^2/(2(1-.00015))<1.2\cdot10^{-8}\). This gives both strict bounds on \(h\), even on the degenerate cap 150. The gain calculation uses \(\partial_D(D\,\mathrm{exprel}(hD))=e^{hD}\). The estimate for \(D-1\) must include the denominator's \(2H\) contribution. [germcheck121](../computations/germcheck121.py) includes it.

**Lines 17–24.** Substitution of \(h+s^2=h/(1-z^2)\) gives the stated \(w\). On the whole disk \(\Re(hD)\ge a-.002H>0\). At zero \(w=e^h\) solves the small equation with \(D=1\). The two analytic maps have the same nonzero derivative \(-\sqrt h\,e^{-h/2}\) there. Their squared identity therefore fixes the sign throughout. Taking principal square roots at each new site after a winding could change this sign.

**Lines 29–37.** The independent radius .0259 pays for the residual, .026 for the chart difference. The exponent 2002 becomes 1001 in the exponential gain. Dividing the holomorphic correction by \(z^{2002}\) gives a complete supremum norm up to a fixed scale. Turn off the defect while adding the delayed correction. The inverse and transfer estimates control the derivative along this path, ruling out first exit. For two solutions integrate both derivative blocks along the same segment before inverting. The strict gain also proves local uniqueness among germs with this jet by shrinking the disk.

**Lines 39–45.** The two logs have arguments in the right half-plane. Their difference has imaginary part of magnitude below \(\pi\). The derivative of the time map is \(\sigma h/(e^{hv}-1)\). The earlier and present logarithms differ by a continuous integral multiple of \(2\pi i\), zero at a real anchor. Continue first in the product of mesh cap and scalar position ball, then substitute the position polynomial. The ratio of the numerators at \(v+D,v\) is \(we^{-hD}\). Both principal increment and small log lie in the same imaginary strip, giving the next time equation. The two continuous curves use signs \(\pm e^{-hv/2}\) and exchange at each unit step.

**Lines 50–64.** The case of small imaginary part requires restricting the real coordinate to at most .000012. Otherwise the phase interval has endpoints bounded by \(M(.000020)-32H\) and \((40200+32)H\). Both ends matter for the sine bound. Dropping the radial term at this step would yield only \(H/.24>.02375^2\). Each translated unit progression needs at most \(n-M\) lifts to meet the disk. Local gluing follows from current uniqueness. Also \(|v'-1|\le2|s|^2/(1-2|s|^2)\) with derivative in site. Hence \(\Re(hv')>0\), making the two signed paths strictly decreasing in modulus. This holds on the new arcs too.

**Lines 64–71.** For \(d=1.002,\ N=n-M\) the defects cost at most \(4\cdot10^5(d^N-1)/(d-1)\) times the common ratio to power 2002. The disk term uses its own radius. The new checker uses this accounting for all seven caps including 138. At \(M\) compare descents at the same position, using \(G\) for every shorter product and three to restore physical coordinates.

## 207 and 208, line by line

**Solve121 lines 4–29.** For the six caps the time point lies on the disk side directly. Strict slack permits a common slightly enlarged disk locally even at the single-point cap. Choose a local square root of \(h\). Normal convergence gives mesh and position holomorphy. Constant polynomials suffice for the position comparison.

**Lines 31–43.** Only the terminal row changes. The inverse finite frame costs three. The trial position costs below two, so .005 about each displaced position fits the allowed ball. The derivative changes only in this scalar coordinate. Cauchy's estimate needs no dimension multiplier. The old frozen inverse gives gain below \(10^{-9}+1.5\cdot10^{10}(3\cdot10^{-p})/.005\) and step below \(6\cdot10^{-38}+4.5\cdot10^{10-p}\). The old equations at the new root have just a terminal discrepancy, giving the signed charge \(3(88000+8)10^{-p}\). A comparison only at the nominal root would miss the derivative control.

**Lines 48–83.** Index 224 has angle \(\pi/8\). The two other meshes are real. The rate and cycle enclosures are recomputed for each parameter. The scale in [nodes120](../computations/nodes120.py) restores \(64^3\) on the cubic coefficient. Each convolution pair enters the dyadic block of its smaller index and the aligned block of the larger. A coincident block needs one product. Composition splits by parity and restores the extra series factor on the odd part. It is finite even when \(|W^2/h|>1\).

[chart121](../computations/chart121.py) checks containment at encoding precision and widths at decoding precision. High and low precision parses of decimal balls need not be nested. I regenerated the original intervals and checked containment directly at the receiving precision. All three nodes had zero failures. To repeat the additional check run this Python from the [computations directory](../computations/README.md) with assertions enabled.

    import chart121 as c
    for j in (0,224,1792):
        v=c.build(j)
        enc=[[c.encode(t) for t in row] for row in v]
        c.ctx.dps=1010
        assert all(c.decode(enc[i][k]).contains(x)
                   for i,row in enumerate(v) for k,x in enumerate(row))

Specialization to real parts additionally uses the analytic reality of the selected chart. Intersection with the real axis alone would be insufficient.

**Lines 85–93.** Write \(U=(e^{hv}-1)/h\). The residual uses \(\log U-hv\) at the candidate's own position. Division by \(1-.0012\) fits the time enlargement. The chart evaluation divides the actual argument by the same decimal weight used for scaling. The finite tail starts at \(L+1\) and vanishes for \(L=2001\). The Horner derivative uses \(ds/dy=-s(1+hU)/(2(U-\sigma))\) by implicit differentiation. This guides proposals only.

**Lines 98–113.** On the radial segment bound \(|\Im h|\) by \(.00015\sin(\pi/8)+1.2\cdot10^{-8}\) for index 224 and zero otherwise. The extra displacement costs \(32|h|\). Each \(ve^{thv}\) lies in the right half-plane by \(1.23+.014<\pi/2\), fixing both branches for \(U\). The first-term guard takes the derivative in time alone, \(ds/dv=-s(h+s^2)/2\). Section 625 supplies .024 on the whole time segment.

**Lines 113–127.** The final sweep in [station121](../computations/station121.py) adds the delayed first row and subtracts the delayed second row. The fold eliminates \(w=(2+\chi-G)/(2+\chi-T_0)\), leaving \(f-F\) and \((2+\chi-T_0)f_T+w f_w\). Each exact regular midpoint becomes the next delayed input. The guard covers the upper descent. The lower states through \(J\) and both scalar unknowns are compared against the dyadic proposal. The inverse frame leaves error below \(6\cdot10^{-37}\), inside the root ball. The raw row at \(J\) finishes the descent and the resulting discrepancy supplies the stationary terminal row. The normalized tolerance follows from \(|\alpha|>.95\).

**Lines 128–139.** The largest charge is \(9G(4+2(M-J))10^{-875}\). Even after multiplying by \(3(1.5\cdot10^{10})\) it lies below \(10^{-848}\). The alternate sweep in [decimal121](../computations/decimal121.py) checks exact rational endpoint inclusion using the same charts. The new checker reads the printed pairs as rationals and uses direct powers of the mesh with the original dyadic coefficients. The largest absolute displacement error is below \(3.85\cdot10^{-12}\). Both narrow terminal intervals at node zero pass, supplementing the coarser assertions in [points121](../computations/points121.py). The germ shift fits the saved reserve at nodes 0 and 224 even with the frame factor. At 1792 only the finite claim applies.

## Independent checks on the new arc argument

The transfer refinement uses the nonconstant mesh contribution at a fixed spatial argument. Each positive-degree mesh monomial at \(A\) costs at most \(A/r\) times its bound at \(r\). The degree 270 tail, critical terms above 60 and the tube cost below \(10^{-10}\) together. The change in \(w\) costs \(1.02A+12/J^2\). The derivative bound \(.51|s|\) then gives \(X_*\). In the rate remainder take \(d=1.24A\) and keep \((4.4+41.4(1.002))d^2/(2(.05-d))\). The state coefficients are \(22.5(1.002)\) and \(4.6\), the frame term \(1.4X_*\). The old critical rate cancellation and inverse perturbation bounds now give an excess below \(9.494\cdot10^{-6}\).

The displacement calculation needs the floor on \(|h|\), the contraction calculation the one on \(\Re h\). The sharper estimate on \(D-1\) applies only on the distant disk. The early angular estimate stops strictly before \(q=\pi\). The radial estimate thereafter permits arbitrarily many rotations. The two charts have common coefficients through 2001. A translated progression changes chart at one site in \([100000,100001)\), fully covered by the first block after the switch. The interface costs below \(10^{-1500}\) after transport. The solver itself still uses degree 2001 at site 21000.

For integer length blocks the half-open convention prevents an extra point on a translated unit progression. Every partial product is dominated by the cumulative product through the corresponding block, so the total controls first exit anywhere. A product exceeding \(10^{1211}\) is harmless only when applied to the distant terminal term. The individual defects need their own shorter products. The two resulting physical bounds are \(3.29\cdot10^{-1131}\) and \(8.45\cdot10^{-342}\). These concern replacement, separately from the precision of a computed node.

## Extra comparison on the old widest cap

At \(g=6\) a refinement gives \(p=57\), enough to apply the stationary proof of 207 to the remaining cap. Keep the original weighted lift at \(n=45000\) and take blocks of ten. Before 41800 let \(x=a\ell-32H\), \(t=H(d+32)/2\), \(s=(\sin t/t)^2\) for a block \([\ell,d)\). With \(\xi=hv\), the hyperbolic sine identity gives
\[
 |e^\xi-1|^2\ge e^x\{s|h|^2(\ell-32)^2+(1-s)x^2\}.
\]
The upper bound for \(|h|/|e^\xi-1|\) increases with \(|h|\) when all other bounds are fixed. Substitute \(H\) there, then use only the radial bound after 41800. The following standalone outward calculation returned a maximum spatial bound below .023247 and physical error below \(5.77\cdot10^{-58}\). The same translated-block and local holomorphy arguments apply. Substitution of \(p=57\) in the frozen inverse inequalities above proves the claim.

    from flint import arb as B, ctx
    ctx.prec=155
    H=B('.000150012')
    a=B('5.988e-6')
    total=B(0)
    gain=B(1)
    n=45000
    for l in range(21000,n,10):
        x=a*l-32*H
        t=H*(l+42)/2
        if l<41800:
            assert t<B.pi()
            s=(t.sin()/t)**2
            U=H*(-x/2).exp()/(s*(H*(l-32))**2+(1-s)*x**2).sqrt()
        else:
            U=H/x.expm1()
        assert U<B('.023247')**2
        gain*=B('.02').exp()
        total+=gain*4000000*(U/B('.0259')**2)**1001
    W=H/(n*a-32*H).expm1()
    assert W<B('.02375')**2
    total+=gain*B('2e8')*(W/B('.0259')**2)**1001
    assert 3*B('4.68e10')*total<B('5.77e-58')

## Final chart allowance

The degree-4001 chart charge in the switch and tail tests uses .090. This includes .089 divided by the mesh factor 1 minus .0000064/.0015. The degree-2001 charge .15 already covers its corresponding factor. Both upper comparisons pass with this extra allowance.
