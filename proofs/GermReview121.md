# Complex continuation at the remote cutoff

The line references below concern [Descent120](../paper/Descent120.tex). The [checker](../computations/germcheck121.py) and its [transcript](../computations/germcheck121.log) cover the new inequalities in Parts 3 and 4. Run python -B germcheck121.py with python-flint. The arguments use the selected rates and regular chart normalization of Sections 420 and 605, the transfer proof of Sections 625–626 and the branch assumptions of Section 627.

## 1. Review of Theorems 197–198

**Lines 189–196.** The first calculation checks the 385 representatives of an even, conjugate grid. In [branch120](../computations/branch120.py), \(u=1-\sqrt{1+\epsilon/R_*}\) gives \(R_*u(2-u)=-\epsilon\). Either sign of the scaled square root is valid since the odd width changes sign and exchanges the two sites. The retained polynomial has omitted tail at most \(20|t|^{20}\) in addition to the certified remainder. The real and imaginary enclosure radii each receive this full allowance. The sign in the scalar determinant agrees with \(\lambda=-\sqrt{1-\epsilon}\). In the two-site system, differentiating the reflected contribution in width reverses its sign. Reversing the argument of the entire second row then reverses only its width column. The two row sums in the derivative tests correspond to the fixed inverse at the proposed pair applied to the interval Jacobian. The segment to the already enclosed solution lies inside each comparison box. Preconditioned residual less than half the requested radius and derivative defect below .1 imply inclusion even after division by .9. The larger cycle allowance \(10^{10}d\) is charged before multiplier evaluation.

The near-one multiplier follows from \(M=\exp(h/b)\), \(|b-1/2|<.01\) and \(|h|<.001\) on the selected solution. The other root is \(\exp(8\alpha)/M\) and is excluded explicitly. These checks also prevent a logarithm period error. The final tests use the complex radii after the boxes have been added. Conjugation concerns entire parameters. A position polynomial with nonreal coefficients need not lead to conjugate time values.

**Lines 201–208.** In [nodes120](../computations/nodes120.py), order \(i=1\) fixes the raw center derivative to \(1/64\), and solves the first pencil row for width. The other row follows from the determinant condition. At all higher orders the exponential differential equation supplies both lower exponential coefficients, with the factors \(i\) on the input columns and division by the output order. Subtraction of the lower width-times-quotient convolution gives the quotient term. The quotient derivatives are \(\alpha\cosh\alpha-\sinh\alpha,\ \alpha\sinh\alpha\). Restoring them after the solve is necessary. With \(\lambda=(-\sqrt{1-\epsilon})^i,\ \chi=\tanh\alpha,\ c=e^{-4\alpha}\), the second lower row has the factor \(1-c\lambda\) multiplying the lower mean plus \((2+\chi)f-[TF]_i^{+,+}\), followed by \(-4f\). The first lower row is \((\lambda-1)[AT]_i\). The numerator signs in the two-by-two solve implement the negative of these rows.

If the smaller positive index belongs to \([p,2p)\), take \(l=p\lfloor\max(i,j)/p\rfloor\). The pair enters exactly the multiplication at \(l+p\), which is no later than \(i+j\). At equality of blocks a single product already includes both orientations. The code only needs blocks with \(2p\le l+p\le L\), so a partial last output does not require a future operand. The explicit small-order checks through 43 include an incomplete last block.

**Lines 210–212.** The factor \(64^3\) restores the unscaled \(T_3\). The root check near 1.5608 selects the intended sign of the scale. In the binary splitting routine the power array stores successive squares of \(g^2\). A shift by \(p\) reduces the required precision by \(p\). Odd terms include the extra \(g\) and both parities include their correct \(S\)-powers. This is finite substitution, valid even when the infinite binomial series fails at the chosen weight. The conclusion about \(10^{-995}\) is for three charts at .0082. The 385 parameter checks alone would not give those chart bounds. The estimate \(1.187/\sqrt{21000}<.0082\) refers to the moving radius.

**Lines 217–229.** Subtract \(TPz\), insert \(Tx\), then add \(TPz\) back only after estimating the two errors. The result holds in any normed space with bounded linear operators, including the realification of complex coordinates. It bounds every input in the block. The observation about failed eight-step resets is a diagnostic and carries no necessity claim.

## 2. Review of Theorems 199–200

**Lines 231–241.** The stored position is reconstructed at precision 340 from the fixed inputs of [recover119](../computations/recover119.py), with powers of \(2^{18}\) undone. The root derivative in [shoot120](../computations/shoot120.py) is \(1-\sigma/U\), since \(U'=1+hU\). The test on the whole 32-ball and the residual give the claimed \(10^{-1250}\) enclosure. Here \(.131\) bounds the sum of the individual spatial suprema at weight .026 on the .003 mesh disk. No mesh coefficient extraction occurs at this scalar evaluation. Thus the charge from degree 1032 onward is \(.131(.00265/.026)^{1032}\). Across the two stored decimal intervals the displayed digit strings really are prefixes. The rational containment in [recheck120](../computations/recheck120.py) provides a second check on serialization with a different step precision and blocking.

**Lines 246–248.** In the notation of the code the delayed first row is \((2-\chi+e,1+d)\), and the delayed second row is \(-e^{-4\alpha}(f_w,f_T)\) at the plus sign. The matrix H is their negative. The scalar elimination derivative is \(f_T+f_w w/(2+\chi-T)\). Only interval tests after the proposal enter the proof. The centers retained as \(w-1,T\) are verified exact dyadics. On the enlarged box the integral derivative bound of Section 597 controls each pure Hessian, with zero mixed current-delayed derivative. The spare factor in \(10^{11}\) covers both Hessians and the preconditioner. The new error map on the radius \(V\) ball has Lipschitz norm below \(10^{11}V\) and differs from the linear propagation by less than \(100\cdot10^{-880}+10^{11}V^2<10^{-876}\).

The local remainder is distinct from the error coming from the block entrance. At an odd index the saved old error is the local one **before** this step. At the even index the product is \(U_{\rm even}U_{\rm odd}\) and the two local charges cost \((1+\|U_{\rm even}\|)10^{-876}\). Both resets and termination occur at even indices, so no pair straddles a reset. In particular 21000 need not be divisible by 64. The first block ends at 20992. All gains are computed from outward upper endpoints and every step, including the odd steps, checks the half-ball margin. The contracted errors solve the actual implicit equations with their older inputs fixed.

**Lines 250–255.** At an equal delayed state the first equation fixes \(w=(2+\chi-G)/(2+\chi-T)\). Two candidates with positive width force a positive numerator. Their joining graph stays in the same box and has derivative \(w/(2+p)\). Multiplying the second derivative along the graph by \((2+p)e^{-\alpha T}\) gives
\[
 \alpha w^2 b+(p-2)(\alpha\cosh(\alpha w)-b)
 +(p+2)\{\alpha(\cosh(\alpha w)+(p-2)b)-b\}.
\]
This simplifies to the stated expression. The positive term costs at most .81 and the negative term is below \(-1.9\). Uniqueness therefore identifies the exact real branch by induction. This monotonicity step is restricted to real data. For nonreal components the linear-term guard and averaged inverse from Section 627 replace it.

**Lines 260–273.** The \(.00017\) ball and the derivative in [realcheck120](../computations/realcheck120.py) use \(\partial_D(D\,\mathrm{exprel}(hD))=e^{hD}\). The centered estimate gives \(|w|\ge1.00014\), so the exponent on the contraction factor really is 1001. The independent residual bound follows from the outer disk and exact vanishing. The argument in Sections 625–626 only uses the small spatial bound, shift and fixed parameters for a single step. The common spatial slots cancel through 641. The \(10^{-620}\) allowance for the difference of the longer polynomial and the 641 chart leaves room for the correction in the same derivative tube.

**Lines 278–293.** For each argument use a path turning off the base defect and adding the delayed correction at the same speed. The transfer and inverse bounds control the derivative of the solution along this path. The total in the divided norm is \(4\cdot10^5+1.002(.87)4\cdot10^6<4\cdot10^6\). A putative first exit contradicts the strict estimate. Invertibility of the averaged block identifies the local solutions on overlaps, and division by the vanishing power defines a complete holomorphic norm. To compare two fixed germs on a smaller disk it suffices that both are in the derivative tube there. Their difference divided by \(s^{2002}\) is bounded, and subtraction of their equations followed by averaged inversion gives the same strict contraction without a prescribed norm cap. Finally the factor three returns to physical components and \(G=4.68\cdot10^{10}\) pays the descent. The positive-mesh comparison stands. It says nothing about a stationary Taylor coefficient by itself.

## 3. A uniform complex comparison

The result in [Germ121](../paper/Germ121.tex) gives a domain with nonempty interior and a positive lower bound on the real mesh coordinate. It compares the germ and the finite substitute at the **same prescribed position**. The extension uses a change in the spatial norm, followed by a short additional descent for the widest cap.

### The change of variable

Fix the parameters of Section 644. Write \(E(u)=(e^u-1)/u\). For \(R_0=.00082\) the bounds
\[
 d=\frac{-2\log(1-R_0)+2H}{1-2H},\qquad U=1+d
\]
give \(|D-1|\le d<.002\), \(|D|\le U\). The shift maps the ball about one strictly inside itself since
\[
 (H+W_0^2)U e^{HU}<R_0,\qquad
 (H+W_0^2)e^{HU}\frac{2}{(1-R_0)(1-2H)}<.002 .
\]
It is the same branch as in Section 625 because \(R_0<2.02/J\). Also \(W_0/\sqrt{1-R_0}<.024\). At zero \(w=e^h\) solves the shift and gives \(D=1\).

Use \(s=\sqrt h\,z/\sqrt{1-z^2}\), with the square root of \(h\) having positive real part and the denominator equal to one at zero. The inverse squared coordinate is \(z^2=s^2/(h+s^2)\). The derivative \(s'(z)=\sqrt h/(1-z^2)^{3/2}\) does not vanish on the disk. Direct substitution gives \(h+s^2=h/(1-z^2)\) and hence
\[
 w=1+\frac{e^{hD}-1}{1-z^2}.
\]
The function \(Z(z)=-z\exp(-hD/2)\) contracts the modulus off zero by the factor \(\exp(-(a-.002H)/2)\). The functions \(s(Z(z))\) and \(X(s(z))\) have identical squares and equal derivatives at zero, which proves the signed identity by analytic continuation. In particular there is no square-root sign choice on each successive step.

### Control of the correction

On \(|z|\le\sqrt t\), use the moving frame at \(s(z)\) and compare with \(F_{2001}(s(z))\). The normalized defect vanishes through 2001. On the .0259 disk it is bounded by 100 as in [OrbitReview119](OrbitReview119.md), with the shift staying within .026. Even if the Cauchy bound is summed coefficient by coefficient, \(100/(1-W_0/.0259)<2\cdot10^5\). The new weight bounds \((|s(z)|/.0259)^{2002}\) from above. The ratio \(L(Z(z))/L(z)\), continued at zero in the inequality, is at most \(\exp(-1001(a-.002H))\).

Use the Banach space of moving corrections divisible by \(z^{2002}\) with the supremum after dividing by the indicated weight. One may use functions continuous on the closed disk and holomorphic inside. Start at the polynomial, turn the two current residuals linearly to zero and insert the delayed correction at \(Z(z)\) at the same speed. Until first exit, the integrated estimate at \(z\) is bounded by
\[
 4\cdot10^5 L(z)+1.002\,(2\cdot10^8)L(Z(z))<2\cdot10^8L(z)
 \quad (z\ne0).
\]
At zero the equation keeps the zero correction. Averaged inversion gives uniqueness at each step and the contraction estimate for differences of the lifted corrections. The current block inverse and delayed transfer bounds use the actual \(s\), its actual shift, the fixed parameter and the derivative tube only. The displacement plus the framed difference between the charts is strictly inside that tube, uniformly including the boundary. This gives a holomorphic fixed point. Local uniqueness with its prescribed jet follows from the same divided estimate on a sufficiently small disk. Shrinking the disk puts any competing analytic germ with that jet inside the derivative tube. Thus this construction agrees with the regular spatial selection wherever the earlier germ is defined.

### Selection of the time and continuation along the curve

For every real site parameter \(j\ge M\) and \(|v-j|\le32\), put \(x=\Re(hv)>.12\). Then \(1-e^{-hv}\) and \(h\) lie in the right half-plane. The modulus of their quotient lies between \((1-e^{-.12})/H>1\) and \(2/a\). The log difference is the principal log of the quotient. Its real part is bounded as in the paper, and its imaginary part has modulus strictly less than \(\pi\). Consequently the time map displaces the center by at most
\[
 3+2\sqrt{\log^2(2/a)+\pi^2}<30
\]
and has derivative bounded by \(2H/(e^{.12}-1)<.003\). The fixed point is unique in the ball and depends holomorphically on all inputs locally. At \(M\) the argument, log and root agree with Section 627, first for positive mesh and zero position and then throughout the connected cap and position ball, since the arguments stay nonzero. In detail, at the fixed point of Section 627 the exponential of its logarithm is \((1-e^{-hv})/h\). The difference from the log above is a continuous multiple of \(2\pi i\), zero at the real anchor. Uniqueness then identifies the times. The square roots agree by the same continuation.

When \(|s|\le W_0\), form \(v'=v+D\). Then \(|v'-(j+1)|<30.002\) and
\[
 \frac{1-e^{-hv'}}{1-e^{-hv}}=w\,e^{-hD}.
\]
The principal log increment of the numerator relative to the denominator has imaginary part of modulus less than \(\pi\). The quantity \(\log w-hD\) has modulus below .002. Thus they agree. The identity \(D=1+\sigma(\log w-hD)\) gives the time equation for \(v'\), proving the shift.

On the disk at \(n\) the germ provides values on both curves \(z=\pm e^{-hv_j/2}\) for all real \(j\ge n\). For \(g=6\) and \(\Re\epsilon\le.000012\) the remaining \(M\le j\le n\) satisfy the phase estimate in Section 646. Specifically \(|h|\le\sqrt{(.000012+1.2\cdot10^{-8})^2+.000020^2}\) in the small imaginary case. In the other case \(M(.000020)-32H>.415\) and \((40200+32)H<6.036\). The sine bound follows from its two endpoint comparisons on this interval.

Suppose the corrections are known for \(j\ge b\) on both curves. For \(j\in[b-1,b]\) the delayed input is already known on the opposite curve at \(j+1\). The local implicit lift therefore extends the analytic branches, agreeing at the joining point and on overlaps by averaged inversion. One can take neighborhoods of each curve point by using the holomorphic shift \(X\) there. In moving coordinates the uniform estimate after \(m\) such intervals is
\[
 \left(2\cdot10^8 (1.002)^m+
 4\cdot10^5\frac{(1.002)^m-1}{.002}\right)
 (W_0/.0259)^{2002}.
\]
It is below the second line of the stated bound with \(m=n-M\). This controls all interim points, so the first-exit argument applies at each lift. On the remaining finite descent the analytic regular branch is obtained by varying the input at \(M\) along its segment to the corrected value. The pre-existing margin in Section 627 and \(GE<10^{-12}\) exclude exit. This also gives local continuation in the mesh and prescribed position. No assumption of a single-valued extension to all complex spatial arguments is required.

### Extent and limitations

On the circle of radius .00015, the widest proved arc is \(|\arg\epsilon|\le\arccos(.04)\). The bound near its boundary is far weaker than the one at the real mesh. The cap \(\Re\epsilon\ge45\cdot10^{-6}\) already suffices to make the physical comparison at \(J\) smaller than \(10^{-824}\). The positive endpoint improves the bound from \(10^{-1938}\) to \(10^{-1979}\). This does not give a disk around zero. At negative real mesh the infinitesimal modulus of the new shift is \(e^{-\Re h/2}>1\). Using this contraction proof for those nodes would reverse a necessary inequality. The finite substitute has its own distinct mesh disk of analyticity.

## 4. Smaller complete circles for the finite substitute

For the complete scalar trajectory rule of Section 627 the number of nodes can be reduced at the price of stronger per-node precision. The following bounds use the finite substitute throughout. The germ result in Part 3 is unnecessary here.

For \(a=\rho\) set
\[
 u=(M+32)a/(4(1-a)),\qquad C=\sqrt{u/\tan u},\qquad
 W=(2-C+u/C)/\sqrt{M-32}.
\]
This is the scalar time bound from Section 625 with the mesh radius reduced only in the estimate for \(s_M\). The position is already bounded by three. Let \(\delta=10^{-d}\). It suffices to evaluate the polynomial through order \(L\) with physical error at most \(\delta/2\) at that site's actual argument, including all parameter and argument evaluation errors. In each row the omitted part of the **finite** polynomial through degree 2001 costs at most \(.131(W/.026)^{L+1}<\delta/2\). The same \(\delta\) bounds each normalized step residual. The branch guard remains necessary.

| Nodes | Radius | \(d\) | \(L\) | Upper bound on \(W\) |
|---:|---:|---:|---:|---:|
| 480 | .0000068 | 1117 | 1999 | .007155 |
| 512 | .0000085 | 1095 | 1971 | .007217 |
| 576 | .000012 | 1062 | 1939 | .007347 |
| 640 | .0000165 | 1030 | 1917 | .007515 |
| 768 | .000025 | 989 | 1903 | .007837 |

The checker uses the unrounded \(W\) in each omission estimate. If \(E_{\rm phys}\) denotes the entire right side of the error estimate in Section 627, the checked number is
\[
 .501(1.2\cdot10^{674})(2\cdot10^8)
 \left(7.33\cdot10^{-744}+4E_{\rm phys}\right)<10^{-59}.
\]
For example, the first line requires 241 independent trajectories when the position polynomial has real coefficients. The sample counts are sufficient and carry no claim of optimality or of attained run time. The smaller radii may worsen the conditioning of the raw chart recurrence. The displayed cost includes neither Fourier reconstruction rounding nor the work of finding a stationary position.

At a single fixed position the scalar theorem certifies the terminal value error. Interpreting the last inequality as an error after solving the fold still requires the uniform holomorphic terminal and fold comparison of Section 606 or a separate residual proof at a proposed solution. No full grid is evaluated by this checker. No sign at the proposed onset follows from these bounds alone.
