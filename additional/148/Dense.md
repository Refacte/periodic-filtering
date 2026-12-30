# Dense fallback exercise

The additional integration test ran the central-cut backend on the record selected for [(3.5, 1e-5), (17, 1)], k=2, absolute tolerance 1/8. The selector chose a fixed origin, nine cells, relative retained sites 2 and 4, and three absolute bits. This run exercises the direct endpoint shortening, the finite solver, and the readout. A loose target was chosen to make the dense demonstration manageable. Its tolerance exceeds the universal depth bound and its accuracy alone is uninformative.

The initial fraction-by-fraction version took more than four minutes and was stopped. After the matrix update was converted to an integer numerator with a common positive denominator, the instrumented rerun completed 15,360 iterations and returned 6353/268435456. The diagnostic printed the iteration count at multiples of 1,000. This count includes coordinate cuts. Do not extrapolate this test to the long worst-case dimension. The final package converts rational coordinates directly to balls instead of passing through the same rational in decimal numerator/denominator notation. The regular replay runs the small fixed and free finite solves and three known minimization tests. This larger integration run is separate from the automatic replay.

To repeat the longer check from the article Notes directory, use Python with the indicated dependencies and run the following.

~~~python
from guarantee import guaranteed
out = guaranteed([("3.5","1e-5"), (17,1)], 2, "1/8", 10)
assert out["iterations"] == 15360 and out["cells"] == 9
print(out)
~~~

The principal numerical evidence for the paper is the independent acceptance of the short adaptive windows at demanding accuracy. The general backend supplies a finite option if all proposed faces fail. A practical runtime guarantee for arbitrary conditioning remains open.
