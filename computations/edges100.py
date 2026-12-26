'''Rational last step and two extra rate controls. See Cut-review100.md.'''
from fractions import Fraction as Q
from math import ceil
def need(ok):
    if not ok:raise ArithmeticError
def cutoff(b,M,d):
    b,M,d=map(Q,(b,M,d))
    need(b>0 and M>0 and 0<d<1)
    beta=max(d,20*d/(7*(2+d)))
    C=(48*M/b)**2/beta**3
    L=max(12,(C.numerator//C.denominator).bit_length())
    k=L.bit_length()
    N=ceil((L+3*k)/(2*beta))
    need(2**L>C and 2**k>=L+1 and 3*k<=L and N*d>3 and N*beta<=L+1)
    return N
if __name__=='__main__':
    need(cutoff(1,4,Q(9,1280))==2698)
    need(len(str(cutoff(1,4,Q(1,10**500))))==504)
    print('PASS rational cutoff 2698 and 504-digit index')
    import tiecone99 as tc
    rows=[tc.certify(i,i+1,1000) for i in range(1160,1164)]
    for row, bound in zip(zip(*rows), (5510,679,174,1241)):
        need(all(v>tc.D(bound)/100000 for v in row))
    print('PASS four closed cells extend strict signs through 291/250')
    old=tc.old
    old.N,old.L,old.U=16,tc.D(4)/10,tc.D(98)/100
    v=old.initial(tc.T(tc.P([tc.D(1165)/1000])))[2][4]
    need(tc.D(46994)/100000<v<tc.D(46995)/100000)
    print('PASS negative control at 1.165, b4 between .46994 and .46995')
