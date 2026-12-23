S=2**96
h=S//2
q=3*S//32
def box(x,z):
    lo,hi=0,S//4
    while hi-lo>1:
        y=(hi+lo)//2
        a=(h+x-y)**2*max(0,S*S-4*S*(x+y)+4*(x-y)**2)
        b=(h+z-y)**2*max(0,S*S-4*S*(z+y)+4*(z-y)**2)
        w=h*h*S*S-a-b
        if w>0 and w*w>4*a*b: hi=y
        else: lo=y
    return lo,hi
L,U=0,S//4
J=32
for it in range(J):
    L,U=box(U,U)[0],box(L,L)[1]
assert 10**6*max(q-L,U-q)<=S
a,b=[0]*96,[0]+[S//4]*95
for it in range(162):
    a,b=([0]+[box(b[i-1],b[i+1])[0] for i in range(1,95)]+[0],
         [0]+[box(a[i-1],a[i+1])[1] for i in range(1,95)]+[S//4])
assert a[J]<=b[J]<q
d,e=q-b[J],q-a[J]
m=d*3**J*(S-8000*e)
M=e*3**J*(S+8000*e)
print(m*10**12//S**2, -(-M*10**12//S**2))

if not 71139769141*S**2<m*10**12<=M*10**12<71139769142*S**2:
    raise ArithmeticError('enclosure')
print('PASS zero-rate amplitude')
