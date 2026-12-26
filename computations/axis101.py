'''Additional rigorous checks for Axis-review101.md. Run beside contour100.py.
Recompute all regular preconditioners with interval bounds, use the common
vertical line 3/2, and restrict the first positive cut integral to [3/2,29/16].
'''
import contour100 as c
from flint import arb as B, acb as C, ctx
from fractions import Fraction as Q
from contour100 import need

original_solve=c.solve
calls=0
def checked(y,k,A,T,old,trace=False):
    global calls
    X,Y,W=original_solve(y,k,A,T,old,trace)
    G,U,*J1=c.delayed(A,T)
    L,R,b,d,e,f=c.current(X,Y,G,U)
    det=b[0]*f[0]-d[0]*e[0]
    need(ctx.cap==30 and all(z.prec>=30 for z in [X,Y,G,U,L,R,b,d,e,f,*J1]))
    need(W<B('1e-9') and old<B('1e-9'))
    for u,v in ((f[0]/det,-d[0]/det),(-e[0]/det,b[0]/det)):
        M=abs(u)+abs(v)
        K=c.variation(u*b+v*e)+c.variation(u*d+v*f)+2*c.tail*M
        need(K<B('.38') and M<34)
    calls+=1
    return X,Y,W

def grids(net):
    for (i,k),tiles in net.items():
        area=Q(0)
        for v in tiles:
            x,y,d=map(Q,(v.x,v.y,v.d))
            need(v.k==k*(-1)**i and x>=i+1 and x+d<=i+2 and y>=0 and y+d<=26)
            need(v.k>0 or x>=Q(3,2))
            if v.k>0:
                need(y>=Q(1,128) or x>=Q(117,64) or x+d<=Q(29,16))
            area+=d*d
        need(area==(26 if i else 13 if k<0 else 26-Q(2,128**2)))

def cut(net):
    totals=[B(0),B(0)]
    xend=Q(1)
    for v in sorted(net[0,1],key=lambda tile:tile.x):
        if v.y or v.x>=1.8125:continue
        need(Q(v.x)==xend and (Q(v.x)>=Q(3,2) or Q(v.x)+Q(v.d)<=Q(3,2)))
        xend+=Q(v.d)
        for j,p in enumerate([v.T,c.mapJ(v.A,v.T)]):
            need(p.prec>=30)
            er=v.err if j==0 else 200*v.err+c.tail
            D=sum(i*abs(a)*B('.82')**(i-1) for i,a in enumerate(p.coeffs()) if i)
            for i in range(32):
                h=B(v.d)/32
                x=B(v.x)+h*i
                z=(x+h/2-v.c)/v.h
                need(abs(z)+h/(2*v.h)<B('.82') or
                     (abs(z-h/(2*v.h))<B('.82') and abs(z+h/(2*v.h))<B('.82')))
                b=-c.val(z,p).imag-er-h*D/(2*v.h)
                need(b>B(['.02','.09'][j]))
                if v.x>=1.5:
                    totals[j]+=9*h*b*(3*(x-B('1.5'))).exp()
    need(xend==Q(29,16))
    need(totals[0]>B('.376') and totals[1]>B('1.618'))
    print('PASS entire cut to 29/16, common-line lower integrals > .376 and 1.618')
    return totals

def common_line(net,k):
    # Exact rational segments. Each has half-length .8 times its disk radius.
    z=Q(0)
    n=0
    t=j=B(0)
    while z<26:
        h=Q(1)
        while h>min((1+z)/8,26-z):h/=2
        while True:
            try:
                need(Q(float(h))==h and Q(float(z+h/2))==z+h/2 and h>=Q(1,16384))
                r=B(float(h))*5/8
                A,T,E=c.local(net,1.5,float(z+h/2),r,k)
                J=c.mapJ(A,T)
                break
            except c.Retry:
                if h<=Q(1,16384):raise
                h/=2
        need(J.prec>=30)
        t+=c.bounds(T,r,E)*B(float(h))
        j+=c.bounds(J,r,200*E+c.tail)*B(float(h))
        n+=1
        z+=h
    need(z==26 and n==43)
    print('PASS character',k,'43 disks at 3/2')
    A,T,E=c.local(net,1.5,0,B(1)/64,k)
    J=c.mapJ(A,T)
    need(J.prec>=30)
    if k>0:
        for p,e,b,d in [(T,E,'.131','.213'),(J,200*E+c.tail,'.563','.906')]:
            need(-p[0].imag-e>B(b) and 64*(p[1].imag-e)>B(d))
    return t,j

def run():
    c.setup()
    ctx.prec=405
    c.solve=checked
    net,ns=c.cart(1)
    grids(net)
    need(sum(ns)==1739)
    c.collar(net)
    t,j=cut(net)
    a,b=common_line(net,1)
    d,e=common_line(net,-1)
    need(a<B('.309') and b<B('1.289') and d<B('.538') and e<B('1.814'))
    need(calls==3785)
    print('PASS compact integrals and boundary signs, 3785 steps, M < 34, K < .38')
    need(B('.375')+3*B('.130')+B('.212')-B('.31')-B('.54')-B('.03')>B('.09'))
    need(B('1.617')+3*B('.562')+B('.905')-B('1.29')-B('1.82')-B('.05')>1)
    print('PASS common-line margins .09 and 1 under stated high-ray bounds')
if __name__=='__main__':run()
