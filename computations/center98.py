'''Second observable in the validated two-sheet solution of recheck96.'''
import recheck96 as a
h=a.rootbound(a.G,a.p)*(1+a.k)
x=a.m+a.l
a.need(h.c[0]*100>38*a.S and (h.norm()-h.c[0])*100<7*a.S)
a.need(10**5*h.tail(13)<5*a.S and 10**9*x.tail(48)<a.S)
a.need(31*10**7-320*50001>29*10**7)
print('PASS all center signs from degree 48 and positive limiting amplitude')
for n in range(1,48):
    v=a.q[n]*(x.row(n)+h.row(n))-sum(a.b[n-j]*a.q[j]*h.row(j) for j in range(n))
    a.pos(-v)
print('PASS first 47 center signs directly on [1.1375,1.1575]')
