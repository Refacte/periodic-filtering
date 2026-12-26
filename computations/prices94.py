from tiecheck91 import mp,model
from jet93 import J,prices
from finite93 import I,S
mp.dps=165
H=mp.findroot(lambda h: (1-mp.exp(-2*h))*(mp.exp(-2*h)+4*mp.exp(-h)-1)-h*mp.exp(-h)*(mp.exp(-2*h)+3),mp.mpf("0.57"))
L=2*H
r,q,ref=model(L)
_,seed=ref(194,0,False,0)
Z=J(I(int(S*L),int(S*L)+1),1)
for mode in [False,True]:
    Q,C,_=prices(Z,1,mode)
    A,B,_=prices(Z,2,mode)
    sig=-(B-C).a/(A-Q).d
    sig=mp.mpf(sig.mid())/S
    eta=mp.mpf("0.36582834434512779519")
    for N in [36,37,56,57,76,77]:
        e=seed[N-1]-q
        def gap(c):
            lam=L+sig*e+(N*eta*sig**2+c)*e**2
            R,_,opt=model(lam)
            a,b=[opt(N,k,mode,210,seed)[0] for k in (1,2)]
            return (b-a)/(lam*R**N*e**4)
        a,b=gap(0),gap(200)
        print(mode,N,mp.nstr(200*a/(a-b),21),mp.nstr((b-a)/200,16),flush=True)
