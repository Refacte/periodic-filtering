"""Audit the fresh grid and its primary node prices. No pilot output enters this calculation."""
from evidence129 import P,audit,price,Q,json,scaled,digest,parse
import sys,hashlib
assert __debug__
def verify(root,complete=True):
    assert digest(P('refine129.py'))=='c772dbdd781898db564609bb9ab2cb1fa093fb0d370acf0ad5670924505c0889'
    s=P("refine129.py").read_text()
    for a,b in [('path,1220)','path,1246)'),('path,1250,True','path,1290,True'),('ctx.dps=1250','ctx.dps=1290'),('1e-1210','1e-1240'),('2e-1210','2e-1240'),('1e-1176','1e-1232'),('1e-1180','1e-1232')]:
        assert s.count(a)==1
        s=s.replace(a,b)
    assert P('refine130.py').read_text()==s
    d=audit(root,complete=complete)
    prior=audit(P('circle129'),mutate=False)
    assert d
    for i,v in d.items():
        assert max(v[:3])<Q('1e-1232')
        assert price(v)<Q('2.4e-1222')
        old=prior[i]
        delta=sum((x-y)**2 for x,y in zip(v[-1],old[-1]))
        assert delta<Q('1e-1208')**2
        assert v[3]<Q('6.8e-1167')**2
    return d
if __name__=='__main__':
    partial=len(sys.argv)>2 and sys.argv[2]=='--partial'
    root=P(sys.argv[1] if len(sys.argv)>1 else 'circle131')
    d=verify(root,complete=not partial)
    print('successful positions',len(d),'complete',not partial,'tested corruptions',len(d)*5)
    for name,f,e in [('regular',lambda v:v[0],1248),('terminal',lambda v:v[1],1248),('fold',lambda v:v[2],1248),('stripped',price,1236)]:
        x,i=max((f(v),i) for i,v in d.items())
        a=sum((1 if i==0 else 2)*f(v) for i,v in d.items())/(2*len(d)-int(0 in d))
        print(name,'peak index',i,'peak <=',scaled(x,e),'mean <=',scaled(a,e),'units 1e-'+str(e))
    print("PASS individual allowances and primary node prices")
