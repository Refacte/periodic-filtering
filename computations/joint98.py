'''Interval proof of the determinant signs through 64 from rate 1/4 to onset.
Use jets97's verified scaled switch routine, returning its arrays on success.
The smaller rates are covered by the proof in Section 331.'''
from pathlib import Path
from jets97 import T,P,D,need
import jets97
src=Path(jets97.__file__).read_text(encoding='utf8')
src=src[src.index('def jets('):src.index('def cover(')]
need(src.count(' return n\n')==1)
exec(src.replace(' return n\n',' return U,V,eps\n'))
def signs(L,n):
 vals=jets(L,n)
 if type(vals)==int:return False
 U,V,e=vals
 b=L/4
 y=b.exp()
 h=[T(1)]+[2*(v-u) for u,v in zip(U[1:],V[1:])]
 w=[(y-1/y)/(y+1/y)]+[2*(u+v) for u,v in zip(U[1:],V[1:])]
 C=[(y+1/y)/2];H=[(y-1/y)/2]
 R=[H[0]/b];K=[(C[0]-R[0])/b]
 F=[w[0]*w[0]-3]
 for j in range(1,n+1):
    def wt(i):
        return e if (0<i<j and (j%2==1 or i%2==0)) else 1
    def dot(f,g,start=0,extra=0):
        return sum(f[i]*g[j-i]*wt(i) for i in range(start,j+extra))
    def ex(f):
        return b*sum(i*h[i]*f[j-i]*wt(i) for i in range(1,j+1))/j
    C.append(ex(H));H.append(ex(C))
    R.append(H[j]/b-dot(h,R,1,1))
    K.append((C[j]-R[j])/b)
    F.append(dot(h,h,0,1)+dot(w,w,0,1))
    if not dot(F,R,0,1)+2*dot(w,K,0,1)>0:return False
 return True
def cover98(pair):
 a,b=pair
 try:
    L=T(P([D(a+b)/2000000,D(b-a)/2000000]))
    if signs(L,64):return [(a,b)]
 except ArithmeticError:pass
 need(b-a>1)
 m=(a+b)//2
 return cover98((a,m))+cover98((m,b))
if __name__=='__main__':
 from concurrent.futures import ProcessPoolExecutor
 top=3830017
 cuts=[250000]+list(range(300000,3200000,100000))+list(range(3200000,3760000,40000))+[3760000,3780000,3800000,3820000,top]
 with ProcessPoolExecutor(max_workers=5) as pool:
    cells=[x for t in pool.map(cover98,zip(cuts,cuts[1:])) for x in t]
 need(cells[0][0]==250000 and cells[-1][1]==top and all(a<b for a,b in cells))
 need(all(x[1]==y[0] for x,y in zip(cells,cells[1:])))
 print('PASS 64 consecutive strict determinant signs from 1/4 to onset in',len(cells),'closed cells')
 print('Right endpoints in millionths',*(b for a,b in cells))
