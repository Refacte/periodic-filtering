from pathlib import Path
from io import StringIO
from contextlib import redirect_stdout
mutations=[
 ("amplitude93.py","V=[R(0)]*(B+1)+[dq]*3","V=[R(0)]*(B+4)"),
 ("amplitude93.py","X=[R(0)]+[y.pad","Y[183]+=R(1,10**48)\n    X=[R(0)]+[y.pad"),
 ("amplitude93.py","for i,(aa,bb,cc,rhs,_) in enumerate","V[100]+=R(1,10**43)\n    for i,(aa,bb,cc,rhs,_) in enumerate"),
 ("amplitude93.py","dy=V[J].pad(S//10**43)-dq","dy=V[J].pad(S//10**43)"),
 ("amplitude93.py","dA=A*(-2/L-l-L*dl+(r*l","dA=A*(-2/L-l-L*dl+(-r*l"),
 ("amplitude93.py","return slopeJ.pad(S//10**15)","return slopeJ.pad(2*S//10**15)"),
 ("jet93.py","k,j=divmod(i,K);w=theta[j];n=Z+k","k,j=divmod(i,K);w=theta[j];n=Z"),
 ("jet93.py","(n-2)*d**3/6","(n-2)*d**3/3"),
 ("jet93.py","A.b*shift**2","2*A.b*shift**2"),
 ("jet93.py","v)*u*v/(r-u*v)","u+v)*u*v/(r-u*v)"),
 ("jet93.py","1+11*q+11*q*q+q**3","1+11*q+10*q*q+q**3"),
 ("jet93.py","F+beta*mixed(alpha,alpha2)","F-beta*mixed(alpha,alpha2)")]
for i,(path,f,g) in enumerate(mutations,1):
    src=Path(path).read_text()
    if src.count(f)!=1: raise ValueError(i)
    try:
        with redirect_stdout(StringIO()):
            exec(compile(src.replace(f,g),path,'exec'),{'__file__':path,'__name__':'__main__'})
    except ArithmeticError: print(i,'rejected')
    else: print(i,'UNDETECTED')
