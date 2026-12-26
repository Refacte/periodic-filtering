from pathlib import Path
from finite93 import mag,lt,R
env={"__file__":"amplitude93.py","__name__":"test"}
source=Path("amplitude93.py").read_text()
exec(source.replace("return slopeJ.pad(S//10**15)","return locals()"),env)
v=env['proof']()
V=v['V']
for *_,e in v['base'][1:]:
    lt(mag(e),R(384,10**51))
for i,(a,b,c,f,_) in enumerate(v['box'][1:],1):
    lt(R(3096,1000),b-a-c)
    lt(b,R(13304,1000))
    lt(mag(a*V[i-1]+b*V[i]+c*V[i+1]+f),R(114,10**45))
print('PASS')
