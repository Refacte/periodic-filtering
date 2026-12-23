'''Optional regeneration of saved examples for the independent rational checker.
A floating LP proposes the old filters. Only verify84.py accepts the data.'''
import json
from pathlib import Path
from overlap82 import design
from assembled84 import canonical,check,F,parse
from types import SimpleNamespace
def saveCase(name,a,D,bank,k,J,depth):
    rule,ws=design(a,D,bank,k=k,J=J,precision=165,depth=depth)
    v=ws[-1];states=list(zip(v.z,v.u))
    states.append(states[0])
    data=[a,D,bank,rule.now,rule.sections,states,rule.radius.l,rule.radius.r]
    path=Path('cases84',name+'.json')
    path.parent.mkdir(exist_ok=True)
    path.write_text(json.dumps(data,default=str,separators=(',',':'))+'\n',encoding='utf8')
    print(name,float(rule.radius.r/rule.radius.l-1),flush=True)
if __name__=='__main__':
    for k in (3,6,12,24):saveCase('integer'+str(k),[0],0,[(1,'1e-6')],k,8*k,8)
    saveCase('split',[0,'3/16','15/16'],'1/8',[(1,'1e-6')],12,32,7)
    saveCase('bank',[0,'1/65536'],1,[('2/3','1e-6'),('1/3','1/256')],4,32,7)
