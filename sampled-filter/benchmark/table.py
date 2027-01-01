from pathlib import Path as P
if not __debug__: raise RuntimeError("Assertions required")
import re,csv
from fractions import Fraction as F
r=P(__file__).resolve().parent
d={(t['case'],t['rule']):t for t in csv.DictReader((r/'certified.csv').read_text().splitlines())}
a=(r.parent/'paper'/'experiments.tex').read_text(encoding='utf8')
rows=[l for l in a.splitlines() if l.startswith(('U &','P &'))]
assert len(rows)==9
n=0
for l in rows:
 t=[s.strip().replace('$','') for s in l.split('&')]
 name=t[0]+{'1/8,1/4':'C','1/16,1/8':'V','1/8,1':'S'}[t[1]]+{'0':'Z','1/160':'N','1/16':'H'}[t[2]]
 for rule,s in zip(['D','O','C'],t[4:]):
  if s.startswith('---'):assert name[0]=='P' and rule=='C';continue
  g=re.match(r'\[([.\d]+),([.\d]+)\]10\^\{(-\d+)\}',s)
  assert g
  lo,hi=[F(v)*F(10)**int(g[3]) for v in g.groups()[:2]]
  z=d[name,rule+t[3]]
  assert lo<=F(z['excess_lo'])<=F(z['excess_hi'])<=hi,(name,rule,z)
  n+=1
print('Checked cells',n)


assert n==23
def rows_of(name):
 return list(csv.DictReader((r/name).read_text().splitlines()))
a={(t['case'],t['rule']):t for t in rows_of('hardware.csv')}
for m,b,k,v in [('D',64,195,193),('O',64,46,44),('C',32,27,25)]:
 t=a['UCZ',m+str(b)]
 assert int(t['mults'])==k and int(t['input_samples'])+int(t['delayed_scalars'])==v
 assert F(d['UCZ',m+str(b)]['excess_hi'])<F(1,10000)
 assert all(F(d['UCZ',m+str(j)]['excess_lo'])>F(1,10000) for j in (16,32,64,128,256) if j<b)
w={(t['case'],t['rule']):F(t['absolute_excess_upper']) for t in rows_of('prefix.csv')}
assert len(w)==15 and max(w.values())<F('1.001e-10')
assert w['UCZ','C64']<=F('4.313e-11')<F('1.234e-9')*F(d['UCZ','C64']['R_lo'])
print('PASS matched accuracy and finite prefix bounds')
