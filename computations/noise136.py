"""Admissible raw row forcing, auxiliary comparison problem only.
Run python -B noise136.py from the package root. No trajectory, optimizer
or substitution of one terminal for another. Analytic hypotheses in text.
"""
from pathlib import Path as P
import json
from fractions import Fraction as Q
from math import factorial
from flint import arb as B,ctx
from docket134 import sha,read,upper
from evidence133 import verify
assert __debug__
ctx.prec=200

# a_m = coeff[m]/10^6. Only this rounded witness is used.
coeff=(
    33797137,2104649789,67552913,2108464247,68607715,2101426098,66909946,2083085052,
    66076341,2070596558,65092538,2059769155,65244901,2038807068,62840450,2006408460,
    61393748,1982293624,60047939,1957995677,59941430,1924469249,57260751,1879649501,
    55449229,1845344363,53975764,1809584805,54142871,1765974417,51728950,1711548722,
    49872625,1669782369,48564724,1625530951,49334351,1574395965,47214847,1513114388,
    45474256,1466454192,44163007,1416044801,44808688,1359523450,42600766,1293637188,
    40516876,1243845541,38628346,1189385809,38564923,1129713359,36041814,1061452822,
    33462783,1010550304,31078013,954470550,30256482,894134740,27544547,826220584,
    25243436,776388152,22928097,721700789,22013160,663921845,19702557,599620258,
    17849349,554070445,15958676,504203963,15218042,452258404,13587834,395022747,
    12127690,356855664,10690283,315371104,10104199,272556920,8851183,225916788,
    7662285,197694897,6455759,167129509,5828886,135830613,4758751,102203929,
    3861783,85311574,2849308,67032566,2213907,48272103,1491112,28457599,
    1127777,21955399,582713,14898619,211255,7680000,
)
assert len(coeff)==110 and coeff[109]==7680000
l1=4*sum(map(abs,coeff))
assert l1<241000*10**6
# Factors 1-cos(8t), cos(2t)-cos(4pi/744) and the cosine sum.
# Direct Laurent coefficient at frequency -119.
signed_lead=-Q(coeff[-1],8*10**6)
assert signed_lead==Q("-.96")
lead=abs(signed_lead)
assert lead==Q('.96') and 489-119==370 and 489+119==608
pilots=set(range(0,744,93))|{1,743,371,373}
assert len(pilots)==12
assert all((8*i)%744==0 or (2*i)%744 in {2,742} for i in pilots)

r=P("circle134")
old=P("circle133")
assert sha(r/'runs.jsonl')=='8bd7e88b6c86da35d6ca37caaa45c330a1eb326773f5378d6dd92be5ed294738'
assert sha(old/'runs.jsonl')=='dc386cbc568a4c227c40824bc068257ce44fc4fe0007fe9a189866c8f9e04d87'
measured=read(r,489,2351)
older=verify(old,mutate=False)
assert min(v[0] for v in older.values()) > Q('1e-1450') > Q(241000,10**1625)
raw={}
for row in map(json.loads,(r/'runs.jsonl').read_text().splitlines()):
    i=row['i']
    data=(r/row['file']).read_bytes()
    lines=data.decode('ascii').splitlines()
    assert sha(r/row['file'])==row['sha']
    T,R,F=(upper(v,k,1600) for v,k in zip(lines[5:8],['terminal','ordinary','fold'],strict=True))
    assert 23900000000*R+11500000*T+4*F==measured[i][2]
    raw[i]=R*10**1625
assert set(raw)==set(range(245))
def ball(x):
    return B(x.numerator)/x.denominator
def val(i):
    t=B(2*i)/489
    a=sum(c*(j*t).cos_pi() for j,c in enumerate(coeff))/10**6
    return (1-(8*t).cos_pi())*((2*t).cos_pi()-(B(4)/744).cos_pi())*a
slack=[ball(raw[i])-abs(val(i)) for i in range(245)]
assert all(a>B('.00198') for a in slack)
print('max absolute coefficient sum',l1,'/ 1000000')
print('489 min slack in 1e-1625',min(slack).str(9),'429 raw cap and twelve exact zeros PASS')

# Section 707 recursion at mesh zero. The analytic inputs at the selected
# terminal and the inverse defect are hypotheses justified in the text.
a,h,total=B(78000),B('.016'),B(0)
for j in range(2450,21000):
    total+=a*(B('1.02')-B('.56')*h)
    g=1+B('1.474')/(j+32)-B('3e-9')-B('.003501')*h
    assert g>1
    h=(B('.722')/(j-32)+B('3e-9')+B('.02301')*h)/g
    assert 0<h<B('.001')
    a*=g
assert total>B('1.56261e10')
rho=Q(59,10**7)
scale=Q(977,1000*4096)/rho
assert 40<scale<42
assert 2*241000*42**608 <10**(1625-632)
assert 3*46800000000*(4+2*(21000-2450))<6*10**15
assert 3*6*15000000000*2<10**12
assert 2000*3*6*15000000000<10**15
assert Q(1,10**599)+Q('1.936e-240')+Q('1e-556')<Q('2e-240')
W=(2*B.pi()**2)**370/(factorial(369)*B('4503063780.4878928094','1e-8'))
ampl=W/ball(rho)**370
assert B('5.52694e1615')<ampl<B('1e1616')
lower=B('5.52694')*ball(lead)*B('1.56261')
assert lower>B('8.29') and lower*369*368/(226*227)>B('21.94')
alias=B('1e1616')*B('1e-599')/(40**370*(40**489-1))
assert alias<B('1e-359')
print('raw gain',total.str(11),'G lower',lower.str(11),'X lower',(lower*369*368/(226*227)).str(11))
print('additional G alias upper',alias.str(9))
print('PASS independent residual model about the unforced solution, no physical sign inference')
