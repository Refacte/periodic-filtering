'''Adversarial tests of strengthened replay and finite hierarchy, in memory.
Run python -B -S guard94.py. Dependencies are the neighboring proof sources.'''
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
def rejected(path,old,new,name):
    src=Path(path).read_text()
    if src.count(old)!=1:raise ValueError(old)
    try:
        with redirect_stdout(StringIO()):
            exec(compile(src.replace(old,new),path,'exec'),{'__file__':path,'__name__':'__main__'})
    except ArithmeticError:
        print('PASS rejected',name)
        return
    raise ValueError('undetected',name)

rejected('replay94.py','1147480389338577334714376309349389898',
         '1147480389338577334714376309349389899','one last-place rate change')
rejected('orders94.py','F(9,10)*F(6,5)','F(99,100)*F(6,5)','tightened lower without slack')
rejected('orders94.py','poles=[z**j','poles=[(-z)**j','alternating root sign loss')
rejected('orders94.py','F(52,100)','F(51,100)','unsupported ratio for order 6')
rejected('critical94.py','i*(i-1)','i*i','missing linear curvature correction')
rejected('binary94.py','3*sum(comb','-3*sum(comb','wrong sign in the scaled equation')
