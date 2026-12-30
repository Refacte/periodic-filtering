"""All unit-period data. Rates, weights, phases and widths are exact rationals."""
from fractions import Fraction as F

GRIDS = {'U': [F(0)], 'P': [F(0), F(1,20), F(2,5)]}
BANKS = {'V':[F(1,16),F(1,8)],'C': [F(1,8), F(1,4)], 'S':[F(1,8), F(1)]}
WIDTHS = {'Z': F(0), 'N': F(1,160), 'H': F(1,16)}
CASES = ['UCZ','UVZ','USN', 'PCZ', 'PCN', 'PCH', 'PSN']
BUDGETS = [16, 32, 64]
def budgets(a):
    return BUDGETS+[128,256] if len(a)==1 else BUDGETS

REF = 160
STOP = 512

def settings(name):
    assert name in CASES
    a, b, d = name
    return GRIDS[a], BANKS[b], WIDTHS[d]

