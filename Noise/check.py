"""Exact check of the four-channel example. Scale the output columns by sqrt(2)."""
from fractions import Fraction as Q
from pathlib import Path
import csv
v = [(Q(3,5),Q(4,5)), (Q(3,5),-Q(4,5)), (Q(1),Q(0)), (Q(0),Q(1))]
X = [[x,-x,y,-y] for x,y in v]
def cross(a,b):
    return 2*sum(x*y for x,y in zip(a,b))/len(a)
assert all(sum(a)==0 and cross(a,a)==1 for a in X)
R=[cross(a,b) for a in X[:2] for b in X[2:]]
assert R==[Q(3,5),Q(4,5),Q(3,5),-Q(4,5)]
for k in [0,1]:
    y=[5*a-3*b-4*(-1)**k*c for a,b,c in zip(X[k],X[2],X[3])]
    assert cross(y,y)==0
assert sum(-3*(-4)*(-1)**k for k in [0,1])==0
bias=(50-5*(3*R[0]+4*R[1]+3*R[2]-4*R[3]))/144
assert bias==0 and (1+bias)/2==Q(1,2)
assert min((1+t*r)/4 for r in R for t in [-1,1])==Q(1,20)
with Path(__file__).with_name("waves.csv").open(encoding="utf-8-sig") as f:
    rows=list(csv.reader(f))[1:]
assert [r[0] for r in rows]==['A0','A1','B0','B1']
assert [[Q(a) for a in r[1:]] for r in rows]==X
print("Four channels, four samples. Multiply CSV amplitudes by sqrt(2).")
print("AB correlations:",*(str(r) for r in R))
print("Unit mean squares. Both mixer outputs vanish. W = 1/2.")
print("Minimum cell probability = 1/20. PASS")
