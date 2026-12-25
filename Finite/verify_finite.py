"""Python 3.10+, standard library. Run with assertions enabled."""
import csv
import io
import json
import sys
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run without -O.')
base = Path(__file__).resolve().parent
def compare_csv(name, rows):
    s = io.StringIO()
    csv.writer(s, lineterminator='\n').writerows(rows)
    p = base/name
    if '--write' in sys.argv:
        p.write_bytes(s.getvalue().encode('ascii'))
    assert p.read_text(encoding='ascii') == s.getvalue()

bits = (0, 1)
pairs = tuple(product(bits, repeat=2))
points = list(product([1,-1],bits,range(4)))  # c,t,k
f = tuple(F(c if not t else [3,1,-3,-1][k]) for c,t,k in points)
coins = defaultdict(list)
for w in product([-1,1],repeat=4):
    coins[sum(w[:3])].append(w)
perm = []
for x in bits:
    perm.append(tuple(points.index((c,1-t,(x-k)%4)) for c,t,k in points))
for y in bits:
    perm.append(tuple(points.index((c,1-t,(k+(-1)**t*y)%4)) for c,t,k in points))
rows = [['id','u1','u2','u3','u4','c','k','t','f','partner_A0','partner_A1','partner_B0','partner_B1']]
for n,(c,t,k) in enumerate(points):
    rows.append([n,*coins[f[n]].pop(),c,k,t,f[n],*(r[n] for r in perm)])
assert not any(coins.values())
compare_csv('coins.csv',rows)
for r in perm:
    assert all(r[r[i]]==i!=r[i] for i in range(16))
for a,b in product(perm[:2],perm[2:]):
    assert all(a[b[i]]==b[a[i]] for i in range(16))

# Compute from prefix means. The alternative calculation uses involutions.
def split(r,v,i):
    return tuple((x+(-1)**i*v[r[k]])/2 for k,x in enumerate(v))
def sq(v):
    return sum(x*x for x in v)/48  # divided by K=3 and record count 16
def grid(library):
    table={}
    for x,y in pairs:
        a,b=library[x],library[y+2]
        q=tuple(sq(split(b,split(a,f,i),j)) for i,j in pairs)
        assert min(q)>=0 and sum(q)==1
        table[x,y]=q
    return table
tab=grid(perm)
expected=[(11,1,1,11),(10,2,2,10),(10,2,2,10),(3,9,9,3)]
for (x,y),m in zip(pairs,expected):
    q=tab[x,y]
    assert tuple(24*z for z in q)==m
    assert q[0]-q[1]-q[2]+q[3]==sum(f[i]*f[perm[x][perm[2+y][i]]] for i in range(16))/48
    print('four coins',x,y,'numerators over 24',m)
game=sum(q[2*i+j] for (x,y),q in tab.items() for i,j in pairs if i^j==x*y)/8
assert game==F(5,12) and 16*game-4==F(8,3)
print('CHSH',16*game-4,'audit',game)

# Process signed cards, aggregating all hidden decks before guessing.
cards,decks=json.loads((base/'cert.json').read_text('ascii'))
assert len(cards)==13 and len(decks)==5 and all(len(row)==len(cards) for row in decks)
assert max(len(a)+len(b) for a,b in cards)==2
def red(g,h):
    v=[]
    for i in g[::-1]+h:
        if v and v[-1]==i:
            v.pop()
        else:
            v.append(i)
    return ''.join(v)
den=sum(sum(map(abs,row))**2 for row in decks)
signs=Counter()
freq=Counter()
swaps=0
for row in decks:
    for (g,a),(k,b) in product(zip(cards,row),repeat=2):
        w=tuple(map(red,g,k))
        signs[w]+=a*b
        freq[w]+=abs(a*b)
        swaps+=abs(a*b)*len(g[1])*len(w[0])
assert sum(freq.values())==den
mean=F(swaps,den)
C=2*(1+4*mean)
assert mean<F(5,8) and C<7
weights=Counter()
for (a,b),u in freq.items():
    z=signs[a,b]
    for i,j in pairs:
        if max(len(a),len(b))>1:
            weights[0,0,i,j]+=u-abs(z)
        else:
            weights[int(a or 0),int(b or 0),i,j]+=u-z*(-1)**(i*bool(a)+j*bool(b))
total=sum(weights.values())
B=F(total,2*den)
assert len(weights)==16 and min(weights.values())>=0
assert B==F(5548372226430152,3208968744200269)
compare_csv('audit.csv',[['x','y','i','j','integer_weight']]+[[*k,v] for k,v in sorted(weights.items())])
def audit(table):
    return sum(v*table[x,y][2*i+j] for (x,y,i,j),v in weights.items())/total
def card_bias(table):
    t=0
    for (a,b),z in signs.items():
        if max(len(a),len(b))>1:
            t+=abs(z)
        else:
            q=table[int(a or 0),int(b or 0)]
            t+=z*sum(q[2*i+j]*(-1)**(i*bool(a)+j*bool(b)) for i,j in pairs)
    assert t/den==1-2*B*audit(table)
    return t/den
p=list(map(F,['9/20','2/11','2/11','9/20','22/125','37/700','15713484/100000000','22/125']))
aq={}
for x,y in pairs:
    a,b,c=p[x],p[2+y],p[4+2*x+y]
    aq[x,y]=(1-a-b+c,b-c,a-c,c)
    assert min(aq[x,y])>=0
bias=card_bias(aq)
assert bias==F(-158763037931407003824,317136364172917209765625)
eps=F(1,65536)
early=(1+7*eps)/(2*B)
late=audit(aq)
assert late-early>F(11388,10**8)
print('swaps',mean,float(mean),'C',float(C),'B',B)
print('W',(1+bias)/2,float((1+bias)/2),'early <=',float(early),'late',float(late),'gap >=',float(late-early))
N = sum(4**ell for ell in range(3))*4*2
rho = 2400000
a = 1/(2*B)
b = 7*a
single_gap = (late-a-b*b*N/(4*rho))/(1+rho)
assert N==168 and single_gap > F(304,10**13)
print('single score, early/late gap at least',float(single_gap))
with localcontext() as ctx:
    ctx.prec=55
    diff=(-bias-7*eps)/2
    raw=2*Decimal(100).ln()*(Decimal(diff.denominator)/Decimal(diff.numerator))**2
    assert 237562481<raw<237562482
    print('sufficient sample size',int(raw)+1)

# Compute both terms of H directly on the four-coin tables, with no
# identification of different paths except for the prescribed long correction.
def H(library):
    def h(card):
        a,b=card
        v=f
        for r in reversed([library[int(x)] for x in a]+[library[2+int(y)] for y in b]):
            v=tuple(v[i] for i in r)
        return v
    vals=list(map(h,cards))
    main=sum(sq([sum(n*u for n,u in zip(row,col)) for col in zip(*vals)]) for row in decks)/den
    correction=sum(abs(z)*sq([a-(1 if z>0 else -1)*b for a,b in zip(f,h(w))])
                   for w,z in signs.items() if z and max(map(len,w))>1)/(2*den)
    return main,correction
def leak(library,depth):
    def step(r,v):
        return tuple(split(r,v,i) for i in bits)
    def D(a,b,v):
        return sum(sq(split(a,u,1-i)) for i,t in enumerate(step(a,v)) for u in step(b,t))
    worst=F(0)
    for n in range(depth+1):
        for hist in product(library,repeat=n):
            leaves=[f]
            for r in hist:
                leaves=[z for v in leaves for z in step(r,v)]
            assert sum(map(sq,leaves))==1
            for a,b in product(library[:2],library[2:]):
                for r,s in [(a,b),(b,a)]:
                    worst=max(worst,sum(D(r,s,v) for v in leaves))
    return worst
assert leak(perm,2)==0
main,correction=H(perm)
assert main>0 and correction>0 and card_bias(tab)==main+correction
assert (main,correction)==(F(23992992023661761,221418843349818561),F(1233540718,221418843349818561))
print('exact squared terms',main,correction,'bias',card_bias(tab))
# Alter a pairing by swapping labels 0 and 9 on Bob's side only.
tau=list(range(16))
tau[0],tau[9]=tau[9],tau[0]
pert=perm[:3]+[tuple(tau[perm[3][tau[i]]] for i in range(16))]
bad=leak(pert,2)
err=abs(card_bias(grid(pert))-sum(H(pert)))
assert 0.00035512<float(err)<0.00035514 and bad==F(5,24) and err**2<=C*C*bad
print('altered pairing, worst squared leakage',bad,'absolute residual',float(err))
print('all finite checks passed')
