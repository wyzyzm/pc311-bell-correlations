"""Checks independent of external modules. Use Python 3.10+ without -O."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, exp, fsum, log2, sqrt, prod
from pathlib import Path
import re, subprocess, sys

base = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError('Run with assertions enabled.')
def run(file):
    return subprocess.check_output([sys.executable, '-X', 'utf8', str(base / file)],cwd=base, text=True)
r0 = run('original/verify311.py')
assert r0.strip() == (base/'original/expected.txt').read_text(encoding='utf8').strip()
print(r0.strip())
r1 = run('evidence/verify.py')
assert '1199 [19, -18, 311, 311, -18, -267, 117, -179, -267]' in r1
print(r1.strip())
idx = tuple(product(range(2),repeat=2))
def matrix(p,q):
    g=defaultdict(lambda: [0,0,0])
    for i,j in product(range(4),repeat=2):
        z=g[p*i+q*j]
        w=comb(3,i)*comb(3,j)
        z[0]+=w
        z[1]+=w*(2*i-3)
        z[2]+=w*(2*j-3)
    return tuple(sum(F(z[i+1]*z[j+1],192*z[0]) for z in g.values()) for i,j in idx)
def reflect(C):
    return [2*a-int(i==j) for (i,j),a in zip(idx,C)]
C=[matrix(1,0),matrix(1,1)]
D=[matrix(2,1),matrix(2,-1)]
assert C[0]==(1,0,0,0) and C[1]==(F(1,2),)*4
assert D[0]==(F(129,160),F(31,80),F(31,80),F(9,40))
assert D[1]==tuple(x*(-1)**(i+j) for x,(i,j) in zip(D[0],idx))
def corr(A,B):
    a,b,c,d=[x*y for x,y in zip(reflect(A),reflect(B))]
    return ((2*a+d)/3,(b+c)/3)
es=[corr(C[x],D[y]) for x,y in idx]
s0,s1=[sum((-1)**(x*y)*es[2*x+y][i] for x,y in idx) for i in (0,1)]
assert (s0,s1)==(F(71,60),F(62,60))
S=s0+s1*sqrt(2)
print('six pairs CHSH, exact coefficients of 1 and sqrt(2)',s0,s1,'value',S)
# Independent route. Form the joint count law from the 4096 raw outcomes,
# then compute the four conditional mutual informations via entropies.
def countlaw(theta):
    joint=defaultdict(float)
    for u in product((-1,1),repeat=6):
        for v in product((-1,1),repeat=6):
            ct=lambda a: (a[:3].count(1),a[3:].count(1))
            joint[ct(u),ct(v)]+=prod((1+theta*a*b/sqrt(1+i//3))/4 for i,(a,b) in enumerate(zip(u,v)))
    assert abs(fsum(joint.values())-1)<1e-12
    return joint
def mutual(joint,A,B):
    a,b,c=defaultdict(float),defaultdict(float),defaultdict(float)
    for (u,v),w in joint.items():
        a[A(u)]+=w
        b[B(v)]+=w
        c[A(u),B(v)]+=w
    return fsum(p*log2(p/(a[i]*b[j])) for (i,j),p in c.items())
def shares(theta):
    law=countlaw(theta)
    full=lambda t:t
    total=mutual(law,full,full)
    values=[]
    for x,y in idx:
        f=lambda t:t[0]+x*t[1]
        g=lambda t:2*t[0]+(-1)**y*t[1]
        i,j,k=[mutual(law,a,b)/total for a,b in [(f,g),(f,full),(full,g)]]
        cells=[i,j-i,k-i,1-j-k+i]
        assert min(cells)>-1e-8 and abs(sum(cells)-1)<1e-10
        values.append(1-2*(j+k-2*i))
    return sum(values[:3])-values[3]
for t in [0.2,0.05,0.01,0.002]:
    st=shares(t)
    print('raw outcomes theta',t,'CHSH',st,'abs error',abs(st-S))
    assert abs(st-S)<2*t*t
assert abs(st-S)<5e-6

# Re-read the actual manuscript's single-cell test, and identify all nine
# coefficients of the Bell functional, including the constant.
rows=re.findall(r'^\| ([01]{2}) \| (.*?) \|$',(base/'report.md').read_text(encoding='utf8'), re.M)
assert len(rows)==4
weights={tuple(map(int,xy)):list(map(int,v.split(' | '))) for xy,v in rows}
assert sum(map(sum,weights.values()))==2380
def reward(t):
    ans=0
    for x,y in idx:
        a,b,p=t[1+x],t[3+y],t[5+2*x+y]
        ans+=sum(c*w for c,w in zip([t[0]-a-b+p,b-p,a-p,p],weights[x,y]))
    return 758*t[0]-ans
assert [reward([int(i==j) for i in range(9)]) for j in range(9)] == [19,-18,311,311,-18,-267,117,-179,-267]
point=list(map(F,['1','9/20','2/11','2/11','9/20','22/125','37/700','15713484/100000000','22/125']))
gap=-reward(point)/2380
assert gap==F(69187493,4581500000000)
print('single cell bound',F(758,2380),'excess',gap,float(gap))

# Enumerate all ordered pairs including repetitions and hard words.
d0=['A0']*5+['B0']*3+['B1']*4
def bias(E):
    ans=defaultdict(int)
    for a in range(2):
        deck=[(w.replace('A0','A'+str(a)),(-1 if w.startswith('B') else 1)*(-1 if a and w=='B1' else 1)) for w in d0]
        for (g,s),(h,t) in product(deck,repeat=2):
            k=() if g==h else ((g,h) if g[0]==h[0] else tuple(sorted((g,h))))
            ans[k]+=s*t
    assert ans['B0','B1']==ans['B1','B0']==0
    return F(ans[()]+sum(ans['A'+str(x),'B'+str(y)]*E[2*x+y] for x,y in idx),288)
E=list(map(F,['3/5','4/5','3/5','-4/5']))
assert min((1+sign*e)/4 for sign in [-1,1] for e in E)==F(1,20)
assert (bias(E),bias([0]*4),bias([1,1,1,-1]))==(0,F(25,72),F(-5,36))
for t in [F(i,64) for i in range(65)]:
    assert bias([(1-t)*e for e in E])==F(25,72)*t
assert 11*exp(1/8)<16
print('dark detector P0, noise, PR',bias(E),bias([0]*4),bias([1,1,1,-1]))
# Check coefficient sorting of the fixed source via exact squared values.
for n in [1,3,4,9,17,40,64,99]:
    for d in range(1,n+1):
        l=n//d
        w=sorted([F(2*i,d*(d+1)*j) for i in range(1,d+1) for j in range(1,l+1)],reverse=True)
        assert all(x*(r+1)<=1 for r,x in enumerate(w))
# I.i.d. pairs, no coins discarded. Bob uses group sizes 1,2,3.
# Alice takes the first of each and pools the remaining three.
ga=((0,),(1,),(3,),(2,4,5))
gb=((0,),(1,2),(3,4,5))
def sums(u, groups):
    return tuple(sum(u[i] for i in group) for group in groups)
scores=defaultdict(int)
cnt=defaultdict(int)
for a,b in product(product((-1,1),repeat=6),repeat=2):
    key=sums(a,ga),sums(b,gb)
    cnt[key]+=1
    scores[key]+=sum(i*j for i,j in zip(a,b))
for (a,b),value in scores.items():
    predicted=sum(F(a[i]*b[j]*len(set(u)&set(v)),len(u)*len(v)) for i,u in enumerate(ga) for j,v in enumerate(gb))
    assert predicted==F(value,cnt[a,b])
v=sum(F(value**2,cnt[k]*4096) for k,value in scores.items())
assert v==F(11,6)+F(11,18)
print('iid grouping: 4096 microstates, count pairs',len(cnt),'variance',v)
print('all checks passed')
