"""Finite checks for PC-311. Python 3.10+, no packages required."""
from fractions import Fraction as F
from itertools import product, permutations
from collections import defaultdict
from math import sqrt

def check(ok):
    if not ok:
        raise ValueError('check failed')

rows = [(1,3,0,12),(4,0,4,8),(1,3,0,12),(0,4,8,4)]
P = [[F(v,16) for v in row] for row in rows]
W = [(9,14,0,23),(9,0,0,9),(9,0,0,9),(0,9,9,0)]
pairs = list(product(range(2), repeat=2))

def routing():
    check(sum(map(sum,W))==100)
    check(all(sum(row)==1 and min(row)>=0 for row in P))
    for i in range(2):
        check(sum(P[i][::2])==sum(P[i+2][::2]))
        check(sum(P[2*i][:2])==sum(P[2*i+1][:2]))
    def score(box):
        return sum(W[i][j]*box[i][j] for i,j in product(range(4),repeat=2))/100
    strategies=[]
    for a0,a1,b0,b1 in product(range(2),repeat=4):
        strategies.append([[F(j==2*a+b) for j in range(4)]
                           for a,b in product((a0,a1),(b0,b1))])
    for box in [P]+strategies:
        S=sum((-1)**(x*y+a+b)*box[2*x+y][2*a+b]
              for x,y in pairs for a,b in pairs)
        beta=sum((-1)**b*box[0][2*a+b] for a,b in pairs)
        check(score(box)==(50+9*S-14*beta)/200)
    check(score(P)==F(33,80))
    check(max(map(score,strategies))==F(41,100))
    print('16 direct local routes: max = 41/100. P* route =',score(P))
    print('Unassisted supremum ~ %.10f. Demonstrated excess ~ %.10f' %
          ((50+4*sqrt(65))/200, (65-8*sqrt(65))/400))
    check(129**2 > 16**2*65)
    # CHSH, fixed product signal
    check(max(sum(int(a[x]^b[y]==x*y) for x,y in pairs)
              for a in pairs for b in pairs)==3)
    print('CHSH fixed product signal: unassisted 3/8; quantum route (2+sqrt(2))/8')

# Coefficients a+b*sqrt(65), exact arithmetic. Cross-party letters commute.
def times(z,w):
    a,b=z
    c,d=w
    return a*c+65*b*d,a*d+b*c

def reduce_word(x,y):
    out=list(x)
    for t in y:
        if out and out[-1]==t:
            out.pop()
        else:
            out.append(t)
    return tuple(out)

def squares():
    total=defaultdict(lambda:[0,0])
    for x in range(2):
        s=(-1)**x
        terms=[((x,),(),(0,-2)),((),(0,),(9,0)),((),(1,),(9*s,0)),
               ((x,),(0,),(-7,0)),((x,),(1,),(7*s,0))]
        for (u,v,z),(i,j,w) in product(terms,repeat=2):
            v0=total[reduce_word(u,i),reduce_word(v,j)]
            a,b=times(z,w)
            v0[0]+=a
            v0[1]+=b
    target={((),()):[1040,0],((),(0,)):[0,56]}
    for x,y in pairs:
        target[(x,),(y,)]=[0,-36*(-1)**(x*y)]
    check({k:v for k,v in total.items() if any(v)}==target)
    # XZ=ZX=0 in expectation; ZZ=1, XX=4/sqrt(65).
    check(7**2+4**2==65 and 65+4**2==9**2)
    # Calculate S*sqrt(65) and beta*sqrt(65).
    s_scaled=sum(F((-1)**(x*y)*(65 if y==0 else (-1)**x*16),9)
                 for x,y in pairs)
    check(s_scaled==18 and 9*s_scaled+14*7==4*65)
    print('SOS identity and saturation coefficients PASS. Gap > 1/800 exactly.')

def retention(observations):
    cells=defaultdict(list)
    for z,f in observations:
        cells[z].append(f)
    return sum(F(sum(a)**2,len(a)) for a in cells.values())/len(observations)

def coding():
    # Input is two bits on either side. Exact direct conditional expectations
    # versus Fourier support rule for all 24^2 encoders, 16 erasure masks.
    F0=[(-1)**(r[0]+s[0])+2*(-1)**(r[1]+s[0]+s[1])
         +3*(-1)**(r[0]+r[1]+s[1]) for r in pairs for s in pairs]
    check(sum(v*v for v in F0)==16*14)
    check(all(sum(F0[i::4])==sum(F0[4*i:4*i+4])==0 for i in range(4)))
    n=0
    for a,b in product(permutations(range(4)),repeat=2):
        words=[4*i+j for i in a for j in b]
        coeff=[sum((-1)**((w&k).bit_count())*f
                   for w,f in zip(words,F0)) for k in range(16)]
        check(sum(t*t for t in coeff)==14*256)
        for mask in range(16):
            val=retention([(w&mask,f) for w,f in zip(words,F0)])
            check(val==F(sum(t*t for k,t in enumerate(coeff) if k&mask==k),256))
            n+=1
    print(n,'encoder/erasure combinations PASS')
    obs=[((mode,a if mode else c,b if mode else d),(-1)**(a+b))
          for mode,a,b,c,d in product(range(2),repeat=5)]
    check(retention(obs)==F(1,2))
    check(retention([(z[1:],f) for z,f in obs])==F(1,4))
    print('Recorded vs hidden mode = 1/2 vs 1/4 PASS')

def harmonic():
    count=0
    for n in [4,8,16,32,64,128]:
        H=sum(F(1,i) for i in range(1,n+1))
        for mass in [(1,1),(1,2,3),(1,4,9,16),(3,17)]:
            sq=sorted((F(u,sum(mass)*i)/H for u in mass for i in range(1,n+1)),
                      reverse=True)
            check(sum(sq)==1 and all(sq[i-1]<=F(1,i)/H for i in range(1,n+1)))
            check(sum(sq[:n])>=sum(F(1,i) for i in range(1,n//len(mass)+1))/H)
            count+=1
    print(count,'harmonic sorting examples PASS')

if __name__=='__main__':
    routing()
    squares()
    coding()
    harmonic()
    print('PASS finite checks only')
