"""独立枚举每个有序抽签对，使用 Python 3.10+ 标准库的精确分数。"""
from fractions import Fraction as F
from collections import defaultdict, Counter
from itertools import product

# Pompili & Weilenmann, arXiv:2610.06604v2, Eq. (4) / (S85).
# 行 xy = 00,01,10,11；列 ab = 00,01,10,11。
P = tuple(tuple(F(v,16) for v in row) for row in
          ((1,3,0,12),(4,0,4,8),(1,3,0,12),(0,4,8,4)))

def check(ok):
    if not ok:
        raise ArithmeticError('验证失败')

def deck(x,m,b,d):
    sign=(-1)**x
    data=[((x,),(),-m),((),(0,),b),((),(1,),sign*b),
          ((x,),(0,),-d),((x,),(1,),sign*d)]
    return [(u,v,int(n<0)) for u,v,n in data for _ in range(abs(n))]

def reduce_pair(u,v):
    word=[]
    for i in u[::-1]+v:
        if word and word[-1]==i: word.pop()
        else: word.append(i)
    return tuple(word)

def evaluate(box,m,b,d,verbose=False):
    for row in box:
        check(sum(row)==1 and min(row)>=0)
    for i in range(2):
        check(sum(box[2*i][:2])==sum(box[2*i+1][:2]))
        check(sum(box[i][::2])==sum(box[2+i][::2]))
    total=0
    direct=F(0)
    calls=0
    hidden=defaultdict(lambda:[0,0])
    counts=Counter()
    for x in range(2):
        cards=deck(x,m,b,d)
        for (u,v,s),(w,z,t) in product(cards,repeat=2):
            total+=1
            r=reduce_pair(u,w)
            q=reduce_pair(v,z)
            target=s^t
            if len(r)>1 or len(q)>1:
                hidden[r,q][target]+=1
                continue
            counts[r,q]+=(-1)**target
            calls+=int(bool(r or q))
            ix=r[0] if r else 0
            iy=q[0] if q else 0
            for ab,prob in enumerate(box[2*ix+iy]):
                a,bval=divmod(ab,2)
                guess=(a if r else 0)^(bval if q else 0)
                if guess==target: direct+=prob
    # 猜测者只看化简后指令，故在两副牌合并后才逐项选最有利的答案。
    check(all(i==j for i,j in hidden.values()))
    hard=sum(max(pair) for pair in hidden.values())
    result=(direct+hard)/total
    if verbose:
        print('ordered pairs:',total,'direct successes (weighted):',direct,
              'fallback successes:',hard,'calls:',calls)
        print('unqueryable counts (target=0, target=1):',dict(hidden))
        print('signed counts:',dict(counts))
        print('success:',result,'advantage over 1/2:',result-F(1,2))
    return result

def functional(box,m,b,d):
    E=[r[0]-r[1]-r[2]+r[3] for r in box]
    S=sum(E[:3])-E[3]
    B=2*sum(box[0][::2])-1
    bias=(m*m+2*(b*b+d*d)-m*b*S+2*m*d*B)/(m+2*b+2*d)**2
    return (1+bias)/2

def main():
    for m,b,d,expected in [(5,3,2,F(899,1800)),(7,4,3,F(587,1176)),(16,9,7,F(575,1152))]:
        print('m,b,d =',m,b,d)
        check(evaluate(P,m,b,d,True)==functional(P,m,b,d)==expected)
    white=tuple((F(1,4),)*4 for _ in range(4))
    noisy=tuple(tuple((129*p+q)/130 for p,q in zip(row,w)) for row,w in zip(P,white))
    check(evaluate(noisy,16,9,7)==F(1,2))
    print('white noise threshold (16,9,7): 129/130 PASS')
    for bits in product(range(2),repeat=4):
        local=tuple(tuple(F(int(ab==2*bits[x]+bits[2+y])) for ab in range(4))
                    for x,y in product(range(2),repeat=2))
        check(evaluate(local,5,3,2)==functional(local,5,3,2)>=F(1,2))
    print('16 local deterministic boxes PASS')
    for h in (F(1,16),F(1,6),F(1,4),F(1,3),F(1,2)):
        a=F(1,2)
        box=((h,a-h,0,1-a),(a,0,0,1-a),(h,a-h,0,1-a),(0,a,a,0))
        n=h.denominator
        k=h.numerator
        check(evaluate(box,2*n,n+2*k,n-2*k)==F(1,2)-2*h*h/9)
    print('5 four-zero examples PASS')

if __name__=='__main__':main()
