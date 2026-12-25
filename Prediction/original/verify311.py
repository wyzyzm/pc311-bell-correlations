"""只需 Python 3.10+。有限算术复核，不替代一般定理的证明。"""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product


def check(ok, *args):
    if not ok:
        raise ArithmeticError(args)

# PC-311。用三元组(输入名,掩码,答案位)代表单指令卡。
def evaluate(p,q,distribution):
    cards=[[('A0',1,0)]*p+[('B0',1,1)]*q+[('B1',1,1)]*q,
           [('A1',1,0)]*p+[('B0',1,1)]*q+[('B1',1,0)]*q]
    correct=F(0)
    unknown=defaultdict(lambda:[0,0])
    calls=0
    size=2*(p+2*q)**2
    for deck in cards:
        for (x,u,b),(y,v,c) in product(deck,repeat=2):
            bit=b^c
            if x==y:
                check(u==v)
                correct+=int(bit==0)
            elif x[0]==y[0]:
                unknown[(x,y)][bit]+=1
            else:
                a,bname=sorted([x,y])
                calls+=1
                for outA,outB,prob in distribution(int(a[1]),int(bname[1])):
                    correct+=prob*int((outA^outB)==bit)
    check(all(a==b for a,b in unknown.values()),unknown)
    correct+=sum(max(pair) for pair in unknown.values())
    return correct/size,F(calls,size)

def test311():
    for m in [2,3]:
        def box(x,y):
            for a in range(m):
                b=(x*y-a)%m
                yield int(a==0),int(b==0),F(1,m)
        for p,q in [(1,1),(3,2),(7,5),(17,12)]:
            prob,alpha=evaluate(p,q,box)
            S=2+F(4,m)
            check(2*prob-1==(p*p+2*q*q-p*q*S)/(p+2*q)**2)
            if p==q==1:
                check(prob=={2:F(4,9),3:F(13,27)}[m])
                print('PC-311',m,'outcomes, success',prob,'queries',alpha,'distance >=',(F(1,2)-prob)/alpha)
    for a0,a1,b0,b1 in product([0,1],repeat=4):
        def local(x,y):
            return [((a0,a1)[x],(b0,b1)[y],F(1))]
        for p,q in [(1,1),(3,2),(7,5)]:
            check(evaluate(p,q,local)[0]>=F(1,2))
    print('PC-311 deterministic local strategies: 16 x 3 PASS')

if __name__ == '__main__':
    test311()
