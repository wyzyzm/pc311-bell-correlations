"""用标准库核对任务分布、P*、卡片到任务的系数和 CHSH 例子。"""
from fractions import Fraction as F
from collections import Counter
from itertools import product

def require(test):
    if not test:
        raise ArithmeticError('核验失败')

# (Alice 输入, Bob 输入, 隐藏目标位, 权重)，None 表示不计入该侧回答
tasks=[(None,None,1,51),(None,0,1,20),(0,0,0,15),(0,1,0,15),
       (1,0,0,15),(1,1,1,15)]
P=tuple(tuple(F(t,16) for t in row) for row in
        [(1,3,0,12),(4,0,4,8),(1,3,0,12),(0,4,8,4)])

def score(box):
    num=F(0)
    for x,y,t,w in tasks:
        for index,p in enumerate(box[2*(x or 0)+(y or 0)]):
            a,b=divmod(index,2)
            num+=p*w*int(((a if x is not None else 0)^(b if y is not None else 0))==t)
    return num/sum(w for x,y,t,w in tasks)

def reduce_pair(s,t):
    word=[]
    for i in s[::-1]+t:
        if word and word[-1]==i:word.pop()
        else:word.append(i)
    return tuple(word)

def compile_game():
    net=Counter()
    for x in range(2):
        s=(-1)**x
        c=[((x,),(),-5),((),(0,),3),((),(1,),3*s),((x,),(0,),-2),((x,),(1,),2*s)]
        for (u,v,k),(p,q,j) in product(c,repeat=2):
            net[reduce_pair(u,p),reduce_pair(v,q)]+=k*j
    goal={((x,) if x!=None else (),(y,) if y!=None else ()):-2*(-1)**t*w
          for x,y,t,w in tasks}
    require({k:v for k,v in net.items() if v}==goal)
    return net

# Q(sqrt(2)) 的数用 (a,b) 表示 a+b*sqrt(2)，只需乘加。
def mul(u,v):
    a,b=u
    c,d=v
    return (a*c+2*b*d,a*d+b*c)

def add(*args):
    return tuple(map(sum,zip(*args)))

def chsh():
    cs=[(1,0),(0,F(1,2)),(0,0),(0,F(-1,2)),(-1,0),(0,F(-1,2)),(0,0),(0,F(1,2))]
    def f(i,j):return cs[(i-j)%8]
    def corr(x,y):
        return mul((F(1,64),0),add(*[mul(f(i,j),f(x-i,y-j))
                         for i,j in product(range(8),repeat=2)]))
    R=[corr(x,y) for x,y in product((0,2),(1,-1))]
    norm=mul((F(1,64),0),add(*[mul(f(i,j),f(i,j)) for i,j in product(range(8),repeat=2)]))
    require(R==[(0,F(1,4))]*3+[(0,F(-1,4))] and norm==(F(1,2),0))
    print('CHSH memory: norm^2 = 1/2, raw CHSH = sqrt(2), normalized = 2 sqrt(2)')

def main():
    require(all(sum(row)==1 and min(row)>=0 for row in P))
    for i in (0,1):
        require(sum(P[2*i][:2])==sum(P[2*i+1][:2]))
        require(sum(P[i][::2])==sum(P[i+2][::2]))
    local=[]
    for a0,a1,b0,b1 in product((0,1),repeat=4):
        box=[[F(int(j==2*a+b)) for j in range(4)] for a,b in product((a0,a1),(b0,b1))]
        local.append(score(box))
    require(max(local)==F(65,131))
    print('Local optimum (16 strategies):',max(local))
    p=score(P)
    require(p==F(525,1048))
    print('P* (direct evaluation):',p,'excess:',p-F(1,2))
    net=compile_game()
    require(sum(map(abs,net.values()))==262)
    require((p-F(1,2))*262==F(1,1800)*450)
    print('Deck reduction: total absolute weight = 262, original hit rate = 899/1800')
    # 非零的不可查询系数并入常数的独立小例。
    # (2I-A0+A1)^*(2I-A0+A1) = 6I - 4A0 + 4A1 - A0A1 - A1A0
    z=[((),2),((0,),-1),((1,),1)]
    c=Counter()
    for (u,k),(v,l) in product(z,repeat=2):
        c[reduce_pair(u,v)]+=k*l
    require(c=={():6,(0,):-4,(1,):4,(0,1):-1,(1,0):-1})
    require(sum(abs(w) for k,w in c.items() if len(k)>1)==2)
    print('Nonzero fallback check: constant increases from 6 to 8')
    chsh()
    print('PASS: local example checks only')
if __name__=='__main__':main()
