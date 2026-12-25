from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
import json
p,q,t,d,h,j,k,l,o=map(F,['9/20','2/11','22/125','15713484/100000000','37/700','17/155','14361407/100000000','84261498/1000000000','21/158'])
b=F(4,53)
G=[
[1,p,q,q,p,t,d,h,t],
[p,p,j,t,h,t,k,h,l],
[q,j,q,d,t,k,d,l,t],
[q,t,d,q,j,t,d,l,k],
[p,h,t,j,p,l,k,h,t],
[t,t,k,t,l,t,k,l,o],
[d,k,d,d,k,k,d,b,k],
[h,h,l,l,h,l,b,h,l],
[t,l,t,k,t,o,k,l,t]]
def check():
    W=['','A','a','B','b','AB','aB','Ab','ab']
    C={}
    for i,u in enumerate(W):
        for z,v in enumerate(W):
            key=''
            for seq in ('Aa','Bb'):
                w=''
                for c in u[::-1]+v:
                    if c in seq and not w.endswith(c):w+=c
                key+=w
            assert G[i][z]==G[z][i]==C.setdefault(key,G[i][z])
    H=[[F(x) for x in row] for row in G]
    for i in range(9):
        assert H[i][i]>0
        print('pivot',float(H[i][i]))
        for a in range(i+1,9):
            s=H[a][i]/H[i][i]
            for c in range(i,9):H[a][c]-=s*H[i][c]
check()
A=[p,q];B=[q,p];P=[[t,h],[d,t]]
for x in range(2):
    for y in range(2):
        v=P[x][y]
        assert min(v,A[x]-v,B[y]-v,1-A[x]-B[y]+v)>=0
def red(a,b):
    while a and b and a[0]==b[0]:a,b=a[1:],b[1:]
    return a[::-1]+b
W,M=json.loads(Path(__file__).with_name('cert.json').read_text())
C=defaultdict(int)
for row in M:
    for (a,b1),i in zip(W,row):
        for (c,e),s in zip(W,row):C[red(a,c),red(b1,e)]+=i*s
D=sum(sum(map(abs,row))**2 for row in M)
total=F(0)
for (a,c),s in C.items():
    if max(len(a),len(c))>1:total+=abs(s)
    else:
        v=1-2*(A[int(a)] if a else 0)-2*(B[int(c)] if c else 0)+4*(P[int(a)][int(c)] if a and c else 0)
        total+=s*v
print('bias',total/D,float(total/D),'success',float((1+total/D)/2))
assert total<0

# Orthogonal projections in the rational Gram basis.
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def apply(M,x):return [dot(r,x) for r in M]
def unit(i):return [F(i==j) for j in range(9)]
def reflect(ids,v):
    basis=[]
    for i in ids:
        w=unit(i)
        for u in basis:
            c=dot(u,apply(G,w))/dot(u,apply(G,u))
            w=[a-c*b for a,b in zip(w,u)]
        basis.append(w)
    ans=v[:]
    for u in basis:
        c=2*dot(u,apply(G,v))/dot(u,apply(G,u))
        ans=[a-c*b for a,b in zip(ans,u)]
    return ans
ops=[[1,5,7],[2,6,8],[3,5,6],[4,7,8]]
def act(i,v):return reflect(ops[i],v)
def comm(i,j,v):
    return [a-b for a,b in zip(act(i,act(j,v)),act(j,act(i,v)))]
for i in range(2):
    for j in range(2):
        assert not any(comm(i,j+2,unit(0)))
        assert dot(unit(0),apply(G,act(i,act(j+2,unit(0)))))==1-2*A[i]-2*B[j]+4*P[i][j]
w=comm(0,2,act(1,unit(0)))
assert dot(w,apply(G,w))>0
print('squared discrepancy after A1',float(dot(w,apply(G,w))))
# Linear form in (1,A0,A1,B0,B1,P00,P01,P10,P11)
L=[0]*9
for (a,c),s in C.items():
    if max(len(a),len(c))>1:
        L[0]+=abs(s)
        continue
    L[0]+=s
    if a:L[1+int(a)]-=2*s
    if c:L[3+int(c)]-=2*s
    if a and c:L[5+2*int(a)+int(c)]+=4*s
assert dot(L,[1,*A,*B,*P[0],*P[1]])==total
white=dot(L,[1]+[F(1,2)]*4+[F(1,4)]*4)
print('L',L,'D',D,'noise',float(-total/(white-total)))
for i in range(16):
    a,b,c,e=[(i>>k)&1 for k in range(4)]
    assert dot(L,[1,a,b,c,e,a*c,a*e,b*c,b*e])>=0
for scale in range(1,10000):
    R=[round(F(s*scale,D)) for s in L]
    R[0]+= -(-sum(max(0,s*scale-r*D) for s,r in zip(L,R))//D)
    if dot(R,[1,*A,*B,*P[0],*P[1]])<0:break
print(scale,R,dot(R,[1,*A,*B,*P[0],*P[1]]))
assert R==[19,-18,311,311,-18,-267,117,-179,-267]
assert dot(R,[1,*A,*B,*P[0],*P[1]])==F(-69187493,1925000000)
