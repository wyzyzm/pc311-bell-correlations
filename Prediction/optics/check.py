import numpy as np
from itertools import product
from collections import defaultdict
from random import Random
I=np.eye(2)
Z=np.diag([1.,-1.])
X=np.array([[0.,1.],[1.,0.]])
Y=np.array([[0.,-1j],[1j,0.]])
A=[Z,X,Y]
B=[Z,0.6*Z+0.8*X,Y]
e=((),())
phi=np.array([1,0,0,1])/np.sqrt(2)
def word(w):
    def local(m,l):
        r=I
        for x in l:r=r@m[x]
        return r
    return np.kron(local(A,w[0]),local(B,w[1]))
def relative(g,h):
    def reduce(a,b):
        r=list(a[::-1])
        for i in b:
            if r and r[-1]==i:r.pop()
            else:r.append(i)
        return tuple(r)
    return tuple(map(reduce,g,h))
def direct(w,v):
    # Born probabilities of measured outcomes, no word overlaps
    p=0
    for a,b in product([1,-1],repeat=2):
        def proj(l,m,t):return (I+t*(m[l[0]] if l else I))/2
        p+=a*b*np.linalg.norm(np.kron(proj(w[0],A,a),proj(w[1],B,b))@v)**2
    return p
def test(plan,v):
    C=defaultdict(float)
    port=0
    for weight,d in plan:
        # state immediately before and after Fourier recombination
        n=len(d)
        paths=np.array([t*word(g)@v for g,t in d])/np.sqrt(n)
        outputs=np.fft.fft(paths,axis=0,norm="ortho")
        assert abs(np.linalg.norm(outputs)**2-1)<1e-10
        port+=weight*np.linalg.norm(outputs[0])**2
        for (g,t),(h,u) in product(d,repeat=2):
            C[relative(g,h)]+=weight*t*u/n**2
    score=correction=T=0
    for w,c in C.items():
        if max(map(len,w))<=1:score+=c*direct(w,v)
        else:
            score+=abs(c)
            T+=abs(c)
            correction+=2*abs(c)*np.linalg.norm((v-np.sign(c)*word(w)@v)/2)**2
    assert abs(score-port-correction)<1e-10
    return np.array([port,correction,score,(1+score)/2,score/(1+2*T)])
d=[((((0,),()),1),(((),(0,)),-1),(((),(1,)),s)) for s in (-1,1)]
print("port correction score W normalized_port")
for t in [1,0,.5,.75]:
    print(t,test([(t,d[0]),(1-t,d[1])],phi))
assert np.allclose(test([(1,d[0])],phi),[1/9,4/45,1/5,3/5,9/65])
assert np.allclose(test([(.5,d[0]),(.5,d[1])],phi),[1/9,0,1/9,5/9,1/9])
r=Random(311)
def sample():
    return tuple(tuple(r.randrange(3) for _ in range(r.randrange(5))) for _ in range(2))
for _ in range(400):
    v=np.array([complex(r.random(),r.random()) for _ in range(4)])
    v/=np.linalg.norm(v)
    test([(p,[(sample(),r.choice([-1,1])) for i in range(r.randrange(1,9))]) for p in (.2,.3,.5)],v)
print("400 complex-state simulations passed")
def ry(t):
    c,s=np.cos(t/2),np.sin(t/2)
    return np.array([[c,-s],[s,c]])
H=(Z+X)/np.sqrt(2)
theta=np.arctan2(4,3)
assert np.allclose(ry(theta)@Z@ry(-theta),B[1])
prep=np.kron((I+Z)/2,H)+np.kron((I-Z)/2,I)
prep=prep@np.kron(ry(2*np.arcsin(1/np.sqrt(3))),I)
def circuit(u,ops):
    state=np.array([x*op@phi for x,op in zip(u[:,0],ops)])
    return np.linalg.norm(u.T@state,axis=1)**2
for t in (-1,1):
    prob=circuit(prep,[np.kron(Z,I),-np.kron(I,Z),t*np.kron(I,B[1]),np.eye(4)])
    assert np.allclose(prob,np.array([1,4,2,2])/9)
assert np.allclose(circuit(H,[np.eye(4),np.kron(I,Z@B[1])]),[.8,.2])
print("gate check passed")
A[0]=Z
for u in [X,-X]:
    B[:2]=[X,u]
    assert all(abs(direct(((0,),(i,)),phi))<1e-10 for i in (0,1))
    print("same Bell table",test([(1,d[0])],phi))
    assert np.isclose(test([(1,d[0])],phi)[2],5/9)

