"""Checks for Fox-Ranks.tex, using Python 3.9+ and no packages.
Uses the (2,3,5) presentation to test general perfect-group identities.
Does not build the infinite group or the associated matroid.
"""
from fractions import Fraction
from itertools import product
from random import Random

if not __debug__:
    raise RuntimeError("Enable assertions")
rng=Random(250710709)
rels=((1,1),(2,2,2),(1,2)*5,(-2,-1)*5)
length=sum(map(len,rels))
squares=sum(len(r)**2 for r in rels)
def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]
def zero(n,m=None):
    return [[0]*(n if m is None else m) for _ in range(n)]
def red(x,p):
    if p and type(x) is Fraction:
        return (x.numerator*pow(x.denominator,-1,p))%p
    return x%p if p else x
def add(x,y,p,c=1):
    return [[red(a+c*b,p) for a,b in zip(r,s)] for r,s in zip(x,y)]
def mul(x,y,p):
    assert len(x[0])==len(y)
    z=zero(len(x),len(y[0]))
    for u,r in zip(z,x):
        for a,s in zip(r,y):
            if a:
                for j,b in enumerate(s):
                    if b: u[j]+=a*b
    if p: z=[[red(x,p) for x in r] for r in z]
    return z
def cat(*xs):
    return [sum(rows,[]) for rows in zip(*xs)]
def gauss(x,p,inverse=False):
    n=len(x)
    if inverse:
        assert len(x[0])==n
        z=cat(x,eye(n))
    else:
        z=[r[:] for r in x]
    k=0
    for j in range(len(x[0])):
        if k==n: break
        r=next((r for r in range(k,n) if z[r][j]),None)
        if r is None: continue
        z[k],z[r]=z[r],z[k]
        t=pow(z[k][j],-1,p) if p else Fraction(1,z[k][j])
        z[k]=[red(a*t,p) for a in z[k]]
        for i in range(n) if inverse else range(k+1,n):
            a=z[i][j]
            if i!=k and a:
                z[i]=[red(x-a*y,p) for x,y in zip(z[i],z[k])]
        k+=1
    if not inverse: return k
    assert k==n
    return [r[n:] for r in z]
def rk(x,p): return gauss(x,p)
def inv(x,p): return gauss(x,p,True)
def invertible(n,p):
    while True:
        x=[[rng.randrange(p) for _ in range(n)] for _ in range(n)]
        if rk(x,p)==n: return x

def values(A,p):
    n=len(A[0]);I=eye(n)
    X=cat(*(add(a,I,p,-1) for a in A))
    letters={i+1:a for i,a in enumerate(A)}
    letters.update({-i-1:inv(a,p) for i,a in enumerate(A)})
    residual=[]
    rows=[[] for _ in A]
    for w in rels:
        f=[zero(n) for _ in A]
        suffix=I
        for i in reversed(w):
            if i>0:
                f[i-1]=add(f[i-1],suffix,p)
            suffix=mul(letters[i],suffix,p)
            if i<0:
                f[-i-1]=add(f[-i-1],suffix,p,-1)
        # Independent left-to-right product.
        v=I
        for i in w: v=mul(v,letters[i],p)
        assert suffix==v
        residual.append(add(v,I,p,-1))
        for i,M in enumerate(f): rows[i].append(M)
    F=sum((cat(*r) for r in rows),[])
    assert mul(X,F,p)==cat(*residual)
    a=sum(rk(R,p) for R in residual)
    z=len(F)-rk(F,p);mu=rk(X,p)
    assert mu-a<=z<=len(A)*mu
    return a,z,mu

def allinv(n,p):
    for data in product(range(p),repeat=n*n):
        x=[list(data[i:i+n]) for i in range(0,n*n,n)]
        if rk(x,p)==n: yield x

for n,p in [(2,2),(2,3),(3,2)]:
    mats=list(allinv(n,p))
    counts=[0,0,0]
    for pair in product(mats,repeat=2):
        a,z,u=values(pair,p)
        counts[0]+=1;counts[1]+=int(a==0 and u>0);counts[2]+=int(z>0)
    print("n",n,"p",p,"tuples, nontrivial exact, positive cokernel",*counts)

def extend(x,y,p):
    n=len(x);k=len(y)
    return [r+[rng.randrange(p) for _ in range(k)] for r in x]+[[0]*n+r for r in y]
for i in range(120):
    p=[2,3,5][i%3]
    X=[invertible(2,p) for _ in range(2)]
    Y=[invertible(3,p) for _ in range(2)]
    T=[extend(x,y,p) for x,y in zip(X,Y)]
    a,z,u=values(T,p)
    l=values(X,p);r=values(Y,p)
    assert a>=l[0]+r[0] and z<=l[1]+r[1]
    U=T[0];V=T[1];changed=[V,U]
    b,t,_=values(changed,p)
    cost=rk(add(U,V,p,-1),p)
    assert abs(a-b)<=cost*length and abs(z-t)<=cost*squares
for n in range(2,12):
    u=eye(n)
    for i in range(n-1): u[i][i+1]=1
    a,z,mu=values([u,eye(n)],2)
    assert z==0 and mu==n-1 and a>=mu
print("120 extension and perturbation tests, 10 unitriangular depths")

def permblock(perm,k,p):
    n=len(perm)
    x=zero(n*k)
    for j,i in enumerate(perm):
        block=invertible(k,p) if k>1 else [[1]]
        for r,row in enumerate(block):
            x[i*k+r][j*k:(j+1)*k]=row
    return x
for i in range(60):
    n=2+i%4;k=2;p=[2,3,5][i%3]
    perms=[list(range(1,n))+[0],rng.sample(range(n),n)]
    a,z,u=values([permblock(g,k,p) for g in perms],p)
    b,t,v=values([permblock(g,1,2) for g in perms],2)
    assert v==n-1 and k*b<=a
print("60 permuted-block tests in three characteristics")

def unipotent(n,p):
    x=eye(n)
    for i in range(n):
        for j in range(i+1,n):
            x[i][j]=Fraction(rng.randint(-7,7),p+1)
    return x
for i in range(30):
    p=[2,3,5][i%3];n=3
    pair=[]
    for _ in range(2):
        x=unipotent(n,p);y=list(map(list,zip(*unipotent(n,p))))
        pair.append(mul(x,y,0))
    a,z,u=values(pair,0)
    b,t,v=values([[[red(c,p) for c in r] for r in x] for x in pair],p)
    assert a>=b and z<=t
print("30 exact rational reductions at 2, 3, 5")
