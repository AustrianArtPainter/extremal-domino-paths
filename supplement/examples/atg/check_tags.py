"""Exact verification of the area-tag examples. U=(0,1), R=(1,0)."""
from itertools import combinations
from collections import Counter
from math import comb
import hashlib,sys
from pathlib import Path
from datetime import datetime,timezone
import sympy as sp
def now():return datetime.now(timezone.utc).isoformat()
def cells(m,n):return {(i,j) for i in range(m) for j in range(n)}
def frame(i,j):return {(i,j,'R'),(i,j,'U'),(i,j+1,'R'),(i+1,j,'U')}
def words(m,n):
    for rights in combinations(range(m+n),m):
        yield ''.join('R' if i in rights else 'U' for i in range(m+n))
def read(w,m,n):
    p=set()
    x=y=z=0
    for c in w:
        assert c in 'UR'
        p.add((x,y,c))
        if c=='U':y+=1
        else:x+=1;z+=y
    assert (x,y)==(m,n) and len(p)==m+n
    assert z==sum(w[:i].count('U') for i,c in enumerate(w) if c=='R')
    return p,z
def matchings(q):
    if not q:yield set();return
    x,y=min(q)
    for i,j,u in ((x+1,y,'U'),(x,y+1,'R')):
        if (i,j) in q:
            for h in matchings(q-{(x,y),(i,j)}):
                yield h|{(i,j,u)}
def data(m,n):
    W={w:read(w,m,n) for w in words(m,n)}
    assert len(W)==comb(m+n,m)
    q=cells(m,n)
    hist=Counter()
    for M in matchings(q):
        assert 2*len(M)==m*n and all(len(M&frame(*c))==1 for c in q)
        S=[z for p,z in W.values() if not p&M]
        assert all(z%2==0 for z in S)
        hist[len(S)]+=1
    return W,hist
def sign(a,b,k,m=1):
    # sign of k/m - Q. P=((k/m)^2-a^2-b^2)^3-27a^2 b^2 (k/m)^2.
    assert k>=0 and m>0 and a+b>=1
    z=k*k-(a*a+b*b)*m*m
    if z<0:return -1
    p=z**3-27*(a*b*k*m*m)**2
    return int(p>0)-int(p<0)
def bound(a,b):
    m=10**12
    l=0;h=2*(a+b)*m
    while l+1<h:
        mid=(l+h)//2
        if sign(a,b,mid,m)<=0:l=mid
        else:h=mid
    assert sign(a,b,l,m)<=0 and sign(a,b,h,m)>0
    return [l,h,m]
def inspect(m,n,S,E,O,expected):
    W,h=data(m,n)
    D=max(h)
    f=set().union(*(W[w][0] for w in S))
    assert all(not frame(*p)<=f for p in cells(m,n))
    closed={w for w,(p,_) in W.items() if p<=f}
    assert set(S)==closed and len(S)==len(closed)
    a=sum(W[w][1]%2==0 for w in S)
    b=len(S)-a
    assert (a,b,D)==(E,O,expected)
    assert sign(a,b,D)<0
    r=sp.Rational(2,3)
    Q=(sp.Integer(a)**r+sp.Integer(b)**r)**(1/r)
    print(m,n,'D',D,'tilings',sum(h.values()),'hist',dict(sorted(h.items())),'closed',
          [(w,W[w][1]) for w in S],'E O',a,b,'Q',Q.evalf(23),'bounds',bound(a,b))
    for R in range(1,13):
        e=sum(comb(R,j)*a**(R-j)*b**j for j in range(0,R+1,2))
        assert 2*e==(a+b)**R+(a-b)**R
def shortest():
    for m,n in [(1,2),(1,4),(2,2),(1,6),(2,3)]:
        W,h=data(m,n)
        failures,good=Counter(),Counter()
        for l in range(1,len(W)+1):
            for S in combinations(W,l):
                f=set().union(*(W[w][0] for w in S))
                if any(frame(*p)<=f for p in cells(m,n)): continue
                b=sum(W[w][1]%2 for w in S)
                good[l]+=1
                if sign(l-b,b,max(h))<0:failures[l]+=1
        assert max(good)==max(h)
        assert bool(failures)==(m*n==6)
        print('area check',m,n,'families',dict(good),'violations by size',dict(failures))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    print(now(),sys.version,sp.__version__,hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    inspect(2,3,['UUURR','UURRU','RURUU'],2,1,4)
    A=(0,2,4,6,8,10);B=(0,2,4,7,9,11)
    inspect(2,12,['U'*a+'R'+'U'*(b-a)+'R'+'U'*(12-b) for a in A for b in B if a<=b],6,15,28)
    inspect(1,6,['RUUUUUU','UURUUUU','UUUUURU'],2,1,4)
    shortest()
    print(now(),'PASS')
