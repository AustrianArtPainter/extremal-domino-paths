# Distribution edit: read the 50 entries from the public certificate index.
"""Independent exact polynomial numerators and common-denominator tail estimates."""
from functools import cache
from hashlib import sha256
from itertools import accumulate
from math import comb,prod
from pathlib import Path
import json
import re

if not __debug__:
    raise RuntimeError("Enable assertions")

BASE = Path(__file__).resolve().parent
ANCHORS = {(12,12):18666,(14,14):118008}
source = json.loads((BASE.parents[1]/'certificates'/'index.json').read_text())['placements']
boards = {tuple(r['board']):r for r in source if r['board'][0]<=19 and r['board'][1]<=26}
assert set(boards)=={(m,n) for m in range(15,20) for n in range(m,27)}
def F(k,r):
    return comb(k+r,r) if k>=0 else 0


def J(k,r):
    return sum(F(i,r) for i in range(k,-1,-2))


for board,r in boards.items():
    m,n=board
    r['normal']=(J if n%2 else F)(m,n//2)
    if r['normal']!=r['value']:
        ANCHORS[board]=r['value']
assert len(ANCHORS)==10

def exact(k,n):
    u,v = sorted((k,n))
    assert u<=19
    return ANCHORS.get((u,v),J(u,v//2) if v%2 else F(u,v//2))


def add(*polys):
    result = [0]*max(map(len,polys))
    for p in polys:
        for i,v in enumerate(p):
            result[i] += v
    while len(result)>1 and not result[-1]:
        result.pop()
    return tuple(result)


def prodpoly(*polys):
    p = (1,)
    for q in polys:
        out = [0]*(len(p)+len(q)-1)
        for i,v in enumerate(p):
            if v:
                for j,w in enumerate(q):
                    out[i+j] += v*w
        p = out
    return tuple(p)


def mon(n,v=1):
    return (0,)*n+(v,)


@cache
def ab(a,b):
    assert min(a,b)>=0
    return prodpoly(tuple((-1)**i*comb(a,i) for i in range(a+1)),
                    tuple(comb(b,j) for j in range(b+1)))


D0 = (1,-1,-1)
# sigma = (1-z-z²) S(9); R(9)=(1-z²)S(9).
SIGMA = tuple(F(i,9)-J(i-1,9) for i in range(17))
assert min(SIGMA)>0


@cache
def num_payment(d):
    # D (1-z)^(d-4) Lambda(z,2d), D=(1-z-z²)(1-z²)^17.
    # Split into all even and all odd widths as if 2d were the short edge.
    # Below width 2d replace the formula by the rectangle's actual value.
    corr = tuple(exact(i,2*d)-(J(2*d,i//2) if i%2 else F(2*d,i//2))
                 for i in range(2*d+1))
    assert 1<=d<=8
    even = ab(12-d,16-2*d)
    odd = add(*(ab(12+d-2*i,16-2*i) for i in range(d+1)))
    return prodpoly(D0,add(even,prodpoly(mon(1),odd),prodpoly(ab(13+d,17),corr)))


def numerator(j,d):
    if j==0:
        return add(prodpoly((0,0,2,-5),D0,ab(7,17)),prodpoly((-8,),SIGMA,ab(17,17)),
                   prodpoly((8,),D0,ab(6,16)))
    # p(z,r)=z (1-z)^(10-r) sigma(z), so the p term at b=4
    # simplifies before clearing the common denominator.
    factors = [prodpoly(D0,mon(1+2*h)) for h in range(j)]
    if j<3:
        factors.append(mon(2*j+2))
    factors.append(prodpoly((-2 if d==9 else -1,),ab(0,1)))
    return add(prodpoly(SIGMA,ab(23,17),add(*factors)),prodpoly((2,),D0,ab(12,17)),
               (0,) if d==9 else prodpoly((-1,),num_payment(d)))


@cache
def reciprocal(n):
    # Coefficient of the inverse common denominator, positive convolution.
    f = [1,1]
    for k in range(2,n+1):
        f.append(f[-1]+f[-2])
    return tuple(sum(comb(16+h,16)*f[i-2*h] for h in range(i//2+1))
                 for i in range(n+1))


def coefficients(j,d,n):
    p = numerator(j,d)
    return prodpoly(p,reciprocal(n))[:n+1]


def name(j,d):
    return f'j{j}d{d}' if j else 'odd'


def weights(j,d,N,K):
    if not j:
        return [9**i*25**(N-i) for i in range(N+1)],9,25
    l = 10-d
    # All weights are scaled by a common integer, equal to weights[0].
    w = [prod(K-h for h in range(min(i,l)))*prod(2*K-h-l for h in range(min(i,l),l))
         *2**(N-max(i-l,0)) for i in range(N+1)]
    return w,1,2


def tail(j,d,N,K):
    p = numerator(j,d)
    degree = len(p)-1
    g = coefficients(j,d,N)
    assert degree<110 and g[0]==0 and (j or not g[1])
    w,a,b = weights(j,d,N,K)
    prefix = list(accumulate(x*y for x,y in zip(g,w,strict=True)))
    start = 1 if j else 2
    low = min(prefix[start:])
    assert low>0
    # At 3/5, D=16^17/25^18. Bound the omitted terms directly in
    # the integer units of these weights using w_N*a/b*(5/3)^(N+1).
    norm5 = sum(abs(c)*3**i*5**(degree-i) for i,c in enumerate(p))
    num = w[N]*a*norm5*5**(N+1-degree)*25**18
    den = b*3**(N+1)*16**17
    assert prefix[-1]*den>num
    assert low*1000 > 38*w[0] and num*10**14 < den*w[0]
    return degree,low*10**9//w[0],(num*10**14+den*w[0]-1)//(den*w[0]),prefix.index(low)


def authenticate():
    lines = (BASE/'checks.txt').read_text().splitlines()
    for key,r in boards.items():
        assert r['value']==exact(*key)
        m,n = key
        assert r['normal']==(J if n%2 else F)(m,n//2)
    m = [re.fullmatch(r'(j.d.|odd) numdegree (\d+) K (\d+) minprefix x10\^9 (\d+) tail x10\^14 upper (\d+) finite (\d+) minval,index \((\d+), (\d+)\)',s)
         for s in lines]
    expected = {v.group(1):tuple(map(int,v.groups()[1:])) for v in m if v}
    assert len(expected)==28
    return expected


if __name__=='__main__':
    results = authenticate()
    print('nonstandard',sorted(ANCHORS.items()))
    print('sigma',SIGMA)
    for j,d in ([(j,d) for j in range(1,4) for d in range(1,10)]+[(0,0)]):
        K = 1000 if j else 100
        degree,low,high,idx = tail(j,d,420,K)
        assert results[name(j,d)][:4]==(degree,K,low,high)
        print(name(j,d),'degree',degree,'prefix floor at 1e9',low,'argmin',idx,'tail ceiling at 1e14',high)
