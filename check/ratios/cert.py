# Distribution edit: read the 50 entries from the public certificate index.
"""Exact finite parts of the two-ended payments. No floating point sign decisions."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as Q
from math import comb
from functools import cache
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from shift import *
N=420
def check_inputs():
    path=Path(__file__).resolve().parents[2]/'certificates'/'index.json'
    rows=json.loads(path.read_text())['placements']
    table={tuple(x['board']):x['value'] for x in rows if x['board'][0]<=19 and x['board'][1]<=26}
    assert set(table)=={(m,n) for m in range(15,20) for n in range(m,27)}
    assert all(exact(i,n)==p for (i,n),p in table.items())
    assert {p for p in excepts if p[0]<=14}=={(12,12),(14,14)}
    assert excepts[12,12]==18666 and excepts[14,14]==118008
    print('predecessors verified',len(table),len(excepts),'width 14 by Lean')
def anchor():
    R,S=seed(9,N)
    for i in range(17):assert R[i]==F(i,9) and S[i]==J(i,9)
    for i in range(17,N+1):assert R[i]==S[i-1] and S[i]==S[i-1]+S[i-2]
    for i in range(1,N+1):
        assert R[i]>=S[i-1]
        assert i*R[i]>=(i+9)*R[i-1]
        assert S[i]==R[i]+(S[i-2] if i>=2 else 0)
        assert S[i]>=exact(i,19) and R[i]>=exact(i,18) and R[i]>=F(i,9)
    for i in range(17,102):
        assert 2*S[i]>=3*S[i-1] and S[i]<=2*S[i-1]
        if i>=18:assert 2*R[i]>=3*R[i-1]
    for i in range(99,102):
        for n in [18,19]:assert 4*exact(i+2,n)<=9*exact(i,n)
    print('anchor from index 14 to 19',R[14:20],S[14:20])
    # Coefficients of T_M and old two-edge estimates near the small boundary.
    for n in range(2,12):
        for r in range((3*(n-1))//2+1,13):
            if (n,r)==(2,2):continue
            v=r-1
            if 4*v>=5*n:continue
            t=2*F(n-1,r)-5*F(n-2,r)
            assert v>=n and r<=9 and 8*(J(n,v)-2*J(n-1,v))>=t
            print('odd edge',n,r,8*(J(n,v)-2*J(n-1,v))-t)
def poly(seq,n=17):
    # Multiply by (1-X-X²)(1-X²)^n
    g=seq.copy()
    for _ in range(n):
        for i in range(N,1,-1):g[i]-=g[i-2]
    for i in range(N,0,-1):g[i]-=g[i-1]+at(g,i-2)
    assert not any(g[110:])
    return g[:110]
@cache
def tail_const(a):
    t=Q(3,5)
    return (a/t)**(N+1)/(1-t*t)**17/(1-t-t*t)
def norm(p):
    return sum(abs(x)*Q(3,5)**i for i,x in enumerate(p))
def check_positive(label,g,b,K,boundary,tilt,degree):
    """Certify coefficients of g(z)/(1-z)^(r-b) for k>=1, r>=boundary(k).
    Below K use the boundary and Pascal. From K use decreasing coefficient ratios.
    """
    assert len(g)==N+1 and not g[0] and K>N//20 and 0<=degree<=min(N,K-1)
    P=poly(g)
    h=norm(P)*tail_const(tilt)
    assert h<Q(1,10**8)
    # Worst-case ratios. After degree, replace by a geometric sequence.
    p=1;s=0;small=None
    for i in range(N+1):
        if i:p*=Q(K-i+1, K-i+boundary(K)-b) if i<=degree else tilt
        if i==degree:scale=p/tilt**i
        s+=g[i]*p
        if i>=1 and not (label=='odd' and i==1):
            assert s>0,(label,i,s)
            if small is None or s<small:small=s
    assert s>h*scale
    assert scale<=2
    # For degree=0 the endpoint estimate is used only when all ratios <= tilt.
    if degree==0:assert Q(K,K+boundary(K)-b-1)<=tilt
    else:assert tilt==Q(1,2) and K-boundary(K)+b+1==degree
    # Integer Pascal boundary calculation. Reconstruct coefficients after N
    # from the verified rational numerator using its denominator.
    den=poly([1]+[0]*N)
    assert den[0]==1
    table=g.copy()
    sparse=[(j,x) for j,x in enumerate(den) if j and x]
    for i in range(N+1,K+1):table.append(-sum(x*table[i-j] for j,x in sparse))
    min_at=None;positive=0
    a=b
    for k in range(1,K):
        assert boundary(k)>=a
        for _ in range(a,boundary(k)):
            for i in range(1,K):table[i]+=table[i-1]
        a=boundary(k)
        if k==1 and label=='odd':assert table[k]==0;continue
        assert table[k]>0,(label,k,boundary(k),table[k])
        positive+=1
        if min_at is None or table[k]<min_at[0]:min_at=(table[k],k)
    print(label,'numdegree',max(i for i,x in enumerate(P) if x),'K',K,'minprefix x10^9',
          (small*10**9).__floor__(),'tail x10^14 upper',(h*scale*10**14).__ceil__(),
          'finite',positive,'minval,index',min_at,flush=True)

def main():
    if not __debug__:raise RuntimeError('need assertions')
    print(now(),sys.argv,sys.version)
    for p in [Path(__file__),Path(__file__).with_name('shift.py')]:
        print(p.name,sha256(p.read_bytes()).hexdigest())
    check_inputs()
    anchor()
    for j,d,g in series(9,4,N,3):
        # r >= max(k,20)-5+d, d=9 covers every first-failure height >=9.
        check_positive(f'j{j}d{d}',g,4,1000,lambda k:max(k,20)-5+d,Q(1,2),10-d)
    R,S=seed(9,N)
    g=[2*F(k-2,9)-5*F(k-3,9)-8*(S[k]-J(k,9)) for k in range(N+1)]
    check_positive('odd',g,9,100,lambda k:2*max(k,20)-10,Q(9,25),0)
    print(now(),'PASS')
if __name__=='__main__':main()
