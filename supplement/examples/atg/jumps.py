"""Exact tests of the column-ratio sufficient condition, no enumeration of boards."""
from math import comb
from datetime import datetime, timezone
from itertools import accumulate
import sys
if not __debug__:
    raise RuntimeError("requires normal assertions")

def now():
    return datetime.now(timezone.utc).isoformat()

def gain(x,u,j,e):
    # Prefix t-values for [a,b) at a common board height j. Pad one zero.
    def term(t):
        if t>=j:return 0
        k=j-1-t
        h=2*t+e
        return (comb(x+k,k)*comb(u+h,u)
                -comb(x+k-1,k)*comb(u+h+1,u))
    return list(accumulate((term(t) for t in range(j+1)),initial=0))

def prevmax(A,B):
    return A if A[0]*B[1]>=B[0]*A[1] else B

def check(d,p,e,j):
    # Tests all comparable pairs. M[a][b] is a prefix maximum with witness.
    M=[[(0,1,None)]*(j+2) for _ in range(j)]
    count=pos=neg=0
    for i in range(d):
        x,u=p+2*i+1,d-1-i
        P= gain(x,u,j,e)
        Q= gain(x,u,j+1,e)
        N=[row.copy() for row in M]
        for a in range(j):
            for b in range(a+1,j+2):
                left=P[b]-P[a];right=Q[b]-Q[a]
                count+=1
                if left>=0:
                    assert right>=0
                    if left>0:
                        assert right>0
                        pos+=1
                        v,w,z=M[a][b]
                        if right*w<left*v:
                            return False,(z,(i,a,b,left,right))
                elif right<0:
                    neg+=1
                    N[a][b]=prevmax(N[a][b],(-right,-left,(i,a,b,left,right)))
                # Prefix in a then b, illegal entries a>=b have no new
                # contribution. N[a][a] is not needed since N[a-1][a+1]
                # already covers the rectangle through (a-1,a).
                if a:N[a][b]=prevmax(N[a][b],N[a-1][b])
                if b>a+1:N[a][b]=prevmax(N[a][b],N[a][b-1])
        M=N
    return True,(count,pos,neg)

def family(d,p,e):
    lim=max(2*(p+2*i+1)*(d-1-i) for i in range(d))
    stats=[0,0,0]
    for j in range(1,lim+1):
        ok,result=check(d,p,e,j)
        assert ok,(d,p,e,j,result)
        stats=[a+b for a,b in zip(stats,result)]
    assert stats[0]==sum(d*j*(j+3)//2 for j in range(1,lim+1))
    print("PASS d p e last_j intervals pos negneg",d,p,e,lim,*stats,now())

def choose(d,b,e,p,rows):
    """Construct a common board for one nondecreasing history (small demonstrations)."""
    assert all(len(v)==d and sorted(v)==list(v) and 0<=min(v)<=max(v)<=j for j,v in enumerate(rows))
    assert len(rows)==b+1 and all(x<=y for u,v in zip(rows,rows[1:]) for x,y in zip(u,v))
    def data(j):
        return [(g+[g[-1]]*b)[:b+1] for i in range(d)
                for g in [gain(p+2*i+1,d-i-1,j,e)]]
    def val(j,seq):
        return sum(g[-1]-g[t] for g,t in zip(data(j),seq))
    R=tuple(rows[-1])
    steps=0
    while True:
        for j,V in enumerate(rows):
            DP={0:(0,())}
            for r,v,g in zip(R,V,data(j)):
                DP={t:max((s+g[r]-g[t],path+(t,)) for c,(s,path) in DP.items() if c<=t)
                    for t in range(min(r,v),r+1) if t>=min(DP)}
            best,T=max(DP.values())
            if best>0:
                assert sum(T)<sum(R)
                R=T;steps+=1
                break
        else:break
    diff=[val(j,R)-val(j,V) for j,V in enumerate(rows)]
    assert min(diff)>=0
    print("example",d,b,e,p,"steps",steps,"A",R,"surplus",diff)

def main():
    print(now(),sys.version,sys.argv)
    for d in range(1,9):
        for e in range(2):family(d,0,e)
    print("counter-check",check(34,0,0,3))
    assert not check(34,0,0,3)[0]
    for i in (0,33):
        print("column",i,"interval [0,4)",*[gain(2*i+1,33-i,j,0)[4] for j in (3,4)])
    choose(6,12,1,0,[[min(j,a) for a in ([0,0,1,1,2,2] if j<=4 else
        [1,1,1,4,4,5] if j<=8 else [1,3,6,6,7,9])] for j in range(13)])
    choose(16,23,0,3,[[min(j,5+3*(j+i>=18)+5*(i>=8)) for i in range(16)]
                         for j in range(24)])
    print(now())
if __name__=="__main__":main()
