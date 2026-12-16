"""Search for exact integer Pascal comparisons with a variable payment horizon."""
from math import comb
from datetime import datetime,timezone
import sys
def now():return datetime.now(timezone.utc).isoformat()
def F(i,r):return 0 if i<0 else comb(i+r,i)
def J(i,r):return sum(F(t,r) for t in range(i,-1,-2))
excepts={(12,12):18666,(14,14):118008,(15,15):298020,(16,16):753599,(17,17):1911633,
         (17,18):3145572,(18,18):4863027,(18,19):7977668,(19,19):12378210,(19,20):20297889}
def exact(i,n):
    i,n=sorted([i,n])
    assert i<=19
    return excepts.get((i,n),(J if n%2 else F)(i,n//2))
def seed(r,K):
    R={};S={-2:0,-1:0}
    for i in range(K+1):
        R[i]=max(exact(i,2*r),exact(i,2*r+1)-S[i-2],S[i-1])
        S[i]=R[i]+S[i-2]
    return [R[i] for i in range(K+1)],[S[i] for i in range(K+1)]
def pas(v,n):
    v=v.copy()
    for _ in range(abs(n)):
        if n>0:
            for i in range(1,len(v)):v[i]+=v[i-1]
        else:
            for i in range(len(v)-1,0,-1):v[i]-=v[i-1]
    return v
def sub(x,y):return [a-b for a,b in zip(x,y,strict=True)]
def at(u,i):return 0 if i<0 else u[i]
def series(r0,b,K,horizon):
    r,s=seed(r0,K)
    R,S,O=pas(r,b-r0),pas(s,b-r0),pas(s,b-r0-1)
    norm=[F(i,b) for i in range(K+1)]
    C=sub(R,norm)
    payments=[pas([max(0,exact(i,2*d)-F(i,d)) for i in range(K+1)],b-d) for d in range(1,r0)]+[C]
    p=[R[i]-at(R,i-2)-O[i] for i in range(K+1)]
    for j in range(1,horizon+1):
        gain=[sum(at(p,i-2*w) for w in range(j))+(at(O,i-2*j-2) if j<horizon else 0)
              for i in range(K+1)]
        for d,u in enumerate(payments,1):
            yield j,d,sub(sub(gain,C),u)
