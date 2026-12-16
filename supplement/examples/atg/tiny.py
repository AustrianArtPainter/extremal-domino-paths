"""Explicit certificates for the three 3 by 4 transport tests, by brute force over ≤ 8 letters."""
from pathlib import Path
import sys
from itertools import combinations
from fractions import Fraction
from math import prod
import hashlib
sys.path.insert(0,str(Path(__file__).resolve().parent))
from check_tags import now,frame,cells,words,read,matchings
def decode(layout):
    m,n=3,4
    cuts=set()
    for j,row in enumerate(layout.split('/')[::-1]):
        for i,c in enumerate(row):
            if c=='>':cuts.add((i+1,j,'U'))
            if c=='<':cuts.add((i,j,'U'))
            if c=='^':cuts.add((i,j+1,'R'))
            if c=='v':cuts.add((i,j,'R'))
            if c=='o':cuts.add((0,n,'R') if i==0 else (m,0,'U'))
    assert all(frame(*p)&cuts for p in cells(m,n))
    return cuts
def close(x,y,rule):
    dif=[x[:i].count('R')-y[:i].count('R') for i in range(len(x)+1)]
    if max(map(abs,dif))>1:return False
    if rule==3:return True
    if any(a*b for a,b in zip(dif,dif[1:])):return False
    return rule==2 or sum(map(abs,dif))<=1
def minratio(A,B,rel):
    v=[]
    while A:
        candidates=[]
        for k in range(1,len(A)+1):
            for S in combinations(A,k):
                T=sorted(y for y in B if any(rel(x,y) for x in S))
                candidates.append((Fraction(len(T),k),-k,S,T))
        r,n,S,T=min(candidates)
        v.append((len(S),len(T)))
        A=[x for x in A if x not in S]
        B=[y for y in B if y not in T]
    return v,prod(Fraction(b,a)**a for a,b in v)
def go(layout,rule,tag):
    W={w:read(w,3,4)[0] for w in words(3,4)}
    S=sorted(w for w in W if not W[w]&decode(layout))
    print('source',layout,rule,len(S),S,sorted(decode(layout)))
    assert all(not frame(*p)<=set.union(*(W[w] for w in S)) for p in cells(3,4))
    allvals=[]
    for i,M in enumerate(matchings(cells(3,4))):
        Y=sorted(w for w in W if not W[w]&M)
        rel=lambda x,y:close(x,y,rule)
        v,z=minratio(S,Y,rel)
        hall=all(a<=b for a,b in v)
        print(i,'M',sorted(M),'targets',len(Y),v,z,'Hall',hall)
        if z>0:print('adjacency',Y,[''.join('1' if rel(x,y) else '.' for y in Y) for x in S])
        allvals.append((z,hall))
    assert len(allvals)==11 and max(z for z,_ in allvals)==tag[0] and any(h for _,h in allvals)==tag[1]
    print('best',tag)
if __name__=='__main__':
    print(now(),hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    go('o></vvv/^^*/><^',1,(Fraction(1),False))
    go('o></vvv/^^^/><o',2,(Fraction(9,16),False))
    print(now(),'PASS')
