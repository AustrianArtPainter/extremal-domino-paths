"""Monomer projection, pinning costs, signed comparison and protected cuts."""
from collections import Counter
from hashlib import sha256
from itertools import combinations,product
from pathlib import Path
import sys
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent/'general/independent'))
from augment import Box,now

class Model(Box):
    def holes(self,g):
        return [i for i,l in enumerate(self.adjacent(g)) if not l]
    def fig(self,g):
        m=self.m
        letters={1:'>',-1:'<',m:'^',-m:'v'}
        t=['o' if not a else letters[a[0]-i] for i,a in enumerate(self.adjacent(g))]
        return '/'.join(''.join(t[i:i+m]) for i in reversed(range(0,len(t),m)))
    def parse(self,s):
        m=self.m;w=''.join(s.split('/')[::-1])
        g=sum(self.bits[i,i+(1 if c=='>' else m)] for i,c in enumerate(w) if c in '>^')
        assert self.fig(g)==s
        return g
    def corner(self,c):
        y,x=divmod(c,self.m)
        return c+y
    def missing(self,g):
        return {v[2:] for d,v in self.gaps.items() if d&g}
    def total(self,g,holes=None):
        if holes is None:holes=self.holes(g)
        H={self.corner(c) for c in holes}
        w=self.m+1
        p=[0]*(self.N+1);p[0]=1
        q=[0]*(self.N+1);q[-2]=1
        for i,j,e,k,f in self.vertex_data:
            if not g&e:p[i]+=p[j]
            if not g&f:p[i]+=p[k]
            if i-w-1 in H:p[i]-=p[i-w-1]
        for i,j,e,k,f in reversed(self.vertex_data):
            if not g&e and j<self.N:q[j]+=q[i]
            if not g&f and k<self.N:q[k]+=q[i]
            if i-w-1 in H:q[i-w-1]-=q[i]
        assert p[-2]==q[0] and min(p+q)>=0
        return p[-2],p,q,self.missing(g)|{(a,a+w+1) for a in H}
    def antichain(self,D):
        w=self.m+1
        return all(b%w>c%w or b//w>c//w for _,b in D for c,_ in D)
    def loss(self,p,q,c,d):
        a=self.corner(c)
        x,y=self.gaps[d][2:]
        return p[x]*q[y]-p[a]*q[a+self.m+2]
    def each(self,g):
        A=self.parts(g)[1]
        for T in product(*(E for _,E in A)):
            L={t:self.bits[t,r] for t,(r,_) in zip(T,A)}
            yield g^sum(L.values()),L
    def auditpins(self,G,g,L):
        Z,p,q,D=self.total(g)
        v=self.count(G)
        assert set(L)==set(self.holes(g))
        def state(S):
            return self.total(g^sum(L[c] for c in S),set(L)-set(S))
        B=0
        Ls={c:self.loss(p,q,c,d) for c,d in L.items()}
        for I in range(1<<len(L)):
            S={c for j,c in enumerate(L) if I>>j&1}
            Y,P,Q,_=state(S)
            assert Z>=Y>=v
            if len(S)==len(L):assert Y==v
            for c in set(L)-S:
                d=self.loss(P,Q,c,L[c])
                assert d>=0 and state(S|{c})[0]==Y-d
            if self.antichain([self.gaps[L[i]][2:] for i in S]):
                assert Y==Z-sum(Ls[c] for c in S)
                B=max(B,Z-Y)
        sep=all((a,b) not in self.bits for a,b in combinations(L,2))
        assert Z-B>=v
        if sep:assert Z-sum(Ls.values())<=v
        mate={c:sum(self.gaps[d][:2])-c for c,d in L.items()}
        pairs=set()
        bonus=0
        for c,d in combinations(sorted(L),2):
            if (c,d) not in self.bits:continue
            i=mate[c]-c
            j=mate[d]-d
            if (d-c,i,j) not in [(1,-self.m,self.m),(self.m,-1,1)]:continue
            assert not pairs.intersection({c,d})
            pairs.update({c,d})
            w=p[self.corner(c)]*q[self.corner(d)+self.m+2]
            assert w>0 and state([c,d])[0]==Z-Ls[c]-Ls[d]-w
            bonus+=w
        assert Z-sum(Ls.values())-bonus<=v
        assert (v==Z)==(bonus==sum(Ls.values())==0)
        if all(c<=mate[c] for c in L) or all(c>=mate[c] for c in L):assert not bonus
        return v,Z,B,sum(Ls.values()),sep
    def compare(self,g,h):
        u,p,q,A=self.total(g)
        v,_,r,B=self.total(h)
        def diff(t):
            return sum(p[i]*t[j] for i,j in A-B)-sum(p[i]*t[j] for i,j in B-A)
        assert v-u==diff(r)
        ok=self.antichain(A^B)
        if ok:assert v-u==diff(q)
        return v-u,ok
    def project(self,g):
        m=self.m
        D=self.missing(g)
        H=set(self.holes(g))
        A=self.adjacent(g)
        def go(x,y,t,mask,last):
            u=x+y*(m+1)
            if u==self.N-1:
                labels=[mask>>i&1 for i in self.cells]
                assert all(labels[i]==labels[j] for i,l in enumerate(A) for j in l)
                yield tuple(labels[i] for i,l in enumerate(A) if l),t
                return
            if x<m and (u,u+1) not in D:
                yield from go(x+1,y,t,mask+sum(1<<(x+m*z) for z in range(y)),True)
            if y<self.n and (u,u+m+1) not in D:
                yield from go(x,y+1,t and not(last and x-1+y*m in H),mask,False)
        L=list(go(0,0,True,0,False))
        z=Counter(x for x,_ in L)
        y=Counter(x for x,t in L if t)
        assert set(z)==set(y) and min(y.values())==max(y.values())==1
        assert self.total(g)[0]==len(y)
        return len(L),len(y)
    def chains(self,g):
        z=self.adjacent(g)
        def go(i,h,path):
            for a in self.adj[i]:
                if a-i not in (1,-self.m):continue
                if not z[a]:
                    yield h^self.bits[i,a],path+(a,)
                    continue
                j=z[a][0]
                if j-a not in (1,-self.m):continue
                yield from go(j,h^self.bits[i,a]^self.bits[a,j],path+(a,j))
        for c in self.holes(g):
            yield from go(c,g,(c,))

def micro(m,n):
    b=Model(m,n)
    c=Counter()
    seen=set();negative=None;interaction=None
    for G in b.covers():
        for g,L in b.each(G):
            v,z,r,f,sep=b.auditpins(G,g,L)
            c['pin masks']+=1
            if not sep and z-f>v and not interaction:
                interaction=b.grid(G),b.fig(g),v,z,f,r
            if g in seen:continue
            seen.add(g)
            b.project(g)
            c['projections']+=1
            if len(L)==2:
                for h,p in b.chains(g):
                    d,a=b.compare(g,h)
                    assert a
                    c['chains']+=1
                    if d<0 and d+r>=0 and not negative:
                        negative=(b.grid(G),b.fig(g),b.fig(h),p,v,z,r,d)
    for g,h in zip(sorted(seen),sorted(seen,reverse=True)):
        _,a=b.compare(g,h)
        c['other comparisons']+=1
        c['other cuts']+=int(a)
    print(m,n,dict(c),'interaction',interaction,'credit',negative)
    b.count.cache_clear()

def demo():
    b=Model(4,6)
    g=b.parse('><vv/><^^/><oo/v><v/^><^/><><')
    x,y=b.holes(g)
    h=g^b.bits[x,y]
    print('bad fill',b.fig(g),b.project(g),b.fig(h),b.project(h),b.compare(g,h))
    assert b.compare(g,h)==(-1,True)
    for a,c in [(10,11),(10,19)]:
        L={x:b.bits[x,a],y:b.bits[y,c]}
        G=g^sum(L.values())
        assert (g,L) in list(b.each(G))
        print('same filling, different pins',b.grid(G),b.auditpins(G,g,L))
    b=Model(3,4)
    for G in b.covers():
        if b.grid(G)!='o*</v^v/*v*/^^^':continue
        for g,L in b.each(G):
            if b.fig(g)=='o></oov/vv^/^^o':
                print('interaction details',b.grid(G),b.fig(g),[b.gaps[d][:2] for d in L.values()],b.auditpins(G,g,L))
    b=Model(4,5)
    g=b.parse('o><v/v><^/^><v/v><^/^><o')
    print('cannot move single end',b.fig(g),b.project(g))
    z=b.adjacent(g)
    for a in b.holes(g):
        for d in b.adj[a]:
            if a==d:continue
            h=g^b.bits[a,d]^b.bits[d,z[d][0]]
            print('slide',a,d,b.fig(h),b.compare(g,h))
            assert b.compare(g,h)[0]<0
    v=[(b.compare(g,h),b.fig(h),p) for h,p in b.chains(g)]
    print('all SE augmentations',len(v),max(v,default=None))
    assert not v or max(v)[0][0]<0

if __name__=='__main__':
    print(now(),sys.version)
    for p in [Path(__file__),base.parent/'general/independent/augment.py']:
        print(p.name,sha256(p.read_bytes()).hexdigest())
    demo()
    for m,n in [(2,3),(3,4),(4,4)]:micro(m,n)
    print(now(),'pass')
