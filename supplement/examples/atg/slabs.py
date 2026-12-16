"""Seam simulations of the physical path graph. Entries are row cumulatives."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))

from holes import Model,now
from collections import Counter
from functools import lru_cache
from itertools import product,accumulate
from bisect import bisect_left

def source(M,g,bounds):
 m=M.m;n=M.n;w=m+1
 miss={(a,b)for d,(i,j,a,b)in M.gaps.items()if d&g}
 end={y for y in range(n+1)if all((j*w+m,(j+1)*w+m)not in miss for j in range(y,n))}
 S=[]
 for x0,x1 in zip(bounds,bounds[1:]):
  C=[]
  for p in range(n+1):
   A=[int(u==p) for u in range(n+1)]
   for x in range(x0,x1):
    for y in range(1,n+1):
     h=w*y+x
     if (h-w,h)not in miss:A[y]+=A[y-1]
    for y in range(n+1):
     h=w*y+x
     if (h,h+1)in miss:A[y]=0
   C.append(A)
  S.append(C)
 # restrict exits to reachable sink
 for C in reversed(S):
  for row in C:
   for y in range(n+1):
    if y not in end:row[y]=0
  end={i for i,row in enumerate(C)if any(row)}
 a=[1]+[0]*n
 for C in S:
  for i in range(n+1):
   if not a[i]:C[i]=[0]*(n+1)
  a=[sum(x*y for x,y in zip(row,a))for row in zip(*C)]
 assert sum(a)==M.count(g)
 return tuple(tuple(tuple(accumulate(Cp))for Cp in C)for C in S)

def target(n,B):
 # B word 'H' or 'V' width two slabs
 rows=0;E=[];Nv=[]
 for c in B:
  E.append(rows)
  if c=='V':Nv.extend([rows+1,rows+2])
  rows+=1+(c=='V')
 assert rows==n
 E.append(n)
 return tuple(tuple(sum(all(k in Nv for k in range(h+1,y+1)) and h>=p for y in E if y<=q for h in E if h<=y) for q in range(n+1))for p in range(n+1))

def words(n):
 if n==0:yield '';return
 for s in words(n-1):yield 'H'+s
 if n>1:
  for s in words(n-2):yield 'V'+s

def push(f,S,T,ratio=(1,1)):
 n=len(f)-1
 # f(p) minimal target starting height bound when source starts at p
 ans=[0]*(n+1)
 num,den=ratio
 for y,W in enumerate(S):
  if not W[-1]:continue
  B=T[f[y]]
  if num*B[-1]<den*W[-1]:return
  for j,v in enumerate(W):
   if v:ans[j]=max(ans[j],bisect_left(B,(v*den+num-1)//num))
 return tuple(ans)

@lru_cache(None)
def opts(n,style):
 if style=='full':u=list(words(n))
 if style=='stairs':u=['V'*i+'H'*(n-i-i)for i in range(n//2+1)]
 return {t:target(n,t)for t in u}

def solve(U,style='full'):
 n=len(U[0])-1
 T=opts(n,style)
 K={((0,)*(n+1),n):[]}
 for S in U:
  Y={}
  for (f,r),v in K.items():
   for t,Z in T.items():
    h=t.count('V')if style=='stairs'else n
    if h>r:continue
    q=push(f,S,Z)
    if q is None:continue
    Y.setdefault((q,h),v+[(t,q)])
  K=Y
  if not K:return
 return next(iter(K.values()))


from fractions import Fraction as Q
from itertools import combinations_with_replacement
def maps(S,n):
 live=[i for i,h in enumerate(S) if h[-1]>0]
 for m in combinations_with_replacement(range(n+1),len(live)):
  a=[0]*(n+1)
  for k,v in zip(live,m):a[k]=v
  yield tuple(accumulate(a,max))
def back(S,T,h,p,lam):
 V=[0]*len(h)
 for x,y in enumerate(S):
  if not y[-1]:continue
  a=Q(0)
  for j,k in enumerate(y):
   w=k-(y[j-1]if j else 0)
   if not w:continue
   a+=w*lam[j]
   b=T[h[x]][p[j]]
   if b==0:return
   V[x]=max(V[x],a/b)
 return tuple(V)

def templates(U,style='full'):
 n=len(U[0])-1
 T=opts(n,style)
 for w in product(T,repeat=len(U)):
  if style=='stairs' and any(s.count('V')<t.count('V') for s,t in zip(w,w[1:])):continue
  yield w,tuple(T[t]for t in w)
def trial1(U,style='stairs'):
 n=len(U[0])-1
 assert len(U)==2
 for tw,(T1,T2) in templates(U,style):
  X=U[0][0];Y=[t[-1]for t in U[1]];x=T1[0];y=[t[-1]for t in T2]
  B={0:Q(0)}
  for i,c in enumerate(Y):
   a=X[i]-(X[i-1]if i else 0)
   if not a:continue
   B2={}
   for j,t in enumerate(y):
    k=[v for r,v in B.items()if r<=j]
    if not k:continue
    cost=min(k)+Q(a*c,t)
    if cost<=x[j]:B2[j]=cost
   B=B2
   if not B:break
  if B:return tw

def offset(m,n,M):
 assert m%2==0 and n%2
 t=0
 for y in range(n):
  for x in range(1,m-1,2):t|=M.bits[m*y+x,m*y+x+1]
  if y%2:t|=M.bits[m*y+m-1,m*(y+1)+m-1]
  elif y<n-1:t|=M.bits[m*y,m*(y+1)]
 return t|M.bits[m-1,m-1]|M.bits[m*(n-1),m*(n-1)]
def split(U):
 A=[x-(U[0][0][i-1]if i else 0)for i,x in enumerate(U[0][0])]
 B=[x[-1]for x in U[1]]
 return A,B,[a*b for a,b in zip(A,B)]
def tidy(A,G,T):
 b={0:Q(0)}
 for i,s in enumerate(A):
  w=s-(A[i-1] if i else 0)
  if not w: continue
  bb={};r=None
  for j,t in enumerate(T):
   if j in b and (r is None or b[j]<r):r=b[j]
   if r is not None and G[i][j] is not None and r+w*G[i][j]<=t:bb[j]=r+w*G[i][j]
  if not bb:return False
  b=bb
 return True
@lru_cache(maxsize=5000)
def trans(S,T,f,lam):
 n=len(S)-1;B=[]
 for s in S:
  if not s[-1]:B.append((0,)*(n+1));continue
  a=Q(0);K={}
  for j,v in enumerate(s):
   h=v-(s[j-1]if j else 0)
   if h:
    a+=h*lam[j];K[f[j]]=a
  B.append(tuple(max(a/t[k]for k,a in K.items())if t[min(K)]else None for t in T))
 return tuple(B)
def test3(U,style='stairs'):
 n=len(U[0])-1
 assert len(U)==3
 for tw,(T1,T2,T3)in templates(U,style):
  B=[[Q(r[-1],u[-1])for u in T3]for r in U[-1]]
  for f in maps(U[-1],n):
   lam=tuple(b[w]for b,w in zip(B,f))
   H=trans(U[1],T2,f,lam)
   if tidy(U[0][0],H,T1[0]):return tw

def rot(M,g):
 a=M.m*M.n-1
 return sum(M.bits[a-i,a-j]for bit,(i,j,x,y) in M.gaps.items() if g&bit)

def physical(M,w):
 g=0
 for i,t in enumerate(w):
  y=0
  for k in t:
   v=y*M.m+2*i
   if k=='V':
    g|=M.bits[v,v+M.m]|M.bits[v+1,v+1+M.m]
    y+=2
   else:
    g|=M.bits[v,v+1];y+=1
  assert y==M.n
 return M.count(g)
def benchmark(m,n):
 M=Model(m,n);c=Counter();fail=None
 for g in M.covers():
  if not M.parts(g)[1]:continue
  c['all']+=1
  for k,u in enumerate((g,rot(M,g))):
   U=source(M,u,list(range(0,m+1,2)))
   v=solve(U,'stairs')
   if v:tw=tuple(t for t,_ in v);c[k,'unit']+=1
   else:
    search=trial1 if m==4 else test3
    tw=search(U)
    if tw:c[k,'stairs']+=1
    else:
     tw=search(U,'full')
     if tw:c[k,'full']+=1
   if tw:
    assert physical(M,tw)>=M.count(g)
    break
  else:
   c['fail']+=1
   if not fail or M.count(g)>fail[0]:fail=M.count(g),M.grid(g),g
 print(m,n,c,'max failed',fail)
 M.count.cache_clear()
def obstruction():
 M=Model(6,3)
 U=source(M,offset(6,3,M),[0,2,4,6])
 V=list(maps(U[2],3));assert len(V)==35
 c=Counter();b=None;opt=None
 for w,T in templates(U,'full'):
  best=None
  for f in V:
   l2=tuple(Q(row[-1],T[2][i][-1])for row,i in zip(U[2],f))
   for h in V:
    l1=back(U[1],T[1],h,f,l2)
    if not l1:continue
    l0=back(U[0],T[0],(0,)*4,h,l1)
    if not l0:continue
    if best is None or l0[0]<best:best=l0[0]
    if b is None or l0[0]<b:opt=[w,h,f,l1,l2];b=l0[0]
  c[best]+=1
 assert sum(c.values())==27 and b==Q(43,36)
 print('kernels',U)
 print('histogram',c,'best',b,opt)
def main():
 print(now(),sys.version,sys.argv)
 for m,n in [(4,3),(4,4),(4,5),(6,3)]:benchmark(m,n)
 obstruction()
 print(now())
if __name__=='__main__':main()
