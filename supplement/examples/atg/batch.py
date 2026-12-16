"""A simultaneous all-exponent proof on the same three slabs; integer checks only."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from slabs import Model,offset,source,opts,now
from itertools import product
from math import prod

def expand(arrays):
 return sorted((prod(x) for x in product(*arrays)),reverse=True)

def logorder(src,dst):
 x=expand(src);y=expand(dst)
 assert len(x)<=len(y)
 a=b=1
 for p,q in zip(x,y):
  assert 0<p and 0<q
  a*=p;b*=q
  assert a<=b
 print('sorted prefix products passed',len(x),'of',len(y),'final checked lengths (bits)',a.bit_length(),b.bit_length())
def main():
 print(now(),sys.version,sys.argv)
 M=Model(6,3);g=offset(6,3,M)
 S=source(M,g,[0,2,4,6])
 T=opts(3,'full')['HHH']
 assert S[1]==T
 a=[1,1,2,2];b=[2,2,1,1];c=[1]*4;d=[4,3,2,1]
 assert S[0][0]==(1,2,4,6)and [r[-1]for r in S[2]]==b
 assert T[0]==(1,2,3,4)and [r[-1]for r in T]==d
 K=[[20,0,0,0],[4,16,0,0],[3,7,3,7],[0,0,12,8]]
 assert [sum(k)for k in K]==[20]*4
 assert [2*sum(x*y for x,y in zip(a,r))for r in zip(*K)]==[60]*4
 print(M.grid(g),'balanced prefix',K)
 X=[[3*v for v in b[i:]]for i in range(4)]
 Y=[[2*v for v in d[i:]]for i in range(4)]
 logorder([X[0]],[Y[0]])
 logorder([X[1]]*5,[Y[0]]+[Y[1]]*4)
 distributions=[[29,26,24,21],[37,33,30],[53,47],[100]]
 z=prod(den**(k*den)for k,D in zip(K[2],distributions)for den in D)
 w=prod(r**(k*den)for k,D,J in zip(K[2],distributions,Y)for den,r in zip(D,J))
 assert all(sum(D)==100 and len(D)==len(J)for D,J in zip(distributions,Y))
 assert z*2**2000<100**2000 and w>3**2000
 print('weighted AM-GM strict',100**2000//(z*2**2000),w//3**2000,'(floors of ratios)')
 assert 4**3*2**2>3**5
 print('last row',4**3*2**2,3**5)
 print(now())
if __name__=='__main__':main()
