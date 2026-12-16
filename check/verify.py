"""Portable verifier for the released, fixed finite proof. Python 3.10+.
No calls to the searcher. Full mode streams all fifty-six trees to intervals.cpp.
"""
from pathlib import Path
import argparse
import hashlib
import json
from math import comb
import os
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/"certificates"
def require(cond, *why):
    if not cond:
        raise ValueError(why)
def sha(data):
    return hashlib.sha256(data).hexdigest()
def read(p):
    return json.loads(p.read_bytes())
def digests():
    covered=set()
    for line in (ROOT/"SHA256SUMS").read_text().splitlines():
        h,name=line.split('  ',1)
        path=ROOT/name
        require(path.resolve().is_relative_to(ROOT) and name not in covered and not path.is_symlink(),name)
        require(sha(path.read_bytes())==h,'file hash',name)
        covered.add(name)
    print('Manifest entries checked:',len(covered))

def audits():
    folder=ROOT/'verification'
    for name,h in read(folder/'sources.json').items():
        require(sha((ROOT/name).read_bytes())==h,name)
    targets=set()
    for p in sorted(folder.glob("*.json")):
        if p.stem=="sources": continue
        d=read(p)
        deps=d["axioms_by_target"]
        require(d['exporter']['targets']==list(deps),p)
        require(set(sum(deps.values(),[]))<=set(['propext','Classical.choice','Quot.sound']),p)
        targets.update(deps)
        tests={row['id']:row for row in d['commands']}
        for name in ('leanchecker','leanchecker-paranoid','lean4lean','con-leche','con-ron','nanoda_bin'):
            require(tests['accept-'+name]['status']==0 and tests['reject-'+name]['status']!=0,p,name)
        require(tests['fresh']['status']==0,p)
    require(len(targets)==144)
    print('Lean source hashes and recorded outcomes checked. Distinct targets:',len(targets))

def regular(m,n):
    s=n//2
    return sum(comb(i+s,i) for i in range(m,-1,-2)) if n%2 else comb(m+s,m)

def placement(m,n,r):
    """Count paths in a concrete tiling or (odd area) graph with a corner singleton."""
    require(len(r)==n//2 and all(0<=a<=m//2 for a in r) and r==sorted(r,reverse=True),m,n,r)
    used=set()
    missing=set()
    def mark(i,j):
        require(0<=i<m and 0<=j<n and (i,j) not in used,'overlap',i,j)
        used.add((i,j))
    def put(i,j,v):
        mark(i,j)
        mark(i+1-v,j+v)
        missing.add((i+1-v,j+v,1-v))
    for j,a in enumerate(r):
        if m%2: put(0,2*j,1)
        for i in range(m//2):
            v=int(i<a)
            put(2*i+m%2,2*j,v)
            put(2*i+m%2+v,2*j+1-v,v)
    if n%2:
        for i in range(m%2,m,2): put(i,n-1,0)
        if m%2:
            mark(0,n-1)
            missing.add((0,n,0))
    require(len(used)==m*n,'uncovered')
    for i in range(m):
        for j in range(n):
            require(len(missing.intersection(((i,j,0),(i,j+1,0),(i,j,1),(i+1,j,1))))==1,'square')
    dp=[[0]*(n+1) for i in range(m+1)]
    dp[0][0]=1
    for i in range(m+1):
        for j in range(n+1):
            if i and (i-1,j,0) not in missing: dp[i][j]+=dp[i-1][j]
            if j and (i,j-1,1) not in missing: dp[i][j]+=dp[i][j-1]
    return dp[m][n]

def tail():
    def F(i,s): return comb(i+s,i) if i>=0 else 0
    def J(i,s): return sum(F(h,s) for h in range(i,-1,-2))
    # The four branch slacks in order of height 2s+1 and 2s+2.
    for m in range(1,23):
        xs=[]
        for s in range(16,16+m+1):
            require(J(m,s)==J(m-1,s)+J(m,s-1)==F(m,s)+J(m-2,s))
            require(F(m,s+1)==F(m-1,s+1)+F(m,s))
            xs.append(F(m,s+1)-J(m,s)-F(m-2,s+1))
        for r in range(m+1):
            require(xs[0]>0 if r<m else xs[0]==0,'tail',m,r)
            xs=[b-a for a,b in zip(xs,xs[1:])]
    print('Polynomial tails checked for all widths 1..22 at base semiheight 16.')

def verify(mode,exe=None):
    record=read(DATA/'index.json')
    trees={tuple(a['board']):a for a in record['trees']}
    witnesses={tuple(a['board']):a for a in record['placements']}
    require(len(trees)==56 and len(witnesses)==116)
    known={}
    used=set()
    caps=direct=branches=evens=0
    replays=0
    for p in range(55):
        for m in range(min(22,p//2)+1):
            n=p-m
            if n>32: continue
            b=(m,n)
            if m==0: known[b]=1; continue
            if m<=14:
                z={(12,12):18666,(14,14):118008}.get(b,regular(m,n))
                r=[m//2]*(n//2)
                if b in ((12,12),(14,14)): r[-1]=0
            else:
                z=witnesses[b]['value']
                r=witnesses[b]['witness']
                evens+=int(m*n%2==0)
            require(z==placement(m,n,r),'physical lower bound',b,r)
            if n>=31: require(z==regular(m,n),'tail anchor',b)
            def earlier(i,j):
                require(i+j<p,'circular input')
                return known[min(i,j),max(i,j)] if min(i,j)>=0 else 0
            upper=max(earlier(m-1,n)+earlier(m,n-2),earlier(m,n-1)+earlier(m-2,n))
            require(upper>=z,'contradiction',b)
            if b in trees:
                require(upper>z,'unnecessary tree',b)
                used.add(b)
                row=trees[b]
                raw=(DATA/f'{m}-{n}.tree').read_bytes()
                header,body=raw.split(b'\n',1)
                require(list(map(int,header.split()))==[m,n,z,row['splits']] and row['value']==z and
                        sha(raw)==row['sha256'],'tree header or checksum',b)
                pairs=[(i,j) for i in range(m+1) for j in range(i,n+1) if (i,j)!=b]
                vals=[earlier(i,j) for i,j in pairs]
                inp=header+b'\n'+' '.join(map(str,vals)).encode()+b'\n'+body
                if m>14:
                    rawcap=(DATA/f'{m}-{n}.in').read_bytes()
                    require(sha(rawcap)==row['in_sha256'] and sha(inp)==row['input_sha256'],'replay input hash',b)
                    tab=[list(map(int,t.split())) for t in rawcap.splitlines()]
                    require(tab[:-1]==[[i,j,v] for (i,j),v in zip(pairs,vals)],'predecessors',b)
                    require(tab[-1][:2]==[m,n] and 0<tab[-1][2]<=z,'unused search seed',b)
                    caps+=len(vals)
                    branches+=1
                if mode=="full" or mode=="small" and m<=14 or mode=="sample" and b in ((4,4),(12,12),(15,17),(22,26)):
                    a=list(map(int,subprocess.check_output([exe],input=inp).split()))
                    require(a[:5]==[m,n,z,upper,row['splits']] and a[5]==row['leaves'] and a[10]==row['mirrored_leaves'],'leaf result',b,a)
                    replays+=1
                    print('Verified tree',m,n,'bound',z,'leaves',a[5],'reflections',a[10],flush=True)
            else:
                require(z==upper,'missing proof tree',b)
                direct+=m>14
            known[b]=z
    require(used==set(trees) and (caps,direct,branches,evens)==(7679,84,32,86))
    require(known[12,12]==18666>comb(18,6)==18564 and known[22,22]==205970021)
    require(sum((i+1)*comb(17-2*i,5) for i in range(7))==18666)
    require(replays==dict(quick=0,small=24,full=56,sample=4)[mode],replays)
    tail()
    print('Checked all placements, direct inequalities and 7679 strict predecessor entries.')
    print('Trees replayed in this run:',replays,'of 56. Lean was not rerun.')
    if replays<56: print('Unreplayed tree bounds rely on the archived evidence.')

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('mode',nargs='?',choices=['quick','sample','small','full'],default='quick')
    args=cli.parse_args()
    digests()
    audits()
    if args.mode=='quick': verify(args.mode)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            exe=Path(tmp)/"intervals"
            subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++20',str(ROOT/'check/intervals.cpp'),'-o',str(exe)],check=True)
            verify(args.mode,exe)
