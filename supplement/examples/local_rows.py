"""Exact small obstructions for the two-row replacement rules."""
if not __debug__: raise SystemExit("Assertions required")

def grid(m,rows,cuts=None):
    if cuts is None:cuts={}
    d=[1]*(m+1)
    for y,row in enumerate(rows):
        assert all(i+1 not in row for i in row if i not in cuts.get(y,set()) and i not in cuts.get(y+1,set()))
        d=[v if i in row else 0 for i,v in enumerate(d)]
        for i in range(1,m+1):
            if i-1 not in cuts.get(y+1,set()):
                d[i]+=d[i-1]
    return d

def choices(m):
    if m==0:
        yield ()
    for i in (1,2):
        if i<=m:
            for tail in choices(m-i):yield (i,)+tail

def six(r,mid):
    m=4*r+3
    bot=(2,)*r+(1,)+(2,)*(r+1)
    rows=[];cuts={}
    for blocks in (bot,mid,bot[::-1]):
        x=0
        row={0}
        cuts[len(rows)+1]=set()
        for w in blocks:
            if w==1:cuts[len(rows)+1].add(x)
            x+=w
            row.add(x)
        assert x==m
        rows.extend([row,row])
    return grid(m,rows,cuts)[-1]

def two_rows():
    lo=[{0,2},{0,5}]
    hi=[{9-x for x in S} for S in reversed(lo)]
    weights=grid(9,lo)
    assert weights==[1]*5+[3]*5
    assert grid(9,lo+[{0,2,5,7,9},{0,2,4,7,9}]+hi)[-1]==34
    ind=[{i for i in range(10) if z>>i&1} for z in range(1<<10) if not z&(z>>1)]
    assert max(grid(9,lo+[K,K]+hi)[-1] for K in ind)==33
    print('two_rows §1: 9x6 counterexample mixed=34, aligned=33, independent sets',len(ind))
    all_scores=[six(3,p) for p in choices(15)]
    assert len(all_scores)==987 and max(all_scores)==1415
    for r in range(7):
        a=six(r,(2,)*r+(3,)+(2,)*r)
        b=six(r,(2,)*(2*r+1)+(1,))
        assert 120*(a-b)==r**5+20*r**4+115*r**3+100*r*r-356*r-600
        print('two_rows fixed bands r,A,B',r,a,b)
    assert grid(15,[set(range(0,15,2))|{15}]*6,{1:{14},3:{14},5:{14}})[-1]==2083
    print('15x6: 987 middle tilings, max=1415 vs 1450; unfreezing witness=2083')

if __name__ == "__main__":
    two_rows()
