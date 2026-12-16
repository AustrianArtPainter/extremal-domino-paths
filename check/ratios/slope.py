"""Auxiliary geometric weights and a negative limiting comparison one step further."""
from itertools import accumulate
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from series import coefficients,numerator,name

N = 420


def evaluate(p,a,b):
    return sum(c*a**i*b**(len(p)-1-i) for i,c in enumerate(p))


def geometric(j,d,a,b):
    p = numerator(j,d)
    g = coefficients(j,d,N)
    sums = list(accumulate(v*a**i*b**(N-i) for i,v in enumerate(g)))
    least = min(sums[1:])
    assert least*10**6>80*b**N
    # Weighted tail bound in units b^N.
    norm5 = evaluate(tuple(map(abs,p)),3,5)
    top = a**(N+1)*5**(N+2-len(p))*norm5*25**18
    bot = b*3**(N+1)*16**17
    assert 10**14*top<bot*b**N and sums[-1]*bot>top
    print(name(j,d),'argmin',sums.index(least),'prefix floor at 1e12',least*10**12//b**N,
          'tail ceiling at 1e14',(top*10**14+bot*b**N-1)//(bot*b**N))


if __name__=='__main__':
    for a,b in [(1000,1997),(320,639)]:
        print('geometric ratio',a,b)
        for j in range(1,4):
            for d in range(1,10):
                geometric(j,d,a,b)
    p = numerator(3,2)
    assert evaluate(p,320,639)>0
    assert evaluate(p,319,637)<0
    print('j3d2 signed numerator P(319/637) scaled by 637^degree',evaluate(p,319,637))
