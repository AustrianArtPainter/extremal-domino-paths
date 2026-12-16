"""Exact algebra and local checks for beta.md. No board search."""
from fractions import Fraction as Q
from math import comb
import sympy as sy

x,u,t,j,h = sy.symbols("x u t j h")
for e in (0,1):
    H=2*t+e
    r=t*((H+u-1)*(H+u-2)/H/(H-1)-1)
    assert sy.cancel(r-(u-1)-(u-1)*(u-2*e)/2/(2*t+2*e-1))==0
print("both adjacent quotient identities exact")
for a, U, D in (("u >= 5", u+5, 3*(u+5)/sy.Integer(10)),
                 ("u = 3,4", u+3,(u+3)/sy.Integer(4)),
                 ("u = 2", sy.Integer(2), j/(x+1+2*j))):
    l=(U*j+x*D)/(j-D)
    f=sy.cancel((j-1)*l-(l-U)*(x+l))
    p,q=sy.fraction(sy.cancel(f.subs(j,t+21*(x+2*U)/sy.Integer(50))))
    for typ, part in [('num',p),('den',q)]:
        P=sy.Poly(part,x,u,t)
        assert min(P.coeffs())>0 and P.coeff_monomial(1)>0
        print(a,typ,len(P.terms()),'terms, min',min(P.coeffs()),'constant',P.coeff_monomial(1))
def C(x,k):
    m=Q(1)
    for i in range(k):
        m*=(x+i)/(i+1) if isinstance(x,Q) else Q(x+i,i+1)
    return m if k>=0 else Q(0)

def local(x,u,j,e,a,c):
    T=range(j+1)
    p=[C(x,j-t)*comb(u-1+2*t+e,u-1)*(a<=t<c) for t in T]
    s=sum(i*q for i,q in enumerate(p))/sum(p)
    left=sum(C(x,j-1-t)*comb(u+2*t+e,u)*(a<=t<c) for t in T)/sum(
             C(x,j-t)*comb(u+2*t+e,u)*(a<=t<c) for t in T)
    right=sum(C(x+2,j-1-t)*comb(u-1+2*t+e,u-1)*(a<=t<c) for t in T)/sum(
             C(x+2,j-t)*comb(u-1+2*t+e,u-1)*(a<=t<c) for t in T)
    if s:
        lam=x*s/(j-s)
        m=x+lam
        b=[C(x,j-t)*C(lam,t) for t in T]
        assert sum(i*q for i,q in enumerate(b))==s*sum(b)
        for v in T:
            f=lambda P:sum(max(i-v,0)*q for i,q in enumerate(P))/sum(P)
            assert f(p)<=f(b)
        L= j/(j+m-1)*(u+e+2*(j-1)*lam/m)/(u+e+2*j*lam/m)
        R= j/(j+m+1)
        assert left>=L and right<=R and ((L>=R)==(lam<=u+e+(j-1)*s/j))
        d=Q(sum(comb(u,2*i+e)*max(i,a) for i in range(u+1)),2**(u-1))
        assert s<=(u*j+x*d)/(x+u)
    assert 50*j<21*(x+2*u) or left>=right
    print((x,u,j,e,a,c),'s',s,'1/g',left,right,'ok',left>=right)
for v in [(1,2,3,0,0,4),(1,2,4,1,0,1),(7,3,6,1,0,7),
          (5,4,6,0,0,5),(1,5,5,0,1,6),(2,8,8,1,1,5),
          (3,11,11,1,2,12),(30,2,15,0,0,16),(1,33,3,0,0,4)]:
    local(*v)
