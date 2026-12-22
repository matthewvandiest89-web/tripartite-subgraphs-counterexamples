"""Section 3 (bound 135) checked symbolically, and the inequality e >= f(p) and all constraints of Section 4 on real vertex sets of the graph."""
import sympy as sp, numpy as np, itertools
from fractions import Fraction as F
p=sp.symbols('p'); f=1500*p**2-400*p+500*p*(1-p)*(1-2*p)/(sp.Rational(26,5)-6*p); L=sp.Rational(25,144)*(3281*p-835)
assert sp.simplify(f-L-125*(3*p-1)**2*(2171-2560*p)/(144*(13-15*p)))==0
assert sp.Rational(25,144)*(3281-3*835)==sp.Rational(2425,18) and 134<sp.Rational(2425,18)<135
g=1500*p**2-400*p-L; assert g.subs(p,sp.Rational(1,2))>0 and sp.diff(g,p).subs(p,sp.Rational(1,2))>0
assert 22**3+22*(-8)**3+77*2**3==0
ls=open('higman_sims_edges.txt').read().split('\n'); i=[k for k,l in enumerate(ls) if l.startswith('Higman-Sims ')][0]; v=list(map(int,ls[i+1].split()))
n=100;A=np.zeros((n,n),dtype=np.int64)
for a,b in zip(v[::2],v[1::2]):A[a,b]=A[b,a]=1
I=np.eye(n,dtype=np.int64);J=np.ones((n,n),dtype=np.int64); assert (A@A==16*I-6*A+6*J).all()
P=20*I-10*A+2*J; assert (P@P==100*P).all(); assert (np.einsum('va,vb,vc->abc',P,P,P)==0).all(); print('100P is 100 x projection; the cubic tensor vanishes in all 10^6 entries')
rng=np.random.default_rng(3)
for t in range(3000):
    s=int(rng.integers(1,51)); x=np.zeros(n,dtype=np.int64)
    if t%2: x[rng.permutation(n)[:s]]=1
    else:                       # sparse sets: greedy
        d=np.zeros(n)
        for _ in range(s): c=np.where(x==1,99,d+rng.random(n)); j=int(c.argmin()); x[j]=1; d+=A[j]
    e=int(x@A@x)//2; q=F(s,100); assert e>=1500*q*q-400*q+500*q*(1-q)*(1-2*q)/(F(26,5)-6*q)
print('identity, tangent and 3000 vertex sets: OK; 2425/18 = 134.7..., so D_3 >= 135; 256*135 =',256*135,'> 30000')
