"""Exact checks of the statements of Sections 1-3 that are not about the certificate. Usage: python3 audit_small.py"""
from fractions import Fraction as F
from itertools import combinations, product
import sympy as sp
V=[sum(1<<i for i in c) for r in(0,2,4) for c in combinations(range(5),r)]; pc=lambda x:bin(x).count('1'); n=16
A=[[int(pc(a^b)==4) for b in V] for a in V]; E=[(i,j) for i in range(n) for j in range(i) if A[i][j]]
assert len(E)==40 and all(sum(r)==5 for r in A) and all(sum(x*y for x,y in zip(A[i],A[j]))==(0 if A[i][j] else 2) for i in range(n) for j in range(i))
ind=[S for S in range(1<<n) if not any(S>>i&1 and S>>j&1 for i,j in E)]; five=[S for S in ind if pc(S)==5]
assert max(map(pc,ind))==5 and sorted(five)==sorted(sum(A[i][j]<<j for j in range(n)) for i in range(n)); print('Lemma 3 ok')
fam=set()
for S,T in combinations(five,2):
    if not S&T:
        R=[v for v in range(n) if not (S|T)>>v&1]; e=[(i,j) for i,j in E if i in R and j in R]; assert len(e)==3 and len({v for x in e for v in x})==6
        u=[i for i in range(n) if sum(A[i][j]<<j for j in range(n)) in(S,T)]; assert A[u[0]][u[1]]; fam.add(frozenset(e+[(max(u),min(u))]))
cov=[sum(any(v in x for x in M) for M in fam) for v in range(n)]; assert len(fam)==10 and all(len({v for x in M for v in x})==8 for M in fam) and set(cov)=={5}; print('Lemma 4 and the ten matchings of Prop. 6 ok')
bad=[k for k in range(1,2000) if 121*3*(k//16)**2<=k*k]; print('largest n not covered by the padded blow-up:',max(bad),'; smaller n that do work:',[k for k in range(1,80) if k not in bad]); assert max(bad)==79
p,R=sp.symbols('p R'); f=1500*p**2-400*p+500*p*(1-p)*(1-2*p)/(sp.Rational(26,5)-6*p); L=sp.Rational(25,144)*(3281*p-835)
assert sp.simplify(f-L-125*(3*p-1)**2*(2171-2560*p)/(144*(13-15*p)))==0
g=1500*p**2-400*p-L; assert g.subs(p,sp.Rational(1,2))>0 and sp.diff(g,p).subs(p,sp.Rational(1,2))>0
assert sp.Rational(25,144)*(3281-3*835)==sp.Rational(2425,18)>134; print('Prop. 8 algebra ok: 2425/18')
assert F(3,256)>F(1,121) and F(3,256)>F(10,854) and F(172,10000)>F(10,582) and F(1,64)<F(43,2500) and F(27,2000)>F(3,256); print('numerical comparisons ok')
