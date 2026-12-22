"""D_3(Higman-Sims) >= 158: exact check of the certificate, independent of the search programs. Integers only.
The graph is built from the extended Golay code (Steiner system S(3,6,22)). For a 3-colouring and a vertex z let A be the class of z,
f = +1/-1 on the two other classes and 0 on A, N = N(z), R = non-neighbours of z other than z,
x=|N&A|, y=|R&A|, u(v) = 6 f(v) + sum_{r in R, r~v} f(r) for v in N, and
  T(z) = 169320 + 13854 x - 13046 y + 99(43x^2-14xy+3y^2) + 59 (sum f)^2 + 5 (22 sum_N u^2 - (sum_N u)^2).
Claim 1: T(z) >= 0.   Claim 2: sum_z T(z) = 50000 P1 - 15701700, P1 = number of ordered monochromatic adjacent pairs."""
import itertools, numpy as np
from fractions import Fraction as Fr
g=0b101011100011; w=[0]
for i in range(12): w+=[x^(g<<i) for x in w]
w=[x|((bin(x).count('1')&1)<<23) for x in w]
assert sorted({bin(x).count('1') for x in w})==[0,8,12,16,24]
B=[[i for i in range(22) if x>>i&1] for x in w if bin(x).count('1')==8 and x>>22==3]; assert len(B)==77
n=100; A=np.zeros((n,n),dtype=np.int64)
def e(a,b):A[a,b]=A[b,a]=1
for p in range(22): e(0,1+p)
for i,b in enumerate(B):
    for p in b: e(1+p,23+i)
    for j in range(i):
        if not set(b)&set(B[j]): e(23+i,23+j)
I=np.eye(n,dtype=np.int64); N=1-A-I
assert (A@A==22*I+6*N).all()                                                    # srg(100,22,0,6)
T3=np.einsum('ia,ib,ic->abc',A,A,A); W=np.einsum('ab,bc,ac->abc',N,N,N); assert set(T3[W==1])=={2}
print('graph: srg(100,22,0,6), three pairwise non-adjacent vertices have exactly 2 common neighbours')
# Claim 1: the part in x,y is a positive semidefinite form in (1,x,y): exact principal minors
C=[[Fr(169320),Fr(6927),Fr(-6523)],[Fr(6927),Fr(99*43),Fr(-693)],[Fr(-6523),Fr(-693),Fr(297)]]
d=lambda S:C[S[0]][S[0]] if len(S)==1 else C[S[0]][S[0]]*C[S[1]][S[1]]-C[S[0]][S[1]]**2 if len(S)==2 else sum(C[0][i]*(C[1][(i+1)%3]*C[2][(i+2)%3]-C[1][(i+2)%3]*C[2][(i+1)%3]) for i in range(3))
m=[d(S) for k in(1,2,3) for S in itertools.combinations(range(3),k)]; assert min(m)>0; print('claim 1: principal minors',*m)
# Claim 2 symbolically: coefficients of (1, P1, P2, S2, S1, S0)
v=lambda *t:np.array(t,dtype=object)
xx,xy,yy=v(0,1,0,1,0,0),v(0,0,0,1,1,0),v(0,0,1,0,1,1)
ff,gg=v(2200,-1,0,0,0,0),v(7700,0,-1,0,0,0)
nn,ra,rn,aa,rr=v(-46200,42,12,-3,0,0),v(-46200,63,6,-3,0,0),v(-123200,56,48,0,-3,0),v(-123200,112,32,0,-3,0),v(-462000,0,240,0,0,-3)
X2,XY,Y2=ff+nn,ra+rn,gg+aa+rr
tot=v(16932000,13854,-13046,0,0,0)+99*(43*xx-14*xy+3*yy)+59*(X2+2*XY+Y2)+5*(22*(36*ff+12*ra+6*gg+2*rr)-(36*X2+72*XY+36*Y2))
print('claim 2: sum T =',tot); assert list(tot)==[-15701700,50000,0,0,0,0]
rng=np.random.default_rng(5); lo=None
for t in range(200):
    c=rng.integers(0,3,n) if t%2 else np.sort(rng.integers(0,3,n)); P1=int((A*(c[:,None]==c)).sum()); s=0
    for z in range(n):
        a=(c==c[z]).astype(np.int64); f=(c==(c[z]+1)%3).astype(np.int64)-(c==(c[z]+2)%3); x=int(A[z]@a);y=int(N[z]@a); u=(6*f+A@(N[z]*f))[A[z]==1]
        q=169320+13854*x-13046*y+99*(43*x*x-14*x*y+3*y*y)+59*int(f.sum())**2+5*(22*int(u@u)-int(u.sum())**2); assert q>=0; s+=q
    assert s==50000*P1-15701700
print('200 colourings: both claims confirmed')
print('P1 >= 15701700/50000 > 314 and P1 is even, so D_3 >= 158; 121*158 =',121*158,'> 10000 ; 256*158 =',256*158,'> 30000')
