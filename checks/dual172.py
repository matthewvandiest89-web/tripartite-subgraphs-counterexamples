"""Own checker for D_3(Higman-Sims) >= 172, written from the text of the report (not from its verify.py); integers only.
Usage: dual172.py dual.json.  Everything is evaluated through explicit row vectors over the 300 states."""
import json, sys, itertools
from math import comb
Q=10**12
state=[(j,(a,b,22-a-b)) for a in range(23) for b in range(23-a) for j in range(3) if (a,b,22-a-b)[j]==min(a,b,22-a-b)]
assert len(state)==300
cost=[d[j] for j,d in state]
def equalities(s):
    R=[]
    for i in range(3): R.append(([int(j==i) for j,d in state],s[i]))                                      # class sizes
    for i,k in((0,1),(0,2),(1,2)): R.append(([(j==i)*d[k]-(j==k)*d[i] for j,d in state],0))              # cross edges
    for i in range(3):                                                                                  # (A-2)^2=20I-10A+6J
        R.append(([(d[i]-2*(j==i))**2+10*(j==i)*d[i] for j,d in state],20*s[i]+6*s[i]**2))
    z=[[5*(d[i]-2*(j==i))-s[i] for i in range(3)] for j,d in state]                                      # -50 P x_i
    for i in range(3): R.append(([v[i]**3 for v in z],0))
    R.append(([v[0]*v[0]*v[1]-v[0]*v[1]*v[1] for v in z],0))
    return R
def inequalities(s):
    R=[]
    for i in range(3):
        for k in range(18,min(s[i],22)+1):
            M=100
            for r in range(1,10):                         # r vertices with >=k neighbours in a class of size s: union too large
                if r*k-6*r*(r-1)//2>s[i]: M=r-1; break
            if M>1:
                for h in range(1,6):
                    p=2*k-s[i]; q=h-(s[i]-2*k+6)
                    if p>0 and q>0: R.append(([p*q*(d[i]>=k)-(M-1)*(max(h-d[i],0) if j==i else 0) for j,d in state],p*q))
            for h in range(1,k-15):
                y=s[i]-k; low=max((k-16)*y,6*y-(y+5*comb(22-k,2))); a=low-h*y
                if a>0: R.append(([a*(d[i]==k)-M*(max(d[i]-h,0) if j==i else 0) for j,d in state],0))
    return R
# derivation sanity: in every state the own-colour degree is at most 7, so vertices with d>=18 lie outside the class
assert max(cost)==7
cert=json.load(open(sys.argv[1])); done=0; worst=None
for s0 in range(0,34):
    for s1 in range(s0,101):
        s2=100-s0-s1
        if s2<s1: break
        s=(s0,s1,s2)
        # spectral: cost >= sum(1500 p^2 - 400 p) = (15 sum s^2 - 40000)/100
        if 15*(s0*s0+s1*s1+s2*s2)-40000>17100: continue
        y,w=cert['%d,%d,%d'%s]; E=equalities(s);U=inequalities(s); assert len(y)==13 and all(type(v) is int for v in y)
        acc=[Q*c for c in cost]; rhs=0
        for m,(row,b) in zip(y,E): acc=[p-m*q for p,q in zip(acc,row)]; rhs+=m*b
        for idx,m in w:
            assert type(m) is int and m<=0 and 0<=idx<len(U); row,b=U[idx]; acc=[p-m*q for p,q in zip(acc,row)]; rhs+=m*b
        val=rhs+100*min(acc); assert val>342*Q,s; done+=1; worst=min(worst or(val,s),(val,s))
assert done==len(cert)==153
print('153 size triples: 2 D_3 >',342,'; smallest bound',worst[0],'/ 10^12 at',worst[1],'=> D_3 >= 172')
