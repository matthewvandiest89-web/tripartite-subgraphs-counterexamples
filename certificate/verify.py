"""Standalone integer verifier. No LP solver or nonstandard libraries required."""
from pathlib import Path
from itertools import combinations
from math import comb
import json
from graphs import gph

ROOT = Path(__file__).resolve().parent
SCALE = 10**12
def check(ok):
    if not ok: raise ValueError("Check failed")

def verify_graphs():
    graphs=gph()
    seen=set()
    for line in (ROOT/'witnesses').read_text().splitlines():
        name,n,b,_,digits=line.split()
        n,b=int(n),int(b)
        E=graphs[name];seen.add(name)
        check(len(digits)==n and set(digits)<=set('012'))
        N=[set() for _ in range(n)]
        for u,v in E:
            check(0<=u<n and 0<=v<n and u!=v and v not in N[u])
            N[u].add(v);N[v].add(u)
        check(all(not (N[u]&N[v]) for u,v in E))
        check(sum(digits[u]==digits[v] for u,v in E)==b)
        if name=='HigmanSims':
            check(n==100 and b==182 and all(len(q)==22 for q in N))
            check(all(len(N[u]&N[v])==(0 if u in N[v] else 6)
                      for u,v in combinations(range(n),2)))
        print(name,n,'vertices, witnessed upper bound',b)
    check(seen==set(graphs))

def size_cases():
    for a in range(34):
        for b in range(a,(100-a)//2+1):
            s=(a,b,100-a-b)
            if 15*sum(t*t for t in s)-40000<=17100:
                yield s

def states():
    for a in range(23):
        for b in range(23-a):
            d=(a,b,22-a-b)
            for i in range(3):
                if d[i]==min(d):
                    yield i,d

def extras(s):
    # Row form sum f <= rhs. Tuples encode (family, color, k, h, M, factor, rhs).
    for i,t in enumerate(s):
        for k in range(18,min(t,22)+1):
            M=next((r-1 for r in range(1,10) if r*k>t+6*comb(r,2)),100)
            if M>1:
                for h in range(1,6):
                    a=max(0,2*k-t)*max(0,h-t+2*k-6)
                    if a:yield ('pair',i,k,h,M,a,a)
            for h in range(1,k-15):
                q=t-k
                L=max((k-16)*q,5*q-5*comb(22-k,2))
                a=L-h*q
                if a>0:yield ('single',i,k,h,M,a,0)

def f(row,j,d):
    kind,i,k,h,M,a,_=row
    if kind=='pair':
        return a*(d[i]>=k)-(M-1)*(j==i)*max(0,h-d[i])
    return a*(d[i]==k)-M*(j==i)*max(0,d[i]-h)

def rhs(s):
    return [*s,0,0,0,*[20*t+6*t*t for t in s],0,0,0,0]

def identities(s,j,d):
    x=[int(i==j) for i in range(3)]
    t=[b-2*a for a,b in zip(x,d)]
    z=[5*b-a for a,b in zip(s,t)]
    return [*x, *[x[u]*d[v]-x[v]*d[u] for u,v in combinations(range(3),2)],
            *[t[i]**2+10*x[i]*d[i] for i in range(3)],
            *[v**3 for v in z], z[0]*z[1]*(z[0]-z[1])]

def dot(a,b):
    check(len(a)==len(b))
    return sum(i*j for i,j in zip(a,b))

def verify():
    cert=json.loads((ROOT/'dual.json').read_text())
    worst=None
    for s in size_cases():
        key=','.join(map(str,s))
        y,w=cert.pop(key)
        rows=list(extras(s))
        check(len(y)==13 and all(type(t)==int for t in y))
        check(all(type(a)==int and type(v)==int and 0<=a<len(rows) and v<=0 for a,v in w))
        reduced=[(rows[a],v) for a,v in w]
        val=dot(y,rhs(s))+sum(row[-1]*v for row,v in reduced)
        # No reliance on exact feasibility of rounded floating point output
        delta=min(SCALE*d[j]-dot(y,identities(s,j,d))-
                  sum(v*f(row,j,d) for row,v in reduced) for j,d in states())
        exact=val+100*delta
        check(exact>342*SCALE)
        worst=min(worst or (exact,s),(exact,s))
    check(not cert)
    print('Size triples:',len(list(size_cases())), 'local states:',len(list(states())))
    print('Minimum exact lower bound on twice the cost:',worst[0],'/',SCALE,'at',worst[1])
    print('All checks passed. 172 <= D3(Higman-Sims) <= 182.')
if __name__=='__main__':
    verify_graphs()
    verify()
