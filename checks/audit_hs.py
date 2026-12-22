"""Third, separately written audit of 172 <= D_3(Higman-Sims) <= 182.  Exact integers only.
Usage: python3 audit_hs.py PKG   (PKG = unpacked project folder)
A  graph: check the Lean adjacency rows; an explicit isomorphism from the certificate numbering to the Lean numbering is constructed in B
B  upper bound 182: count on the Lean graph; local optimality of the witness
C  soundness test of every row used by the certificate, on real vertex sets of the graph
D  certificate: coverage of size triples, signs, weak duality per state, rounding
E  tampering: corrupted certificates must be rejected"""
import sys,re,json,random
from math import comb
P=sys.argv[1]; random.seed(1)
src=open(P+'/lean/D3/HSData.lean').read(); rows=[int(x,16) for x in re.findall(r'0x[0-9a-f]+',src)]; assert len(rows)==100
pc=lambda x:bin(x).count('1'); N=range(100); adj=lambda i,j:rows[i]>>j&1
assert all(adj(i,j)==adj(j,i) for i in N for j in N) and all(pc(rows[i]&rows[j])==(22 if i==j else 0 if adj(i,j) else 6) for i in N for j in N)
print('A graph (100,22,0,6), symmetric, loopless, triangle-free: ok; edges',sum(map(pc,rows))//2)
# graph of the supplied package: weight-7 words of the binary Golay code containing a fixed point -> 77 blocks; vertex 0, points 1..22, blocks 23..99
g=[0]
for i in range(12): g+=[x^(0xae3<<i) for x in g]
B=[{t-1 for t in range(1,23) if x>>t&1} for x in g if x&1 and pc(x)==7]; assert len(B)==77
pk=[0]*100
def e(u,v): pk[u]|=1<<v; pk[v]|=1<<u
for i in range(22): e(0,1+i)
for k,b in enumerate(B):
    for t in b: e(1+t,23+k)
    for l in range(k):
        if not b&B[l]: e(23+k,23+l)
assert all(pc(pk[i]&pk[j])==(22 if i==j else 0 if pk[i]>>j&1 else 6) for i in N for j in N)
# explicit isomorphism package -> Lean graph (backtracking with forced images)
def iso():
    order=[0]; 
    while len(order)<100: order.append(max((v for v in N if v not in order),key=lambda v:(sum(pk[v]>>u&1 for u in order),-v)))
    f={}
    def go(t,used):
        if t==100: return True
        v=order[t]; cand=((1<<100)-1)&~used
        for u in order[:t]: cand&=rows[f[u]] if pk[v]>>u&1 else ~rows[f[u]]
        while cand:
            x=(cand&-cand).bit_length()-1; cand&=cand-1; f[v]=x
            if go(t+1,used|1<<x): return True
            del f[v]
        return False
    assert go(0,0); return [f[v] for v in N]
f=iso(); assert sorted(f)==list(N) and all((pk[i]>>j&1)==adj(f[i],f[j]) for i in N for j in N)
w0=[l.split() for l in open(P+'/certificate/witnesses') if l.startswith('HigmanSims')][0][-1]; assert len(w0)==100 and set(w0)=={'0','1','2'}
assert sum(pk[i]>>j&1 and w0[i]==w0[j] for i in N for j in range(i))==182
w=['']*100
for i in N: w[f[i]]=w0[i]
w=''.join(w); cl=[sum(1<<v for v in N if w[v]==c) for c in '012']; mono=sum(pc(rows[v]&cl[int(w[v])]) for v in N); assert mono==364
assert all(pc(rows[v]&cl[int(w[v])])==min(pc(rows[v]&c) for c in cl) for v in N)
print('B witness: sizes',sorted(map(pc,cl)),'monochromatic edges',mono//2,'on the package graph and, via an explicit isomorphism, on the Lean graph')
print('  package labels = Lean labels:',pk==rows,'; no single recolouring improves the witness; same colouring in Lean labels:'); print('  '+w)

# ---- rows, written from Section 4 of the manuscript; a state is (own class j, degrees d)
def spectral(s,j,d):
    x=[int(j==i) for i in range(3)]; z=[5*(d[i]-2*x[i])-s[i] for i in range(3)]
    return x+[x[0]*d[1]-x[1]*d[0],x[0]*d[2]-x[2]*d[0],x[1]*d[2]-x[2]*d[1]]+[(d[i]-2*x[i])**2+10*x[i]*d[i] for i in range(3)]+[t**3 for t in z]+[z[0]*z[1]*(z[0]-z[1])]
def rhs_eq(s): return list(s)+[0]*3+[20*t+6*t*t for t in s]+[0]*4
def Mof(s,k): return next((r-1 for r in range(1,10) if r*k-6*comb(r,2)>s),100)
def labels(s):                       # order of the inequality rows used by the certificate
    out=[]
    for i in range(3):
        for k in range(18,min(22,s[i])+1):
            M=Mof(s[i],k)
            for h in range(1,6):
                a=max(2*k-s[i],0)*max(h-s[i]+2*k-6,0)
                if M>1 and a>0: out.append((4,i,k,h,a,M))
            q=s[i]-k; l=max((k-16)*q,5*q-5*comb(22-k,2))
            for h in range(1,k-15):
                if l-h*q>0: out.append((5,i,k,h,l-h*q,M))
    return out
def ineq(L,j,d):                     # row value; claim: sum over vertices <= bound(L)
    t,i,k,h,a,M=L; own=j==i
    return a*(d[i]>=k and not own)-(M-1)*(max(h-d[i],0) if own else 0) if t==4 else a*(d[i]==k and not own)-M*(max(d[i]-h,0) if own else 0)
bound=lambda L:L[4] if L[0]==4 else 0

# ---- C: equalities on arbitrary colourings, inequalities for arbitrary sets S (vertices with d>=k counted outside S)
tight=0;tested=0;active=0
def deg(c): return [tuple(pc(rows[v]&x) for x in c) for v in N]
for _ in range(300):
    pr=[random.random()+.05 for _ in range(3)]; col=random.choices(range(3),pr,k=100); c=[sum(1<<v for v in N if col[v]==i) for i in range(3)]; s=[pc(x) for x in c]; d=deg(c)
    assert [sum(t) for t in zip(*(spectral(s,col[v],d[v]) for v in N))]==rhs_eq(s)
for _ in range(6000):
    size=random.randint(20,50); S=0
    for v in random.sample(N,random.randint(1,4)): S|=rows[v]
    S&=~sum(1<<v for v in random.sample(N,random.randint(0,12)))
    while pc(S)>size: S&=~(1<<random.choice([v for v in N if S>>v&1]))
    while pc(S)<size: S|=1<<random.randrange(100)
    dd=[pc(rows[v]&S) for v in N]
    for L in labels((size,0,0)):
        val=sum(ineq(L,0 if S>>v&1 else 1,(dd[v],0,0)) for v in N); tested+=1; assert val<=bound(L),(L,val)
        active+=any(dd[v]>=L[2] and not S>>v&1 for v in N); tight+=val==bound(L)
print('C rows sound on real sets: 300 colourings (13 equalities each),',tested,'inequality tests,',active,'with a vertex of degree >= k,',tight,'tight')

# ---- D
states=[(j,(a,b,22-a-b)) for a in range(23) for b in range(23-a) for j in range(3) if (a,b,22-a-b)[j]==min(a,b,22-a-b)]
assert len(states)==len(set(states))==300
need=[(a,b,100-a-b) for a in range(101) for b in range(a,101) if 100-a-b>=b and 15*(a*a+b*b+(100-a-b)**2)-40000<=17100]
def check(cert):
    assert {tuple(map(int,k.split(','))) for k in cert}==set(need) and len(cert)==len(need); low=None; scale=10**12
    for s in need:
        y,u=cert['%d,%d,%d'%s]; L=labels(s); assert len(y)==13 and len({i for i,_ in u})==len(u)
        assert all(type(m) is int for m in y) and all(type(i) is int and 0<=i<len(L) and type(m) is int and m<=0 for i,m in u)
        const=sum(a*b for a,b in zip(y,rhs_eq(s)))+sum(m*bound(L[i]) for i,m in u)
        slack=min(scale*d[j]-sum(a*b for a,b in zip(y,spectral(s,j,d)))-sum(m*ineq(L[i],j,d) for i,m in u) for j,d in states)
        val=const+100*slack                 # 100 vertices, each contributes at least slack
        assert val>342*scale; low=min(low or (val,s),(val,s))
    return low
cert=json.load(open(P+'/certificate/dual.json')); low=check(cert)
print('D',len(need),'size triples covered exactly; smallest bound on 2m:',low[0],'/ 10^12 at',low[1],'> 342, so m > 171, m >= 172')
print('  rows actually used:',sorted({labels(tuple(map(int,k.split(','))))[i][:1]+labels(tuple(map(int,k.split(','))))[i][2:4] for k,(y,u) in cert.items() for i,_ in u}))
# ---- E
bad=0
for t in range(4):
    c=json.loads(json.dumps(cert)); k='%d,%d,%d'%low[1]
    if t==0: c[k][1][0][1]*=-1
    if t==1: c[k][0][0]-=10**11
    if t==2: del c[k]
    if t==3: c[k][0][9]*=-1
    try: check(c)
    except AssertionError: bad+=1
print('E corrupted certificates rejected:',bad,'of 4'); assert bad==4
print('ALL OK')
