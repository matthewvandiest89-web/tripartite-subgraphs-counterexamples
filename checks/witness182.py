"""Own check of the 182-edge colouring: the edges are read from the definition of the package graph, rebuilt here."""
import itertools,sys
w=[0]
for i in range(12): w+=[x^(0xae3<<i) for x in w]
B=[{j-1 for j in range(1,23) if x>>j&1} for x in w if x&1 and bin(x).count('1')==7]; assert len(B)==77
E=[(0,1+i) for i in range(22)]+[(1+p,23+k) for k,b in enumerate(B) for p in b]+[(23+a,23+b) for a,b in itertools.combinations(range(77),2) if not B[a]&B[b]]
# the package numbers the blocks in the order of its own loop: same order as the list w above
N=[set() for _ in range(100)]
for a,b in E:N[a].add(b);N[b].add(a)
assert len(E)==1100 and all(len(N[a]&N[b])==(0 if b in N[a] else 6) for a,b in itertools.combinations(range(100),2))
for l in open(sys.argv[1]):
    if l.startswith('HigmanSims'): c=l.split()[-1]; print('HS colouring: classes',[c.count(k) for k in '012'],'monochromatic edges',sum(c[a]==c[b] for a,b in E))
