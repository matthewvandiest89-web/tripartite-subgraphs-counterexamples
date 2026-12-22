"""Method 2, independent of enumerate.c: other model of the graph (even subsets of {1..5}, adjacent iff the symmetric
difference has size 4), counting by edge sets of vertex subsets. For every subset A, e(A) = edges inside A; the histogram is
obtained from all ordered pairs (A, B) of disjoint subsets as the counts of e(A)+e(B)+e(rest). Also checks the structure
used in the proof."""
import numpy as np, itertools
V=[s for s in range(32) if bin(s).count('1')%2==0]; n=16
adj=[sum(1<<j for j in range(n) if bin(V[i]^V[j]).count('1')==4) for i in range(n)]
pc=lambda x:bin(x).count('1')
assert all(pc(a)==5 for a in adj)
assert {(adj[i]>>j&1, pc(adj[i]&adj[j])) for i in range(n) for j in range(n) if i!=j}=={(1,0),(0,2)}
e=np.zeros(1<<n,dtype=np.int64)
for A in range(1,1<<n):
    v=A.bit_length()-1; e[A]=e[A^(1<<v)]+pc(adj[v]&A)
full=(1<<n)-1; hist=np.zeros(64,dtype=np.int64)
for A in range(1<<n):
    R=full^A; bits=[1<<i for i in range(n) if R>>i&1]; sub=np.zeros(1,dtype=np.int64)
    for b in bits: sub=np.concatenate([sub,sub+b])
    hist+=np.bincount(e[A]+e[sub]+e[R^sub],minlength=64)
print({int(m):int(c) for m,c in enumerate(hist) if c}, 'total', int(hist.sum()), 3**16)
ind=[A for A in range(1<<n) if e[A]==0]; al=max(map(pc,ind)); five=[A for A in ind if pc(A)==5]
print('independence number',al,'; independent 5-sets',len(five),'; all are neighbourhoods:',sorted(five)==sorted(adj))
for A,B in itertools.combinations(five,2):
    if A&B==0:
        i,j=adj.index(A),adj.index(B); R=full^A^B
        assert adj[i]>>j&1 and e[R]==3 and all(pc(adj[v]&R)==1 for v in range(n) if R>>v&1)
print('disjoint pairs:',sum(A&B==0 for A,B in itertools.combinations(five,2)),': neighbourhoods of adjacent vertices, rest a perfect matching')
