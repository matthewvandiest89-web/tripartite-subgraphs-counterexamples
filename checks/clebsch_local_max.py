"""Uniform weights are a strict local maximum of min_c cost(c,w) on the Clebsch graph (sum of weights 1).
At w=1/16 every optimal colouring c has gradient (1/16)*g_c, g_c = degree vector in the monochromatic graph.  If sum_c g_c is constant
and the g_c span R^16, then for every d != 0 with sum d = 0:  sum_c g_c.d = 0 and not all g_c.d vanish, so some g_c.d < 0, and by
compactness the minimum drops at least linearly.  Everything here is exact integer arithmetic."""
from fractions import Fraction
n=16;S=(1,2,4,8,15);adj=[[u for u in range(v) if u^v in S] for v in range(n)];opt=[]
def go(v,c,m,used):
    if m>3:return
    if v==n: opt.append((m,c));return
    for x in range(min(used+1,3)): go(v+1,c+(x,),m+sum(c[u]==x for u in adj[v]),max(used,x+1))
go(0,(),0,0); assert min(m for m,_ in opt)==3
G=[]
for m,c in opt:
    g=[0]*n
    for v in range(n):
        for u in adj[v]:
            if c[u]==c[v]: g[u]+=1;g[v]+=1
    G.append(g)
tot=[sum(col) for col in zip(*G)]; assert len(set(tot))==1
M=[[Fraction(x) for x in g] for g in G];r=0
for col in range(n):
    p=next((i for i in range(r,len(M)) if M[i][col]),None)
    if p is None: continue
    M[r],M[p]=M[p],M[r]
    for i in range(r+1,len(M)):
        if M[i][col]:
            f=M[i][col]/M[r][col];M[i]=[a-f*b for a,b in zip(M[i],M[r])]
    r+=1
print(len(G),'optimal colourings up to renaming; gradient sum constant',tot[0],'; rank',r); assert r==16; print('STRICT LOCAL MAXIMUM: VERIFIED')
