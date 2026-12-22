"""Independent checks for Clebsch and uniform-weight local maximality."""
from itertools import combinations
from functools import lru_cache
from graphs import gph
E=gph()['Clebsch']
V=range(16)
N=[{j for j in V if (i^j).bit_count()>=3} for i in V]
def check(ok):
    if not ok: raise ValueError('check failed')
def inside(S):return [(i,j) for i,j in E if i in S and j in S]
families=set()
for a,b in E:
    left=set(V)-N[a]-N[b]
    tri=inside(left)
    check(not inside(N[a]) and not inside(N[b]) and len(left)==6)
    check(len(tri)==3 and {i for e in tri for i in e}==left)
    families.add(tuple(sorted(tri+[(a,b)])))
check(len(families)==10)
for family in families:
    check(len({i for e in family for i in e})==8)
check(set().union(*map(set,families))==set(E))
check(all(sum(any(i in e for e in F) for F in families)==5 for i in V))
rows=[]
for F in families:
    for skipped in F:
        rows.append({x for e in F if e!=skipped for x in e})
for i in V:
    for j in V:
        check(sum(i in r and j in r for r in rows)==9*(i==j)-3*(j in N[i])+6)
print('10 matching families, 40 feasible triples, Gram matrix 9I-3A+6J checked.')
# Exact dynamic program for all three-colour assignments, including empty classes.
internal=[0]*65536
for m in range(1,65536):
    bit=m&-m
    v=bit.bit_length()-1
    internal[m]=internal[m-bit]+sum((m>>u)&1 for u in N[v])
best=40
for m in range(65536):
    if internal[65535^m]>=best:continue
    a=m
    while True:
        best=min(best,internal[65535^m]+internal[a]+internal[m^a])
        if not a:break
        a=(a-1)&m
check(best==3)
print('Subset dynamic program: D3(Clebsch) =',best)
