from itertools import combinations
def hs():
    blocks=[]
    for i in range(4096):
        w=0
        for j in range(12):
            if (i>>j)&1:w^=0xae3<<j
        if w.bit_count()==7 and w&1:blocks.append(w>>1)
    assert len(blocks)==77
    return [(0,i) for i in range(1,23)]+[(i+1,23+j) for j,B in enumerate(blocks) for i in range(22) if (B>>i)&1]+[(23+i,23+j) for i,j in combinations(range(77),2) if not blocks[i]&blocks[j]]
def sub(E,V):
    D={v:i for i,v in enumerate(V)}
    return [(D[i],D[j]) for i,j in E if i in D and j in D]
def cut(E):
    return sub(E,sorted({i for e in E for i in e}-{0}-{j for i,j in E if i==0}))
def m(E):
    n=max(max(e) for e in E)+1
    return E+[(i,j+n) for a,b in E for i,j in [(a,b),(b,a)]]+[(n+i,2*n) for i in range(n)]
def gph():
    H=hs();M=cut(H)
    C=[(i,j) for i,j in combinations(range(16),2) if (i^j).bit_count()>=3]
    F=[(i,(i+1)%5) for i in range(5)]
    P=[(i,j) for i,j in combinations(range(10),2) if not list(combinations(range(5),2))[i][0] in list(combinations(range(5),2))[j] and not list(combinations(range(5),2))[i][1] in list(combinations(range(5),2))[j]]
    S=[(5*x+y,5*x+(y+1)%5) for x in range(5) for y in range(5)]+[(25+5*x+y,25+5*x+(y+2)%5) for x in range(5) for y in range(5)]+[(5*x+y,25+5*a+(a*x+y)%5) for x in range(5) for y in range(5) for a in range(5)]
    return dict(Clebsch=C,HigmanSims=H,M22=M,Gewirtz=sub(H,sorted(set(range(23,100))-{j for i,j in H if i==1})),HoffmanSingleton=S,Petersen=P,Grotzsch=m(F),Mycielski23=m(m(F)),Mycielski47=m(m(m(F))),Mycielski33=m(C))
if __name__=='__main__':
    for name,E in gph().items():
        n=max(max(e) for e in E)+1
        assert len(set(tuple(sorted(e)) for e in E))==len(E)
        N=[{v for e in E if i in e for v in e if v!=i} for i in range(n)]
        assert all(not N[i]&N[j] for i,j in E)
        print(name,n,len(E),*[x for e in E for x in e])
