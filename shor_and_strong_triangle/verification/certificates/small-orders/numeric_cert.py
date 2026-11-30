"""Integer rectangle inequalities and residual Boolean models for small orders."""
from itertools import combinations, product

from exact_model import thresholds


def validate_families(model,g,cliques,selectors):
    n=model.order
    assert cliques and selectors
    p,q=len(cliques[0]),len(selectors[0])
    assert p*q==n
    for family,mask,size in ((cliques,g,p),(selectors,g^model.all_classes,q)):
        adj=model.adj(mask)
        assert len(family)==len({tuple(s) for s in family})
        for clique in family:
            assert len(clique)==size and sorted(set(clique))==list(clique)
            assert all(type(x) is int and 0<=x<n for x in clique)
            assert all(adj[x]>>y&1 for x,y in combinations(clique,2))
    # Each cyclic sum tiling follows from the difference disjointness and p*q=n.
    return p,q


def validate_dual(n,cliques,selectors,k,scale,expected,weights):
    assert type(scale) is int and scale>0 and type(expected) is int
    value=[[0]*n for _ in range(n)]
    seen=set()
    for c,s,w in weights:
        assert type(c) is int and 0<=c<len(cliques)
        assert type(s) is int and 0<=s<len(selectors)
        assert type(w) is int and w!=0 and (c,s) not in seen
        seen.add((c,s))
        for x,y in product(cliques[c],selectors[s]):
            value[x][y]+=w
    assert sum(w for c,s,w in weights)==expected
    budget=expected-(k+1)*scale
    allowed=[]
    for x,y in product(range(n),repeat=2):
        surplus=value[x][y]-scale*int(x+y+1<=k)
        assert surplus>=0
        if surplus<=budget:
            allowed.append((x,y))
    return allowed


def cnf(model,g,cliques,selectors,k,allowed):
    edges=model.adj(g)
    variables={p:j for j,p in enumerate(allowed,1)}
    clauses=[list(row) for row in sorted({
       tuple(variables[x,y] for x,y in product(c,s) if (x,y) in variables)
       for c,s in product(cliques,selectors)
    })]
    for ((l,r),a),((m,t),b) in combinations(variables.items(),2):
        if (l==m or edges[l]>>m&1) and not (edges[r]>>t&1):
            clauses.append([-a,-b])
    count=len(variables)
    def allocate():
        nonlocal count
        count+=1
        return count
    objective=[v for (l,r),v in variables.items() if l+r+1<=k]
    root=thresholds(objective,k+1,allocate,clauses.append)
    clauses.append([root[k]] if len(root)>k else [])
    return variables,count,clauses
