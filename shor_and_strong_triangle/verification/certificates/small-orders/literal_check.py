"""Literal and graph verification for a complete bayonet table."""
from itertools import combinations


def independent(model, mask, table):
    adj=model.adj(mask)
    return all(not (i==k or adj[i]>>k&1) or adj[j]>>l&1
               for (i,j),(k,l) in combinations(table,2))


def verify_ud(n,table):
    """Sardinas–Patterson with each finite residual visited once."""
    words={'a'*n}|{'a'*l+'b'+'a'*r for l,r in table}
    seen=set()
    pending={v[len(u):] for u in words for v in words if u!=v and v.startswith(u)}
    while pending:
        s=pending.pop()
        if s in seen:
            continue
        assert s and s not in words
        seen.add(s)
        for w in words:
            if w.startswith(s):
                pending.add(w[len(s):])
            if s.startswith(w):
                pending.add(s[len(w):])


def congruence_reach(n,table):
    outgoing=[set() for _ in range(n)]
    for (l,r),(m,t) in combinations(table,2):
        a,b=(l-m)%n,(t-r)%n
        outgoing[a].add(b)
        outgoing[-a%n].add(-b%n)
    visited=set()
    pending=list(outgoing[0])
    while pending:
        vertex=pending.pop()
        assert vertex!=0
        if vertex not in visited:
            visited.add(vertex)
            pending.extend(outgoing[vertex]-visited)
    return visited
