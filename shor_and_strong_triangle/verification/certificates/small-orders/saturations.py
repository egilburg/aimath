"""Additional necessary tests from common border and allowed CBC dilations."""
from functools import cache
from math import gcd
from graphs36 import ORDER, DIVISORS, ALL_CLASSES, candidates, classes, graph, max_clique, color_order
from ordinary_partitions import witnesses


@cache
def clique_with_pair(code, first, other, want):
    neighbors = graph(code)
    assert neighbors[first] >> other & 1
    def find(P, remaining):
        if not remaining:
            return True
        ordered, bounds = color_order(P, neighbors)
        for v, bound in reversed(list(zip(ordered,bounds))):
            if bound < remaining:
                return False
            if find(P & neighbors[v], remaining-1):
                return True
            P ^= 1 << v
        return False
    return want >= 2 and find(neighbors[first] & neighbors[other], want-2)


def saturated_codes():
    """Both orientations are considered before taking complements."""
    for code in candidates():
        out = []
        for g in (code, ALL_CLASSES ^ code):
            D = set(classes(g))
            p, q = len(max_clique(g)), len(max_clique(ALL_CLASSES ^ g))
            if not all(clique_with_pair(g,0,d,p) for d in D):
                continue
            if any(gcd(ORDER,d*u) not in D for d in D for u in range(ORDER) if gcd(u,p)==1):
                continue
            admissible_lead = sum(1<<i for i,d in enumerate(DIVISORS)
                if all(gcd(ORDER,d*u) not in D | {ORDER} for u in range(ORDER) if gcd(u,q)==1))
            if len(max_clique(admissible_lead)) < q:
                continue
            out.append(g)
        if out:
            yield code, tuple(out)


if __name__=='__main__':
    valid = dict(saturated_codes())
    print('Count up to complement:',len(valid))
    ordinary = witnesses()
    out = {g:v for g,v in valid.items() if g not in ordinary}
    print('Remaining nonordinary masks:',len(out), out)
