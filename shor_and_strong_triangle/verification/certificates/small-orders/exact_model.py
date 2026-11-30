"""Integer dual validation and deterministic CNFs for remaining Full36 thresholds."""
from itertools import combinations, product
from json import loads
from pathlib import Path

from full36_model import ORDER, edge, rectangle_families


def validate_dual(item, cliques, selectors):
    k, scale, bound, weights = (item[name] for name in ('k', 'scale', 'bound', 'weights'))
    assert type(scale) is int and scale > 0 and type(bound) is int
    assert type(k) is int and 1 <= k <= ORDER
    precision = [[0]*ORDER for _ in range(ORDER)]
    seen = set()
    for c,s,w in weights:
        assert type(c) is int and 0 <= c < len(cliques)
        assert type(s) is int and 0 <= s < len(selectors)
        assert type(w) is int and w != 0
        assert (c,s) not in seen
        seen.add((c,s))
        for l,r in product(cliques[c], selectors[s]):
            precision[l][r] += w
    assert sum(w for _,_,w in weights) == bound
    surplus = {(l,r): precision[l][r]-scale*int(l+r+1 <= k) for l,r in product(range(ORDER), repeat=2)}
    assert min(surplus.values()) >= 0
    budget = bound-scale*(k+1)
    allowed = [p for p,s in surplus.items() if s <= budget]
    return scale, bound, allowed


def thresholds(lits, cap, allocate, emit):
    """Build exact unary thresholds up to the requested cap."""
    if len(lits) < 2:
        return lits[:cap]
    split = len(lits)//2
    a = thresholds(lits[:split], cap, allocate, emit)
    b = thresholds(lits[split:], cap, allocate, emit)
    root = [allocate() for _ in range(min(len(lits), cap))]
    for i in range(len(a)+1):
        for j in range(len(b)+1):
            if 0 < i+j <= len(root):
                emit(([-a[i-1]] if i else []) + ([-b[j-1]] if j else []) + [root[i+j-1]])
            if i+j < len(root):
                emit(([a[i]] if i < len(a) else []) + ([b[j]] if j < len(b) else []) + [-root[i+j]])
    return root


def build_cnf(k, allowed, cliques, selectors):
    # Include one positive clause for every rectangle. The incompatibility clauses
    # enforce at most one cell per rectangle, so any model has exactly 36 cells.
    variables = {p:i for i,p in enumerate(allowed,1)}
    clauses = [list(clause) for clause in sorted({
        tuple(variables[(l,r)] for l,r in product(c,s) if (l,r) in variables)
        for c,s in product(cliques,selectors)
    })]
    for ((l,r),a),((m,t),b) in combinations(variables.items(),2):
        if (l == m or edge(l-m)) and not edge(r-t):
            clauses.append([-a,-b])
    count = len(variables)
    def allocate():
        nonlocal count
        count += 1
        return count
    objective = [lit for (l,r),lit in variables.items() if l+r+1 <= k]
    top = thresholds(objective, k+1, allocate, clauses.append)
    clauses.append([top[k]] if len(top) > k else [])
    return variables, count, clauses


def load_dual(k):
    return loads(Path(__file__).with_name(f'dual-{k:02d}.json').read_text())
