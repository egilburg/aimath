#!/usr/bin/env python3
"""Verify triangle bounds for every 36-CBC with exact integer arithmetic."""
from gzip import open as gzip_open
from itertools import combinations, product
from json import load
from pathlib import Path

from exact_model import validate_dual
from full36_model import edge
from graphs36 import ALL_CLASSES, ORDER, candidates, graph, max_clique
from ordinary_partitions import witnesses
from saturations import saturated_codes
from verify_triangle import verify as verify_full36


def validate_rectangles(g, cliques, selectors):
    for tables, code in ((cliques,g),(selectors,ALL_CLASSES^g)):
        mask=graph(code)
        size=len(max_clique(code))
        assert tables and len({tuple(s) for s in tables})==len(tables)
        for s in tables:
            assert len(s)==size and sorted(set(s))==s
            assert all(type(x) is int and 0<=x<ORDER for x in s)
            assert all(mask[x]>>y&1 for x,y in combinations(s,2))
    # The tiling identity, checked explicitly for each rectangle used.
    assert all(len({(x+y)%ORDER for x,y in product(c,s)})==ORDER
               for c,s in product(cliques,selectors))


def main():
    covers = candidates()
    saturated = dict(saturated_codes())
    ordinary = witnesses()
    residual = {g:choices for g,choices in saturated.items() if g not in ordinary}
    assert len(covers)==116 and len(saturated)==40
    assert residual=={13:(13,),41:(41,214),44:(211,),96:(159,)}
    for g in saturated.keys() & ordinary.keys():
        p,q=ordinary[g]
        assert p[0]==q[0]==0
        assert sorted(x+y for x,y in product(p,q))==list(range(ORDER))
        assert all(graph(g)[x]>>y&1 for x,y in combinations(p,2))
        assert all(graph(ALL_CLASSES^g)[x]>>y&1 for x,y in combinations(q,2))
    print('116 graph classes before dilation tests; 40 after; 36 have ordinary partition proofs.')
    print('Four residual graph masks:',sorted(residual))

    c=ALL_CLASSES^41
    assert all(edge(x-y)==bool(graph(c)[x]>>y&1) for x,y in product(range(ORDER),repeat=2))
    verify_full36()

    cert_path=Path(__file__).with_name('ADDITIONAL_GRAPH_CERTIFICATES.json.gz')
    with gzip_open(cert_path,'rt') as inp:
        records=load(inp)
    assert [row['graph'] for row in records]==[13,44,96]
    for row in records:
        g,cliques,selectors,duals=(row[x] for x in ('graph','cliques','selectors','duals'))
        validate_rectangles(g,cliques,selectors)
        assert len(duals)==ORDER
        for k,record in enumerate(duals,1):
            assert k==record['k']
            scale,bound,allowed=validate_dual(record,cliques,selectors)
            assert bound<scale*(k+1) and not allowed
        print(f'Graph {g}: exact upper bounds for all {ORDER} thresholds.')
    print('Every 36-CBC satisfies the triangle property.')


if __name__=='__main__':
    main()
