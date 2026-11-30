#!/usr/bin/env python3
"""Exact minimal-data replay of the sharp maximum excess at order 72."""
from itertools import combinations,product
from json import load
from lzma import open as lzma_open
from pathlib import Path

from divisor_reduction import OrderGraphs
from literal_check import independent,verify_ud
from numeric_cert import validate_dual,validate_families

ROOT=Path(__file__).resolve().parent
SCALE=1000000


def main():
    n=72
    model=OrderGraphs(n)
    ordinary,residual=model.cases()
    witnesses=model.ordinary()
    assert len(ordinary)==357 and len(residual)==76
    for g in ordinary:
        code=g if g in witnesses else g^model.all_classes
        a,b=witnesses[code]
        assert a[0]==b[0]==0
        assert sorted(x+y for x,y in product(a,b))==list(range(n))
        assert all(model.adj(code)[x]>>y&1 for x,y in combinations(a,2))
        assert all(model.adj(code^model.all_classes)[x]>>y&1 for x,y in combinations(b,2))

    with lzma_open(ROOT/'EXCESS_72_COMPACT.json.xz','rt') as stream:
        data=load(stream)
    assert [r[0] for r in data]==list(residual)
    num_bounds=0
    max_excess=0
    for g,cliques,selectors,trace in data:
        validate_families(model,g,cliques,selectors)
        width=len(selectors)
        end=0
        weights={}
        for a,b,k,delta in trace:
            assert a==end+1 and a<=b<=k<=n
            assert len({i for i,_ in delta})==len(delta)
            for i,num in delta:
                assert type(i) is int and 0<=i<len(cliques)*width and type(num) is int and num
                w=weights.get(i,0)+num
                if w:
                    weights[i]=w
                else:
                    del weights[i]
            total=sum(weights.values())
            terms=[(*divmod(i,width),v) for i,v in weights.items()]
            validate_dual(n,cliques,selectors,k,SCALE,total,terms)
            assert total<SCALE*(a+3)
            max_excess=max(max_excess,total-SCALE*a)
            end=b
            num_bounds+=1
        assert end==69
    print('357 ordinary cases, 76 residual cases,',num_bounds,'exact weighted interval bounds.')
    print('Largest certified real excess upper',f'{max_excess}/{SCALE}')

    with (ROOT/'WITNESS_72.json').open() as stream:
        witness=load(stream)
    assert witness['order']==n
    table=witness['pairs']
    assert len(table)==n and len(set(map(tuple,table)))==n
    assert all(0<=i<n and 0<=j<n for i,j in table)
    assert independent(model,witness['graph'],table)
    verify_ud(n,table)
    k=witness['k']
    assert sum(l+r+1<=k for l,r in table)==k+2
    print(f'Maximal excess is exactly 2, attained at k={k}.')


if __name__=='__main__':
    main()
