#!/usr/bin/env python3
"""Independently verify the first violating cutoffs of 72-CBCs."""
from itertools import combinations,product
from json import load
from lzma import open as lzma_open
from math import gcd
from pathlib import Path

from divisor_reduction import OrderGraphs
from literal_check import congruence_reach,independent,verify_ud
from numeric_cert import cnf,validate_dual,validate_families
from verify_triangle import RUP

ROOT=Path(__file__).resolve().parent
SCALE=1000000
N=72


def ordinates(model,ordinary):
    witnesses=model.ordinary()
    for g in ordinary:
        code=g if g in witnesses else g^model.all_classes
        a,b=witnesses[code]
        assert a[0]==b[0]==0
        assert sorted(x+y for x,y in product(a,b))==list(range(N))
        assert all(model.adj(code)[x]>>y&1 for x,y in combinations(a,2))
        assert all(model.adj(code^model.all_classes)[x]>>y&1 for x,y in combinations(b,2))


def check_witness(model,k,excess):
    with (ROOT/('WITNESS_72.json' if k==32 else f'WITNESS_{k}.json')).open() as inp:
        data=load(inp)
    assert data['order']==N and data['k']==k
    goal=k+excess
    table=data['pairs']
    assert len(table)==N and len(set(map(tuple,table)))==N
    assert all(type(l) is int and type(r) is int and 0<=l<N and 0<=r<N for l,r in table)
    assert independent(model,data['graph'],table)
    assert {gcd(N,x) for x in congruence_reach(N,table)}=={1,8,9}
    verify_ud(N,table)
    assert sum(l+r+1<=k for l,r in table)==data['count']==goal
    print(f'Literal UD witness: {goal} words of length at most {k}.',flush=True)


def main():
    model=OrderGraphs(N)
    ordinary,residual=model.cases()
    assert len(ordinary)==357 and len(residual)==76
    ordinates(model,ordinary)
    with lzma_open(ROOT/'EARLY_72_CERTIFICATES.json.xz','rt') as inp:
        rows=load(inp)
    assert [r[0] for r in rows]==list(residual)
    exceptions=[]
    for g,cliques,selectors,trace,proofs in rows:
        validate_families(model,g,cliques,selectors)
        assert len(trace)==31 and all(1<=int(k)<=30 for k in proofs)
        width=len(selectors)
        weights={}
        for k,delta in enumerate(trace,1):
            assert len({i for i,_ in delta})==len(delta)
            for i,c in delta:
                assert type(i) is int and 0<=i<len(cliques)*width and type(c) is int and c
                weight=weights.get(i,0)+c
                if weight:
                    weights[i]=weight
                else:
                    del weights[i]
            total=sum(weights.values())
            terms=[(*divmod(i,width),w) for i,w in weights.items()]
            domain=validate_dual(N,cliques,selectors,k,SCALE,total,terms)
            if k==31:
                assert total<SCALE*(k+2)
            elif str(k) not in proofs:
                assert total<SCALE*(k+1)
            else:
                _,size,clauses=cnf(model,g,cliques,selectors,k,domain)
                sizes,proof=proofs[str(k)]
                assert sizes==[len(domain),size,len(clauses)]
                RUP(size,clauses).replay(proof)
                exceptions.append((g,k,len(proof)))
                print(f'Checked RUP graph {g}, k={k}, {len(proof)} additions.',flush=True)
    assert len(exceptions)==6
    check_witness(model,31,1)
    check_witness(model,32,2)
    print('First cutoff for any violation: 31. First cutoff for excess two: 32.')


if __name__=='__main__':
    main()
