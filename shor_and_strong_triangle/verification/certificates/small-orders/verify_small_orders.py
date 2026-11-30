#!/usr/bin/env python3
"""Verify the exact least triangle-counterexample order for complete bayonet codes."""
from collections import Counter
from itertools import combinations, product
from json import load
from lzma import open as lzma_open
from math import gcd
from pathlib import Path

from divisor_reduction import OrderGraphs
from literal_check import congruence_reach,independent,verify_ud
from numeric_cert import cnf,validate_dual,validate_families
from verify_all36 import main as verify_36
from verify_triangle import RUP

SCALE=1000000
ROOT=Path(__file__).resolve().parent


def verify_graph_record(model,g,record):
    n=model.order
    cliques,selectors,trace,rup=record
    width=len(selectors)
    validate_families(model,g,cliques,selectors)
    assert len(trace)==n and all(1<=int(k)<=n for k in rup)
    weights={}
    checked=[]
    for k,delta in enumerate(trace,1):
        assert len({i for i,_ in delta})==len(delta)
        for i,w in delta:
            assert type(i) is int and 0<=i<len(cliques)*width and type(w) is int and w
            value=weights.get(i,0)+w
            if value:
                weights[i]=value
            else:
                del weights[i]
        cost=sum(weights.values())
        terms=[(*divmod(i,width),v) for i,v in weights.items()]
        allowed=validate_dual(n,cliques,selectors,k,SCALE,cost,terms)
        key=str(k)
        if key in rup:
            assert cost>=SCALE*(k+1)
            _,num_vars,clauses=cnf(model,g,cliques,selectors,k,allowed)
            sizes,proof=rup[key]
            assert sizes==[len(allowed),num_vars,len(clauses)]
            RUP(num_vars,clauses).replay(proof)
            checked.append((k,len(proof)))
        else:
            assert cost<SCALE*(k+1) and not allowed
    return checked


def verify_ordinary(model,g,pair):
    p,q=pair
    assert p[0]==0 and q[0]==0
    assert sorted(x+y for x,y in product(p,q))==list(range(model.order))
    clique,independent=model.adj(g),model.adj(g^model.all_classes)
    assert all(clique[x]>>y&1 for x,y in combinations(p,2))
    assert all(independent[x]>>y&1 for x,y in combinations(q,2))


def verify_counterexample():
    with (ROOT/'WITNESS_72.json').open() as f:
        witness=load(f)
    n,g,k,table=(witness[x] for x in ('order','graph','k','pairs'))
    assert n==72 and k==32
    assert len(table)==n and len(set(map(tuple,table)))==n
    assert all(type(l) is int and type(r) is int and 0<=l<n and 0<=r<n for l,r in table)
    model=OrderGraphs(n)
    assert independent(model,g,table)
    reached=congruence_reach(n,table)
    assert {gcd(n,x) for x in reached}=={1,8,9}
    verify_ud(n,table)
    low=sum(l+r+1<=k for l,r in table)
    assert low==witness['count']==34 and low>k
    print(f'Order {n} witness: {low} points of length at most {k}; literal UD verified.')


def main():
    with lzma_open(ROOT/'ORDERS_BELOW_72.json.xz','rt') as f:
        rows=load(f)
    records={(n,g):(c,s,w,r) for n,g,c,s,w,r in rows}
    assert len(records)==len(rows)
    checked=Counter()
    ordinary_count=0
    for n in range(1,72):
        if n==36:
            verify_36()
            continue
        model=OrderGraphs(n)
        simple,residual=model.cases()
        ordinary=model.ordinary()
        for g in simple:
            code=g if g in ordinary else g^model.all_classes
            verify_ordinary(model,code,ordinary[code])
            ordinary_count+=1
        for g in residual:
            proofs=verify_graph_record(model,g,records.pop((n,g)))
            if proofs:
                print(f'Order {n}, graph {g}: checked RUP thresholds {proofs}.',flush=True)
            checked[n]+=1
    assert not records
    print('Verified all orders 1 through 71; nonordinary graph counts apart from 36:',dict(checked))
    print('Number of ordinary graph cases processed apart from 36:',ordinary_count)
    verify_counterexample()
    print('The least order of a triangle-violating complete bayonet code is 72.')


if __name__=='__main__':
    main()
