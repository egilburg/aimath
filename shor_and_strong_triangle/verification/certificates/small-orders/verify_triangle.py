#!/usr/bin/env python3
"""Replay exact Full36 triangle bounds using only the Python standard library."""
from collections import defaultdict, deque
from gzip import open as gzip_open
from itertools import product
from json import load
from pathlib import Path

from exact_model import build_cnf, validate_dual
from full36_model import ORDER, partition, rectangle_families, shifted_reverse


class RUP:
    """Check clause additions by unit propagation, retaining deleted premises."""
    def __init__(self, n, clauses):
        self.n = n
        self.clauses = []
        self.lengths = []
        self.by_literal = defaultdict(list)
        self.units = []
        self.has_empty = False
        for clause in clauses:
            self.add(clause)

    def add(self, clause):
        assert all(1 <= abs(v) <= self.n for v in clause)
        assert len(set(clause)) == len(clause)
        idx = len(self.clauses)
        self.clauses.append(clause)
        self.lengths.append(len(clause))
        if not clause:
            self.has_empty = True
        elif len(clause) == 1:
            self.units.append(clause[0])
        for lit in clause:
            self.by_literal[lit].append(idx)

    def contradiction(self, hypotheses):
        if self.has_empty:
            return True
        remaining = self.lengths.copy()
        true = set()
        todo = deque(self.units)
        todo.extend(hypotheses)
        while todo:
            lit = todo.popleft()
            if -lit in true:
                return True
            if lit in true:
                continue
            true.add(lit)
            for idx in self.by_literal[-lit]:
                remaining[idx] -= 1
                if remaining[idx] == 0:
                    return True
                if remaining[idx] == 1:
                    other = next(v for v in self.clauses[idx] if -v not in true)
                    if other not in true:
                        todo.append(other)
        return False

    def replay(self, proof):
        for clause in proof:
            assert self.contradiction(-v for v in clause), clause
            self.add(clause)
        assert self.has_empty


def verify():
    source = Path(__file__).with_name('TRIANGLE_CERTIFICATES.json.gz')
    with gzip_open(source, 'rt') as cert:
        evidence = load(cert)
    cliques, selectors = rectangle_families()
    partitions = partition(cliques, selectors)
    cells = [p for c,s in partitions for p in product(cliques[c], selectors[s])]
    assert sorted(cells) == list(product(range(ORDER), repeat=2))
    # Every clique and selector tile by their cyclic sums. This gives a fixed
    # translate-partition through any rectangle, justifying each equality.
    assert all(len({(l+r) % ORDER for l,r in product(c,s)}) == ORDER
               for c,s in product(cliques,selectors))

    maxima = []
    for k, record in enumerate(evidence, 1):
        assert k == record['k']
        shifted_reverse(k)
        scale, cost, allowed = validate_dual(record, cliques, selectors)
        if 'rup' not in record:
            assert cost < scale*(k+1)
        else:
            assert scale*(k+1) <= cost < scale*(k+2)
            _, variables, clauses = build_cnf(k, allowed, cliques, selectors)
            assert (len(allowed),variables,len(clauses)) == tuple(record['cnf_size'])
            RUP(variables,clauses).replay(record['rup'])
            print(f'k={k}: {len(record["rup"])} exact RUP additions, {len(allowed)} allowed cells')
        maxima.append(k)
    assert maxima == list(range(1,ORDER+1))
    print('Exact maxima for k=1,…,36:', maxima)

if __name__ == '__main__':
    verify()
