"""Check the five supplied automata from their CSVs alone. Python 3.11+."""
import csv
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial, prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions for these checks.")

def read_table(name):
    with Path(name + ".csv").open(encoding="ascii", newline="") as source:
        rows = csv.reader(source)
        assert next(rows) == ["state", "a", "b"]
        table = []
        for state, a, b in rows:
            assert int(state) == len(table)
            table.append((int(a), int(b)))
    assert all(0 <= q < len(table) for row in table for q in row)
    return table


def minimality(table):
    reached, queue = {0}, [0]
    for q in queue:
        for t in table[q]:
            if t not in reached:
                reached.add(t)
                queue.append(t)
    assert len(reached) == len(table)

    # Equivalence on suffixes of length at most n, starting at n = 0.
    part = [int(q == 0) for q in range(len(table))]
    for n in range(1, len(table)):
        classes = {}
        part = [
            classes.setdefault((q == 0, part[a], part[b]), len(classes))
            for q, (a, b) in enumerate(table)
        ]
        if len(classes) == len(table):
            return n
    raise AssertionError("indistinguishable states")


def first_returns(table):
    # Keep only paths that have not returned yet. Exhaustion after at most
    # |Q| letters rules out every reachable cycle avoiding state zero.
    counts, live = Counter(), Counter({0: 1})
    for length in range(1, len(table) + 1):
        nxt = Counter()
        for q, count in live.items():
            for t in table[q]:
                if t == 0:
                    counts[length] += count
                else:
                    nxt[t] += count
        live = nxt
        if not live:
            break
    assert not live
    kraft = sum(Fraction(n, 2**k) for k, n in counts.items())
    assert kraft == 1
    return counts, kraft


def pure_returns(table):
    def distance(q, letter):
        for length in range(1, len(table) + 1):
            q = table[q][letter]
            if q == 0:
                return length
        raise AssertionError("no pure return")

    lengths = [(distance(q, 0), distance(q, 1)) for q in range(len(table))]
    return lengths[0], max(map(min, lengths[1:]))


def act(table, states, word):
    """Preserve the input order, including repetitions."""
    for letter in word:
        i = "ab".index(letter)
        states = tuple(table[q][i] for q in states)
    return states


def parity(values):
    return sum(a > b for a, b in combinations(values, 2)) % 2


def image_orbit(table, word, degree):
    D = tuple(sorted(set(act(table, range(len(table)), word))))
    assert len(D) == degree
    queue, paths, signs = [D], {D: ""}, {D: 0}
    consistent = True
    generators = set()
    for U in queue:
        for x in "ab":
            targets = act(table, U, x)
            V = tuple(sorted(set(targets)))
            assert len(V) == len(D)
            sign = signs[U] ^ parity(targets)
            if V not in paths:
                paths[V] = paths[U] + x
                signs[V] = sign
                queue.append(V)
            if signs[V] != sign:
                consistent = False

            # Close both paths by the same word taking the whole DFA to D.
            # The quotient of these genuine loops cancels this final word.
            # Products of these quotients telescope along any loop at D.
            for prefix in (paths[U] + x, paths[V]):
                result = act(table, D, prefix + word)
                assert set(result) == set(D)
                generators.add(tuple(D.index(q) for q in result))
    assert consistent == all(parity(g) == 0 for g in generators)
    return D, len(queue), consistent, generators


def stabilizer_orbits(generators):
    """Schreier's lemma for the successive pointwise stabilizers."""
    identity = tuple(range(len(next(iter(generators)))))

    def then(g, h):
        return tuple(h[i] for i in g)

    sizes = []
    for base in identity:
        # trans[a] takes base to a in the current stabilizer.
        trans, queue = {base: identity}, [base]
        for a in queue:
            for g in generators:
                if g[a] not in trans:
                    trans[g[a]] = then(trans[a], g)
                    queue.append(g[a])
        sizes.append(len(queue))
        inverse = {a: tuple(t.index(i) for i in identity) for a, t in trans.items()}
        generators = {
            then(then(t, g), inverse[g[a]])
            for a, t in trans.items()
            for g in generators
        } - {identity}
    assert not generators
    return sizes



def main():
    # Name, k, number of phases, states, codewords, height, orbit size, group order.
    cases = [
        ('base', 3, 1, 73, 37990, 36, 40, 36),
        ('simple', 3, 1, 70, 48406, 36, 40, 360),
        ('symm', 3, 1, 73, 41126, 36, 40, 720),
        ('alternating10', 5, 1, 74, 475420, 28, 22, factorial(10)//2),
        ('alternating12', 3, 2, 298, 12224134543104, 72, 1990, factorial(12)//2),
    ]
    for name, k, q, states, words, height, images, order in cases:
        table = read_table(name)
        d = 2*k*q
        assert len(table) == states
        minimality(table)
        counts, kraft = first_returns(table)
        assert sum(counts.values()) == words and max(counts) == height
        orders = pure_returns(table)[0]
        assert orders == ((2*d, 2*d) if d == 10 else (4*d, 2*d))
        marker = 'baaaaab' if q == 1 else 'b'*(3*q) + 'a'*(5*q) + 'b'*(2*q)
        if d == 10:
            marker = 'bbababa'
        D, total, even, generators = image_orbit(table, marker, d)
        assert total == images and even == (name != 'symm')
        sizes = stabilizer_orbits(generators)
        assert prod(sizes) == order
        if d == 10:
            # Section 14. Check both displayed permutations and their supports.
            assert D == (0, 1, 5, 9, 19, 21, 30, 46, 50, 59)
            g = dict(zip(D, act(table, D, 'ba')))
            h = dict(zip(D, act(table, D, 'aabbababa'*7)))
            assert tuple(g.values()) == (5, 9, 21, 30, 46, 19, 50, 0, 59, 1)
            assert {i: h[i] for i in D if i != h[i]} == {5:46, 46:30, 30:5}
            triple = {5, 46, 30}
            triples = []
            for _ in range(5):
                triples.append(sorted(triple))
                triple = {g[i] for i in triple}
            assert len(set(map(tuple, triples))) == 5
            connected = {5}
            for _ in range(5):
                for support in triples:
                    if connected.intersection(support):
                        connected.update(support)
            assert connected == set(D)
            print('  conjugate triples', triples)
        if d == 6:
            # Label F by its positions on the b-cycle as in Section 7.
            labels = (0, 4, 8, 3, 7, 11)
            points = {act(table, [0], 'b'*i)[0]: i for i in labels}
            assert set(points) == set(D)
            line = tuple(points[q] for q in act(table, tuple(points), 'aaaaab'))
            assert line == {
                'base': (4, 8, 0, 7, 11, 3),
                'simple': (4, 7, 0, 11, 8, 3),
                'symm': (4, 7, 0, 8, 11, 3),
            }[name]
            print('  aaaaab takes',labels,'to',line)
        if name == 'base':
            block = {D.index(act(table, [0], 'b'*i)[0]) for i in (0,4,8)}
            assert all({g[q] for q in block} in [block, set(range(6))-block]
                       for g in generators)
        print(name, 'states',len(table),'words',words,'lengths',min(counts),max(counts),
              'Kraft sum',kraft,'letter orders',orders)
        print('  minimum image',D, 'images',total,'sign always even',even)
        print('  stabilizer orbits',sizes,'group order',order)


if __name__ == '__main__':
    main()
