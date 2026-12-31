"""Reproduce the tables and length certificate. Python 3.11+, no dependencies."""

from collections import Counter, deque
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from pathlib import Path

A = "ab"
R = "aaaa aaab aaba aabb ab ba bbaa bbab bbba bbbb".split()
root = (0, "", "")
z = "ababa"


def swap(r, s):
    """The four rows in the report."""
    if r[-2:] in ("ab", "ba"):
        return len(s) == 2 and s != r[-2:]
    if len(s) == 2:
        return r in ("aaaa", "bbbb")
    return r[0] != s[0]


def exponent(r, s):
    def T(t):
        return t in ("aaaa", "aabb")

    e = T(r) ^ T(s)
    u, v = r[-2:]
    for i in range(0, len(s), 2):
        x, y = s[i : i + 2]
        e ^= True ^ (u == x == "a") ^ (v == y == "a")
        u, v = x, y
    return e


def step(rule, q, x):
    j, r, p = q
    s = p + x
    if s not in R:
        assert any(t.startswith(s) for t in R)
        return j, r, s
    if j and swap(r, s):
        h = 1 + (r[0] == "b" if rule == "H" else s[0] == "a")
        j += (j == h) - (j == h + 1)
    return root if j == 4 else (j + 1, s, "")


def automaton(rule):
    nodes, visiting = {}, set()

    @cache
    def tree(q):
        assert q not in visiting, "cycle before a first return"
        visiting.add(q)
        counts, children = Counter(), []
        for x in A:
            nxt = step(rule, q, x)
            if nxt == root:
                counts[1] += 1
                children.append(0)
            else:
                child, hist = tree(nxt)
                children.append(child)
                for n, m in hist.items():
                    counts[n + 1] += m
        visiting.remove(q)
        return nodes.setdefault(tuple(children), len(nodes) + 1), counts

    start, hist = tree(root)
    assert tree.cache_info().currsize == 369
    assert sum(Fraction(m, 2**n) for n, m in hist.items()) == 1
    # Redirect leaves to the root. Number states breadth first, a before b.
    edges = {i: (a or start, b or start) for (a, b), i in nodes.items()}
    order, label, table = [start], {start: 0}, []
    for q in order:
        for dest in edges[q]:
            if dest not in label:
                label[dest] = len(order)
                order.append(dest)
        table.append(tuple(label[t] for t in edges[q]))
    assert len(order) == len(nodes)
    lines = ["state,a,b"] + [f"{j},{a},{b}" for j, (a, b) in enumerate(table)]
    Path(f"{rule}.csv").write_bytes(("\n".join(lines) + "\n").encode("ascii"))
    print(rule, "words, longest, states:", sum(hist.values()), max(hist), len(table))
    print("lengths:", sorted(hist.items()))

    @cache
    def longest(q):
        return max(
            (x + (longest(t) if t else "") for x, t in zip(A, table[q])), key=len
        )

    print("a longest word:", longest(0))
    if rule == "H":
        q = 0
        for i, x in enumerate("a" * 8 + "b" * 8 + "a" * 12, 1):
            q = table[q][A.index(x)]
            assert (q == 0) == (i == 28)

    # Check rank and parity independently on the reduced automaton.
    def image(T, w):
        for x in w:
            T = sorted({table[j][A.index(x)] for j in T})
        return tuple(T)

    start_image = image(range(len(table)), z)
    assert len(start_image) == 10
    parity, todo = {start_image: 0}, deque([start_image])
    while todo:
        U = todo.popleft()
        for x in (0, 1):
            targets = [table[q][x] for q in U]
            assert len(set(targets)) == 10
            V = tuple(sorted(targets))
            inversions = sum(a > b for a, b in combinations(targets, 2))
            sign = parity[U] ^ (inversions % 2)
            if V not in parity:
                todo.append(V)
                parity[V] = sign
            assert parity[V] == sign
    print("marker rank, reachable images:", len(start_image), len(parity))
    return sum(hist.values()), max(hist), len(table)


def readings(w):
    for r, t in (("ba", w), ("ab", "a" + w)):
        while len(t) >= 2:
            n = 2 if t[0] != t[1] else 4
            s, t = t[:n], t[n:]
            assert s in R
            yield r, s
            r = s
        assert (r, t) in (("ba", ""), ("ab", "a"))


def lower_bound():
    # Coefficient of the constant occupies bit zero. Pivot on highest variable.
    variable = {
        e: 1 << j for j, e in enumerate(((r, s) for r in R for s in R if r != s), 1)
    }
    basis = {}
    for n in range(9):
        for prefix in product(A, repeat=n):
            w = "".join(prefix) + z
            row = len(w) % 2
            for edge in readings(w):
                row ^= variable.get(edge, 0)
            while row:
                pivot = row.bit_length() - 1
                assert pivot > 0
                if pivot not in basis:
                    basis[pivot] = row
                    break
                row ^= basis[pivot]

    def reduce_row(row):
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                return row
            row ^= basis[pivot]
        return row

    def e(i, j):
        return variable.get((R[i], R[j]), 0)

    def d(i, j):
        return e(i, j) ^ e(j, i)

    u, other, v = d(0, 3), d(9, 6), d(3, 6)
    assert reduce_row(u ^ other ^ v) == 0
    for circuit, differences, total in [
        ([0, 3, 7, 6], [u, 1 ^ other, 0, u], v),
        ([1, 3, 6, 8], [0, v, 0, v], 1 ^ v),
        ([9, 6, 2, 3], [other, 1 ^ u, 0, other], v),
    ]:
        for i, j, target in zip(circuit, circuit[1:] + circuit[:1], differences):
            assert reduce_row(d(i, j) ^ target) == 0
            total ^= e(i, j)
        assert reduce_row(total) == 0
        print("checked circuit:", circuit)
    # Cross-check the circuit deduction by enumerating all free-variable choices.
    free = sorted(set(range(1, 91)) - basis.keys())
    pairs = list(combinations([t for t in R if len(t) == 4], 2))
    hist = Counter()
    for bits in product((0, 1), repeat=len(free)):
        sol = 1 + sum(bit << i for i, bit in zip(free, bits))
        for pivot in sorted(basis):
            if (basis[pivot] & sol).bit_count() % 2:
                sol |= 1 << pivot
        assert all((row & sol).bit_count() % 2 == 0 for row in basis.values())
        hist[
            sum(
                bool(sol & variable[r, s]) and bool(sol & variable[s, r])
                for r, s in pairs
            )
        ] += 1
    print("rank, solutions, minimum:", len(basis), hist.total(), min(hist))
    assert (len(basis), hist.total(), min(hist)) == (77, 8192, 1)
    counts = Counter(e for i in range(3, 7) for e in readings("a" * i + z))
    assert [e for e, n in counts.items() if n % 2] == [("aaaa", "aaaa")]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so checks are enabled.")
    assert all(swap(r, s) == exponent(r, s) for r in R for s in R)
    assert automaton("H") == (471790, 28, 58)
    assert automaton("S") == (549550, 32, 50)
    lower_bound()
