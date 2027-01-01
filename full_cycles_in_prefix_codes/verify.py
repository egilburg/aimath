"""Independent degree-six verification. Run python3 verify.py."""
import csv
import hashlib
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run with assertions enabled')


def load(name):
    file = Path(__file__).resolve().parent / 'automata' / (name + '.csv')
    print(name, hashlib.sha256(file.read_bytes()).hexdigest())
    with file.open() as f:
        rows = csv.reader(f)
        assert next(rows) == ['state', 'a', 'b']
        p = []
        for q, a, b in rows:
            assert int(q) == len(p)
            p.append((int(a), int(b)))
    assert set(x for row in p for x in row) == set(range(len(p)))
    return p


def structure(p, size):
    # Positive-length first returns, counting separately even for parallel edges.
    pending = set()
    @cache
    def first(q):
        assert q not in pending
        pending.add(q)
        answer = Counter()
        for v in p[q]:
            if not v:
                answer[1] += 1
            else:
                answer.update({k + 1: n for k, n in first(v).items()})
        pending.remove(q)
        return answer
    lengths = first(0)
    assert (first.cache_info().currsize, sum(lengths.values()), min(lengths), max(lengths)) == (len(p), size, 8, 36)
    assert sum(n << (36 - k) for k, n in lengths.items()) == 2**36
    # Nonzero states have different first-hit languages iff their finite labeled
    # binary trees with stop leaves differ. Tree IDs give separating suffixes.
    signatures = {}
    @cache
    def tree(q):
        key = tuple(tree(v) if v else 0 for v in p[q])
        return signatures.setdefault(key, len(signatures) + 1)
    assert len({tree(q) for q in range(1, len(p))}) == len(p) - 1
    print(' minimal states', len(p), 'first returns', sum(lengths.values()), 'min/max', min(lengths), max(lengths))


def image(p, line, word):
    for ch in word:
        line = tuple(p[q]['ab'.index(ch)] for q in line)
    return line


def exhaustive(p, target_order, even_count):
    # Every reachable ordered tuple records one restriction, without quotienting
    # by any possible relabeling or using a list of putative generator words.
    start = tuple(sorted(set(image(p, range(len(p)), 'baaaaab'))))
    assert len(start) == 6
    first_words = [''.join(w) for k in range(8) for w in product('ab', repeat=k)
                   if len(set(image(p, range(len(p)), w))) <= 6]
    assert first_words == ['baaaaab']
    print(' shortest minimum-rank words', first_words)
    frontier = [start]
    seen = {start}
    for line in frontier:
        assert len(set(line)) == 6
        for j in (0, 1):
            dest = tuple(p[q][j] for q in line)
            if dest not in seen:
                seen.add(dest)
                frontier.append(dest)
    loops = [line for line in frontier if set(line) == set(start)]
    even = sum(sum(a > b for a, b in combinations(line, 2)) % 2 == 0 for line in loops)
    unord = len({frozenset(t) for t in frontier})
    assert (len(seen), unord, len(loops), even) == (40 * target_order, 40, target_order, even_count)
    assert {line[0] for line in loops} == set(start)
    blocks = []
    for i in (1, 2):
        for rest in combinations(range(1, 6), i):
            positions = (0,) + rest
            block = {start[j] for j in positions}
            if all(len(block.intersection(line[j] for j in positions)) in (0, i + 1) for line in loops):
                blocks.append(sorted(block))
    assert blocks == ([[0, 11, 40]] if target_order == 36 else [])
    print(' start', start, 'ordered', len(frontier), 'unordered', unord, 'group', len(loops), 'even', even, 'proper non-singleton blocks at 0', blocks)


def compact(p, delta):
    # A separate certificate evaluated only on Qb and certain paths from Qb.
    b = [0]
    while p[b[-1]][1]:
        v = p[b[-1]][1]
        assert v not in b
        b.append(v)
    assert len(b) == 12 and set(b) == {row[1] for row in p}
    assert image(p, b, 'a'*14) == image(p, b[4:] + b[:4], 'a'*6)
    h = [tuple(b.index(v) for v in image(p, b, 'a'*k + 'b')) for k in range(14)]
    H = tuple(int(ch, 12) for ch in '3AB07678B234')
    def expr(*factors):
        s = tuple(range(12))
        for r in factors:
            s = tuple(H[j] if r == 'H' else (j + r) % 12 for j in s)
        return s
    assert h[:5] == [expr(t) for t in range(1, 5)] + [H]
    assert h[6:9] == [expr('H', 2, 'H', 'H', 8), expr('H', 11, 'H', 'H'), expr(7, 'H', 3, 'H', 1)]
    assert h[9:12] == [expr(t) for t in (6, 7, 8)]
    assert h[12:14] == [expr(4, 'H', 7, 'H'), expr(4, 'H', 8, 'H')]
    change = dict(zip(delta, delta[1:] + delta[:1]))
    assert h[5] == tuple(change.get(v, v) for v in h[7])
    charts = [tuple((x + j) % 12 for x in [0, 3, 4, 7, 8, 11]) for j in range(4)]
    assert set(h[5]) == set(h[7]) == set(charts[0])
    def induced(f):
        ans = []
        for s in charts:
            y = tuple(f[x] for x in s)
            j = [set(t) for t in charts].index(set(y))
            perm = tuple(charts[j].index(v) for v in y)
            assert len(set(perm)) == 6
            assert sum(x > y for x, y in combinations(perm, 2)) % 2 == 0
            assert len({v % 2 for v in perm[::2]}) == 1
            ans.append((j, ''.join(map(str, perm))))
        return ans
    assert induced(h[0]) == [(1, '012345'), (2, '012345'), (3, '012345'), (0, '234501')]
    assert induced(H) == [(0, '103452'), (3, '321450'), (3, '412503'), (0, '034125')]
    print(' h_0 to h_13 and recurrence verified, extra cycle', delta, 'on b-cycle', b)


def composition(p, eligible):
    # Candidate q passes exactly when all first returns parse into R_q words.
    def viable(q):
        frontier = [(0, q)]
        seen = {(0, q)}
        for i, j in frontier:
            for v, w in zip(p[i], p[j]):
                if v == 0:
                    if w != 0:
                        return False
                elif (v, w or q) not in seen:
                    frontier.append((v, w or q))
                    seen.add((v, w or q))
        return True
    viable_states = [q for q in range(len(p)) if viable(q)]
    assert viable_states == eligible
    print(' all passing inner states', viable_states)
    if len(eligible) > 2:
        return
    def hits(q, word):
        v = q
        times = []
        for k, c in enumerate(word, 1):
            v = p[v or q]['ab'.index(c)]
            if v == 0:
                times.append(k)
        return times, v
    candidates = {q for q in range(1, len(p)) if p[q] != (0, 0)}
    for w in ['baaaabaa', 'bbbbaaaaabbbaaa']:
        assert hits(0, w) == ([len(w)], 0)
        if len(w) == 15:
            print(' second word end states', [hits(q, w)[1] for q in sorted(candidates)])
        candidates = {q for q in candidates if len(w) in hits(q, w)[0]}
        print(' after', w, 'remaining nontrivial candidates', sorted(candidates))
    assert not candidates


def run():
    for name, count, ord_, even, delta, eligible in [
        ('base', 37990, 36, 36, (), [0, 28, 36, 40]),
        ('simple', 48406, 360, 360, (7, 11, 8), [0, 35]),
        ('symm', 41126, 720, 360, (7, 8), [0, 36]),
    ]:
        p = load(name)
        structure(p, count)
        exhaustive(p, ord_, even)
        compact(p, delta)
        composition(p, eligible)

if __name__ == '__main__':
    run()
