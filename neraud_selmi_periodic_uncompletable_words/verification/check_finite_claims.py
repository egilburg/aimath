from functools import cache
from itertools import product


def words(alphabet, n):
    return ("".join(chars) for chars in product(alphabet, repeat=n))


def reader(tokens):
    tokens = set(tokens)
    states = frozenset(x[:i] for x in tokens for i in range(len(x)))
    edges = {(q, a): ("" if q+a in tokens else q+a)
             for q in states for a in "01"
             if q+a in tokens or q+a in states}

    def read(S, w):
        for a in w:
            S = frozenset(edges[q, a] for q in S if (q, a) in edges)
        return S

    return states, read


def check_shortest_factor():
    t = "00101"
    D = {w for w in words("01", 4) if w.startswith(("01", "101"))}
    X = D | {w for w in words("01", 5) if w != t and w[:4] not in D}
    states, read = reader(X)
    seen = {states}
    layer = {states}
    depth = 0
    while frozenset() not in layer:
        layer = {read(S, a) for S in layer for a in "01"} - seen
        assert layer
        seen |= layer
        depth += 1
    assert depth == 20
    assert not read(states, "01001000100101000101")
    print("Shortest missing factor length:", depth)

def cycle_label_sets(v, h, admissible):
    p = len(v)
    doubled = v + v
    result = set()

    def visit(start, i, used, tokens):
        for length in range(1, h + 1):
            j = (i + length) % p
            if j < start or j in used:
                continue
            extension = tokens | {doubled[i:i + length]}
            if admissible(extension):
                if j == start:
                    result.add(extension)
                else:
                    visit(start, j, used | {j}, extension)

    for start in range(p):
        visit(start, start, set(), frozenset())
    minimal = []
    for labels in sorted(result, key=lambda S: (len(S), sorted(S))):
        if not any(S <= labels for S in minimal):
            minimal.append(labels)
    return minimal


def compatible_union(groups, admissible):
    @cache
    def search(tokens):
        best = None
        for group in groups:
            if any(labels <= tokens for labels in group):
                continue
            extensions = {tokens | labels for labels in group
                          if admissible(tokens | labels)}
            if not extensions:
                return False
            if best is None or len(extensions) < len(best):
                best = extensions
                if len(best) == 1:
                    break
        if best is None:
            return True
        return any(search(extension) for extension in best)

    return search(frozenset())

def has_compatible_cycles(t):
    h = len(t)
    alphabet = "".join(dict.fromkeys(t))

    @cache
    def admissible(tokens):
        if any(x[:i] in tokens for x in tokens for i in range(1, len(x))):
            return False
        suffix = t
        while suffix:
            for i in range(1, len(suffix) + 1):
                if suffix[:i] in tokens:
                    suffix = suffix[i:]
                    break
            else:
                return not any(x.startswith(suffix) for x in tokens)
        return False

    groups = [cycle_label_sets(t + s, h, admissible)
              for n in range(h + 1) for s in words(alphabet, n)]
    return compatible_union(sorted(groups, key=len), admissible)


check_shortest_factor()
for h, expected in enumerate((1, 2, 5, 15), 1):
    count = 0
    for t in words("0123"[:h], h):
        alphabet = "".join(dict.fromkeys(t))
        if alphabet == "0123"[:len(alphabet)]:
            assert not has_compatible_cycles(t), t
            count += 1
    assert count == expected
    print("Height", h, "root patterns:", count)
