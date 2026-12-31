"""Cross-check the CSV files directly, independently of token decoding."""

from collections import deque
from csv import DictReader
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O so checks are enabled.")

for rule in "HS":
    with Path(rule + ".csv").open(newline="") as f:
        rows = list(DictReader(f))
    assert [int(row["state"]) for row in rows] == list(range(len(rows)))
    table = [(int(row["a"]), int(row["b"])) for row in rows]
    states = set(range(len(table)))
    reached = {0}
    pending = [0]
    while pending:
        for dest in table[pending.pop()]:
            assert dest in states
            if dest not in reached:
                reached.add(dest)
                pending.append(dest)
    assert reached == states
    part = [int(i == 0) for i in range(len(table))]
    for rounds in range(len(table)):
        classes = {}
        refined = [
            classes.setdefault((i == 0, part[a], part[b]), len(classes))
            for i, (a, b) in enumerate(table)
        ]
        part = refined
        if len(classes) == len(table):
            break
    assert len(classes) == len(table)
    v = {0: 1}
    lengths = {}
    for i in range(1, 34):
        w = {}
        for s, n in v.items():
            for d in table[s]:
                w[d] = w.get(d, 0) + n
        if 0 in w:
            lengths[i] = w.pop(0)
        v = w
    assert not v
    print(
        rule,
        "distinguishing depth",
        rounds + 1,
        "states",
        len(classes),
        "words",
        sum(lengths.values()),
        "max length",
        max(lengths),
    )
    assert (len(classes), sum(lengths.values()), max(lengths)) == {
        "H": (58, 471790, 28),
        "S": (50, 549550, 32),
    }[rule]

    def on(q, word):
        for c in word:
            q = table[q][int(c == "b")]
        return q

    # Two first returns, one a proper suffix of the other (Section 4).
    for word in ("abbabaab", "aaabbabaab"):
        assert on(0, word) == 0
        assert all(on(0, word[:i]) != 0 for i in range(1, len(word)))
    for letter in "ab":
        assert next(i for i in range(1, 21) if on(0, letter * i) == 0) == 20

    marker = "ababa"
    T = sorted({on(i, marker) for i in states})
    assert len(T) == 10

    def perm(word):
        return tuple(T.index(on(t, word)) for t in T)

    generators = [perm(word) for word in (marker, "ba" * 3, "ba" * 4)]
    assert all(sorted(g) == list(range(10)) for g in generators)
    identity = tuple(range(10))
    G = {identity}
    queue = deque([identity])
    while queue:
        h = queue.popleft()
        for g in generators:
            p = tuple(g[i] for i in h)
            if p not in G:
                G.add(p)
                queue.append(p)

    def period(p):
        i = p[0]
        n = 1
        while i:
            i = p[i]
            n += 1
        return n

    print(
        rule,
        "generated subgroup",
        len(G),
        "maximum orbit of point 0 under one element",
        max(map(period, G)),
    )
    assert len(G) == 14400 and max(map(period, G)) < 10
