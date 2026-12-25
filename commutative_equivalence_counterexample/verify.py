"""Check the finite data in revision r3. Use Python 3.10+ with assertions on.

By default read just the adjacent LaTeX and write the 307 words to stdout.
Optionally supply the path to Li's words.txt as the sole argument to check
the separate comparison in the verification notes as well. No downloads or third-party libraries.
"""

from collections import Counter
from math import comb
from pathlib import Path
import re
import sys


def profile(w):
    return w.count("a"), w.count("b")


def commute(series):
    out = Counter()
    for w, value in series.items():
        out[profile(w)] += value
    return out


def quotient(words):
    counts = Counter(map(profile, words))
    result = Counter({(0, 0): 1})
    depth = max(map(len, words))
    for n in range(1, depth + 1):
        for i in range(n + 1):
            j = n - i
            result[i, j] = result[i - 1, j] + result[i, j - 1] - counts[i, j]
    assert all(result[i, depth - i] == 0 for i in range(depth + 1))
    return result


def residuals(left, right):
    return {v[len(u):] for u in left for v in right if v.startswith(u)}


def trim(c):
    while c and not c[-1]:
        c.pop()
    return c


def remainder(g, f):
    # Repeated leading-term cancellation in F_7[t].
    g = trim(g[:])
    inv = pow(f[-1], -1, 7)
    while len(g) >= len(f):
        k, c = len(g)-len(f), g[-1]*inv
        for j, a in enumerate(f):
            g[j+k] = (g[j+k]-c*a) % 7
        trim(g)
    return g


def check_factorization(tex, P, Q, words):
    assert {"baba", "babaa", "aaa", "bbaaa"} <= words
    p, q = commute(Counter(P)), commute(Q)
    assert len(+p) == 16 and len(+q) == 14 and -q == Counter({(1, 3): 1})
    # Compare the reductions directly with the numerical lists in the proof.
    for c, label in [(p, "p"), (q, "q")]:
        line = next(row for row in tex.splitlines() if label + "(t,t+1)" in row)
        f = [int(x) for x in line.split("quad (")[1].split(")")[0].split(",")]
        assert len(f) == 11 and f[-1] and c[0, 0] == 1
        expected = [0] * 11
        for (i, j), a in c.items():
            assert i + j <= 10
            for k in range(j+1):
                expected[i+k] += a*comb(j, k)
        assert f == [x % 7 for x in expected]
        r = [0, 1]
        for _ in range(5):
            # Seventh power in characteristic seven.
            seventh = [0]*(7*(len(r)-1)+1)
            seventh[::7] = r
            r = remainder(seventh, f)
            u, v = f, r[:] + [0, 0]
            v[1] = (v[1]-1) % 7
            while trim(v):
                u, v = v, remainder(u, v)
            assert len(u) == 1 and u[0] != 0
    # Coefficients of the alternative representative on a+b=1.
    positive = Counter(q)
    for (i, j), n in q.items():
        positive[i+1, j+1] -= n
        positive[i+2, j+1] += n
        positive[i+1, j+2] += n
    assert not -positive and sum(positive.values()) == 36


def check_data(tex):
    tables = re.findall(r"\\begin\{tabular\}[^\n]*\n(.*?)\\end\{tabular\}", tex, re.S)
    assert len(tables) == 4
    sets = {}
    for table in tables[:2]:
        for row in table.strip().splitlines():
            name, terms = row.split("&")
            if name.strip():
                key = name.strip(" $")
                assert key not in sets
                sets[key] = set()
            for term in terms.split(r"\ttfamily")[1].strip(" \\").split():
                word = "" if term == "1" else term
                assert set(word) <= set("ab") and word not in sets[key]
                sets[key].add(word)
    P, U, H, D, Y = (sets[k] for k in "PUHDY")
    X = re.search(r"\$X=\\w\{([ab]+)\}\$", tex)[1]
    assert X == "abbb" and "" in P and "" not in H
    assert all(u[i:] in U for u in U for i in range(len(u) + 1))
    L = {c + u for c in "ab" for u in U} - U
    assert L == {"ba", "bb", "aaa", "baa", "aab", "bab"}
    PL = Counter(p + t for p in P for t in L)
    assert max(PL.values()) == 1 and P - {""} <= PL.keys()
    assert not any(p.endswith(X) for p in P)
    S = {p[:-2] for p in P if p.endswith("ab")}
    assert {w for w in PL if w.endswith(X)} == {s + X for s in S}
    AH = {c + h for c in "ab" for h in H}
    assert Y == AH - H and D == (set("ab") | H) - AH
    assert not set("ab") & H
    pairs, used = set(), set()
    for row in tables[2].splitlines():
        if "&" not in row or "$p$" in row:
            continue
        cells = re.sub(r"[$\s{}]|\\w|\\\\", "", row).split("&")
        assert len(cells) in (6, 12)
        for i in range(0, len(cells), 6):
            p = "" if cells[i] == "1" else cells[i]
            for d, tag in zip(("a", "b", "ba", "bb", "aab"), cells[i + 1:i + 6]):
                w = p + d
                if tag == "s":
                    assert w in S
                elif tag == "0":
                    assert w in P
                else:
                    n = int(tag)
                    assert 1 <= n <= len(w) and w[:-n] in P and w[-n:] in Y
                assert (w, tag) not in used and (p, d) not in pairs
                pairs.add((p, d))
                used.add((w, tag))
    assert len(pairs) == 85 and pairs == {(p, d) for p in P for d in D}
    assert Counter(p + d for p, d in pairs) - Counter({w: 1 for w, _ in used}) == Counter(
        ["baba", "babb"]
    )

    Q = Counter(U)
    Q.update(h + X for h in H)
    Q[X] -= 1
    assert Q[X] == -1
    products = []
    for letter in ("a", "b", ""):
        polynomial = Counter()
        for p in P:
            for q, value in Q.items():
                polynomial[p + letter + q] += value
        products.append(polynomial)
    C = Counter({"": 1})
    C.update(products[0])
    C.update(products[1])
    C.subtract(products[2])
    assert set(C.values()) == {0, 1} and C[""] == 0
    words = set(+C)
    assert len(words) == 307 and max(map(len, words)) == 21
    assert sum(2 ** (21 - len(w)) for w in words) == 2**21
    assert {w for w in words if len(set(w)) == 1} == {"aaa", "bbbb"}
    # Test every way a codeword might cross the cut between u and v.
    u, v = re.search(r"\$u=\\w\{([ab]+)\}\$ and \$v=\\w\{([ab]+)\}\$", tex).groups()
    assert (u, v) == ("aabaaa", "baba") and {u, v} <= words
    cuts = 0
    for w in words:
        for k in range(1, len(w)):
            s, t = w[:k], w[k:]
            assert not ((u.endswith(s) or s.endswith(u)) and
                        (v.startswith(t) or t.startswith(v)))
            cuts += 1
    assert cuts == 3796
    check_factorization(tex, P, Q, words)
    seen = set()
    current = residuals(words, words) - {""}
    while current:
        assert "" not in current
        seen.update(current)
        current = (residuals(current, words) | residuals(words, current)) - seen
    assert len(seen) == 454
    assert [commute(v)[6, 9] for v in products] == [8, 9, 5]
    q = quotient(words)
    assert q == commute(products[2]) and -q == Counter({(5, 4): 1})
    counted = [w for w in words if w.count("a") <= 5 and w.count("b") <= 4]
    places = Counter()
    for w in counted:
        places[len(w)] += comb(9 - len(w), 5 - w.count("a"))
    assert len(counted) == 39 and sum(places.values()) == 127 > comb(9, 4) == 126
    for label, values in (("Words", Counter(map(len, counted))), ("Places required", places)):
        row = next(s for s in tables[3].splitlines() if s.startswith(label))
        assert list(map(int, re.findall(r"\d+", row))) == [
            values[i] for i in range(3, 10)
        ] + [sum(values.values())]
    return words


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) > 2:
        raise SystemExit("Use python3 verify.py [path-to-Li-words.txt] with assertions on")
    if len(sys.argv) == 2:
        lines = Path(sys.argv[1]).read_text().splitlines()
        li = [w for line in lines for w in line.split()[1:]]
        assert len(set(li)) == len(li) == 111 and max(map(len, li)) == 15
        assert all(w and set(w) <= set("ab") for w in li)
        q = quotient(li)
        assert not -q and len(+q) == 47
    path = Path(__file__).with_name("a_counterexample_to_the_commutative_equivalence_conjecture.tex")
    print("\n".join(sorted(check_data(path.read_text(encoding="utf-8")))))
