"""Finite checks for Commutatively prefix powers of finite codes, r1.

Use Python 3.10+ with assertions enabled. See README.txt for word list exports.
"""
from bisect import bisect_left
from itertools import product as choices
from collections import Counter
from hashlib import sha256
from math import comb
import sys


def product(left, right):
    out = Counter()
    for x, a in left.items():
        for y, b in right.items():
            out[x + y] += a * b
    return out


def minus(a, b):
    # Counter.__sub__ would drop the negative coefficients in Q and V.
    result = a.copy()
    result.subtract(b)
    return Counter({w: c for w, c in result.items() if c})


def dot(a, b):
    return sum(c * b[w] for w, c in a.items())


def shift(v, poly):
    return Counter({v + w: c for w, c in poly.items()})


def digest(words):
    return sha256("".join(w + "\n" for w in sorted(words)).encode("ascii")).hexdigest()


def construct():
    one = Counter([""])
    P = Counter([""] + "ba bb aab bab baaab bbaab bbbab babaab babbab".split())
    H = Counter("aba abb abba abbb ba bb bba bbb".split())
    Q = Counter(["", "a", "ab", "b"])
    Q.update(product(minus(H, one), Counter(["abaa"])))
    V = product(minus(one, Counter("ab")), Q)
    d, u = "ab", "aab"
    dV, duV = shift(d, V), shift(d + u, V)
    C = minus(one, product(P, V))
    R = minus(Q, dV)
    S = minus(R, duV)
    assert (dot(Q, Q), dot(V, V), dot(Q, dV), dot(Q, duV), dot(dV, duV)) == (
        13, 21, 6, -1, -6
    )
    overlaps = Counter(q[len(p):] for p in P for q in P if p != q and q.startswith(p))
    expected = {"aab": (4, -6), "bab": (3, -6), "b": (1, 1)}
    for words, value in [("ba bb", -4), ("baab bbab", -1), ("babaab babbab", 1),
                         ("baaab bbaab bbbab", 0)]:
        expected.update({w: (1, value) for w in words.split()})
    assert {v: (n, dot(V, shift(v, V))) for v, n in overlaps.items()} == expected
    for poly, size, length in ((C, 111, 15), (P, 10, 6), (R, 22, 11), (S, 33, 14)):
        assert set(poly.values()) == {1}
        assert (len(poly), max(map(len, poly))) == (size, length)
    assert "" not in C and "" in R and "" in S
    X = set(C) | {p + "z" + q for p in P for q in (R if p else S)}
    assert len(X) == 342 and max(map(len, X)) == 18
    assert digest(X) == "947372535f35b89224a4b2301f7959d208848f9eb973cb356ecb53a207f89fc9"
    return X, P, H, Q, C, R, S


def decipherability(words):
    """Sardinas–Patterson with a sorted index for the longer words."""
    assert "" not in words
    ordered = sorted(words)
    pending = {w[j:] for w in words for j in range(1, len(w)) if w[:j] in words}
    seen = set()
    while pending:
        r = pending.pop()
        assert r and r not in words, "two decodings"
        seen.add(r)
        # Codeword shorter than the remainder.
        for j in range(1, len(r)):
            if r[:j] in words and r[j:] not in seen:
                pending.add(r[j:])
        # Remainder shorter than the codeword.
        k = bisect_left(ordered, r)
        while k < len(ordered) and ordered[k].startswith(r):
            suffix = ordered[k][len(r):]
            if suffix not in seen:
                pending.add(suffix)
            k += 1
    return len(seen)


def places(i, j, k):
    return comb(i + j + k, k) * comb(i + j, j)


def count(words):
    hist = Counter(tuple(w.count(letter) for letter in "abz") for w in words)
    power = {(0, 0, 0): 1}
    for r in range(1, 6):
        new = Counter()
        for (i, j, k), n in power.items():
            for (a, b, z), m in hist.items():
                # Discard only profiles exceeding the largest target.
                if i+a <= 38 and j+b <= 15 and k+z <= 1:
                    new[i+a, j+b, k+z] += n*m
        power = new
        x, y = 8*r - 2, 3*r
        available = places(x, y, 1)
        demand = sum(n * places(x-i, y-j, 1-k)
                     for (i, j, k), n in power.items() if i <= x and j <= y)
        assert demand == available + 1
        print(r, (x, y, 1), available, demand)


def histogram(words):
    result = Counter()
    for word, coefficient in words.items():
        result[word.count("a"), word.count("b")] += coefficient
    return result


def convolve(p, q):
    result = Counter()
    for (i, j), c in p.items():
        for (k, l), d in q.items():
            result[i+k, j+l] += c*d
    return result


def comparison(X, P, H, Q, C, R, S):
    X0 = set(C) | {p + "z" + r for p in P for r in R}
    assert len(X0) == 331 and X0 != X
    assert decipherability(X) == 300
    assert decipherability(X | {"zzabzb"}) == 301
    assert histogram(product(P, H)) >= histogram(minus(P, Counter([""])))
    assert not -histogram(product(P, Q))
    # Check the two markings have the stated algebraic form C + z(PQ - tau DQ).
    pq = product(P, Q)
    v = product(minus(Counter([""]), Counter("ab")), Q)
    for words, extra in ((X0, []), (X, ["abaab"])):
        tau = Counter([p + "ab" for p in P] + extra)
        actual = Counter(w.replace("z", "") for w in words if "z" in w)
        assert histogram(actual) == histogram(minus(pq, product(tau, v)))
    print("uniform right part, words and residuals:", len(X0), decipherability(X0))


def square():
    # Section 7. Independent reconstruction of the earlier binary code.
    one = Counter([""])
    P = Counter([""] + ("ba bb aab bab baaaa baaab bbaab bbbab aabbab babaab "
                        "babbab baaaaba baaaaaab bbaabbab baaaabaaab baaaababab").split())
    H = Counter("ba bb aab aba abb bba bbb aabb abba abbb baab aaabb abaab aaaabb".split())
    Q = Counter(["", "a", "b", "aa", "ab"])
    Q.update(product(minus(H, one), Counter(["abbb"])))
    D = minus(one, Counter("ab"))
    E = minus(one, product(P, product(D, Q)))
    assert set(E.values()) == {1} and "" not in E and len(E) == 307
    assert decipherability(set(E)) == 454
    assert max(map(len, E)) == 21 and sum(2**(21-len(w)) for w in E) == 2**21
    T = histogram(product(P, Q))
    G = histogram(E)
    G[0, 0] += 1
    assert -T == Counter({(5, 4): 1}) and len(G) == 94
    TG = convolve(T, G)
    assert not -TG and len(+TG) == 417
    columns = [[TG[5+i, 4+j] for k, j in G if k == i] for i in range(14)]
    sizes = [len(column) for column in columns]
    minima = [min(column) for column in columns]
    assert sizes == [2, 2, 9, 10, 11, 10, 9, 10, 10, 7, 6, 4, 3, 1]
    assert minima == [68, 176, 124, 64, 164, 103, 135, 58, 56, 42, 36, 210, 162, 109]
    # Directly test the coefficients by length, without P or Q.
    F = histogram(E)
    FF = convolve(F, F)
    free = Counter({(0, 0): 1})
    for n in range(1, 43):
        for i in range(n+1):
            j = n-i
            free[i, j] = free[i-1, j] + free[i, j-1] - FF[i, j]
            assert free[i, j] == TG[i, j] >= 0
    assert not any(free[i, 42-i] for i in range(43))
    if sys.argv[1:] == ["--binary"]:
        print(*sorted(E), sep="\n")
        return
    print("square, nonzero coefficients:", len(+TG))
    print("counts:", sizes)
    print("minima:", minima)


def add(*polys):
    # Retain signs. Counter's + operator removes nonpositive coefficients.
    out = Counter()
    for poly in polys:
        out.update(poly)
    return Counter({w: c for w, c in out.items() if c})


def complete_ternary(X, P, Q, C):
    """Section 8. Expand the factors, without using the matching proof."""
    one = Counter([""])
    m, c, u = "zab", "bzabz", "aab"
    T = add(product(P, Counter([m])), Counter([m + u, c, c + u, c + "bab"]))
    L = add(P, product(T, Counter(["", m])), Counter([c + m + m]))
    U = Counter(["", "a", "b", "ab", "z", "bz", "abz", m + "z"])
    bV = Counter(["ba", "bb", c])
    tails = Counter(["abaa", "abazbaabaa"])
    K = add(U, product(minus(product(U, bV), one), tails))
    Z = add(one, product(product(L, minus(Counter("abz"), one)), K))
    assert len(L) == 39 and set(L.values()) == {1}
    assert -K == tails and sum(K.values()) == 54
    assert {w: k for w, k in K.items() if "z" not in w} == Q
    assert (max(map(len, L)), max(map(len, K))) == (12, 19)
    assert len(Z) == 4213 and set(Z.values()) == {1} and "" not in Z and "zz" in Z
    assert max(map(len, Z)) == 32 and sum(3**(32-len(w)) for w in Z) == 3**32
    assert {w for w in Z if "z" not in w} == set(C)
    first = {w for w in Z if w.count("z") == 1}
    assert len(X.intersection(Z)) == 336 and len(first - X) == 166
    assert X.difference(Z) == {"z", "zbaabaa", "zbbabaa", "baz", "bazbaabaa", "bazbbabaa"}
    return set(Z), L, K


def leading(f, weight):
    """Highest terms of a signed polynomial modulo s^2, as (t,s) exponents."""
    assert max(len(w) - 3*w.count("b") for w in f) == weight
    rows = Counter()
    for w, c in f.items():
        b, z = w.count("b"), w.count("z")
        if len(w) - 3*b == weight and z < 2:
            rows[b, z] += c
    return rows


def high_terms(Z, L, K):
    """Section 9. Check both the factors and the expanded dictionary."""
    assert leading(L, 0) == Counter({(0, 0): 1, (1, 0): 1, (1, 1): 1, (2, 1): 2})
    # Expand 1+s + (t+ts-1)(t+st^3).
    assert leading(K, 1) == Counter({
        (0, 0): 1, (0, 1): 1, (2, 0): 1, (1, 0): -1,
        (2, 1): 1, (4, 1): 1, (3, 1): -1,
    })
    assert leading(Counter(Z), 2) == Counter({
        (0, 0): 1, (3, 0): 1, (0, 1): 2, (1, 1): 2,
        (2, 1): 2, (4, 1): 2, (5, 1): 1,
    })


def complete_binary(Z, L, K):
    """Section 10. Make a fresh choice at each z."""
    table = {"a": ("xx",), "b": ("yy",), "z": ("xy", "yx")}
    W = {"".join(blocks) for w in Z for blocks in choices(*(table[a] for a in w))}
    assert sum(k * 2**w.count("z") for w, k in L.items()) == 128
    assert sum(k * 2**w.count("z") for w, k in K.items()) == 263
    assert len(W) == sum(2**w.count("z") for w in Z) == 100993
    assert max(map(len, W)) == 64 and sum(2**(64-len(w)) for w in W) == 2**64
    return W


def binary_deficits(W):
    """Direct extension counts at the first five predicted pairs, without substitution."""
    hist = Counter((w.count("x"), w.count("y")) for w in W)
    power = {(0, 0): 1}
    for r in range(1, 6):
        power = {k: n for k, n in convolve(power, hist).items()
                 if k[0] <= 16*5 - 3 and k[1] <= 6*5 + 1}
        x, y = 16*r - 3, 6*r + 1
        available = comb(x + y, y)
        demand = sum(n * comb(x-i + y-j, y-j)
                     for (i, j), n in power.items() if i <= x and j <= y)
        assert demand == available + 2
        print(r, (x, y), available, demand)


def main():
    flags = ["--words", "--binary", "--complete-ternary", "--complete-binary"]
    if not __debug__ or (sys.argv[1:] and (len(sys.argv) != 2 or sys.argv[1] not in flags)):
        raise SystemExit("Use python3 verify.py [" + " | ".join(flags) + "] with assertions enabled.")
    X, P, H, Q, C, R, S = construct()
    if sys.argv[1:] == ["--words"]:
        print(*sorted(X), sep="\n")
        return
    if sys.argv[1:] == ["--binary"]:
        square()
        return
    Z, L, K = complete_ternary(X, P, Q, C)
    if sys.argv[1:] == ["--complete-ternary"]:
        print(*sorted(Z), sep="\n")
        return
    W = complete_binary(Z, L, K)
    if sys.argv[1:] == ["--complete-binary"]:
        print(*sorted(W), sep="\n")
        return
    print("Incomplete ternary example, words, longest, SHA-256:", len(X), max(map(len, X)), digest(X))
    print("power, counts, available, required")
    count(X)
    comparison(X, P, H, Q, C, R, S)
    square()
    high_terms(Z, L, K)
    for words, expected in [(Z, 5829), (W, 147940)]:
        residuals = decipherability(words)
        assert residuals == expected
        print("Complete example, words, longest, residuals, SHA-256:",
              len(words), max(map(len, words)), residuals, digest(words))
    print("power, counts, available, required")
    count(Z)
    binary_deficits(W)


if __name__ == "__main__":
    main()
