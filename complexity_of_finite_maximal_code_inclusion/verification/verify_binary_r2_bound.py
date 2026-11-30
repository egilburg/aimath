#!/usr/bin/env python3
"""
Standalone verification suite for:
Binary-Alphabet (A = {a, b}) NP-Completeness of Finite Maximal Code Inclusion
(both Positive and Ordinary / signed factorization).

Runs cleanly under `python3 -W error verify_binary_r2_bound.py` using Python stdlib only.
"""

from __future__ import annotations

import math
import random
import time
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product


# ---------------------------------------------------------------------------
# Noncommutative polynomial arithmetic over Z<a, b>
# ---------------------------------------------------------------------------

AM1 = {"a": 1, "b": 1, "": -1}


def poly_mul(p: dict[str, int], q: dict[str, int]) -> dict[str, int]:
    res: dict[str, int] = {}
    for w1, c1 in p.items():
        if not c1:
            continue
        for w2, c2 in q.items():
            if not c2:
                continue
            w = w1 + w2
            res[w] = res.get(w, 0) + c1 * c2
    return {w: c for w, c in res.items() if c != 0}


def poly_add(p: dict[str, int], q: dict[str, int], scale: int = 1) -> dict[str, int]:
    res = dict(p)
    for w, c in q.items():
        if c:
            res[w] = res.get(w, 0) + scale * c
    return {w: c for w, c in res.items() if c != 0}


def eval_c_word(P: dict[str, int], Q: dict[str, int], w: str) -> int:
    """Exact coefficient of word w in C = 1 + P * (a + b - 1) * Q."""
    res = 1 if w == "" else 0
    for i in range(len(w) + 1):
        pw = w[:i]
        pc = P.get(pw, 0)
        if pc == 0:
            continue
        qw = w[i:]
        res -= pc * Q.get(qw, 0)
        if i < len(w):
            qw2 = w[i + 1 :]
            res += pc * Q.get(qw2, 0)
    return res


def kraft_sum(words: set[str] | list[str] | dict[str, int], base: int = 2) -> Fraction:
    if not words:
        return Fraction(0)
    by_len: dict[int, int] = {}
    for w in words:
        l = len(w)
        by_len[l] = by_len.get(l, 0) + 1
    max_l = max(by_len)
    num = sum(cnt * (base ** (max_l - l)) for l, cnt in by_len.items())
    return Fraction(num, base ** max_l)


def is_ud_trie(words: set[str] | list[str]) -> bool:
    """Exact trie-based Sardinas-Patterson test for unique decodability."""
    W = set(words)
    if "" in W:
        return False
    root: dict = {}
    for w in W:
        node = root
        for ch in w:
            node = node.setdefault(ch, {})
        node["$"] = True

    def suffixes(u: str) -> list[str]:
        res: list[str] = []
        node = root
        for i, ch in enumerate(u):
            if "$" in node:
                res.append(u[i:])
            if ch not in node:
                return res
            node = node[ch]
        if "$" in node:
            res.append("")
            return res
        stack = [(node, "")]
        while stack:
            nd, suf = stack.pop()
            if "$" in nd and suf:
                res.append(suf)
            for c2, child in nd.items():
                if c2 != "$":
                    stack.append((child, suf + c2))
        return res

    S: set[str] = set()
    for w in W:
        node = root
        for i, ch in enumerate(w):
            if "$" in node and i > 0:
                S.add(w[i:])
            node = node[ch]

    seen: set[str] = set()
    cur = S
    while cur:
        if "" in cur:
            return False
        nxt: set[str] = set()
        for u in cur:
            if u in seen:
                continue
            seen.add(u)
            for v in suffixes(u):
                if v == "":
                    return False
                if v not in seen:
                    nxt.add(v)
        cur = nxt
    return True


def is_ud_tuple_trie(words: set[tuple[int, ...]] | list[tuple[int, ...]]) -> bool:
    """Exact trie-based Sardinas-Patterson test over arbitrary integer alphabets."""
    W = set(words)
    if () in W:
        return False
    root: dict = {}
    for w in W:
        node = root
        for ch in w:
            node = node.setdefault(ch, {})
        node["$"] = True

    def suffixes(u: tuple[int, ...]) -> list[tuple[int, ...]]:
        res: list[tuple[int, ...]] = []
        node = root
        for i, ch in enumerate(u):
            if "$" in node:
                res.append(u[i:])
            if ch not in node:
                return res
            node = node[ch]
        if "$" in node:
            res.append(())
            return res
        stack = [(node, ())]
        while stack:
            nd, suf = stack.pop()
            if "$" in nd and suf:
                res.append(suf)
            for c2, child in nd.items():
                if c2 != "$":
                    stack.append((child, suf + (c2,)))
        return res

    S: set[tuple[int, ...]] = set()
    for w in W:
        node = root
        for i, ch in enumerate(w):
            if "$" in node and i > 0:
                S.add(w[i:])
            node = node[ch]

    seen: set[tuple[int, ...]] = set()
    cur = S
    while cur:
        if () in cur:
            return False
        nxt: set[tuple[int, ...]] = set()
        for u in cur:
            if u in seen:
                continue
            seen.add(u)
            for v in suffixes(u):
                if v == ():
                    return False
                if v not in seen:
                    nxt.add(v)
        cur = nxt
    return True


def build_Xk(k: int) -> list[str]:
    return ["a"] + ["b" + "".join(u) for u in product("ab", repeat=k - 1)]


def build_P_X(X: list[str]) -> dict[str, int]:
    res = {"": 1}
    for w in X:
        for i in range(1, len(w)):
            res[w[:i]] = 1
    return res


def verify_positive_factorization_and_power_series(
    P: dict[str, int],
    Q: dict[str, int],
    C: dict[str, int],
    max_series_len: int = 8,
) -> None:
    """
    Verify C - 1 = P (a + b - 1) Q with P, Q, C in {0, 1}<a,b>, 1 in P, Q,
    and directly verify Q * C^* * P = {a, b}^* up to length `max_series_len`
    (checking the algebraic consequence of P, Q >= 0 that C is maximal UD).
    """
    assert P.get("", 0) == 1 and Q.get("", 0) == 1
    assert all(c in (0, 1) for c in P.values())
    assert all(c in (0, 1) for c in Q.values())
    assert "" not in C and set(C.values()) == {1}

    # Check truncated formal power series Q * C^* * P == sum_{w in {a,b}^{<=max_series_len}} w
    p_short = {w: c for w, c in P.items() if len(w) <= max_series_len}
    q_short = {w: c for w, c in Q.items() if len(w) <= max_series_len}
    c_short = {w: 1 for w in C if len(w) <= max_series_len}

    c_star: dict[str, int] = {"": 1}
    cur: dict[str, int] = {"": 1}
    for _ in range(max_series_len):
        nxt: dict[str, int] = {}
        for w1, c1 in cur.items():
            for w2 in c_short:
                w = w1 + w2
                if len(w) <= max_series_len:
                    nxt[w] = nxt.get(w, 0) + c1
        if not nxt:
            break
        for w, cnt in nxt.items():
            c_star[w] = c_star.get(w, 0) + cnt
        cur = nxt

    qc: dict[str, int] = {}
    for w1, c1 in q_short.items():
        for w2, c2 in c_star.items():
            w = w1 + w2
            if len(w) <= max_series_len:
                qc[w] = qc.get(w, 0) + c1 * c2
    qcp: dict[str, int] = {}
    for w1, c1 in qc.items():
        for w2, c2 in p_short.items():
            w = w1 + w2
            if len(w) <= max_series_len:
                qcp[w] = qcp.get(w, 0) + c1 * c2

    expected_count = sum(1 << length for length in range(max_series_len + 1))
    assert len(qcp) == expected_count and set(qcp.values()) == {1}, (
        f"Q C^* P != A^* up to len {max_series_len}"
    )


# ---------------------------------------------------------------------------
# 1. Prefix-code Q_X = 1 uniqueness & X_k structure
# ---------------------------------------------------------------------------

def test_prefix_code_uniqueness() -> None:
    print("[1/6] Testing binary prefix-code Q_X = 1 lemma and X_k structure...")
    for k in (2, 3, 4, 6, 8):
        Xk = build_Xk(k)
        PX = build_P_X(Xk)
        Xk_m1 = {w: 1 for w in Xk}
        Xk_m1[""] = -1
        assert poly_mul(PX, AM1) == Xk_m1, f"X_{k} - 1 != P_X (a+b-1)"
        assert kraft_sum(Xk) == 1
        assert is_ud_trie(set(Xk))
        # Also test non-uniform maximal binary prefix codes with 'a' in X:
        # e.g. X_alt = {'a', 'ba', 'bba', 'bbb'}
    X_alt = ["a", "ba", "bba", "bbb"]
    PX_alt = build_P_X(X_alt)
    X_alt_m1 = {w: 1 for w in X_alt}
    X_alt_m1[""] = -1
    assert poly_mul(PX_alt, AM1) == X_alt_m1
    assert kraft_sum(X_alt) == 1 and is_ud_trie(set(X_alt))

    # Verify analytic Q_X = 1 uniqueness explicitly on X_2 = {a, ba, bb}
    # by testing all signed Q_X of deg <= 2, P_X of deg <= 3 satisfying X_2 - 1 = P_X (a+b-1) Q_X:
    # Since X_2 has no word starting with 'a' except 'a', deg(P_X) + deg(Q_X) = 1.
    # For deg(Q_X) = 1 (so P_X in Z, Q_X in Z + Z a + Z b), deg(P_X) = 0 -> X_2 - 1 = c (a+b-1)(q0+q1 a+q2 b)
    # cannot match ba+bb without mixing; verify exhaustively in [-2, 2]:
    words_le2 = [""] + ["".join(t) for l in (1, 2) for t in product("ab", repeat=l)]
    PX2_can = {"": 1, "b": 1}
    X2_m1 = {"a": 1, "ba": 1, "bb": 1, "": -1}
    found = []
    # P_X can have deg <= 1 when Q_X has deg 0, or deg 0 when Q_X has deg <= 1
    for p_b in range(-2, 3):
        for p0 in (-1, 1):
            Pt = {"": p0}
            if p_b:
                Pt["b"] = p_b
            for q0 in (-1, 1):
                for qa in range(-2, 3):
                    for qb in range(-2, 3):
                        Qt = {"": q0}
                        if qa:
                            Qt["a"] = qa
                        if qb:
                            Qt["b"] = qb
                        if poly_mul(Pt, poly_mul(AM1, Qt)) == X2_m1:
                            found.append((Pt, Qt))
    assert len(found) == 2 and (PX2_can, {"": 1}) in found and ({"": -1, "b": -1}, {"": -1}) in found, (
        f"Unexpected factorizations of X_2 - 1: {found}"
    )
    print("      PASS: X_k - 1 = P_{X_k}(a+b-1) verified for k in {2,3,4,6,8}; Q_X = +-1 unique on X_2.")


# ---------------------------------------------------------------------------
# 2. Exhaustive hostile off-grid split verification on G_{X_2}(2) at L = 9
# ---------------------------------------------------------------------------

def test_gx2_hostile_splits() -> None:
    print("[2/6] Running exhaustive hostile off-grid split check on G_{X_2}(2) at L=9...")
    PX2 = {"": 1, "b": 1}
    P_can = poly_mul({"": 1, "aaba": 1}, PX2)
    Q_can = poly_mul({"": 1, "a": 1}, {"": 1, "ba": 1})
    G22 = poly_add({"": 1}, poly_mul(P_can, poly_mul(AM1, Q_can)))
    assert set(G22.values()) == {1} and max(map(len, G22)) == 9
    assert kraft_sum(G22) == 1 and is_ud_trie(set(G22))

    G22_1 = {w for w in G22 if w.count("b") == 1}
    G22_2 = {w for w in G22 if w.count("b") == 2}
    assert G22_1 == {"baa", "aabaaa"}

    # Step A: P_0 = 1+a, Q_0 = 1 killed by C_1(-1, 1) = 2 != 0 = 0 (mod [2]_x)
    c1_val = sum(((-1) ** w.index("b")) for w in G22_1)
    assert c1_val == 2

    # Step B: Exhaust all 9 positive degree splits (dP, dQ) with dP + dQ = 8 for (P_0, Q_0) = (1, 1+a)
    total_sols = []
    for dP in range(9):
        dQ = 8 - dP
        P1_ws = ["a" * i + "b" + "a" * j for i in range(dP) for j in range(dP - i)]
        Q1_ws = ["a" * i + "b" + "a" * j for i in range(dQ) for j in range(dQ - i)]
        stage1_sols = []
        if dP <= 4:
            for mask in range(1 << len(P1_ws)):
                p1 = {P1_ws[idx]: 1 for idx in range(len(P1_ws)) if (mask >> idx) & 1}
                tgt = poly_add({"baa": 1, "aabaaa": 1}, {"b": -1, "ba": -1})
                for w, c in p1.items():
                    tgt[w + "aa"] = tgt.get(w + "aa", 0) - c
                    tgt[w] = tgt.get(w, 0) + c
                tgt = {w: c for w, c in tgt.items() if c != 0}
                q1 = {}
                ok = True
                by_suf: dict[str, dict[int, int]] = {}
                for w, c in tgt.items():
                    pos = w.index("b")
                    by_suf.setdefault(w[pos:], {})[pos] = c
                for suf, xm in by_suf.items():
                    if sum(xm.values()) != 0:
                        ok = False
                        break
                    cur = 0
                    for i in range(max(xm) + 1):
                        cur -= xm.get(i, 0)
                        if cur not in (0, 1):
                            ok = False
                            break
                        if cur == 1:
                            wq = "a" * i + suf
                            if len(wq) > dQ:
                                ok = False
                                break
                            q1[wq] = 1
                    if not ok:
                        break
                if ok:
                    stage1_sols.append((p1, q1))
        else:
            for mask in range(1 << len(Q1_ws)):
                q1 = {Q1_ws[idx]: 1 for idx in range(len(Q1_ws)) if (mask >> idx) & 1}
                tgt = poly_add({"baa": 1, "aabaaa": 1}, {"b": -1, "ba": -1})
                for w, c in q1.items():
                    tgt["a" + w] = tgt.get("a" + w, 0) - c
                    tgt[w] = tgt.get(w, 0) + c
                tgt = {w: c for w, c in tgt.items() if c != 0}
                p1 = {}
                ok = True
                by_pref: dict[str, dict[int, int]] = {}
                for w, c in tgt.items():
                    pos = w.index("b")
                    by_pref.setdefault(w[: pos + 1], {})[len(w) - pos - 1] = c
                for pref, ym in by_pref.items():
                    cur_par = [0, 0]
                    for j in range(max(ym) + 1):
                        v = cur_par[j % 2] - ym.get(j, 0)
                        if v not in (0, 1):
                            ok = False
                            break
                        cur_par[j % 2] = v
                        if v == 1:
                            wp = pref + "a" * j
                            if len(wp) > dP:
                                ok = False
                                break
                            p1[wp] = 1
                    if not ok or cur_par != [0, 0]:
                        ok = False
                        break
                if ok:
                    stage1_sols.append((p1, q1))

        for p1, q1 in stage1_sols:
            P01 = {"": 1, **p1}
            Q01 = {"": 1, "a": 1, **q1}
            C01 = poly_add({"": 1}, poly_mul(P01, poly_mul(AM1, Q01)))
            cross2 = {w: c for w, c in C01.items() if w.count("b") == 2}
            if dP <= 4:
                P2_ws = [
                    "".join(t)
                    for l in range(2, dP + 1)
                    for t in product("ab", repeat=l)
                    if t.count("b") == 2
                ]
                for mask in range(1 << len(P2_ws)):
                    p2 = {P2_ws[i]: 1 for i in range(len(P2_ws)) if (mask >> i) & 1}
                    rem = dict(cross2)
                    for w, c in p2.items():
                        rem[w + "aa"] = rem.get(w + "aa", 0) + c
                        rem[w] = rem.get(w, 0) - c
                    by_us: dict[tuple[str, int], dict[int, int]] = {}
                    for w, c in rem.items():
                        if c == 0:
                            continue
                        i1, i2 = w.index("b"), w.rindex("b")
                        by_us.setdefault((w[i1 : i2 + 1], len(w) - i2 - 1), {})[i1] = c
                    for w in G22_2:
                        i1, i2 = w.index("b"), w.rindex("b")
                        by_us.setdefault((w[i1 : i2 + 1], len(w) - i2 - 1), {})
                    ok = True
                    for (u, s), rm in by_us.items():
                        max_rq = dQ - len(u) - s
                        max_r = max(
                            max(rm, default=0),
                            max(
                                (
                                    w.index("b")
                                    for w in G22_2
                                    if w[w.index("b") : w.rindex("b") + 1] == u
                                    and len(w) - w.rindex("b") - 1 == s
                                ),
                                default=0,
                            ),
                            max_rq + 1,
                        )
                        dp = {0}
                        for r in range(max_r + 1):
                            w = "a" * r + u + "a" * s
                            rhs = {1} if w in G22_2 else ({0, 1} if len(w) <= 9 else {0})
                            rv = rm.get(r, 0)
                            ndp = set()
                            for qp in dp:
                                for qn in ((0,) if r > max_rq else (0, 1)):
                                    if qp - qn + rv in rhs:
                                        ndp.add(qn)
                            dp = ndp
                            if not dp:
                                ok = False
                                break
                        if not ok or 0 not in dp:
                            ok = False
                            break
                    if ok:
                        total_sols.append((dP, dQ, sorted(p1), sorted(q1), sorted(p2), []))
            else:
                Q2_ws = [
                    "".join(t)
                    for l in range(2, dQ + 1)
                    for t in product("ab", repeat=l)
                    if t.count("b") == 2
                ]
                for mask in range(1 << len(Q2_ws)):
                    q2 = {Q2_ws[i]: 1 for i in range(len(Q2_ws)) if (mask >> i) & 1}
                    rem = dict(cross2)
                    for w, c in q2.items():
                        rem["a" + w] = rem.get("a" + w, 0) + c
                        rem[w] = rem.get(w, 0) - c
                    by_ru: dict[tuple[int, str], dict[int, int]] = {}
                    for w, c in rem.items():
                        if c == 0:
                            continue
                        i1, i2 = w.index("b"), w.rindex("b")
                        by_ru.setdefault((i1, w[i1 : i2 + 1]), {})[len(w) - i2 - 1] = c
                    for w in G22_2:
                        i1, i2 = w.index("b"), w.rindex("b")
                        by_ru.setdefault((i1, w[i1 : i2 + 1]), {})
                    ok = True
                    p2_found = []
                    for (r, u), rm in by_ru.items():
                        max_sp = dP - r - len(u)
                        max_s = max(
                            max(rm, default=0),
                            max(
                                (
                                    len(w) - w.rindex("b") - 1
                                    for w in G22_2
                                    if w.index("b") == r and w[w.index("b") : w.rindex("b") + 1] == u
                                ),
                                default=0,
                            ),
                            max_sp + 2,
                        )
                        dp_paths: dict[tuple[int, int], tuple[int, ...]] = {(0, 0): ()}
                        for s in range(max_s + 1):
                            w = "a" * r + u + "a" * s
                            rhs = {1} if w in G22_2 else ({0, 1} if len(w) <= 9 else {0})
                            rv = rm.get(s, 0)
                            ndp_paths: dict[tuple[int, int], tuple[int, ...]] = {}
                            for (p2p, p1p), path in dp_paths.items():
                                for pn in ((0,) if s > max_sp else (0, 1)):
                                    if p2p - pn + rv in rhs:
                                        st = (p1p, pn)
                                        if st not in ndp_paths:
                                            ndp_paths[st] = path + (pn,)
                            dp_paths = ndp_paths
                            if not dp_paths:
                                ok = False
                                break
                        if not ok or (0, 0) not in dp_paths:
                            ok = False
                            break
                        for idx_s, val in enumerate(dp_paths[(0, 0)]):
                            if val:
                                p2_found.append("a" * r + u + "a" * idx_s)
                    if ok:
                        total_sols.append((dP, dQ, sorted(p1), sorted(q1), sorted(p2_found), sorted(q2)))

    assert total_sols == [(5, 3, ["aaba", "b"], ["aba", "ba"], ["aabab"], [])], (
        f"Non-unique G_{{X_2}}(2) solution: {total_sols}"
    )
    print("      PASS: Across all 9 splits (dP+dQ=8) at L=9, ONLY canonical (5,3) survives.")


# ---------------------------------------------------------------------------
# 3. Binary 3-Coloring Reduction (X_k, M=floor(k/2), p >= 3k, L=2p+3k-1)
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def choose_binary_params(num_v: int, num_e: int) -> tuple[int, int, int, int]:
    """
    Pick minimal r >= 4 (or minimal M = floor(k/2) >= 4) with C(2r-2, r-2) >= num_v + num_e,
    unless k=6, M=4 suffices for <= 6 tokens? No, use exact uniform theorem rule:
    k = 2r, M = r >= 4, C(2r-2, r-2) >= num_v + num_e, smallest prime p >= 3k, L = 2p + 3k - 1.
    """
    r = 4
    while math.comb(2 * r - 2, r - 2) < max(1, num_v + num_e):
        r += 1
    k = 2 * r
    M = r
    p = 3 * k
    while not is_prime(p):
        p += 1
    L = 2 * p + 3 * k - 1
    return k, M, p, L


def build_binary_instance(
    num_v: int,
    edges: list[tuple[int, int]],
    k: int | None = None,
    M: int | None = None,
    p: int | None = None,
) -> dict:
    if k is None or M is None or p is None:
        k, M, p, L = choose_binary_params(num_v, len(edges))
    else:
        assert is_prime(p) and p >= 3 * k
        L = 2 * p + 3 * k - 1

    Xk = build_Xk(k)
    PX = build_P_X(Xk)
    z = "b" + "a" * (k - 1)
    toksM = [w for w in Xk if w.count("b") == M and w.endswith("b")]
    assert len(toksM) >= num_v + len(edges), "Not enough tokens in T_{k,M}"
    d = toksM[:num_v]
    be = toksM[num_v : num_v + len(edges)]

    P_base = {"": 1, "a" * p + z: 1}
    Q_base = poly_mul({"a" * i: 1 for i in range(p)}, {"": 1, z: 1})
    G_base = poly_add({"": 1}, poly_mul(poly_mul(P_base, PX), poly_mul(AM1, Q_base)))
    assert set(G_base.values()) == {1}

    forb: set[str] = set()
    for dv in d:
        forb.add(dv)
        forb.add("a" * p + z + dv)
    for b_tok in be:
        for s in (0, 1, 2):
            forb.add(b_tok + "a" * s)
            forb.add("a" * p + z + b_tok + "a" * s)

    D = set(G_base.keys()) - forb
    for v in range(num_v):
        D.add("a" * p + z + z + "a" * (p - 3) + d[v])
    for idx, (u, v) in enumerate(edges):
        D.add("a" * (p - 3) + be[idx] + "a" * p + d[u])
        D.add("a" * (p - 2) + be[idx] + "a" * p + d[v])

    return {
        "k": k,
        "M": M,
        "p": p,
        "L": L,
        "Xk": Xk,
        "PX": PX,
        "z": z,
        "d": d,
        "be": be,
        "edges": edges,
        "G_base": G_base,
        "forb": forb,
        "D": D,
    }


def construct_binary_witness(inst: dict, cols: list[int]) -> tuple[dict[str, int], dict[str, int], dict[str, int]]:
    """Construct positive (P_bin, Q_bin, C_bin) from valid 3-coloring cols[v] in {0, 1, 2}."""
    p = inst["p"]
    z = inst["z"]
    d = inst["d"]
    be = inst["be"]
    edges = inst["edges"]
    PX = inst["PX"]

    assert all(c in (0, 1, 2) for c in cols)
    for u, v in edges:
        assert cols[u] != cols[v], f"Invalid coloring on edge {(u, v)}"

    P_sig = {"": 1, "a" * p + z: 1}
    Q_sig = poly_mul({"a" * i: 1 for i in range(p)}, {"": 1, z: 1})
    for v, c in enumerate(cols):
        xv = p - c
        for i in range(xv):
            Q_sig["a" * i + d[v]] = 1
    for idx, (u, v) in enumerate(edges):
        P_sig["a" * (p - 3) + be[idx] + "a" * cols[u]] = 1
        P_sig["a" * (p - 2) + be[idx] + "a" * cols[v]] = 1
        for i in range(p - 3):
            Q_sig["a" * i + be[idx] + "a" * cols[u]] = 1
        for i in range(p - 2):
            Q_sig["a" * i + be[idx] + "a" * cols[v]] = 1

    P_bin = poly_mul(P_sig, PX)
    C_bin = poly_add({"": 1}, poly_mul(P_bin, poly_mul(AM1, Q_sig)))
    return P_bin, Q_sig, C_bin


def test_yes_instances() -> None:
    print("[3/6] Verifying binary YES completions (K_3, C_4, Diamond)...")
    # Case A: K_3 at compact (k=6, M=4, p=19, L=55) AND canonical theorem params (k=8, M=4, p=29, L=81)
    cases = [
        ("K3_k6", 3, [(0, 1), (1, 2), (0, 2)], [0, 1, 2], (6, 4, 19)),
        ("C4_k8", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], [0, 1, 0, 1], None),
        ("Diamond_k8", 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)], [0, 1, 2, 2], None),
    ]
    for name, nv, edges, cols, override in cases:
        t0 = time.time()
        if override is not None:
            inst = build_binary_instance(nv, edges, *override)
        else:
            inst = build_binary_instance(nv, edges)
        P_bin, Q_bin, C_bin = construct_binary_witness(inst, cols)
        L = inst["L"]
        D = inst["D"]

        assert set(P_bin.values()) == {1} and set(Q_bin.values()) == {1}
        assert set(C_bin.values()) == {1} and "" not in C_bin
        assert max(map(len, D)) == L
        assert max(map(len, C_bin)) == L
        assert D <= set(C_bin.keys())
        assert kraft_sum(C_bin) == 1
        assert set(inst["G_base"].keys()) - set(C_bin.keys()) <= inst["forb"]
        if name == "K3_k6":
            assert is_ud_trie(D)
            verify_positive_factorization_and_power_series(P_bin, Q_bin, C_bin, max_series_len=8)
        elif name == "Diamond_k8":
            verify_positive_factorization_and_power_series(P_bin, Q_bin, C_bin, max_series_len=7)
        print(
            f"      PASS {name:11s}: k={inst['k']}, M={inst['M']}, p={inst['p']}, L={L}, "
            f"|D|={len(D)}, |C|={len(C_bin)}, Kraft=1, time={time.time()-t0:.2f}s"
        )


# ---------------------------------------------------------------------------
# 4. NO instance (K_4) UD + Exact Signed Locking & Farkas Checks
# ---------------------------------------------------------------------------

def test_no_instance_and_signed_proof_lemmas() -> None:
    print("[4/6] Verifying D_bin(K_4) UD and all signed-proof lemmas...")
    edges_k4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    inst = build_binary_instance(4, edges_k4)
    k, M, p, L = inst["k"], inst["M"], inst["p"], inst["L"]
    assert (k, M, p, L) == (8, 4, 29, 81)
    D_k4 = inst["D"]

    t0 = time.time()
    assert is_ud_trie(D_k4), "D_bin(K_4) must be uniquely decodable!"
    print(f"      PASS is_ud(D_bin(K_4)) == True (|D|={len(D_k4)}, sp_time={time.time()-t0:.2f}s)")

    # Also test D_Sigma(K_12) UD when n > p (p=11 < n=12)
    edges_k12 = [(i, j) for i in range(12) for j in range(i + 1, 12)]
    p_small = 11
    Sigma = list(range(2 + 12 + len(edges_k12)))
    def smul(p1, q1):
        r: dict[tuple[int, ...], int] = {}
        for w1, c1 in p1.items():
            for w2, c2 in q1.items():
                w = w1 + w2
                r[w] = r.get(w, 0) + c1 * c2
        return {w: c for w, c in r.items() if c != 0}
    Sm1 = {(s,): 1 for s in Sigma}
    Sm1[()] = -1
    P0s = {(): 1, (0,) * p_small + (1,): 1}
    Q0s = smul({(0,) * i: 1 for i in range(p_small)}, {(): 1, (1,): 1})
    Gs = smul(P0s, smul(Sm1, Q0s))
    Gs[()] = Gs.get((), 0) + 1
    if Gs[()] == 0:
        del Gs[()]
    forb_s = set()
    for v in range(12):
        forb_s.add((2 + v,))
        forb_s.add((0,) * p_small + (1, 2 + v))
    for idx in range(len(edges_k12)):
        be_s = 2 + 12 + idx
        for s in (0, 1, 2):
            forb_s.add((be_s,) + (0,) * s)
            forb_s.add((0,) * p_small + (1, be_s) + (0,) * s)
    Ds = set(Gs) - forb_s
    for v in range(12):
        Ds.add((0,) * p_small + (1, 1) + (0,) * (p_small - 3) + (2 + v,))
    for idx, (u, v) in enumerate(edges_k12):
        be_s = 2 + 12 + idx
        Ds.add((0,) * (p_small - 3) + (be_s,) + (0,) * p_small + (2 + u,))
        Ds.add((0,) * (p_small - 2) + (be_s,) + (0,) * p_small + (2 + v,))
    assert is_ud_tuple_trie(Ds)
    print(f"      PASS is_ud(D_Sigma(K_12 with n=12 > p=11)) == True (|D_Sigma|={len(Ds)})")

    # Verify all algebraic signed-proof lemmas on (k=8, M=4, p=29):
    z = inst["z"]
    Xk = inst["Xk"]
    PX = inst["PX"]
    G_set = set(inst["G_base"].keys())
    forb = inst["forb"]
    toksM = [w for w in Xk if w.count("b") == M and w.endswith("b")]

    # Lemma (i): H = 0 and K_m = 0 (2 <= m <= M - 1) word checks in G_safe:
    G_safe = G_set - forb
    # H = 0 checks: b a^{s0 + p} z in G_safe for 0 <= s0 <= k - 2
    for s0 in range(k - 1):
        w0 = "b" + "a" * (s0 + p) + z
        assert w0 in G_safe
        for r in range(1, k):
            assert ("a" * r + w0) not in G_set
        for r in range(k):
            assert ("a" * r + "b" + "a" * (s0 + p) + "b" + "a" * (p + k - 1)) not in G_set

    # K_m = 0 checks: u a^{t0 + p} z in G_safe for all cores u (b-deg m in [2, M-1], |u| + t0 <= k - 1)
    km_pairs = 0
    for length in range(2, k):
        for mid in product("ab", repeat=length - 2):
            u = "b" + "".join(mid) + "b"
            if not (2 <= u.count("b") <= M - 1):
                continue
            for t0 in range(k - length):
                km_pairs += 1
                w0 = u + "a" * (t0 + p) + z
                assert w0 in G_safe
                for r in range(1, k):
                    assert ("a" * r + w0) not in G_set
                for r in range(k):
                    assert ("a" * r + u + "a" * (t0 + p) + "b" + "a" * (p + k - 1)) not in G_set

    # Lemma (ii): Exact Z1 color-squeeze + V1 3-term telescope + E1/E2 + Farkas edge identity
    # Check against giant random [-100, 100] signed coefficients in P_{>=M}, Q_{>=M} across ALL 15 tokens of toksM!
    P_rand = {"": 1, "a" * p + z: 1}
    Q_rand = {}
    for u in PX:
        if u.count("b") <= M - 1:
            P_rand[u] = 1
        if u.count("b") <= M - 2 and u != "":
            P_rand["a" * p + z + u] = 1
        if len(u) == k - 1:
            P_rand["a" * p + z + u] = 1
    for i in range(p):
        Q_rand["a" * i] = 1
        Q_rand["a" * i + z] = 1

    rng = random.Random(20261129)
    for tok in toksM:
        for m in range(p + 2 * k):
            for s in range(p + 2 * k):
                w = "a" * m + tok + "a" * s
                if len(w) <= p + 2 * k - 1:
                    P_rand[w] = rng.randint(-100, 100)
                for t in range(1, k):
                    w2 = w + z[:t]
                    if len(w2) <= p + 2 * k - 1 and w2 not in P_rand:
                        P_rand[w2] = rng.randint(-100, 100)
            for t in range(1, k):
                w = "a" * m + tok[:t]
                if len(w) <= p + 2 * k - 1 and w.count("b") >= M and w not in P_rand:
                    P_rand[w] = rng.randint(-100, 100)
        for m in range(p + k):
            for s in range(p + k):
                w = "a" * m + tok + "a" * s
                if len(w) <= p + k - 1:
                    Q_rand[w] = rng.randint(-100, 100)

    for tok in toksM:
        # 1) Check V1(tok) == Q[a^{p-3} tok] identically
        v1 = "a" * p + z + z + "a" * (p - 3) + tok
        assert eval_c_word(P_rand, Q_rand, v1) == Q_rand.get("a" * (p - 3) + tok, 0)
        # 2) Check Z1(0) == 1 - Q[tok], Z1(r) == Q[a^{r-1} tok] - Q[a^r tok], Z1(p) == Q[a^{p-1} tok]
        assert eval_c_word(P_rand, Q_rand, "a" * p + z + tok) == 1 - Q_rand.get(tok, 0)
        for r in range(1, p):
            assert (
                eval_c_word(P_rand, Q_rand, "a" * p + z + "a" * r + tok)
                == Q_rand.get("a" * (r - 1) + tok, 0) - Q_rand.get("a" * r + tok, 0)
            )
        assert eval_c_word(P_rand, Q_rand, "a" * p + z + "a" * p + tok) == Q_rand.get(
            "a" * (p - 1) + tok, 0
        )
        # 3) Check exact signed edge Farkas identity == 1 and individual P extraction at m in {p-3, p-2}
        for jv in (0, 1, 2):
            m_max = p + k - 1 - jv
            s1 = sum(eval_c_word(P_rand, Q_rand, "a" * m + tok + "a" * jv) for m in range(m_max + 1))
            s2 = sum(
                eval_c_word(P_rand, Q_rand, "a" * m + tok + "a" * (p + jv) + z)
                for m in range(m_max + 1)
            )
            assert s1 + s2 == 1
            for m_crit in (p - 3, p - 2):
                assert eval_c_word(
                    P_rand, Q_rand, "a" * m_crit + tok + "a" * (p + jv) + z
                ) == P_rand.get("a" * m_crit + tok + "a" * jv, 0)

    print(
        f"      PASS H=0, K_m=0 ({km_pairs} pairs), V1/Z1 squeeze, & signed Farkas identity == 1 "
        f"verified across all {len(toksM)} tokens under random [-100, 100] signed perturbations."
    )


# ---------------------------------------------------------------------------
# 5. Target B: Prefix-Code Forward Lift & Explicit Converse-Trap Counterexamples
# ---------------------------------------------------------------------------

def test_target_b() -> None:
    print("[5/6] Verifying Target B Forward-Lift identity & Converse-Trap counterexamples...")
    # A. Forward Lift verification: X_2 = {a, ba, bb} lifting Sigma = {0, 1, 2}
    # Lift a non-trivial finite maximal ternary code C_Sigma - 1 = P_S (0+1+2-1) Q_S:
    phi3 = {"0": "a", "1": "ba", "2": "bb"}
    X2 = ["a", "ba", "bb"]
    PX2 = build_P_X(X2)

    def apply_phi_poly(poly: dict[str, int], mp: dict[str, str]) -> dict[str, int]:
        return {"".join(mp[ch] for ch in w): c for w, c in poly.items()}

    # Non-trivial ternary code: P_S = 1 + 0 + 01, Q_S = 1 + 2
    P_S = {"": 1, "0": 1, "01": 1}
    Q_S = {"": 1, "2": 1}
    S_m1 = {"0": 1, "1": 1, "2": 1, "": -1}
    C_S = poly_add({"": 1}, poly_mul(P_S, poly_mul(S_m1, Q_S)))
    assert set(C_S.values()) == {1} and is_ud_trie(set(C_S.keys()))
    assert kraft_sum(C_S, base=3) == 1

    # Forward lift via phi3:
    P_lift = poly_mul(apply_phi_poly(P_S, phi3), PX2)
    Q_lift = apply_phi_poly(Q_S, phi3)
    C_lift = apply_phi_poly(C_S, phi3)
    assert poly_add({"": 1}, poly_mul(P_lift, poly_mul(AM1, Q_lift))) == C_lift
    assert set(C_lift.values()) == {1} and kraft_sum(C_lift, base=2) == 1
    assert is_ud_trie(set(C_lift.keys()))
    # Bernoulli measure check: sum_{w in C_S} prod_{s in w} 2^{-|phi3(s)|} == 1
    bernoulli = sum(
        (Fraction(1, 2 ** sum(len(phi3[ch]) for ch in w)) for w in C_S), Fraction(0)
    )
    assert bernoulli == 1

    # B. Bounded-L Converse Trap on X_2 = {a, ba, bb}:
    # D_S = {'0', '01', '20'} over Sigma = {0, 1, 2} has NO maximal completion in Sigma^{<=2}
    D_S = ["0", "01", "20"]
    assert is_ud_trie(set(D_S))
    S3_all = ["0", "1", "2"] + [x + y for x in "012" for y in "012"]
    compat_S3 = [w for w in S3_all if w not in D_S and is_ud_trie(set(D_S + [w]))]
    assert set(compat_S3) == {"11", "21", "22"}
    max_kraft_S3 = kraft_sum(D_S, base=3) + kraft_sum(compat_S3, base=3)
    assert max_kraft_S3 == Fraction(8, 9) < 1, "D_S must fail completeness in Sigma^{<=2}"

    # Yet phi3(D_S) = {'a', 'aba', 'bba'} embeds in explicit positive maximal binary code C_trap <= {a,b}^{<=4}!
    D_trap_bin = {"".join(phi3[ch] for ch in w) for w in D_S}
    assert D_trap_bin == {"a", "aba", "bba"}
    P_trap = {"": 1, "ab": 1, "bb": 1}
    Q_trap = {"": 1, "b": 1}
    C_trap = poly_add({"": 1}, poly_mul(P_trap, poly_mul(AM1, Q_trap)))
    assert set(C_trap.keys()) == {"a", "aba", "abab", "abbb", "bba", "bbab", "bbbb"}
    assert D_trap_bin <= set(C_trap.keys())
    assert max(map(len, C_trap.keys())) == 4
    assert kraft_sum(C_trap, base=2) == 1 and is_ud_trie(set(C_trap.keys()))

    # C. Off-grid leakage in uniform U_2 = {aa, ab, ba, bb} even with 3/4 block letters present:
    P_off = {"": 1, "b": 1}
    Q_off = {"": 1, "a": 1}
    C_off = poly_add({"": 1}, poly_mul(P_off, poly_mul(AM1, Q_off)))
    assert set(C_off.keys()) == {"aa", "ba", "bb", "baa", "bba"}
    assert kraft_sum(C_off, base=2) == 1 and is_ud_trie(set(C_off.keys()))

    print("      PASS Forward Lift (Kraft_2=1, Bernoulli=1), X_2 Converse Trap ({0,01,20}), and U_2 off-grid escape verified.")


# ---------------------------------------------------------------------------
# 6. Exact Polynomial Size & Logarithmic Length Bound Scaling Check
# ---------------------------------------------------------------------------

def test_scaling_bounds() -> None:
    print("[6/6] Verifying asymptotic logarithmic bound L(n, m) = O(log(n+m))...")
    for nv, ne in [(3, 3), (4, 6), (20, 50), (100, 300), (1000, 5000), (10000, 50000)]:
        k, M, p, L = choose_binary_params(nv, ne)
        tokens_avail = math.comb(k - 2, M - 2)
        assert tokens_avail >= nv + ne
        assert is_prime(p) and 3 * k <= p < 6 * k
        assert L == 2 * p + 3 * k - 1 < 15 * k
        # Exact upper bound on |D_bin| <= (2p + 2) * (2^{k-1} + 1) + nv + 2*ne
        # Notice also 2^L is poly(nv + ne) since k = O(log(nv + ne)):
        # Asymptotic bound: k = (1 + o(1)) log_2(n+m), p = (3 + o(1)) k, L <= (9 + o(1)) log_2(n+m)
        assert L <= 14.0 * math.log2(nv + ne) + 60.0
    print("      PASS Parameters k, M, p, L verified up to n=10000, m=50000 (L <= 14 log_2(n+m) + 60).")


def main() -> None:
    t_start = time.time()
    test_prefix_code_uniqueness()
    test_gx2_hostile_splits()
    test_yes_instances()
    test_no_instance_and_signed_proof_lemmas()
    test_target_b()
    test_scaling_bounds()
    print(f"\nALL 6 VERIFICATION SUITES PASSED CLEANLY in {time.time() - t_start:.2f}s.")


if __name__ == "__main__":
    main()
