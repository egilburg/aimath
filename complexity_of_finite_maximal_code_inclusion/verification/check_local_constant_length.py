"""Exhaustive local coefficient check for the constant-length witness.

The locality argument restricts every coefficient requiring a check to
at most two gates. Each partition below covers exactly one equality
profile of their slots within the two Boolean sides.
"""

from collections import Counter
from itertools import product

def build_gate_data(k, s, tau_triple):
    """Return local gate alphabet, P_{G_k}, Q_{G_k}, markers, and ann(s)."""
    c = f"c{k}"
    r1, r2 = f"r1_{k}", f"r2_{k}"
    ls = [f"l1_{k}", f"l2_{k}", f"l3_{k}"]
    rs = [f"rp1_{k}", f"rp2_{k}", f"rp3_{k}"]
    ak = [c, r1, r2] + ls + rs
    if s == 4:
        assert tau_triple == ("Q", "Q", "Q")
        Pc = set(range(5))
        Qc = {0, 5, 10, 15, 20, 25}
        Ar = {r1: set(), r2: {1}}
        Bl = {ls[0]: set(), ls[1]: set(), ls[2]: set()}
        ann = 5
    elif s == 21:
        assert tau_triple == ("P", "Q", "P")
        Pc = set(range(10))
        Qc = {0, 10, 20}
        Ar = {r1: set(), r2: set(), rs[0]: set(), rs[2]: {5}}
        Bl = {ls[1]: set()}
        ann = 10
    elif s == 38:
        assert tau_triple == ("P", "P", "Q")
        Pc = set(range(15))
        Qc = {0, 15}
        Ar = {r1: set(), r2: set(), rs[0]: set(), rs[1]: set()}
        Bl = {ls[2]: set()}
        ann = 15
    elif s == 93:
        assert tau_triple == ("Q", "Q", "P")
        Pc = set(range(5)) | set(range(15, 20))
        Qc = {0, 5, 10}
        Ar = {r1: set(), r2: {1}, rs[2]: set()}
        Bl = {ls[0]: set(), ls[1]: set()}
        ann = 5
    elif s == 110:
        assert tau_triple == ("Q", "P", "Q")
        Pc = set(range(5)) | set(range(10, 15)) | set(range(20, 25))
        Qc = {0, 5}
        Ar = {r1: set(), r2: {1}, rs[1]: set()}
        Bl = {ls[0]: set(), ls[2]: set(range(5, 10))}
        ann = 5
    elif s == 127:
        assert tau_triple == ("P", "P", "P")
        Pc = set(range(30))
        Qc = {0}
        Ar = {r1: set(), r2: set(), rs[0]: set(), rs[1]: set(), rs[2]: set()}
        Bl = {}
        ann = 1
    else:
        raise ValueError(f"Unknown split {s}")

    PG = [(c,) * i for i in Pc]
    for i, t in enumerate(tau_triple):
        if t == "Q":
            for j in Bl[ls[i]]:
                PG.append((ls[i],) + (c,) * j)
    QG = [(c,) * i for i in Qc]
    for r, exps in Ar.items():
        for j in exps:
            QG.append((c,) * j + (r,))
    return ak, PG, QG, c, r1, r2, ls, rs, ann


def build_poly_system(gates, tau):
    """Build (alpha, D, P_base, P_minus, P_poly, Q_poly, g_info)."""
    alpha = list(tau.keys())
    P_base = {()}
    Q_poly = {()}
    for v, tv in tau.items():
        (P_base if tv == "P" else Q_poly).add((v,))
    D = {("p", "p"), ("q", "q"), ("p", "q"), ("p", "p", "q")}
    for v in tau:
        D.add((v, v))

    g_info = []
    q_drops = []
    for k, s, vk, tvk in gates:
        ak, PG, QG, ck, r1, r2, ls, rs, ann = build_gate_data(k, s, tvk)
        alpha.extend(ak)
        D.update({
            (ck,) * 30,
            (r1,), (ck, ck, r1),
            (r2,), (ck,) * 3 + (r2,), (ck,) * 6 + (r2,),
        })
        for i in range(3):
            v = vk[i]
            d = 5 * (i + 1)
            D.update({(ls[i],), (v, ls[i]) + (ck,) * d, (rs[i],), (ck,) * d + (rs[i], v)})
            if tvk[i] == "P":
                for t in range(d):
                    P_base.add((v, ls[i]) + (ck,) * t)
                P_base.add((ck,) * d + (rs[i],))
            else:
                for t in range(d):
                    Q_poly.add((ck,) * t + (rs[i], v))
                Q_poly.add((ls[i],) + (ck,) * d)
                q_drops.append((k, ls[i], ck, d))
        P_base.update(PG)
        Q_poly.update(QG)
        g_info.append((k, s, ak, ck, ls, rs, ann))

    P_minus = {p for p in P_base if p != () and p[:-1] not in P_base}
    # Assert no single variable appears in P_minus
    assert all(len(p) >= 6 for p in P_minus)
    P_poly = set(P_base)
    for p in P_minus:
        for k2, s2, ak2, c2, ls2, rs2, ann2 in g_info:
            if p[-1] == c2:
                continue
            for t in range(1, ann2):
                P_poly.add(p + (c2,) * t)
        for k2, l_i, ck2, d in q_drops:
            for t in range(d):
                P_poly.add(p + (l_i,) + (ck2,) * t)

    # Assert zero cascade: P_poly^- == P_base^-
    P_poly_minus = {p for p in P_poly if p != () and p[:-1] not in P_poly}
    assert P_poly_minus == P_minus
    return alpha, D, P_base, P_minus, P_poly, Q_poly, g_info


ROWS = {
    4: "QQQ",
    21: "PQP",
    38: "PPQ",
    93: "QQP",
    110: "QPQ",
    127: "PPP",
}


def partitions(count):
    """Restricted growth strings enumerate partitions of labeled positions."""
    if count == 0:
        yield ()
        return
    for prefix in partitions(count - 1):
        for label in range(max(prefix, default=-1) + 2):
            yield (*prefix, label)


def profiles(types):
    for left in partitions(types.count("P")):
        for right in partitions(types.count("Q")):
            groups = {"P": iter(left), "Q": iter(right)}
            yield tuple(f"{side}{next(groups[side])}" for side in types)


def check(splits, slots):
    sides = "".join(ROWS[split] for split in splits)
    tau = {"p": "P", "q": "Q"}  # Fresh unused variables of the two sides.
    tau.update(zip(slots, sides))
    gates = [
        (j + 1, split, slots[3 * j : 3 * j + 3], tuple(ROWS[split]))
        for j, split in enumerate(splits)
    ]
    _, dictionary, _, _, left, right, _ = build_poly_system(gates, tau)
    reentries = {word for word in left if word and word[:-1] not in left}

    def in_border(word):
        return bool(word) and word not in left and word[:-1] in left

    negative = Counter(word for word in right if word)
    negative.update(pole + word for pole in reentries for word in right)

    # Any collision has b1 strictly before a first re-entry and b2
    # strictly after it. The intervening suffix is a prefix of q1.
    collisions = set()
    for pole in reentries:
        for i in range(1, len(pole)):
            first = pole[:i]
            if not in_border(first):
                continue
            gap = pole[i:]
            for q1 in right:
                if q1[:len(gap)] != gap:
                    continue
                for j in range(len(gap) + 1, len(q1) + 1):
                    if in_border(first + q1[:j]) and q1[j:] in right:
                        collisions.add(first + q1)

    for word in negative.keys() | collisions | dictionary:
        positive = sum(
            in_border(word[:i]) and word[i:] in right
            for i in range(1, len(word) + 1)
        )
        coefficient = positive - negative[word]
        assert coefficient in (0, 1), (splits, slots, word, coefficient)
        assert word not in dictionary or coefficient == 1, (splits, slots, word)
    return len(negative.keys() | collisions | dictionary)


def main():
    for count in range(3):
        cases = words = 0
        for splits in product(ROWS, repeat=count):
            for slots in profiles("".join(ROWS[split] for split in splits)):
                words += check(splits, slots)
                cases += 1
        print(f"{count} gates: {cases} equality profiles, {words} exact coefficient checks")


if __name__ == "__main__":
    main()
