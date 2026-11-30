"""Standalone finite maximal inclusion replay for marker cap three.

Run the controls with `python3 -I -S -B cubic_replay.py`.
Solve an instance with `python3 -I -S -B cubic_replay.py --solve ab aabb aabbb bb`.
Each letter is a single character. The alphabet contains the distinguished a.
The balanced search enumerates finite charts and is intended for small inputs.
"""

import argparse
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import isqrt


def _instance(alphabet, words, order, cap):
    if isinstance(words, str):
        raise ValueError("Supply a collection of words, rather than a single string")
    try:
        letters, required = tuple(alphabet), tuple(words)
    except TypeError as error:
        raise ValueError("Supply iterable alphabets and word collections") from error
    if any(not isinstance(c, str) or len(c) != 1 for c in letters):
        raise ValueError("Every alphabet symbol must be one character")
    letters = frozenset(letters)
    if "a" not in letters:
        raise ValueError("The alphabet must contain a")
    if any(not isinstance(w, str) or not w or not set(w) <= letters for w in required):
        raise ValueError("Supply nonempty strings on the indicated alphabet")
    if order is not None and (type(order) is not int or order < 1):
        raise ValueError("The prescribed pure order must be a positive integer")
    if cap is not None and (type(cap) is not int or cap < 0):
        raise ValueError("The marker cap must be a nonnegative integer")
    return letters, frozenset(required)


def unique_decodable(words):
    """Sardinas–Patterson for a finite set of nonempty strings."""
    code = frozenset(words)
    if "" in code:
        return False
    extensions = defaultdict(set)
    for word in code:
        for cut in range(1, len(word)):
            extensions[word[:cut]].add(word[cut:])
    pending = {suffix for w in code for suffix in extensions.get(w, ())}
    visited = set()
    while pending:
        suffix = pending.pop()
        if not suffix:
            return False
        if suffix in visited:
            continue
        visited.add(suffix)
        pending.update(extensions.get(suffix, ()))
        pending.update(
            suffix[cut:] for cut in range(1, len(suffix) + 1) if suffix[:cut] in code
        )
    return True


def _literal(word):
    markers = []
    runs = [0]
    for letter in word:
        if letter == "a":
            runs[-1] += 1
        else:
            markers.append(letter)
            runs.append(0)
    return tuple(markers), tuple(runs)


def _degree(word):
    return len(word) - word.count("a")


def _order_candidates(required, order, cap, alphabet):
    if cap is not None and any(_degree(word) > cap for word in required):
        return ()
    if cap == 0 and len(alphabet) > 1:
        return ()
    if not unique_decodable(required):
        return ()
    pure = {len(word) for word in required if _degree(word) == 0}
    if order is not None:
        return (order,) if not pure or pure == {order} else ()
    if pure:
        return tuple(pure)
    height = max((max(_literal(word)[1]) for word in required), default=1)
    return range(1, 2 * max(1, height) + 1)


def _prime_divisors(n):
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
    if n > 1:
        yield n


def _digit_charts(n):
    """All prime-refined normalized mixed-radix interval factorizations."""
    def grow(m, remaining, chain, left, right):
        if remaining == 1:
            yield chain, left, right
            return
        for p in _prime_divisors(remaining):
            digits = range(0, m * p, m)
            for on_left in (False, True):
                old = left if on_left else right
                expanded = frozenset(s + k for s in old for k in digits)
                yield from grow(
                    m * p, remaining // p, (*chain, (m, p, on_left)),
                    expanded if on_left else left,
                    right if on_left else expanded,
                )

    yield from grow(1, n, (), frozenset({0}), frozenset({0}))


def _extend_complement(chain, wanted):
    """Extend pinned cyclic residues to a complement of the left pure factor."""
    if not chain:
        return {0}
    m, p, on_left = chain[-1]
    low = {r % m for r in wanted}
    if on_left and len(low) != len(wanted):
        return None
    smaller = _extend_complement(chain[:-1], low)
    if smaller is None:
        return None
    if not on_left:
        return {r + m * k for r in smaller for k in range(p)}
    pins = {r % m: r for r in wanted}
    return {pins.get(r, r) for r in smaller}


def _unary_row(n, chain, left, right, tails, gaps, terminal):
    if not gaps and tails <= right:
        return right, set()
    if terminal:
        return None
    pins = {t % n: t for t in tails}
    if len(pins) != len(tails):
        return None
    if any(g >= t and (g - t) % n in left for g, t in product(gaps, tails)):
        return None
    residues = _extend_complement(chain, pins)
    if residues is None:
        return None
    high = max(gaps, default=-1)
    actual = {
        pins.get(r, r + n * max(0, (high - r) // n + 1))
        for r in residues
    }
    active = {
        k for i, t in product(left, actual) for k in range((i + t) % n, i + t, n)
    }
    return actual, active


def _unary_oriented(n, alphabet, mixed, cap):
    tails, gaps = defaultdict(set), defaultdict(set)
    leads = set()
    for word in mixed:
        positions = [i for i, c in enumerate(word) if c != "a"]
        leads.add(positions[0])
        for i, j in zip(positions, positions[1:]):
            gaps[word[:i + 1]].add(j - i - 1)
        last = positions[-1]
        tails[word[:last + 1]].add(len(word) - 1 - last)
    for chain, left, right in _digit_charts(n):
        if not leads <= left:
            continue
        terminal_rows = {}
        active = {"a" * i for i in left}
        for stem in sorted(tails.keys() | gaps.keys()):
            row = _unary_row(
                n, chain, left, right, tails[stem], gaps[stem], _degree(stem) == cap
            )
            if row is None:
                break
            terminal_rows[stem], children = row
            active.update(stem + "a" * h for h in children)
        else:
            markers = sorted(alphabet - {"a"})
            return {"a" * n} | {
                v + b + "a" * t
                for v, b in product(active, markers)
                for t in terminal_rows.get(v + b, right)
            }
    return None


def _unary_at_order(n, alphabet, words, cap):
    mixed = {w for w in words if _degree(w)}
    for reversed_words in (False, True):
        target = {w[::-1] for w in mixed} if reversed_words else mixed
        code = _unary_oriented(n, alphabet, target, cap)
        if code is not None:
            return {w[::-1] for w in code} if reversed_words else code
    return None


def solve_unary(alphabet, words, order=None, cap=2):
    """Find a completion admitting a unary factor on either side.

    A cap of None allows any output degree. Malformed inputs raise ValueError.
    A well-formed non-UD or infeasible input returns None.
    """
    alphabet, words = _instance(alphabet, words, order, cap)
    for n in _order_candidates(words, order, cap, alphabet):
        code = _unary_at_order(n, alphabet, words, cap)
        if code is not None:
            return code
    return None


@cache
def _interval_pairs(n):
    return tuple(sorted({
        (tuple(sorted(left)), tuple(sorted(right)))
        for _, left, right in _digit_charts(n)
    }))


@cache
def _complements(n, shape):
    """Enumerate cyclic complements by exact cover of the residue classes."""
    tiles = [sum(1 << ((r + s) % n) for s in shape) for r in range(n)]
    full = (1 << n) - 1

    def cover(used):
        if used == full:
            yield ()
            return
        uncovered = full ^ used
        bit = uncovered & -uncovered
        for r, tile in enumerate(tiles):
            if bit & tile and not used & tile:
                for suffix in cover(used | tile):
                    yield tuple(sorted((r, *suffix)))

    return tuple(sorted(cover(0)))


@cache
def _decompositions(n, first, second):
    """The unique pair summing to each residue in a supplied tiling."""
    pairs = {(r + s) % n: (r, s) for r, s in product(first, second)}
    assert len(first) * len(second) == len(pairs) == n
    return pairs


def _rows(n, shape, height, frozen=()):
    """Enumerate visible representatives, using None for a lift above height."""
    for residues in _complements(n, shape):
        if not set(frozen) <= set(residues):
            continue
        options = [
            (r,) if r in frozen else (*range(r, height + 1, n), None)
            for r in residues
        ]
        for values in product(*options):
            yield dict(zip(residues, values))


def _has(row, n, value):
    return row.get(value % n) == value


def _matched_sum(n, first, second, residue):
    r, s = _decompositions(n, tuple(first), tuple(second))[residue % n]
    x, y = first[r], second[s]
    return None if x is None or y is None else x + y


def _identity(values):
    return {value: value for value in values}


def _progression_bit(n, shape, row, gap):
    total = _matched_sum(n, _identity(shape), row, gap)
    return total is None or total > gap


def _visible(n, left, right, right_rows, left_row, literal):
    markers, runs = literal
    lead, tail = runs[0], runs[-1]
    if len(markers) == 1:
        return _has(left_row, n, tail) and (
            tail not in right or _has(right_rows[markers[0], tail], n, lead)
        )
    if tail not in right:
        return False
    right_row = right_rows[markers[-1], tail]
    if len(markers) == 3:
        return (
            _progression_bit(n, left, left_row, runs[1])
            and _progression_bit(n, right, right_row, runs[2])
        )
    gap = runs[1]
    upper = _matched_sum(n, right_row, left_row, gap)
    if upper is not None and upper <= gap:
        return False
    if lead in left:
        return True
    lower = _matched_sum(n, right_row, _identity(right), gap)
    return lower is not None and lower <= gap


def _lift_right(n, right, row, comparisons, height):
    """Solve the lower difference inequalities on right-representative lifts."""
    support = tuple(row)
    targets = _decompositions(n, support, right)
    lift = {
        r: max(0, (height - r) // n + 1) if v is None else (v - r) // n
        for r, v in row.items()
    }
    edges = set()
    for r, v in product(support, comparisons):
        other, j = targets[(r + v) % n]
        edges.add((other, r, (other + j - r - v) // n))
    for _ in support:
        changed = False
        for source, target, delta in edges:
            lower = lift[source] + delta
            if lower > lift[target]:
                lift[target] = lower
                changed = True
        if not changed:
            break
    else:
        return None
    actual = {r: r + n * lift[r] for r in support}
    if any(v is not None and actual[r] != v for r, v in row.items()):
        return None
    return actual


def _progression_support(n, pure, row):
    return {
        k for a, t in product(pure, row.values()) for k in range((a + t) % n, a + t, n)
    }


def _expand(left, right, alphabet):
    coefficients = Counter({"": 1})
    for p, q in product(left, right):
        coefficients[p + q] -= 1
        for letter in alphabet:
            coefficients[p + letter + q] += 1
    if coefficients[""] or any(value not in (0, 1) for value in coefficients.values()):
        raise AssertionError("The noncommutative product is not characteristic")
    return {w for w, value in coefficients.items() if value == 1}


def _finish_chart(n, left, right, right_rows, left_rows, height, alphabet):
    comparisons = {
        v for (_, i), row in left_rows.items() if i not in left
        for v in row.values() if v is not None and v not in right
    }
    actual_right = {}
    for key, row in right_rows.items():
        actual = _lift_right(n, right, row, comparisons, height)
        if actual is None:
            return None
        actual_right[key] = actual
    cutoff = max(height, max(v for r in actual_right.values() for v in r.values()) + max(right))
    left_factor = {"a" * i for i in left}
    for (mark, i), row in left_rows.items():
        actual = {
            r: v if v is not None else r + n * max(0, (cutoff - r) // n + 1)
            for r, v in row.items()
        }
        left_factor.update(
            "a" * i + mark + "a" * k for k in _progression_support(n, left, actual)
        )
    right_factor = {"a" * j for j in right}
    for (mark, j), row in actual_right.items():
        right_factor.update(
            "a" * k + mark + "a" * j for k in _progression_support(n, right, row)
        )
    return _expand(left_factor, right_factor, alphabet)


def _balanced_oriented(n, alphabet, words):
    grouped = defaultdict(list)
    height = 0
    for word in sorted(words):
        markers, runs = _literal(word)
        if markers:
            grouped[markers[0], runs[0]].append((markers, runs))
            height = max(height, *runs)
    markers = sorted(alphabet - {"a"})
    for left, right in _interval_pairs(n):
        if any(
            len(ms) >= 2 and runs[-1] not in right
            for group in grouped.values() for ms, runs in group
        ):
            continue
        right_keys = tuple(product(markers, right))
        for values in product(tuple(_rows(n, right, height)), repeat=len(right_keys)):
            right_rows = dict(zip(right_keys, values))
            choices = {}
            for (mark, i), literals in grouped.items():
                frozen = {j for j in right if not _has(right_rows[mark, j], n, i)}
                valid = tuple(
                    row for row in _rows(n, left, height, frozen)
                    if all(_visible(n, left, right, right_rows, row, w) for w in literals)
                )
                if not valid:
                    break
                choices[mark, i] = valid
            else:
                for selected in product(*choices.values()):
                    code = _finish_chart(
                        n, left, right, right_rows, dict(zip(choices, selected)),
                        height, alphabet,
                    )
                    if code is not None:
                        return code
    return None


def solve(alphabet, words, order=None, cap=3):
    """Decide and reconstruct ordinary same-alphabet inclusion for cap 0–3.

    Malformed inputs raise ValueError. A well-formed non-UD or infeasible
    input returns None. The selected order is bounded, but need not be least.
    """
    alphabet, words = _instance(alphabet, words, order, cap)
    if cap is None or cap > 3:
        raise ValueError("Ordinary inclusion supports marker caps zero through three")
    orders = _order_candidates(words, order, cap, alphabet)
    for n in orders:
        code = _unary_at_order(n, alphabet, words, cap)
        if code is not None:
            return code
    if cap <= 2 or len(alphabet) == 1:
        return None
    for n in orders:
        if not unique_decodable(words | {"a" * n}):
            continue
        for reversed_words in (False, True):
            target = {w[::-1] for w in words} if reversed_words else words
            code = _balanced_oriented(n, alphabet, target)
            if code is not None:
                return {w[::-1] for w in code} if reversed_words else code
    return None


def verify_witness(code, alphabet, words, order=None, cap=3):
    """Check literal containment, same alphabet, the cap, UD and exact Kraft equality."""
    alphabet, required = _instance(alphabet, words, order, cap)
    if code is None:
        raise AssertionError("Expected a completion")
    _, code = _instance(alphabet, code, order, cap)
    height = max(map(len, code), default=0)
    base = len(alphabet)
    if not required <= code or not unique_decodable(code):
        raise AssertionError("Witness lacks literal containment or unique decipherability")
    if cap is not None and any(_degree(w) > cap for w in code):
        raise AssertionError("Witness exceeds the marker cap")
    pure = {len(w) for w in code if not _degree(w)}
    if len(pure) != 1 or (order is not None and pure != {order}):
        raise AssertionError("Witness has the wrong pure order")
    if sum(base ** (height - len(w)) for w in code) != base ** height:
        raise AssertionError("Witness lacks exact Kraft equality")
    return next(iter(pure))


def _unary_interval(n):
    return {"a" * i for i in range(n)}


def _singleton_word(i, g, h, j, markers="bbb"):
    first, middle, last = markers
    return "a" * i + first + "a" * g + middle + "a" * h + last + "a" * j


def _cubic_singleton_witness(i, g, h, j, markers="bbb", alphabet="ab"):
    """Explicit positive certificates for the cubic singleton classification."""
    first, middle, last = markers
    if first == last and (g, h) == (j, i):
        if i == j:
            if i > 0:
                return None
            prefixes = {"", first, first + middle}
            return _expand(prefixes, {""}, alphabet)
        if i < j:
            witness = _cubic_singleton_witness(j, h, g, i, markers[::-1], alphabet)
            return {w[::-1] for w in witness}
        u = "a" * i + first
        v = u + "a" * j + middle
        left = {"", "a" * i} | {
            stem + tail for stem, tail in product((u, v), _unary_interval(2 * i))
        }
        return _expand(left, _unary_interval(i), alphabet)
    if (first, g) == (last, j):
        witness = _cubic_singleton_witness(j, h, g, i, markers[::-1], alphabet)
        return {w[::-1] for w in witness}
    left = {"", "a" * i + first + "a" * g}
    right = _unary_interval(max(i, g, h, j) + 1)
    right.update(k + first + "a" * g for k in _unary_interval(i))
    right.update(k + last + "a" * j for k in _unary_interval(h + 1))
    return _expand(left, right, alphabet)


def _multiletter_singleton_controls():
    alphabet = "abc"
    positive = exceptional = solver_checks = 0
    for markers in product("bc", repeat=3):
        for i, g, h, j in product(range(4), repeat=4):
            word = _singleton_word(i, g, h, j, markers)
            forbidden = i == g == h == j and i > 0 and markers[0] == markers[-1]
            witness = _cubic_singleton_witness(i, g, h, j, markers, alphabet)
            if forbidden:
                assert witness is None
                prefixes = {word[:k] for k in range(len(word))}
                cap_four = _expand(prefixes, {""}, alphabet)
                verify_witness(cap_four, alphabet, {word}, cap=4)
                assert max(map(_degree, cap_four)) == 4
                exceptional += 1
            else:
                verify_witness(witness, alphabet, {word})
                positive += 1
            if max(i, g, h, j) <= 1:
                chosen = solve(alphabet, {word})
                if forbidden:
                    assert chosen is None
                else:
                    verify_witness(chosen, alphabet, {word})
                solver_checks += 1
    for runs, markers, n in (
        ((1, 1, 1, 1), "bcd", 2),
        ((2, 1, 2, 1), "bcb", 4),
        ((1, 2, 1, 2), "bcb", 4),
    ):
        witness = _cubic_singleton_witness(*runs, markers, "abcd")
        verify_witness(witness, "abcd", {_singleton_word(*runs, markers)}, order=n)
    print(
        f"Ternary singleton profiles through height 3: {positive} cubic witnesses, "
        f"{exceptional} cap-four constructions for the exceptional shapes; "
        f"{solver_checks} general selector checks at height at most 1. "
        "Three four-letter controls passed."
    )


def _graph_problem(vertices, edges, pure_free):
    tails = []
    slot = 3
    while len(tails) < vertices:
        if not pure_free or slot & (slot - 1):
            tails.append(slot)
        slot += 1
    edge_gaps = [slot + 3 * k + 2 for k in range(len(edges))]
    if pure_free:
        last_slot = max([3, *tails, *edge_gaps])
        largest_dyadic = 1 << (last_slot - 1).bit_length()
        dyadic = [1 << i for i in range(largest_dyadic.bit_length())]
        gap = largest_dyadic + 1
        n = gap + 1
        top = [(1, gap, tail) for tail in dyadic]
        guard = {"bba"}
    else:
        gap = slot + 3 * len(edges)
        n = gap + 2
        while list(_prime_divisors(n)) != [n]:
            n += 1
        top = [(n, gap, gap + 1)]
        guard = {"a" * n}
    words = guard | {_singleton_word(i, g, 0, j) for i, g, j in top}
    words.update("a" * 3 + "baa" + "b" + "a" * t for t in tails)
    for (u, v), g in zip(edges, edge_gaps):
        words.add("ab" + "a" * g + "b" + "a" * tails[u])
        words.add("aab" + "a" * g + "b" + "a" * tails[v])
    return words, n, top, tails


def _color_chart(words, n, top, tails, colors, pure_free):
    heads = dict(zip(tails, colors))
    lead, gap, _ = top[0]
    heads[gap] = lead
    active = {(lead, gap)}
    for w in sorted(words):
        if _degree(w) != 2 or w == "bba":
            continue
        i, g, tail = _literal(w)[1]
        delay = g - heads[tail]
        if delay < 0 or heads.setdefault(delay % n, i) != i:
            return None
        active.add((i, delay))
    if pure_free:
        for i in range(3):
            heads.setdefault(i, 3)
    for _, _, tail in top:
        heads.setdefault(tail, 1)
        assert heads[tail] > 0
    return heads, active


def _color_witness(n, chart):
    heads, active = chart
    left = {""} | {
        "a" * i + "b" + "a" * k
        for i, delay in active for k in range(delay % n, delay + 1, n)
    }
    right = _unary_interval(n) | {
        "a" * k + "b" + "a" * tail
        for tail, t in heads.items() for k in range(t)
    }
    return _expand(left, right, "ab")


def _graph_controls():
    # These check the chart of the written reduction, not the general solver on K4.
    for pure_free in (True, False):
        instances = assignments = 0
        complete_graphs = []
        for vertices in range(1, 5):
            pairs = tuple(combinations(range(vertices), 2))
            for mask in range(1 << len(pairs)):
                edges = [edge for k, edge in enumerate(pairs) if mask & (1 << k)]
                words, n, top, tails = _graph_problem(vertices, edges, pure_free)
                assert unique_decodable(words)
                assert {_degree(w) for w in words} == ({2, 3} if pure_free else {0, 2, 3})
                assert sum(_degree(w) == 3 for w in words) == len(top)
                colorable = False
                for colors in product(range(3), repeat=vertices):
                    proper = all(colors[u] != colors[v] for u, v in edges)
                    chart = _color_chart(words, n, top, tails, colors, pure_free)
                    assert (chart is not None) == proper
                    if proper and not colorable:
                        code = _color_witness(n, chart)
                        verify_witness(code, "ab", words, n)
                        assert max(map(_degree, code)) == 3
                        colorable = True
                    assignments += 1
                assert colorable == (vertices < 4 or len(edges) < 6)
                if vertices >= 3 and edges == list(pairs):
                    complete_graphs.append(f"K{vertices} {'YES' if colorable else 'NO head vector'}")
                instances += 1
        mode = "Pure-free" if pure_free else "Prescribed-prime"
        print(
            f"{mode} 3-colouring charts: {instances} UD graph inputs, "
            f"{assignments} head vectors, {', '.join(complete_graphs)}."
        )


def controls():
    def expect_malformed(solver, alphabet, words, order=None, cap=2):
        try:
            solver(alphabet, words, order, cap)
        except ValueError:
            return
        raise AssertionError("Malformed input did not raise ValueError")

    for solver in (solve, solve_unary):
        for alphabet, words, order, cap in (
            ("b", {"b"}, None, 2), ("ab", {""}, None, 2), ("ab", {"ac"}, None, 2),
            ({"a", "bc"}, {"a"}, None, 2), ("ab", "ab", None, 2),
            ("ab", {None}, None, 2), ("ab", {"b"}, 0, 2), ("ab", {"b"}, True, 2),
            ("ab", {"b"}, None, -1),
        ):
            expect_malformed(solver, alphabet, words, order, cap)
        assert solver("ab", {"aa", "bb", "aabb"}) is None
        assert solver("ab", {"aa", "b"}, order=3) is None
    expect_malformed(solve, "ab", {"b"}, cap=4)
    assert solve("ab", {"bbb"}, cap=2) is None
    verify_witness(solve("a", {"aaa"}), "a", {"aaa"}, order=3)
    verify_witness(solve("ab", set(), order=1), "ab", set(), order=1)
    assert solve("ab", set(), cap=0) is None
    print("Malformed inputs, non-UD inputs, pure-order conflicts and marker-cap boundaries checked.")

    unary_sample = {"aab", "bba"}
    witness = solve_unary("ab", unary_sample, cap=2)
    verify_witness(witness, "ab", unary_sample, cap=2)
    benchmark = {"aabb", "aabbb", "bb"}
    assert solve_unary("ab", benchmark, cap=3) is None
    assert solve("ab", benchmark, cap=2) is None
    assert solve("ab", benchmark, order=1) is None
    assert solve("ab", benchmark, order=2) is None
    verify_witness(solve("ab", benchmark), "ab", benchmark, order=3)
    mirror = {w[::-1] for w in benchmark}
    verify_witness(solve("ab", mirror, order=3), "ab", mirror, order=3)
    ternary = {"aacc", "aaccb", "cc"}
    verify_witness(solve("abc", ternary, order=3), "abc", ternary, order=3)
    cross_label = {w.replace("b", "c") for w in benchmark} | {"aacbc"}
    assert solve_unary("abc", cross_label, order=3, cap=3) is None
    code = _expand(_unary_interval(3) | {"aac"}, {"", "c"}, "abc")
    verify_witness(code, "abc", cross_label, order=3)
    bad = {"aabbb", "abaaba", "abb"}
    assert unique_decodable(bad | {"aa"}) and solve("ab", bad, order=2) is None
    print("Cap-two reconstruction; binary, reversed and ternary balanced controls; fixed-order UD NO.")

    for H in range(1, 25):
        sharp = {_singleton_word(H, H - 1, H, H - 1)}
        witness = _cubic_singleton_witness(H, H - 1, H, H - 1)
        verify_witness(witness, "ab", sharp, order=2 * H)
        if H <= 3:
            for n in range(1, 2 * H):
                assert solve("ab", sharp, order=n) is None
            verify_witness(solve("ab", sharp), "ab", sharp, order=2 * H)
        repeated = {_singleton_word(H, H, H, H)}
        w = next(iter(repeated))
        prefixes = {w[:k] for k in range(len(w))}
        verify_witness(_expand(prefixes, {""}, "ab"), "ab", repeated, order=H + 1, cap=4)
        if H <= 2:
            assert solve("ab", repeated) is None
    positive_profiles = 0
    for i, g, h, j in product(range(6), repeat=4):
        witness = _cubic_singleton_witness(i, g, h, j)
        if i == g == h == j and i > 0:
            assert witness is None
            continue
        verify_witness(witness, "ab", {_singleton_word(i, g, h, j)})
        positive_profiles += 1
    print(
        "Singleton sharp witnesses and symmetric cap-four controls at H=1..24; "
        f"{positive_profiles} positive cubic profiles through H=5."
    )

    _multiletter_singleton_controls()
    _graph_controls()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solve", nargs="+", metavar="ALPHABET_OR_WORD")
    parser.add_argument("--order", type=int)
    parser.add_argument("--cap", type=int)
    parser.add_argument("--unary", action="store_true", help="Require a unary factor")
    args = parser.parse_args()
    if not args.solve:
        if args.order is not None or args.cap is not None or args.unary:
            parser.error("--order, --cap and --unary require --solve")
        controls()
        return
    alphabet, *words = args.solve
    solver = solve_unary if args.unary else solve
    cap = args.cap if args.cap is not None else (2 if args.unary else 3)
    try:
        code = solver(alphabet, words, args.order, cap)
    except ValueError as error:
        parser.error(str(error))
    if code is None:
        print("NO")
    else:
        verify_witness(code, alphabet, words, args.order, cap)
        print("YES", *sorted(code))


if __name__ == "__main__":
    main()
