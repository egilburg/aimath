"""Integer flow replay of the X2, b-order-2 initial signed branches."""
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path
import argparse

from dual_order3 import add_product, read_x2, ud


@cache
def runs(length, limit):
    if not length:
        return ((),)
    return tuple((first, *other) for first in range(limit + 1)
                 for other in runs(length - 1, limit - first))


def factor_product(known_p, known_q, rank):
    known = Counter()
    for i in range(rank):
        add_product(known, known_p[i], "a", known_q[rank - 1 - i])
    for i in range(1, rank):
        add_product(known, known_p[i], "b", known_q[rank - i])
        add_product(known, known_p[i], "", known_q[rank - i], -1)
    return known


def graph(vertices, edges):
    neighbors = {v: set() for v in vertices}
    for tail, head, side, top in edges:
        neighbors[tail].add(head)
        neighbors[head].add(tail)
    return neighbors


def components(neighbors):
    remaining = set(neighbors)
    parts = []
    while remaining:
        part = {min(remaining)}
        queue = list(part)
        for v in queue:
            extra = neighbors[v] - part
            queue.extend(extra)
            part.update(extra)
        remaining -= part
        parts.append(part)
    return parts


@cache
def block_graph(inner, p_cap, q_cap, p_step, q_step):
    vertices = runs(2, 4 - inner)
    edges = []
    for i, j in vertices:
        degree = i + j + inner
        if degree <= p_cap:
            edges.append(((i, j), (i, j + q_step), 0, degree == p_cap))
        if degree <= q_cap:
            edges.append(((i, j), (i + p_step, j), 1, degree == q_cap))
    parts = components(graph(vertices, edges))
    fixed = None
    cycle_rank = len(edges) - len(vertices) + len(parts)
    assert cycle_rank in (0, 1)
    if cycle_rank:
        for edge in edges:
            if edge[3] and len(components(graph(vertices, [e for e in edges if e != edge]))) == len(parts):
                fixed = edge
                break
        assert fixed is not None
    forest = [edge for edge in edges if edge != fixed]
    order = []
    neighbors = graph(vertices, forest)
    directions = {frozenset(edge[:2]): edge for edge in forest}
    while forest:
        leaf = next(v for v in vertices if len(neighbors[v]) == 1)
        other = neighbors[leaf].pop()
        neighbors[other].remove(leaf)
        edge = directions[frozenset((leaf, other))]
        forest.remove(edge)
        order.append((leaf, other, edge))
    return parts, fixed, order


def support_choices(part, total, must, may):
    mandatory = part & must
    optional = sorted(part & may - mandatory)
    if not len(mandatory) <= total <= len(mandatory) + len(optional):
        return
    for extra in combinations(optional, total - len(mandatory)):
        yield mandatory | set(extra)


def block_options(mid, known, required, allowed, d, e, p_step, q_step):
    inner = sum(mid)
    parts, fixed, order = block_graph(inner, d, e, p_step, q_step)
    base = {v: "a".join("b" * j for j in (v[0], *mid, v[1]))
            for part in parts for v in part}
    must = {v for v, word in base.items() if word in required}
    may = {v for v, word in base.items() if allowed(word)}
    if not must <= may:
        return
    mass = [sum(known[base[v]] for v in part) for part in parts]
    choices = [list(support_choices(part, count, must, may)) for part, count in zip(parts, mass)]
    for support in product(*choices):
        visited = set().union(*support)
        balance = {v: int(v in visited) - known[word] for v, word in base.items()}
        for value in (0, 1) if fixed else (0,):
            remaining = dict(balance)
            layers = [{}, {}]
            if fixed:
                tail, head, side, _ = fixed
                remaining[tail] += value
                remaining[head] -= value
                if value:
                    layers[side][base[tail]] = value
            for leaf, other, (tail, head, side, top) in order:
                coefficient = remaining[leaf] if leaf == head else -remaining[leaf]
                if top and coefficient not in (0, 1):
                    break
                if coefficient:
                    layers[side][base[tail]] = coefficient
                remaining[other] += remaining[leaf]
                remaining[leaf] = 0
            else:
                assert not any(remaining.values())
                yield *layers, {base[v] for v in visited}


def advance(rank, past_p, past_q, partial, d, e):
    known = factor_product(past_p, past_q, rank)
    required = {word for word in partial if word.count("a") == rank}

    @cache
    def allowed(word):
        return word != "a" * rank and ud(partial | {word})

    p_step = 1 + max(map(len, past_p[0]))
    q_step = 1 + max(map(len, past_q[0]))
    frames = []
    for middle in runs(rank - 1, 4):
        options = list(block_options(middle, known, required, allowed, d, e, p_step, q_step))
        if not options:
            return
        if options != [({}, {}, set())]:
            frames.append(options)
    for choices in product(*frames):
        p, q = {}, {}
        code = set()
        for pl, ql, cl in choices:
            p.update(pl)
            q.update(ql)
            code.update(cl)
        new_p, new_q = past_p + [p], past_q + [q]
        if all(any(value < 0 and word.count("b") == top - 1
                   for layer in layers for word, value in layer.items())
               for layers, top in [(new_p, d), (new_q, e)]):
            continue
        tops = [{word for layer in layers for word in layer if word.count("b") == top}
                for layers, top in [(new_p, d), (new_q, e)]]
        forced = {left + "b" + right for left, right in product(*tops)}
        assert required <= code
        assert {word for word in forced if word.count("a") == rank} <= code
        prospective = partial | code | forced
        if ud(prospective):
            yield new_p, new_q, prospective


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("--branch", choices="ABCD", default=None)
    args = parser.parse_args()
    seed = read_x2(args.source) | {"bb", "ba", "bbab"}
    one = {"": 1}
    two = {"": 1, "b": 1}
    variants = [
        ("A", 2, 1, [two, {"a": 1}], [one, {"ab": 1}], 5),
        ("B", 2, 1, [two, {"bba": 1}], [one, {"a": 1}], 2),
        ("C", 1, 2, [two, {"a": 1}], [one, {"ab": 1}], 9),
        ("D", 1, 2, [one, {}], [two, {"a": 1, "ab": 1, "bab": 1}], 5),
    ]
    for name, d, e, start_p, start_q, cutoff in variants:
        if args.branch is not None and args.branch != name:
            continue
        states = [(start_p, start_q, seed)]
        count = []
        for rank in range(2, cutoff + 1):
            states = [new for state in states for new in advance(rank, *state, d, e)]
            count.append(len(states))
            print(name, rank, len(states), flush=True)
        assert count[-1] == 0


if __name__ == "__main__":
    main()
