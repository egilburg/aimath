"""Literal UD one-a table census for the sparse X2 seed."""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from dual_order3 import read_x2, ud


def tables(seed, cap, order):
    domain = [(i, j) for i in range(cap + 1) for j in range(cap + 1 - i) if i + j]
    required = {(1, 0)}
    for pairs in combinations(domain, order):
        if not required <= set(pairs):
            continue
        if len({(i % order, j % order) for i, j in pairs}) != order:
            continue
        words = {"b" * i + "a" + "b" * j for i, j in pairs}
        if ud(seed | {"b" * order} | words):
            yield pairs


def main():
    parser = ArgumentParser()
    parser.add_argument("source", type=Path)
    args = parser.parse_args()
    seed = read_x2(args.source)
    order_two = list(tables(seed, 4, 2))
    order_three = list(tables(seed, 4, 3))
    assert order_two == [((1, 0), (2, 1)), ((1, 0), (2, 2))]
    assert order_three == [((1, 0), (2, j), (3, 1)) for j in range(3)]
    print("cap four, b-order 2", order_two)
    print("cap four, b-order 3", order_three)
    for order in (2, 3, 4):
        print("cap five, b-order", order, "literal tables", sum(1 for _ in tables(seed, 5, order)))


if __name__ == "__main__":
    main()
