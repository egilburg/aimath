"""Prefix-tail enumeration for X2 with pure b^3 and cap four."""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import argparse


def read_x2(source):
    pairs = next(line.split()[1:] for line in source.read_text().splitlines()
                 if line.startswith("X2 "))
    return {"a" * int(pair[0], 17) + "b" + "a" * int(pair[1], 17) for pair in pairs}


def ud(dictionary):
    seen = {y[len(x):] for x in dictionary for y in dictionary
            if x != y and y.startswith(x)}
    work = list(seen)
    for residual in work:
        if residual in dictionary:
            return False
        new = {word[len(residual):] for word in dictionary if word.startswith(residual)}
        new.update(residual[len(word):] for word in dictionary if residual.startswith(word))
        work.extend(new - seen)
        seen.update(new)
    return True


def add_product(target, left, middle, right, sign=1):
    for x, a in left.items():
        for y, b in right.items():
            target[x + middle + y] += a * b * sign


def prior_product(past_p, past_q, rank):
    known = Counter()
    for i in range(1, rank):
        add_product(known, past_p[i], "b", past_q[rank - i])
        add_product(known, past_p[i], "", past_q[rank - i], -1)
    for i in range(rank):
        add_product(known, past_p[i], "a", past_q[rank - 1 - i])
    known = {word: c for word, c in known.items() if c}
    assert all(not word.startswith("bbb") for word in known)
    return known


def top_words(past_p, past_q):
    top_p = {word for layer in past_p for word in layer if word.count("b") == 2}
    top_q = {word for layer in past_q for word in layer if word.count("b") == 1}
    return {left + "b" + right for left, right in product(top_p, top_q)}


def row_options(prefix, residual, required, partial):
    prefix_b = prefix.count("b")
    max_p = 2 - prefix_b
    domain = {k: prefix + "b" * k for k in range(5 - prefix_b)}
    must = {k for k, word in domain.items() if word in required}
    may = {k for k, word in domain.items() if prefix_b + k and ud(partial | {word})}
    total = sum(residual.values())
    if not must <= may or not len(must) <= total <= len(may):
        return
    for extra in combinations(sorted(may - must), total - len(must)):
        positions = must | set(extra)
        previous = 0
        p = {}
        for k, word in domain.items():
            coefficient = previous + residual[k] - int(k in positions)
            if k > max_p and coefficient:
                break
            if k == max_p and coefficient not in (0, 1):
                break
            if coefficient:
                p[word] = coefficient
            previous = coefficient
        else:
            yield p, {domain[k] for k in positions}


def advance(rank, past_p, past_q, partial):
    known = prior_product(past_p, past_q, rank)
    required = {word for word in partial if word.count("a") == rank}
    domain = ["a" * rank]
    domain.extend("a" * k + "b" + "a" * (rank - k) for k in range(rank + 1))
    q_must = {word[3:] for word in required if word.startswith("bbb")}
    q_may = {word for word in domain if word not in required and ud(partial | {"bbb" + word})}
    if not q_must <= q_may:
        return
    optional = sorted(q_may - q_must)
    for how_many in range(len(optional) + 1):
        for extra in combinations(optional, how_many):
            q = dict.fromkeys(q_must | set(extra), 1)
            q_code = {"bbb" + word for word in q}
            accumulated = partial | q_code
            if not ud(accumulated):
                continue
            rows = defaultdict(Counter)
            residual = Counter(known)
            residual.subtract(q)
            for word in set(residual) | (required - q_code):
                prefix, _, tail = word.rpartition("a")
                rows[prefix + "a"][len(tail)] += residual[word]
            options = [list(row_options(p, r, required, accumulated)) for p, r in rows.items()]
            for row_choice in product(*options):
                p = {}
                c = set(q_code)
                for p_row, c_row in row_choice:
                    p.update(p_row)
                    c.update(c_row)
                assert required <= c
                all_p, all_q = past_p + [p], past_q + [q]
                top = top_words(all_p, all_q)
                assert {word for word in top if word.count("a") == rank} <= c
                extended = partial | c | top
                if ud(extended):
                    yield all_p, all_q, extended


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("--rank", type=int, default=4)
    args = parser.parse_args()
    seed = read_x2(args.source)
    for j in (0, 1):
        left = [dict.fromkeys(["", "b", "bb"], 1), dict.fromkeys(["a"] + (["bba"] if j else []), 1)]
        right = [{"": 1}, {"ab": 1}]
        first_dictionary = seed | {"bbb", "ba", "bba" + "b" * j, "bbbab"} | top_words(left, right)
        states = [(left, right, first_dictionary)]
        for rank in range(2, args.rank + 1):
            states = [child for state in states for child in advance(rank, *state)]
            print("dual table", j, "rank", rank, "surviving prefixes", len(states), flush=True)
            if not states:
                break
            cover = sum(ud(c | {"a" * 144}) for _, _, c in states)
            print("minimum literal dictionary size", min(len(c) for _, _, c in states),
                  "compatible with a^144", cover, flush=True)


if __name__ == "__main__":
    main()
