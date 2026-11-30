from itertools import combinations
from math import gcd

from replay import coordinates, is_ud, read_literal_catalogue

N = 144
L = {0, 4, 5, 9, 32, 36, 41, 68, 85, 112, 117, 121}
L1 = {0, 1, 5, 32, 36, 37, 64, 68, 81, 100, 113, 117}
R = {0, 2, 8, 10, 48, 50, 56, 58, 96, 98, 104, 106}
R1 = {0, 3, 6, 24, 54, 57, 72, 75, 78, 96, 126, 129}


def base_table():
    return ({(lead, tail) for lead in L - {5} for tail in R - {8, 10}}
            | {(lead, tail) for lead in L1 - {5} for tail in {8, 10}}
            | {(5, tail) for tail in R1})


def shift_line(table, axis, line, shift):
    assert axis in (0, 1)
    if axis == 0:
        return {(lead, (tail + shift) % N) if lead == line else (lead, tail)
                for lead, tail in table}
    return {((lead + shift) % N, tail) if tail == line else (lead, tail)
            for lead, tail in table}


def invariant(table):
    # If a leading difference is zero or a tail gcd type, the tail difference
    # is nonzero and a tail gcd type. This excludes return to phase zero.
    tail_types = {gcd(i - j, N) for support in (R, R1) for i, j in combinations(support, 2)}
    for (i, j), (k, l) in combinations(table, 2):
        if i == k or gcd(i - k, N) in tail_types:
            assert j != l and gcd(j - l, N) in tail_types


def main():
    base = base_table()
    assert {tail for lead, tail in base if lead == 0} == R
    assert {lead for lead, tail in base if tail == 0} == L
    tables = [base, shift_line(base, 0, 0, 1), shift_line(base, 1, 0, 1), shift_line(base, 1, 0, 2)]
    primary = read_literal_catalogue()
    for i, table in enumerate(tables, 1):
        name = f'X{i}'
        expected = {coordinates(word) for word in primary[name]}
        assert len(table) == N
        assert all(0 <= lead < N and 0 <= tail < N for lead, tail in table)
        assert expected == {(lead, tail) for lead, tail in table if lead + tail + 1 <= 12}
        assert len(expected) == 13
        words = sorted('a' * lead + 'b' + 'a' * tail for lead, tail in table)
        assert is_ud(tuple(words) + ('a' * N,))
        invariant(table)
        print(name, '144 pairs, exact source short set has 13 words, literal SP passed')


if __name__ == '__main__':
    main()
