from itertools import combinations
from math import gcd

from replay import coordinates, read_literal_catalogue
from x_core_probe import all_differences, census

MODULUS = 72
LEAD_ANCHOR = frozenset({0, 4, 5, 9})
LEAD_DIFFS = {1, 4, 5, 9}
TAIL_ANCHORS = (frozenset({0, 2, 8, 10}), frozenset({0, 3, 6}))
TAIL_DIFFS = {2, 3, 6, 8, 10}


def has_translate(table, side, anchor):
    other_side = 1 - side
    for other in {pair[other_side] for pair in table}:
        fiber = {pair[side] for pair in table if pair[other_side] == other}
        if any({a + shift for a in anchor} <= fiber for shift in fiber):
            return True
    return False


def mandatory_holes(leading, trailing):
    translates = {shift: {(left + shift) % MODULUS for left in leading}
                  for shift in range(MODULUS)}
    mandatory = set().union(*(translates[shift] for shift in trailing))
    assert len(mandatory) == len(leading) * len(trailing)
    unfillable = set(range(MODULUS)) - mandatory
    for points in translates.values():
        if points.isdisjoint(mandatory):
            unfillable -= points
    return unfillable


def main():
    source = read_literal_catalogue()
    for i, required_count in enumerate((39, 189, 118, 254), 1):
        name = f'X{i}'
        words = source[name]
        assert len(words) == 13
        one_table = frozenset(coordinates(word) for word in words)
        literal_leads, literal_tails = all_differences({one_table: ()})
        assert {1, 4} <= set(literal_leads) and {2, 3, 8} <= set(literal_tails)
        # That forces 12|n with n>=13. The integer-gap census below therefore applies.
        all_tables = census(words)
        assert len(all_tables) == required_count
        leads, tails = all_differences(all_tables)
        assert set(leads) == LEAD_DIFFS and set(tails) == TAIL_DIFFS
        assert any(has_translate(table, 0, LEAD_ANCHOR) for table in all_tables)
        for tail in TAIL_ANCHORS:
            assert any(has_translate(table, 1, tail) for table in all_tables)
        print(name, 'literal necessary divisibilities and common stable anchors passed')
    # The full spectra force both sizes to be multiples of six and n to be divisible by eight.
    # At n=72 the only possible leading sizes are six and twelve.
    tail_types = {gcd(d, MODULUS) for d in TAIL_DIFFS}
    allowed = {left for left in range(MODULUS)
               if all(gcd(left - anchor, MODULUS) not in tail_types for anchor in LEAD_ANCHOR)}
    assert allowed == {0, 4, 5, 9, 28, 29, 52, 53}
    for extras, hole in zip(combinations(sorted(allowed - LEAD_ANCHOR), 2), (24, 24, 32, 28, 24, 24), strict=True):
        proposed = LEAD_ANCHOR | set(extras)
        assert hole in mandatory_holes(proposed, TAIL_ANCHORS[0])
        print('six-element case', extras, 'unfillable residue', hole)


if __name__ == '__main__':
    main()
