from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent


def read_literal_catalogue():
    data = {}
    for line in (HERE / 'primary_table.txt').read_text().splitlines():
        name, *raw = line.split()
        assert name not in data
        data[name] = raw
    return data


def literal(word, lead_scale, tail_scale):
    lead, tail = (int(digit, 17) for digit in word)
    return 'a' * (lead * lead_scale) + 'b' + 'a' * (tail * tail_scale)


def coordinates(word):
    assert len(word) == 2
    return tuple(int(digit, 17) for digit in word)


def comparisons(words, lead_scale, tail_scale):
    leads = [(hi[0] - lo[0], a, b) for a, b in combinations(sorted(words), 2)
             if (lo := coordinates(a))[1] == (hi := coordinates(b))[1]]
    tails = [(hi[1] - lo[1], a, b) for a, b in combinations(sorted(words), 2)
             if (lo := coordinates(a))[0] == (hi := coordinates(b))[0]]
    for ldiff, llo, lhi in leads:
        for rdiff, rlo, rhi in tails:
            if lead_scale * ldiff != tail_scale * rdiff:
                continue
            terms = tuple(literal(w, lead_scale, tail_scale) for w in (rhi, llo, rlo, lhi))
            assert terms[:2] != terms[2:]
            assert terms[0] + terms[1] == terms[2] + terms[3]
            yield {'scales': [lead_scale, tail_scale],
                   'leading_difference': ldiff, 'trailing_difference': rdiff,
                   'equalities': [[rhi, llo], [rlo, lhi]], 'literal': terms[0] + terms[1]}


def is_ud(strings):
    pending = {right[len(left):] for left in strings for right in strings
               if left != right and right.startswith(left)}
    seen = set()
    while pending:
        current = pending.pop()
        if not current:
            return False
        if current in seen:
            continue
        seen.add(current)
        for word in strings:
            if current.startswith(word):
                pending.add(current[len(word):])
            if word.startswith(current):
                pending.add(word[len(current):])
    return True


def main():
    literal_catalogue = read_literal_catalogue()
    common = literal_catalogue.pop('YCOMMON')
    assert common == '01 07 0D 0E 82 84 86 B1 B2'.split()
    names = [f'Y{i}' for i in range(1, 39)] + [f'Z{i}' for i in range(1, 26)]
    lead_file = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / 'lead_catalogue.json'
    comparison_data = json.loads(lead_file.read_text())
    assert set(comparison_data) == set(names)
    assert all(comparison_data[name].split() == literal_catalogue[name] for name in names)
    witnesses = {}
    summary = Counter()
    for name, partial_row in literal_catalogue.items():
        words = partial_row + (common if name.startswith('Y') else [])
        size, max_length = {'X': (13, 12), 'Y': (16, 15), 'Z': (17, 16), 'P': (18, 17)}[name[0]]
        assert len(set(words)) == len(words) == size
        actual_max_length = max(sum(coordinates(word)) + 1 for word in words)
        assert actual_max_length == max_length and size == max_length + 1
        assert is_ud([literal(word, 1, 1) for word in words])
        options = []
        for lead_side in (True, False):
            power_options = []
            for scale in (2, 4, 8, 16):
                lead_scale, tail_scale = (scale, 1) if lead_side else (1, scale)
                candidates = tuple(w for w in comparisons(words, lead_scale, tail_scale)
                                   if (w['leading_difference'] if lead_side else w['trailing_difference']) % 2)
                if candidates:
                    power_options.append(candidates[0])
            options.append(power_options)
        witnesses[name] = {'lengths': [size, actual_max_length], 'double_lead': options[0], 'double_tail': options[1]}
        signature = tuple(tuple(max(w['scales']) for w in family) for family in options)
        summary[(name[0], signature)] += 1
    for name in names:
        for direction in ('double_lead', 'double_tail'):
            assert witnesses[name][direction], (name, direction)
    for key, count in sorted(summary.items()):
        print(key, count)
    print('Source identity: 63 / 63 rows and nine shared Y words; UD and witness check passed')
    saved = json.loads((HERE / 'witnesses.json').read_text())
    assert set(saved) == set(witnesses)
    for name, results in witnesses.items():
        for direction in ('double_lead', 'double_tail'):
            expect = results[direction][0] if results[direction] else None
            assert saved[name][direction] == expect, (name, direction)
    print('Pinned per-direction literal witnesses agree')


if __name__ == '__main__':
    main()
