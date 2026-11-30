from collections import defaultdict, deque
from itertools import combinations
from replay import coordinates, read_literal_catalogue


def census(token_words, period=None):
    initial = frozenset(coordinates(w) for w in token_words)
    max_gap = max(lead for lead, tail in initial) + max(tail for lead, tail in initial)
    seen = {initial: ()}
    pending = deque([initial])
    while pending:
        row = pending.popleft()
        outgoing = defaultdict(list)
        for lead, prev in row:
            for nxt, tail in initial:
                gap = (prev + nxt) % period if period else prev + nxt
                outgoing[gap].append((lead, tail))
        for gap in range(period or max_gap + 1):
            successor = frozenset(outgoing[gap])
            if len(successor) < len(outgoing[gap]):
                return None
            if successor not in seen:
                seen[successor] = seen[row] + (gap,)
                pending.append(successor)
    return seen


def all_differences(tables):
    leads = defaultdict(list)
    tails = defaultdict(list)
    for table, gaps in tables.items():
        for (i, j), (k, l) in combinations(sorted(table), 2):
            if j == l:
                leads[k-i].append((gaps, ((i,j),(k,l))))
            if i == k:
                tails[l-j].append((gaps, ((i,j),(k,l))))
    return leads, tails


def oddpart(n):
    while n % 2 == 0:
        n //= 2
    return n


if __name__ == '__main__':
    for name, words in read_literal_catalogue().items():
        if not name.startswith('X'):
            continue
        seen = census(words)
        leads, tails = all_differences(seen)
        print(name, len(seen), sorted(leads), sorted(tails))
        for l, r in [(leads, tails), (tails, leads)]:
            print([(a, b) for a in sorted(l) for b in sorted(r)
                   if a % 2 and not b % 2 and a == oddpart(b)])
