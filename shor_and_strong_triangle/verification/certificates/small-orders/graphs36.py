"""Enumeration of divisor-class graphs on the 36 cyclic residues."""
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd

ORDER = 36
DIVISORS = (1,2,3,4,6,9,12,18)
FULL = (1 << ORDER)-1
ALL_CLASSES = (1 << len(DIVISORS))-1


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def classes(code):
    return tuple(DIVISORS[i] for i in bits(code))


@cache
def graph(code):
    gc = set(classes(code))
    deltas = tuple(x for x in range(1, ORDER) if gcd(ORDER,x) in gc)
    return tuple(sum(1 << ((v+x)%ORDER) for x in deltas) for v in range(ORDER))


def color_order(candidates, neighbors):
    ordered = []
    colors = []
    color = 0
    while candidates:
        color += 1
        stable = candidates
        while stable:
            bit = stable & -stable
            v = bit.bit_length()-1
            ordered.append(v)
            colors.append(color)
            candidates ^= bit
            stable &= ~neighbors[v] ^ bit
    return ordered, colors


@cache
def max_clique(code):
    neighbors = graph(code)
    best = ()

    def search(current, candidates):
        nonlocal best
        if len(current) > len(best):
            best = current
        ordered, bounds = color_order(candidates, neighbors)
        for v, bound in reversed(list(zip(ordered,bounds))):
            if len(current)+bound <= len(best):
                return
            search(current+(v,), candidates & neighbors[v])
            candidates ^= 1 << v

    # Every clique can be translated to contain zero.
    search((0,),neighbors[0])
    return tuple(sorted(best))


def candidates():
    return tuple(g for g in range(ALL_CLASSES+1) if g <= (ALL_CLASSES ^ g)
                 and len(max_clique(g))*len(max_clique(ALL_CLASSES ^ g)) == ORDER)


def clique_samples(code, size, normalized_limit=None):
    """Enumerate size-optimal cliques containing 0, then take all their translates."""
    neighbors = graph(code)
    def search(chosen, P):
        if len(chosen) == size:
            yield chosen
            return
        if P.bit_count()+len(chosen) < size:
            return
        for v in bits(P):
            P ^= 1 << v
            yield from search(chosen+(v,), P & neighbors[v])
            if P.bit_count()+len(chosen) < size:
                break
    actual = set()
    for index, block in enumerate(search((0,),neighbors[0])):
        if normalized_limit is not None and index >= normalized_limit:
            break
        actual.update(tuple(sorted((v+t)%ORDER for v in block)) for t in range(ORDER))
    return sorted(actual)


def main():
    accepted = candidates()
    print('Graphs up to complement:',len(accepted),accepted, flush=True)
    for g in accepted:
        a = max_clique(g)
        b = max_clique(ALL_CLASSES ^ g)
        print(f'{g:3d}',classes(g),(len(a),len(b)), a,b, flush=True)

if __name__ == '__main__':
    main()
