"""Find graph cases with a single triangle-proof partition."""
from itertools import combinations, permutations, product
from math import gcd

from graphs36 import ORDER, DIVISORS, ALL_CLASSES, candidates, classes


def divisor_mask(values):
    return sum(1 << DIVISORS.index(d) for d in {gcd(ORDER,x-y) for x,y in combinations(values,2)})


def factor_pairs():
    results = set()
    for digits in set(permutations((2,2,3,3))):
        prefix = 1
        radices = []
        for d in digits:
            radices.append(tuple(prefix*j for j in range(d)))
            prefix *= d
        for side in product((0,1),repeat=4):
            p = tuple(sorted(sum(z) for z in product(*(r for r,i in zip(radices,side) if i==0))))
            q = tuple(sorted(sum(z) for z in product(*(r for r,i in zip(radices,side) if i==1))))
            assert sorted(x+y for x,y in product(p,q)) == list(range(ORDER))
            results.add((p,q))
    return sorted(results)


def witnesses():
    pair_info = [(divisor_mask(p),divisor_mask(q),p,q) for p,q in factor_pairs()]
    answers = {}
    for g in candidates():
        match = next(((p,q) for a,b,p,q in pair_info if not a & ~g and not b & g),None)
        if match is not None:
            answers[g] = match
    return answers


if __name__=='__main__':
    done = witnesses()
    left = sorted(set(candidates())-done.keys())
    print('Ordinary partition witnesses:',len(done))
    print('Remaining graph masks:',len(left),left)
    for g in left:
        print(g,classes(g),classes(ALL_CLASSES ^ g))
