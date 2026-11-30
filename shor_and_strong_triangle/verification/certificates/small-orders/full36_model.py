"""Independent construction of the unchanged Full36 rectangle constraints."""
from itertools import combinations, product

ORDER = 36


def edge(difference):
    return difference % 4 == 2 or difference % 9 in {3, 6}


def crt(a, b):
    return (9*a+28*b) % ORDER


def rectangle_families():
    first_form = {
        tuple(sorted(crt(a+2*i, choices[i]+3*j) for i, j in product(range(2), range(3))))
        for a in range(2) for choices in product(range(3), repeat=2)
    }
    second_form = {
        tuple(sorted(crt(choices[j]+2*i, b+3*j) for i, j in product(range(2), range(3))))
        for b in range(3) for choices in product(range(2), repeat=3)
    }
    cliques = sorted(first_form | second_form)
    selectors = sorted({
        tuple(sorted(crt(i+2*choice_a[i], j+3*choice_b[j]) for i, j in product(range(2), range(3))))
        for choice_a in product(range(2), repeat=2) for choice_b in product(range(3), repeat=3)
    })
    assert (len(cliques), len(selectors)) == (36, 108)
    assert all(len(clique) == 6 and all(edge(x-y) for x, y in combinations(clique, 2)) for clique in cliques)
    assert all(len(selector) == 6 and not any(edge(x-y) for x, y in combinations(selector, 2)) for selector in selectors)
    return cliques, selectors


def independent(pairs):
    return all(not (x == u or edge(x-u)) or edge(y-v) for (x,y), (u,v) in combinations(pairs, 2))


def shifted_reverse(k):
    table = {(x, (k-1-x) % ORDER) for x in range(ORDER)}
    assert independent(table)
    assert sum(x+y+1 <= k for x,y in table) == k
    return table


def partition(cliques, selectors):
    """Row indices for one partition of the 36x36 board into rectangles."""
    clique, selector = cliques[0], selectors[0]
    assert len({(x+y) % ORDER for x, y in product(clique, selector)}) == ORDER
    translated_cliques = [tuple(sorted((x+s-selector[0]) % ORDER for x in clique)) for s in selector]
    translated_selectors = [tuple(sorted((y+c-clique[0]) % ORDER for y in selector)) for c in clique]
    return [(cliques.index(x), selectors.index(y)) for x,y in product(translated_cliques, translated_selectors)]
