"""Exact finite checks for the order-30 clause in the complexity report."""

from collections import Counter
from functools import cache
from itertools import product

ORDER = 30
DIVISORS = (2, 3, 5, 6, 10, 15, 30)
SHIFTS = (5, 10, 15)
# Slot orientation 1 puts 1+x on the left, and 0 puts it on the right.
TEMPLATES = {
    (0, 0, 0): (4, {"t": (1,)}, {}),
    (1, 0, 1): (21, {"R": (5,)}, {}),
    (1, 1, 0): (38, {}, {}),
    (0, 0, 1): (93, {"t": (1,)}, {}),
    (0, 1, 0): (110, {"t": (1,)}, {"r": (5, 6, 7, 8, 9)}),
    (1, 1, 1): (127, {}, {}),
}


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return tuple(result)


def cyclotomic_factors():
    factors = {}
    for n in (1,) + DIVISORS:
        remainder = [-1] + [0] * (n - 1) + [1]
        for d, divisor in factors.items():
            if n % d:
                continue
            degree = len(divisor) - 1
            quotient = [0] * (len(remainder) - degree)
            for i in range(len(quotient) - 1, -1, -1):
                value = remainder[i + degree]
                quotient[i] = value
                for j, coeff in enumerate(divisor):
                    remainder[i + j] -= value * coeff
            assert not any(remainder)
            remainder = quotient
        factors[n] = tuple(remainder)
    return factors


@cache
def feasible(factor, modulus, required, limit):
    """Check divisibility, correct total mass and the prescribed coefficient bounds."""
    mass = sum(factor)
    assert factor[0] == 1 and mass % modulus == 0
    target = mass // modulus
    quotient_length = ORDER - len(factor) + 1
    quotient = [0] * quotient_length
    lower = [int(i in required) for i in range(ORDER)]
    minimum = [[0] * modulus for _ in range(ORDER + 1)]
    maximum = [[0] * modulus for _ in range(ORDER + 1)]
    for i in range(ORDER - 1, -1, -1):
        minimum[i] = minimum[i + 1][:]
        maximum[i] = maximum[i + 1][:]
        minimum[i][i % modulus] += lower[i]
        maximum[i][i % modulus] += limit
    budget = [target] * modulus
    terms = [(j, c) for j, c in enumerate(factor) if j and c]

    def search(i):
        if i == ORDER:
            return not any(budget)
        r = i % modulus
        low = max(lower[i], budget[r] - maximum[i + 1][r])
        high = min(limit, budget[r] - minimum[i + 1][r])
        if low > high:
            return False
        known = sum(c * quotient[i - j] for j, c in terms if 0 <= i - j < quotient_length)
        if i >= quotient_length:
            low, high = max(low, known), min(high, known)
        for coefficient in range(low, high + 1):
            if i < quotient_length:
                quotient[i] = coefficient - known
            budget[r] -= coefficient
            if search(i + 1):
                return True
            budget[r] += coefficient
        return False

    return search(0)


def check_templates(splits):
    alphabet = "cstlmrLMR"
    for row, (mask, right, left) in TEMPLATES.items():
        pure_p, pure_q, _, _ = splits[mask]
        assert set(pure_p + pure_q) <= {0, 1}
        p = ["c" * i for i, x in enumerate(pure_p) if x]
        q = ["c" * i for i, x in enumerate(pure_q) if x]
        p += [letter + "c" * i for letter, exps in left.items() for i in exps]
        q += ["c" * i + letter for letter, exps in right.items() for i in exps]
        assert len(p) == len(set(p)) and len(q) == len(set(q))
        coeff = Counter({"": 1})
        for a, b in product(p, q):
            coeff[a + b] -= 1
            for letter in alphabet:
                coeff[a + letter + b] += 1
        assert set(coeff.values()) <= {0, 1}
        required = {"c" * 30, *alphabet[1:], "ccs", "ccct", "cccccct"}
        for orientation, l, r, d in zip(row, "lmr", "LMR", SHIFTS):
            required.add("c" * d + r if orientation else l + "c" * d)
        assert all(coeff[word] == 1 for word in required)


def main():
    factors = cyclotomic_factors()
    splits = []
    for bits in range(1 << len(DIVISORS)):
        sides = [[d for i, d in enumerate(DIVISORS) if bool(bits & (1 << i)) == s]
                 for s in (True, False)]
        polynomials = []
        for ds in sides:
            polynomial = (1,)
            for d in ds:
                polynomial = multiply(polynomial, factors[d])
            polynomials.append(polynomial)
        assert multiply(*polynomials) == (1,) * ORDER
        moduli = [max({1, 2, 3, 5}.intersection(ds) | {1}) for ds in sides]
        splits.append((*polynomials, *moduli))

    guards = []
    for mask, (p, q, p_mod, q_mod) in enumerate(splits):
        if feasible(p, p_mod, (0, 2), 1) and feasible(p, p_mod, (0, 3, 6), 1):
            guards.append(mask)

    print(f"guard survivors ({len(guards)} of {len(splits)}): {guards}")
    assert len(guards) == 38
    for row in ((1, 0, 0), (0, 1, 1)):
        survivors = guards[:]
        counts = []
        for orientation, d in zip(row, SHIFTS):
            remaining = []
            for i in survivors:
                p, q, p_mod, q_mod = splits[i]
                pair, other = ((p, p_mod), (q, q_mod)) if orientation else ((q, q_mod), (p, p_mod))
                if feasible(*pair, (0, d), 2) and all(feasible(*other, (j,), 1) for j in (0, d)):
                    remaining.append(i)
            survivors = remaining
            counts.append(len(survivors))
        print(f"row {row}, surviving splits after each slot: {counts}")
        assert not survivors
    check_templates(splits)
    print("All six local positive templates verified.")


if __name__ == "__main__":
    main()
