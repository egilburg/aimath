"""Finite exact checks of tag cuts and Fibonacci covers used in the report."""

from fractions import Fraction
from itertools import combinations, product
from math import isqrt


def words(alphabet, length):
    return ["".join(letters) for letters in product(alphabet, repeat=length)]


def dictionary(source):
    return dict(zip(source, ("1" * i + "0" for i in range(len(source) - 1)))) | {
        source[-1]: "1" * (len(source) - 1)
    }


def encode(source, code):
    return "".join(code[letter] for letter in source)


def decode(literal, code):
    inverse = {value: key for key, value in code.items()}
    output = []
    pending = ""
    for digit in literal:
        pending += digit
        if pending in inverse:
            output.append(inverse[pending])
            pending = ""
    return None if pending else "".join(output)


def parsed(literal, code, left, right):
    source = decode(literal, code)
    if source == "":
        return True
    if source is None or "a" not in source:
        return False
    gaps = source.split("a")
    return gaps[0] in left and gaps[-1] in right


def check_endpoint_tags():
    code = dictionary("xycdefag")
    context_l = encode("agxxa", code)
    context_r = encode("agca", code)
    checked_tags = 0
    checked_slice = 0

    for length in range(1, 7):
        for source in words("xy", length):
            binary = encode(source, code)
            # Recover all aligned and unaligned cuts directly.
            starts = [len(encode(source[:k], code)) for k in range(length + 1)]
            slice_pairs = [
                (encode(source[:k], code), encode(source[k:], code))
                for k in range(length + 1)
            ]
            slice_pairs += [
                (encode(source[:k], code) + "1", encode("x" + source[k + 1:], code))
                for k in range(length) if source[k] == "y"
            ]
            assert sorted(slice_pairs) == sorted(
                (binary[:k], binary[k:]) for k in range(len(binary) + 1)
            )
            checked_slice += 1

            left_tests = [
                {source[k:] for k in range(1, length) if source[k - 1:k + 1] == pattern}
                for pattern in ("xx", "yy")
            ]
            left_tests.append({
                "x" + source[k + 1:] for k in range(length) if source[k] == "y"
            })
            for tag_index, test in enumerate(left_tests, 1):
                if not test:
                    continue
                for a, b in combinations(test, 2):
                    longer, shorter = sorted((a, b), key=len, reverse=True)
                    if longer.endswith(shorter):
                        difference = longer[:-len(shorter)]
                        assert difference[0] == difference[-1]
                suffix_tag = "d" + "c" * tag_index
                endpoint = {""} | {item + suffix_tag for item in test}
                literal = encode(source + suffix_tag, code)
                cuts = {
                    k for k in range(len(literal) + 1)
                    if parsed(literal[k:] + context_l, code, endpoint, {""})
                }
                predicted = {len(literal)}
                predicted.update(starts[k] for k in range(length) if source[k:] in test)
                predicted.update(
                    starts[k] + 1 for k in range(length)
                    if source[k] == "y" and "x" + source[k + 1:] in test
                )
                assert cuts == predicted
                checked_tags += 1

            for tag_index, pattern in enumerate(("xy", "yx"), 1):
                test = {
                    source[:k] for k in range(1, length) if source[k - 1:k + 1] == pattern
                }
                if not test:
                    continue
                for a, b in combinations(test, 2):
                    longer, shorter = sorted((a, b), key=len, reverse=True)
                    if longer.startswith(shorter):
                        difference = longer[len(shorter):]
                        assert difference[0] != difference[-1]
                prefix_tag = "e" * tag_index + "f"
                endpoint = {""} | {prefix_tag + item for item in test}
                literal_tag = encode(prefix_tag, code)
                suffix = literal_tag + binary
                cuts = {
                    k for k in range(len(suffix) + 1)
                    if parsed(context_r + suffix[:k], code, {""}, endpoint)
                }
                predicted = {0} | {len(literal_tag) + len(encode(j, code)) for j in test}
                assert cuts == predicted
                checked_tags += 1
    return checked_slice, checked_tags


def red(n):
    return (isqrt(5 * n * n) - n) % 2 == 0


def phase_less(n, boundary):
    floor = (isqrt(5 * n * n) - n) // 2
    p, q = boundary.numerator, boundary.denominator
    return 5 * n * n * q * q < ((n + 2 * floor) * q + 2 * p) ** 2


def check_fibonacci_covers():
    fib = [0, 1]
    while fib[-1] < 10000:
        fib.append(fib[-1] + fib[-2])
    checked = 0
    for m in range(5, 11):
        size = 2 ** m
        for exponent in range(2, m + 1):
            width = Fraction(1, 2 ** exponent)
            for test_red in (False, True):
                q = next(q for k, q in enumerate(fib)
                         if q * q * width >= size and bool(k % 2) == test_red)
                for left in (Fraction(0), Fraction(1, 7), Fraction(1, 3), Fraction(2, 3)):
                    right = left + width
                    classes = {}
                    for j in range(size, 2 * size):
                        if not phase_less(j, left) and phase_less(j, right):
                            classes.setdefault(j % q, []).append(j)
                    assert len(classes) ** 2 <= 36 * width * size
                    for indices in classes.values():
                        assert all(red(y - x) == test_red for x, y in combinations(indices, 2))
                    checked += 1
    return checked


if __name__ == "__main__":
    slices, tags = check_endpoint_tags()
    print(f"{slices} binary slice cut lists and {tags} isolated tag tests passed")
    print(f"{check_fibonacci_covers()} exact Fibonacci cover samples passed")
