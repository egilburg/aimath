from itertools import product

hole = "00001011"
long_prefixes = set("""
000001 000010 000100 000110 000111 001000 001010
001011 001100 001110 010101 010110 010111 011001
011011 011101 011111 100001 101001 110001 111001
""".split())
prefix_for_tail = {
    "00000000": "10000001011",
    "00000001": "10000010110",
    "00000010": "10000001011",
    "00000011": "10000001011",
    "00000101": "10000000010",
    "00001011": "10000000100",
    "00010011": "10000101100",
}


def has_cycle(word):
    size = len(word)
    stream = word * (2 + 7 // size)
    successor = []
    for i in range(size):
        window = stream[i:i + 8]
        step = 8 if window[:6] in long_prefixes else 6
        successor.append(None if window == hole else (i + step) % size)
    for phase in range(size):
        for _ in range(size):
            phase = successor[phase]
            if phase is None:
                break
        else:
            return True
    return False


for length in range(11):
    for letters in product("01", repeat=length):
        assert has_cycle(hole + "".join(letters))
print("All 2047 seed gaps through length ten survive.")

tails = set()
for L in range(11, 83):
    delta = (L + 7) // 9
    offsets = (max(0, L - delta - 1 - i * delta) for i in range(8))
    tail = "".join(
        str(int(offset == delta + 1 or (offset == 0 and bit == "1")))
        for bit, offset in zip(hole, offsets)
    )
    tails.add(tail)
assert tails == set(prefix_for_tail)
for tail, prefix in prefix_for_tail.items():
    assert len(prefix) == 11 and prefix[0] == "1"
    assert not has_cycle(prefix + tail)
print("All seven tail cases have an acyclic nineteen-letter seed period.")
