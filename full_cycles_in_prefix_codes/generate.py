"""Generate the binary first-return automata of the report. Python 3.11+."""
import csv

# Section 4. Target column, offset, and optional interchange before shifting.
ROWS = {
    4: "30 21t 31t 02t",
    5: "01 31t 02t 31",
    6: "30 02 31t 02t",
    7: "01 31t 02t 31",
    8: "11 02t 31 02",
    12: "31t 22 32 03",
    13: "02t 32 03 32u",
}
CHANGES = {'base': (), 'simple': (7, 11, 8), 'symm': (7, 8)}

def timeout(i, k):
    x, c = divmod(i, 4)
    return 8 * (k - x) - (4 + c if c else 0)

def run(i, j, k, change):
    m = 4 * k
    while j >= 14:
        j -= 8
        i = (i + 4) % m
    if j <= 3 or j >= 9 and j <= 11:
        return (i + j + 1 - (4 if j >= 9 else 0)) % m
    x, c = divmod(i, 4)
    d, r, *s = ROWS[j].split()[c]
    if s == ['t'] and x in (0, 1):
        x = 1 - x
    if s == ['u'] and x in (0, k - 1):
        x = k - 1 - x
    q = 4 * ((x + int(r)) % k) + int(d)
    if j == 5 and change and q in change:
        q = change[(change.index(q) + 1) % len(change)]
    return q

def quotient(rows):
    color = [int(i == 0) for i in range(len(rows))]
    while True:
        blocks = {}
        refined = [blocks.setdefault((i == 0, color[a], color[b]), len(blocks))
                   for i, (a, b) in enumerate(rows)]
        if len(blocks) == len(set(color)):
            break
        color = refined
    small = [(refined[rows[refined.index(q)][0]], refined[rows[refined.index(q)][1]])
             for q in range(len(blocks))]
    return small

def base_automaton(k, name):
    assert k >= 3 and k % 2
    change = CHANGES[name]
    root = (0, 0)
    states = [root]
    number = {root: 0}
    table = []
    for i, j in states:
        a = (i, j+1) if j+1 < timeout(i, k) else root
        b = (run(i, j, k, change), 0)
        assert b[0] == 0 or b[0] > i
        for t in [a, b]:
            if t not in number:
                number[t] = len(states)
                states.append(t)
        table.append((number[a], number[b]))
    return quotient(table)

def expanded(k, q):
    """Expanded alternating example, keeping the prefix of W since the last visit."""
    ordinary = base_automaton(k, 'simple')
    target = 'a'*q + 'b'*q + 'a'*(7*q) + 'b'*(2*q)
    root = (0, 0, '')
    pos = [0]
    for _ in range(4*k-1):
        pos.append(ordinary[pos[-1]][1])
    cycle = [(pos[-4], 0), (pos[-3], 0), (pos[-4], 1)]
    memory = [root]
    assigned = {root: 0}
    rows = []
    for state, phase, history in memory:
        row = []
        for x, a in enumerate('ab'):
            r = (phase + 1) % q
            t = ordinary[state][x] if r == 0 else state
            tail = history + a
            if tail == target:
                if (t, r) in cycle:
                    t, r = cycle[(cycle.index((t, r))+1) % 3]
                tail = ''
            if (t, r) == (0, 0):
                tail = ''
            while not target.startswith(tail):
                tail = tail[1:]
            point = (t, r, tail)
            if point not in assigned:
                assigned[point] = len(memory)
                memory.append(point)
            row.append(assigned[point])
        rows.append(row)
    return quotient(rows)


def degree_ten():
    """Construct the table of Section 14 independently of the printed digits.

    Read unlike pairs as single blocks and like pairs with two more
    letters. A counter advances modulo five, with an occasional adjacent
    interchange before the increment. At the end of bbababa permute three
    states. Minimization gives the table in the report.
    """
    word = "bbababa"
    root = (0, "", "")
    cycle = [(4, "ba", ""), (3, "ab", "a"), (4, "ab", "a")]
    change = dict(zip(cycle, cycle[1:] + cycle[:1]))

    def step(state, c):
        j, last, pending = state
        s = pending + c
        if len(s) < 4 and s not in ("ab", "ba"):
            return j, last, s
        if j:
            if last[-2:] in ("ab", "ba"):
                swap = len(s) == 2 and s != last[-2:]
            elif len(s) == 2:
                swap = last in ("aaaa", "bbbb")
            else:
                swap = last[0] != s[0]
            h = 1 if last[0] == "a" else 2
            if swap and j in (h, h+1):
                j = 2*h+1-j
        return root if j == 4 else (j+1, s, "")

    start = (root, "")
    queue, ids, rows = [start], {start: 0}, []
    for state, prefix in queue:
        row = []
        for c in "ab":
            t = step(state, c)
            tail = prefix + c
            if tail == word:
                t = change.get(t, t)
            while tail == word or not word.startswith(tail):
                tail = tail[1:]
            target = start if t == root else (t, tail)
            if target not in ids:
                ids[target] = len(queue)
                queue.append(target)
            row.append(ids[target])
        rows.append(row)
    return quotient(rows)


if __name__ == '__main__':
    cases = {name: base_automaton(3, name) for name in CHANGES}
    cases['alternating10'] = degree_ten()
    cases['alternating12'] = expanded(3, 2)
    for name, table in cases.items():
        with open(name + '.csv', 'w', newline='') as stream:
            w = csv.writer(stream, lineterminator='\n')
            w.writerow(['state', 'a', 'b'])
            w.writerows((i, a, b) for i, (a, b) in enumerate(table))
        print(name, len(table), 'states')
