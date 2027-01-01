Full cycles in the groups of finite maximal codes
Revision r2 · 31 December 2026

Each CSV gives a minimal complete deterministic automaton for X*.
The columns are state, successor under a, successor under b.
State 0 is initial and is the only final state. A codeword is the
label of a nonempty path from 0 to 0 with no internal visit to 0.

File                 Group                 States    Max length             Words
base.csv             order 36 on six           73            36            37,990
simple.csv           alternating on six        70            36            48,406
symm.csv             symmetric on six          73            36            41,126
alternating10.csv    alternating on ten        74            28           475,420
alternating12.csv    alternating on twelve    298            72    12,224,134,543,104

The first three tables have k = 3. They use the identity, a three-cycle
and a transposition respectively in row 5 of the construction. The
positions in the report are indexed by the number of b's read from
the root. They differ from the state IDs assigned on minimizing.
Read b repeatedly from 0 and take positions 0, 4, 8, 3, 7, 11 in
that order. This gives the list F. On that list the word aaaaab acts
by two three-cycles, a four-cycle and a transposition, or a six-cycle,
respectively. The degree-twelve example uses two phases of the alternating
construction as in Section 12. The orders of a and b are 4d and 2d in
these four cases.

The separate example alternating10.csv is the table printed on page 12.
It uses the printed state numbers directly. Starting at 0, each of a
and b first returns after 20 steps, twice the degree. The word bbababa
maps the state set onto D. On D, ba induces two five-cycles and the
seventh power of aabbababa induces a three-cycle. Its five conjugate
triples connect D. The checker verifies these permutations directly.

From the directory containing the programs run

  (cd automata && python3 ../check_tables.py)
  python3 verify.py
  mkdir replay
  (cd replay && python3 ../generate.py)

Use Python 3.11 or later with assertions enabled. The generator writes
five CSVs to the current directory. The two checkers read the supplied
CSVs directly. Expected outputs are in verification/. The mathematical
arguments are in the report at
https://github.com/egilburg/aimath/tree/full_cycles_in_prefix_codes-r2/full_cycles_in_prefix_codes
