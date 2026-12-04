import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import ShorAndStrongTriangle.DivisorGraphCore
import ShorAndStrongTriangle.BayonetWitnesses

/-!
# Ultra-Fast Kernel-Verified Active-Clause LRAT Checker (`ActiveRUPFast`)

This module provides a pure-kernel (`decide +kernel`, zero `native_decide`, zero `sorry`,
zero `axiom`) refutation verifier specialized to RUP cores that use only `.rect` and
`.conflict` clauses (direct coordinate variable encoding `v = r * n + c + 1`, with zero
`ThreshTree` overhead):

1. **Direct Bit-Literal Semantics (`evalLitBit`, `coordVal`, `MaskFalsifiesBits`)**:
   - Cell `(r, c)` maps to variable ID `r * n + c + 1`.
   - Literal `+v` encodes as `2 * v` and `-v` encodes as `2 * v + 1`, eliminating all
     `Int` arithmetic inside kernel verification.
   - `coordVal n T v` evaluates `v ≥ 1` directly as `decide (((v - 1) / n, (v - 1) % n) ∈ T)`.
2. **Packed Chunk Decoding & Row-Mask Rectangle Checking**:
   - `allowedChunks`, `activeChunks`, `stepsChunks` pack 14-bit integers (`val + 1`, `0`
     terminator) into `List Nat` chunks of up to 32 items for instantaneous elaboration.
   - `checkRectRow` checks `c × s ∩ allowed ⊆ cl` via `n`-bit row masks (`n ≤ 72`) rather
     than scanning the full `allowed` list.
   - `buildAdjBits` precomputes the `n`-bit Cayley adjacency mask once per graph.
3. **8-Way `Trie8` & Bottom-Up `OctTree` (`Trie8.getMSB`, `Trie8.get?`, `buildOctTree`)**:
   - Depth `≤ 5` lookup for active clauses and depth `≤ 3`–`5` lookup for derived clauses,
     with `Nat` bitmask (`negMask : Nat`) unit propagation.
4. **Soundness (`realizes_verifyFastSplit_lt`, `verifyFastLRAT_sound`)**:
   - Any realizing table `T` subset of `decodeCells n allowedChunks` yields `False`,
     hence `(shortCells k T).card < target`.
-/

set_option autoImplicit false

namespace ShorAndStrongTriangle

section BitLiteralSemantics

/-- Bit-index encoding of a SAT literal `l : Int` (`+v ↦ 2 * v`, `-v ↦ 2 * v + 1`). -/
def litBit (l : Int) : Nat :=
  if l > 0 then 2 * l.natAbs else 2 * l.natAbs + 1

/-- Evaluate a bit-encoded literal `b : Nat` (`2 * v` positive, `2 * v + 1` negative)
    under Boolean valuation `σ : Nat → Bool`. -/
def evalLitBit (σ : Nat → Bool) (b : Nat) : Bool :=
  if b % 2 == 0 then σ (b / 2) else !(σ (b / 2))

/-- Evaluate a bit-encoded clause `cl : List Nat` under `σ`. -/
def evalClauseBits (σ : Nat → Bool) (cl : List Nat) : Bool :=
  cl.any (evalLitBit σ)

/-- Assignment `σ` satisfies bit-encoded CNF formula `F`. -/
def SatisfiesBits (σ : Nat → Bool) (F : List (List Nat)) : Prop :=
  ∀ c ∈ F, evalClauseBits σ c = true

/-- Bitmask invariant: every bit set in `negMask` encodes a literal falsified by `σ`. -/
def MaskFalsifiesBits (σ : Nat → Bool) (negMask : Nat) : Prop :=
  ∀ b : Nat, negMask.testBit b = true → evalLitBit σ b = false

@[simp]
theorem evalClauseBits_nil (σ : Nat → Bool) : evalClauseBits σ [] = false := rfl

@[simp]
theorem evalClauseBits_cons (σ : Nat → Bool) (b : Nat) (cl : List Nat) :
    evalClauseBits σ (b :: cl) = (evalLitBit σ b || evalClauseBits σ cl) := rfl

theorem evalLitBit_two_mul (σ : Nat → Bool) (v : Nat) :
    evalLitBit σ (2 * v) = σ v := by
  have hmod : (2 * v) % 2 = 0 := Nat.mul_mod_right 2 v
  have hdiv : (2 * v) / 2 = v := Nat.mul_div_right v (by decide)
  simp [evalLitBit, hmod, hdiv]

theorem evalLitBit_two_mul_add_one (σ : Nat → Bool) (v : Nat) :
    evalLitBit σ (2 * v + 1) = !(σ v) := by
  have hmod : (2 * v + 1) % 2 = 1 := by omega
  have hdiv : (2 * v + 1) / 2 = v := by omega
  simp [evalLitBit, hmod, hdiv]

theorem evalLitBit_xor_one (σ : Nat → Bool) (b : Nat) :
    evalLitBit σ (b ^^^ 1) = !(evalLitBit σ b) := by
  have hdiv : (b ^^^ 1) / 2 = b / 2 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_xor]
    have h1 : (1 : Nat).testBit (i + 1) = false := by
      rw [Nat.testBit_add_one]
      simp
    rw [h1, Bool.xor_false]
  have hbit0 : (b ^^^ 1).testBit 0 = !(b.testBit 0) := by
    rw [Nat.testBit_xor]
    simp
  have hmod : ∀ x : Nat, (x % 2 == 0) = !(x.testBit 0) := by
    intro x
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  unfold evalLitBit
  rw [hdiv, hmod (b ^^^ 1), hmod b, hbit0]
  cases b.testBit 0 <;> simp

theorem evalClauseBits_of_mem_true {σ : Nat → Bool} {cl : List Nat} {b : Nat}
    (hb : b ∈ cl) (htrue : evalLitBit σ b = true) : evalClauseBits σ cl = true := by
  unfold evalClauseBits
  exact List.any_eq_true.mpr ⟨b, hb, htrue⟩

theorem evalLitBit_false_of_evalClauseBits_false {σ : Nat → Bool} {cl : List Nat}
    (hc : evalClauseBits σ cl = false) {b : Nat} (hb : b ∈ cl) : evalLitBit σ b = false := by
  unfold evalClauseBits at hc
  cases hval : evalLitBit σ b with
  | false => rfl
  | true =>
    have htrue : cl.any (evalLitBit σ) = true := List.any_eq_true.mpr ⟨b, hb, hval⟩
    rw [htrue] at hc
    cases hc

theorem testBit_one_shiftLeft (a b : Nat) : (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

/-- Bitmask encoding a clause's literals. -/
def clauseBitMask (cl : List Nat) : Nat :=
  cl.foldl (fun (acc : Nat) (b : Nat) => acc ||| (1 <<< b)) 0

theorem maskFalsifiesBits_set {σ : Nat → Bool} {negMask b : Nat}
    (hMask : MaskFalsifiesBits σ negMask) (hb : evalLitBit σ b = false) :
    MaskFalsifiesBits σ (negMask ||| (1 <<< b)) := by
  intro k hk
  rw [Nat.testBit_or, Bool.or_eq_true] at hk
  rcases hk with h1 | h2
  · exact hMask k h1
  · rw [testBit_one_shiftLeft, decide_eq_true_eq] at h2
    subst h2
    exact hb

theorem foldl_clauseBitMask_sound {σ : Nat → Bool} {cl : List Nat} {init : Nat}
    (hinit : MaskFalsifiesBits σ init)
    (hcl : ∀ b ∈ cl, evalLitBit σ b = false) :
    MaskFalsifiesBits σ (cl.foldl (fun (acc : Nat) (b : Nat) => acc ||| (1 <<< b)) init) := by
  induction cl generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact maskFalsifiesBits_set hinit (hcl x (by simp))
    · intro y hy
      exact hcl y (by simp [hy])

theorem clauseBitMask_sound {σ : Nat → Bool} {cl : List Nat}
    (hcl : evalClauseBits σ cl = false) :
    MaskFalsifiesBits σ (clauseBitMask cl) := by
  unfold clauseBitMask
  apply foldl_clauseBitMask_sound
  · intro b hb
    simp at hb
  · intro b hb
    exact evalLitBit_false_of_evalClauseBits_false hcl hb

/-- Direct coordinate Boolean valuation `σ_T` mapping `v ≥ 1` to `((v-1)/n, (v-1)%n) ∈ T`. -/
noncomputable def coordVal (n : Nat) (T : Finset Bayonet.Cell) (v : Nat) : Bool :=
  if v == 0 then false else decide (((v - 1) / n, (v - 1) % n) ∈ T)

theorem coordVal_cell (n : Nat) (T : Finset Bayonet.Cell) {r c : Nat} (hc : c < n) :
    coordVal n T (r * n + c + 1) = decide ((r, c) ∈ T) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le c) hc
  have hne0 : (r * n + c + 1 == 0) = false := by simp
  have hsub : r * n + c + 1 - 1 = r * n + c := by omega
  have hdiv : (r * n + c) / n = r := by
    rw [Nat.mul_comm r n, Nat.mul_add_div hn, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hmod : (r * n + c) % n = c := by
    rw [Nat.mul_comm r n, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  unfold coordVal
  rw [if_neg (by simp), hsub, hdiv, hmod]

theorem coordVal_pos_mem {n : Nat} {T : Finset Bayonet.Cell} {v : Nat}
    (hv : 0 < v) (hval : coordVal n T v = true) :
    ((v - 1) / n, (v - 1) % n) ∈ T := by
  unfold coordVal at hval
  have hne : (v == 0) = false := beq_false_of_ne (Nat.ne_of_gt hv)
  rw [hne] at hval
  exact of_decide_eq_true (by simpa using hval)

end BitLiteralSemantics

section OctTreeContainers

/-- 8-way trie / bottom-up balanced tree for `O(log_8 N)` kernel lookups. -/
inductive Trie8 (α : Type) where
  | empty : Trie8 α
  | leaf (v : α) : Trie8 α
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : Trie8 α) : Trie8 α
  deriving Repr

/-- LSB-first lookup in a `Trie8` of depth `fuel`. -/
def Trie8.get? {α : Type} : Nat → Nat → Trie8 α → Option α
  | _, _, .empty => none
  | _, _, .leaf v => some v
  | 0, _, _ => none
  | f + 1, k, .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    let k' := k >>> 3
    if k &&& 4 == 0 then
      if k &&& 2 == 0 then (if k &&& 1 == 0 then c0.get? f k' else c1.get? f k')
      else (if k &&& 1 == 0 then c2.get? f k' else c3.get? f k')
    else
      if k &&& 2 == 0 then (if k &&& 1 == 0 then c4.get? f k' else c5.get? f k')
      else (if k &&& 1 == 0 then c6.get? f k' else c7.get? f k')

/-- LSB-first insert/update in a `Trie8` of depth `fuel`. -/
def Trie8.set {α : Type} : Nat → Nat → α → Trie8 α → Trie8 α
  | 0, _, v, _ => .leaf v
  | f + 1, k, v, t =>
    let k' := k >>> 3
    match t with
    | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
      if k &&& 4 == 0 then
        if k &&& 2 == 0 then (if k &&& 1 == 0 then .node (c0.set f k' v) c1 c2 c3 c4 c5 c6 c7 else .node c0 (c1.set f k' v) c2 c3 c4 c5 c6 c7)
        else (if k &&& 1 == 0 then .node c0 c1 (c2.set f k' v) c3 c4 c5 c6 c7 else .node c0 c1 c2 (c3.set f k' v) c4 c5 c6 c7)
      else
        if k &&& 2 == 0 then (if k &&& 1 == 0 then .node c0 c1 c2 c3 (c4.set f k' v) c5 c6 c7 else .node c0 c1 c2 c3 c4 (c5.set f k' v) c6 c7)
        else (if k &&& 1 == 0 then .node c0 c1 c2 c3 c4 c5 (c6.set f k' v) c7 else .node c0 c1 c2 c3 c4 c5 c6 (c7.set f k' v))
    | _ =>
      let e := Trie8.empty
      if k &&& 4 == 0 then
        if k &&& 2 == 0 then (if k &&& 1 == 0 then .node (e.set f k' v) e e e e e e e else .node e (e.set f k' v) e e e e e e)
        else (if k &&& 1 == 0 then .node e e (e.set f k' v) e e e e e else .node e e e (e.set f k' v) e e e e)
      else
        if k &&& 2 == 0 then (if k &&& 1 == 0 then .node e e e e (e.set f k' v) e e e else .node e e e e e (e.set f k' v) e e)
        else (if k &&& 1 == 0 then .node e e e e e e (e.set f k' v) e else .node e e e e e e e (e.set f k' v))

/-- MSB-first lookup in a bottom-up `OctTree` starting at bit shift `shift`. -/
def Trie8.getMSB {α : Type} : Nat → Nat → Trie8 α → Option α
  | _, _, .empty => none
  | _, _, .leaf v => some v
  | shift, k, .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    let d := k >>> shift
    let s' := shift - 3
    if d &&& 4 == 0 then
      if d &&& 2 == 0 then (if d &&& 1 == 0 then c0.getMSB s' k else c1.getMSB s' k)
      else (if d &&& 1 == 0 then c2.getMSB s' k else c3.getMSB s' k)
    else
      if d &&& 2 == 0 then (if d &&& 1 == 0 then c4.getMSB s' k else c5.getMSB s' k)
      else (if d &&& 1 == 0 then c6.getMSB s' k else c7.getMSB s' k)

/-- Group a list of subtrees in chunks of 8. -/
def group8 {α : Type} : List (Trie8 α) → List (Trie8 α)
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
    .node a0 a1 a2 a3 a4 a5 a6 a7 :: group8 rest
  | [] => []
  | [a0] => [.node a0 .empty .empty .empty .empty .empty .empty .empty]
  | [a0, a1] => [.node a0 a1 .empty .empty .empty .empty .empty .empty]
  | [a0, a1, a2] => [.node a0 a1 a2 .empty .empty .empty .empty .empty]
  | [a0, a1, a2, a3] => [.node a0 a1 a2 a3 .empty .empty .empty .empty]
  | [a0, a1, a2, a3, a4] => [.node a0 a1 a2 a3 a4 .empty .empty .empty]
  | [a0, a1, a2, a3, a4, a5] => [.node a0 a1 a2 a3 a4 a5 .empty .empty]
  | [a0, a1, a2, a3, a4, a5, a6] => [.node a0 a1 a2 a3 a4 a5 a6 .empty]

/-- Bottom-up 8-way tree construction with explicit structural fuel. -/
def buildOctAux {α : Type} : Nat → List (Trie8 α) → Trie8 α
  | _, [] => .empty
  | _, [t] => t
  | 0, t :: _ => t
  | fuel + 1, ts => buildOctAux fuel (group8 ts)

/-- Build a balanced 8-way `Trie8` from a list in `O(N)` steps. -/
def buildOctTree {α : Type} (xs : List α) : Trie8 α :=
  buildOctAux xs.length (xs.map Trie8.leaf)

/-- Top bit shift `3 * (height - 1)` for a bottom-up `Trie8` of size `len`. -/
def octShift (len : Nat) : Nat :=
  if len ≤ 8 then 0
  else if len ≤ 64 then 3
  else if len ≤ 512 then 6
  else if len ≤ 4096 then 9
  else if len ≤ 32768 then 12
  else 15

/-- Every value stored in a `Trie8` satisfies `P`. -/
def Trie8.All {α : Type} (P : α → Prop) : Trie8 α → Prop
  | .empty => True
  | .leaf v => P v
  | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    c0.All P ∧ c1.All P ∧ c2.All P ∧ c3.All P ∧
    c4.All P ∧ c5.All P ∧ c6.All P ∧ c7.All P

theorem Trie8.get?_all {α : Type} {P : α → Prop} {t : Trie8 α}
    (ht : t.All P) {fuel k : Nat} {v : α} (hget : t.get? fuel k = some v) : P v := by
  induction fuel generalizing k t with
  | zero =>
    cases t with
    | empty => simp [Trie8.get?] at hget
    | leaf w => simp [Trie8.get?] at hget; subst hget; exact ht
    | node _ _ _ _ _ _ _ _ => simp [Trie8.get?] at hget
  | succ f ih =>
    cases t with
    | empty => simp [Trie8.get?] at hget
    | leaf w => simp [Trie8.get?] at hget; subst hget; exact ht
    | node c0 c1 c2 c3 c4 c5 c6 c7 =>
      simp only [Trie8.get?] at hget
      rcases ht with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      split_ifs at hget
      · exact ih h0 hget
      · exact ih h1 hget
      · exact ih h2 hget
      · exact ih h3 hget
      · exact ih h4 hget
      · exact ih h5 hget
      · exact ih h6 hget
      · exact ih h7 hget

theorem Trie8.getMSB_all {α : Type} {P : α → Prop} {t : Trie8 α}
    (ht : t.All P) {shift k : Nat} {v : α} (hget : t.getMSB shift k = some v) : P v := by
  induction t generalizing shift with
  | empty => simp [Trie8.getMSB] at hget
  | leaf w => simp [Trie8.getMSB] at hget; subst hget; exact ht
  | node c0 c1 c2 c3 c4 c5 c6 c7 ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    simp only [Trie8.getMSB] at hget
    rcases ht with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    split_ifs at hget
    · exact ih0 h0 hget
    · exact ih1 h1 hget
    · exact ih2 h2 hget
    · exact ih3 h3 hget
    · exact ih4 h4 hget
    · exact ih5 h5 hget
    · exact ih6 h6 hget
    · exact ih7 h7 hget

theorem Trie8.set_all {α : Type} {P : α → Prop} {fuel k : Nat} {v : α} {t : Trie8 α}
    (ht : t.All P) (hv : P v) : (t.set fuel k v).All P := by
  induction fuel generalizing k t with
  | zero => exact hv
  | succ f ih =>
    cases t with
    | empty =>
      simp only [Trie8.set]
      split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | exact ih (by simp [Trie8.All]) | exact (by simp [Trie8.All])
    | leaf _ =>
      simp only [Trie8.set]
      split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | exact ih (by simp [Trie8.All]) | exact (by simp [Trie8.All])
    | node c0 c1 c2 c3 c4 c5 c6 c7 =>
      simp only [Trie8.set]
      rcases ht with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      split_ifs <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | exact ih h0 | exact ih h1 | exact ih h2 | exact ih h3 |
                exact ih h4 | exact ih h5 | exact ih h6 | exact ih h7 |
                exact h0 | exact h1 | exact h2 | exact h3 |
                exact h4 | exact h5 | exact h6 | exact h7

private theorem group8_all {α : Type} {P : α → Prop} {ts : List (Trie8 α)}
    (hts : ∀ t ∈ ts, t.All P) : ∀ t ∈ group8 ts, t.All P := by
  match ts with
  | [] => intro t ht; simp [group8] at ht
  | [a0] =>
    intro t ht; simp only [group8, List.mem_singleton] at ht; subst ht
    exact ⟨hts a0 (by simp), trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [a0, a1] =>
    intro t ht; simp only [group8, List.mem_singleton] at ht; subst ht
    exact ⟨hts a0 (by simp), hts a1 (by simp), trivial, trivial, trivial, trivial, trivial, trivial⟩
  | [a0, a1, a2] =>
    intro t ht; simp only [group8, List.mem_singleton] at ht; subst ht
    exact ⟨hts a0 (by simp), hts a1 (by simp), hts a2 (by simp), trivial, trivial, trivial, trivial, trivial⟩
  | [a0, a1, a2, a3] =>
    intro t ht; simp only [group8, List.mem_singleton] at ht; subst ht
    exact ⟨hts a0 (by simp), hts a1 (by simp), hts a2 (by simp), hts a3 (by simp),
      trivial, trivial, trivial, trivial⟩
  | [a0, a1, a2, a3, a4] =>
    intro t ht; simp only [group8, List.mem_singleton] at ht; subst ht
    exact ⟨hts a0 (by simp), hts a1 (by simp), hts a2 (by simp), hts a3 (by simp),
      hts a4 (by simp), trivial, trivial, trivial⟩
  | [a0, a1, a2, a3, a4, a5] =>
    intro t ht; simp only [group8, List.mem_singleton] at ht; subst ht
    exact ⟨hts a0 (by simp), hts a1 (by simp), hts a2 (by simp), hts a3 (by simp),
      hts a4 (by simp), hts a5 (by simp), trivial, trivial⟩
  | [a0, a1, a2, a3, a4, a5, a6] =>
    intro t ht; simp only [group8, List.mem_singleton] at ht; subst ht
    exact ⟨hts a0 (by simp), hts a1 (by simp), hts a2 (by simp), hts a3 (by simp),
      hts a4 (by simp), hts a5 (by simp), hts a6 (by simp), trivial⟩
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest =>
    intro t ht
    simp only [group8, List.mem_cons] at ht
    rcases ht with rfl | ht'
    · exact ⟨hts a0 (by simp), hts a1 (by simp), hts a2 (by simp), hts a3 (by simp),
        hts a4 (by simp), hts a5 (by simp), hts a6 (by simp), hts a7 (by simp)⟩
    · exact group8_all (fun q hq => hts q (by simp [hq])) t ht'

private theorem buildOctAux_all {α : Type} {P : α → Prop} (fuel : Nat)
    {ts : List (Trie8 α)} (hts : ∀ t ∈ ts, t.All P) :
    (buildOctAux fuel ts).All P := by
  induction fuel generalizing ts with
  | zero =>
    cases ts with
    | nil => trivial
    | cons t rest => cases rest <;> exact hts t (by simp)
  | succ f ih =>
    cases ts with
    | nil => trivial
    | cons t rest =>
      cases rest with
      | nil => exact hts t (by simp)
      | cons _ _ => exact ih (group8_all hts)

theorem buildOctTree_all {α : Type} {P : α → Prop} {xs : List α}
    (hxs : ∀ x ∈ xs, P x) : (buildOctTree xs).All P := by
  apply buildOctAux_all
  intro t ht
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  exact hxs x hx

end OctTreeContainers

section PackedDecoding

/-- Unpack up to `fuel` 14-bit values (`val + 1`, `0` terminates) from word `w`. -/
def unpackWord (fuel : Nat) (w : Nat) (acc : List Nat) : List Nat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    if w == 0 then acc
    else unpackWord f (w >>> 14) (((w &&& 16383) - 1) :: acc)

/-- Unpack a list of 32-item packed 14-bit words into a flat `List Nat`. -/
def unpackChunks (chunks : List Nat) : List Nat :=
  chunks.foldr (fun w acc => unpackWord 32 w acc) []

/-- Decode packed cell codes `r * n + c` into `List Bayonet.Cell`. -/
def decodeCells (n : Nat) (chunks : List Nat) : List Bayonet.Cell :=
  (unpackChunks chunks).map (fun code => (code / n, code % n))

/-- Build a single `Nat` bitmask from a list of cell codes `r * n + c`. -/
def allowedMaskOfCodes (codes : List Nat) : Nat :=
  codes.foldl (fun (acc : Nat) (x : Nat) => acc ||| (1 <<< x)) 0

/-- Build the `allowedMask` bitmask directly from `allowedChunks`. -/
def allowedMaskOfChunks (chunks : List Nat) : Nat :=
  allowedMaskOfCodes (unpackChunks chunks)

/-- Build the `allowedMask` bitmask directly from an explicit `List Bayonet.Cell`. -/
def allowedMaskOfList (n : Nat) (cells : List Bayonet.Cell) : Nat :=
  cells.foldl (fun (acc : Nat) (p : Bayonet.Cell) => acc ||| (1 <<< (p.1 * n + p.2))) 0

private theorem foldl_natMask_testBit {xs : List Nat} {init k : Nat}
    (hk : init.testBit k = true ∨ k ∈ xs) :
    (xs.foldl (fun (acc : Nat) (x : Nat) => acc ||| (1 <<< x)) init).testBit k = true := by
  induction xs generalizing init with
  | nil =>
    rcases hk with h | h
    · exact h
    · simp at h
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases hk with hinit | hmem
    · left
      rw [Nat.testBit_or, hinit, Bool.true_or]
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · left
        rw [Nat.testBit_or, testBit_one_shiftLeft]
        simp
      · exact Or.inr hmem'

theorem allowedMaskOfCodes_mem {codes : List Nat} {x : Nat} (hx : x ∈ codes) :
    (allowedMaskOfCodes codes).testBit x = true :=
  foldl_natMask_testBit (Or.inr hx)

theorem allowedMaskOfChunks_mem {n : Nat} {chunks : List Nat} {cell : Bayonet.Cell}
    (hmem : cell ∈ decodeCells n chunks) :
    (allowedMaskOfChunks chunks).testBit (cell.1 * n + cell.2) = true := by
  unfold decodeCells at hmem
  rcases List.mem_map.mp hmem with ⟨code, hcode, rfl⟩
  have heq : (code / n) * n + code % n = code := by
    rw [Nat.mul_comm (code / n) n]
    exact Nat.div_add_mod code n
  rw [heq]
  exact allowedMaskOfCodes_mem hcode

theorem allowedMaskOfList_sound {n : Nat} {cells : List Bayonet.Cell} {T : Finset Bayonet.Cell}
    (hT : ∀ cell ∈ T, cell ∈ cells) :
    ∀ cell ∈ T, (allowedMaskOfList n cells).testBit (cell.1 * n + cell.2) = true := by
  intro cell hcell
  have hmem : cell ∈ cells := hT cell hcell
  have hfold : ∀ (xs : List Bayonet.Cell) (init : Nat),
      (init.testBit (cell.1 * n + cell.2) = true ∨ cell ∈ xs) →
      (xs.foldl (fun (acc : Nat) (p : Bayonet.Cell) => acc ||| (1 <<< (p.1 * n + p.2))) init).testBit
        (cell.1 * n + cell.2) = true := by
    intro xs
    induction xs with
    | nil =>
      intro init h
      rcases h with h1 | h2
      · exact h1
      · simp at h2
    | cons p ps ih =>
      intro init h
      simp only [List.foldl_cons]
      apply ih
      rcases h with h1 | h2
      · left; rw [Nat.testBit_or, h1, Bool.true_or]
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · left; rw [Nat.testBit_or, testBit_one_shiftLeft]; simp
        · exact Or.inr h2'
  exact hfold cells 0 (Or.inr hmem)

/-- Split `k` elements from `xs`. -/
def takeDropNat : Nat → List Nat → List Nat × List Nat
  | 0, xs => ([], xs)
  | _ + 1, [] => ([], [])
  | k + 1, x :: xs =>
    let (hd, tl) := takeDropNat k xs
    (x :: hd, tl)

/-- Decode the active-clause stream into bit-encoded clauses `List (List Nat)`. -/
def collectActiveClauses : Nat → List Nat → List (List Nat)
  | _, [] => []
  | 0, _ => []
  | f + 1, 0 :: v₁ :: v₂ :: rest =>
    [2 * v₁ + 1, 2 * v₂ + 1] :: collectActiveClauses f rest
  | f + 1, 1 :: _ :: _ :: len :: rest =>
    let (vars, rest') := takeDropNat len rest
    vars.map (2 * ·) :: collectActiveClauses f rest'
  | _ + 1, _ => []

end PackedDecoding

section FastActiveChecker

/-- Precomputed `n`-bit Cayley adjacency mask: bit `r < n` is `adjMask n mask r 0`. -/
def buildAdjBits (n mask : Nat) : Nat :=
  (List.range n).foldl
    (fun (acc : Nat) (r : Nat) =>
      if r != 0 && maskHasDivisor n mask (Nat.gcd r n) then acc ||| (1 <<< r) else acc)
    0

/-- Fast modular difference `(x - y) mod n` assuming `x < n` and `y < n`. -/
def modDiffFast (n x y : Nat) : Nat :=
  if x ≥ y then x - y else x + n - y

theorem modDiffFast_eq_modDiff {n x y : Nat} (hx : x < n) (hy : y < n) :
    modDiffFast n x y = modDiff n x y := by
  unfold modDiffFast modDiff
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  split_ifs with hge
  · have h1 : x + n - y = (x - y) + n := by omega
    have h2 : x - y < n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
  · have h1 : x + n - y < n := by omega
    rw [Nat.mod_eq_of_lt h1]

private theorem foldl_condBit_testBit {xs : List Nat} {P : Nat → Bool} {init k : Nat} :
    (xs.foldl (fun (acc : Nat) (r : Nat) => if P r then acc ||| (1 <<< r) else acc) init).testBit k =
      (init.testBit k || (decide (k ∈ xs) && P k)) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    by_cases hPx : P x = true
    · rw [if_pos hPx, Nat.testBit_or, testBit_one_shiftLeft]
      by_cases hkx : k = x
      · subst hkx; simp [hPx]
      · have hmem : (k ∈ x :: xs) ↔ k ∈ xs := by simp [hkx]
        simp [Ne.symm hkx, hmem]
    · have hPxf : P x = false := Bool.eq_false_iff.mpr hPx
      rw [if_neg hPx]
      by_cases hkx : k = x
      · subst hkx; simp [hPxf]
      · have hmem : (k ∈ x :: xs) ↔ k ∈ xs := by simp [hkx]
        simp [hmem]

theorem buildAdjBits_testBit {n mask r : Nat} (hr : r < n) :
    (buildAdjBits n mask).testBit r = (r != 0 && maskHasDivisor n mask (Nat.gcd r n)) := by
  unfold buildAdjBits
  rw [foldl_condBit_testBit]
  simp [List.mem_range.mpr hr]

theorem adjBits_testBit_modDiff {n mask x y : Nat} (hn : 0 < n) :
    (buildAdjBits n mask).testBit (modDiff n x y) = adjMask n mask x y := by
  rw [buildAdjBits_testBit (modDiff_lt hn)]
  unfold adjMask
  have hn0 : (n == 0) = false := beq_false_of_ne (Nat.ne_of_gt hn)
  rw [if_neg (by simp [hn0])]

/-- Verify that every allowed cell in rectangle `(c, s)` appears as a positive variable `r*n+col+1`
    in `vars`, using `n`-bit row masks. -/
def checkRectRow (n allowedMask rowLowMask : Nat) (c s vars : List Nat) : Bool :=
  vars.all (0 < ·) &&
  let colMask := s.foldl (fun (acc : Nat) (col : Nat) => acc ||| (1 <<< col)) 0
  let rcPairs := vars.map (fun v => ((v - 1) / n, (v - 1) % n))
  c.all fun r =>
    let rowAllowed := (allowedMask >>> (r * n)) &&& rowLowMask
    let need := rowAllowed &&& colMask
    let haveMask := rcPairs.foldl
      (fun (acc : Nat) (p : Nat × Nat) => if p.1 == r then acc ||| (1 <<< p.2) else acc) 0
    (need &&& haveMask) == need

theorem checkRectRow_sound {n allowedMask : Nat} {c s vars : List Nat}
    (hok : checkRectRow n allowedMask ((1 <<< n) - 1) c s vars = true)
    {r col : Nat} (hr : r ∈ c) (hcol : col ∈ s) (hcol_lt : col < n)
    (hallow : allowedMask.testBit (r * n + col) = true) :
    r * n + col + 1 ∈ vars := by
  unfold checkRectRow at hok
  dsimp only at hok
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hok
  rcases hok with ⟨hpos, hc⟩
  have hrow := hc r hr
  have heq :
      (((allowedMask >>> (r * n)) &&& ((1 <<< n) - 1)) &&&
          s.foldl (fun (acc : Nat) (col : Nat) => acc ||| (1 <<< col)) 0) &&&
        (vars.map (fun v => ((v - 1) / n, (v - 1) % n))).foldl
          (fun (acc : Nat) (p : Nat × Nat) => if p.1 == r then acc ||| (1 <<< p.2) else acc) 0 =
      ((allowedMask >>> (r * n)) &&& ((1 <<< n) - 1)) &&&
        s.foldl (fun (acc : Nat) (col : Nat) => acc ||| (1 <<< col)) 0 := by
    simpa using hrow
  have hneed_col :
      (((allowedMask >>> (r * n)) &&& ((1 <<< n) - 1)) &&&
        s.foldl (fun (acc : Nat) (col : Nat) => acc ||| (1 <<< col)) 0).testBit col = true := by
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
      decide_eq_true hcol_lt, hallow, Bool.true_and]
    simp only [Bool.true_and]
    exact foldl_natMask_testBit (Or.inr hcol)
  have hhave :
      ((vars.map (fun v => ((v - 1) / n, (v - 1) % n))).foldl
        (fun (acc : Nat) (p : Nat × Nat) => if p.1 == r then acc ||| (1 <<< p.2) else acc) 0).testBit col = true := by
    have h1 := congrArg (fun m => m.testBit col) heq
    rw [Nat.testBit_and, hneed_col, Bool.true_and] at h1
    exact h1
  have hmem_rc : ∀ (ps : List (Nat × Nat)) (init : Nat),
      init.testBit col = false →
      (ps.foldl (fun (acc : Nat) (p : Nat × Nat) => if p.1 == r then acc ||| (1 <<< p.2) else acc) init).testBit col = true →
      (r, col) ∈ ps := by
    intro ps
    induction ps with
    | nil =>
      intro init h0 h1
      simp [h0] at h1
    | cons p ps ih =>
      intro init h0 h1
      simp only [List.foldl_cons] at h1
      by_cases hpr : (p.1 == r) = true
      · rw [if_pos hpr] at h1
        have hpr' : p.1 = r := by simpa using hpr
        by_cases hpc : p.2 = col
        · have hp_eq : p = (r, col) := Prod.ext hpr' hpc
          simp [hp_eq]
        · have h0' : (init ||| (1 <<< p.2)).testBit col = false := by
            rw [Nat.testBit_or, h0, testBit_one_shiftLeft]
            simp [hpc]
          exact List.mem_cons_of_mem p (ih (init ||| (1 <<< p.2)) h0' h1)
      · rw [if_neg hpr] at h1
        exact List.mem_cons_of_mem p (ih init h0 h1)
  have hrc := hmem_rc _ 0 (by simp) hhave
  rcases List.mem_map.mp hrc with ⟨v, hv_mem, hv_eq⟩
  have hv_pos : 0 < v := of_decide_eq_true (hpos v hv_mem)
  have h1 : (v - 1) / n = r := congrArg Prod.fst hv_eq
  have h2 : (v - 1) % n = col := congrArg Prod.snd hv_eq
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le col) hcol_lt
  have hv_eq_val : v = r * n + col + 1 := by
    have hdivmod : n * ((v - 1) / n) + (v - 1) % n = v - 1 := Nat.div_add_mod (v - 1) n
    rw [h1, h2, Nat.mul_comm n r] at hdivmod
    omega
  exact hv_eq_val ▸ hv_mem

/-- Verify active clauses directly from the packed stream `activeStream`. -/
def checkActiveFastStream (n allowedMask rowLowMask adjBits : Nat)
    (cliquesTree selectorsTree : BinTree (List Nat)) : Nat → List Nat → Bool
  | _, [] => true
  | 0, _ => false
  | fuel + 1, 0 :: v₁ :: v₂ :: rest =>
    if 0 < v₁ && 0 < v₂ then
      let r₁ := (v₁ - 1) / n
      let c₁ := (v₁ - 1) % n
      let r₂ := (v₂ - 1) / n
      let c₂ := (v₂ - 1) % n
      if r₁ < n && r₂ < n &&
         (if r₁ == r₂ then c₁ != c₂ else ((adjBits >>> modDiffFast n r₁ r₂) &&& 1 == 1)) &&
         ((adjBits >>> modDiffFast n c₁ c₂) &&& 1 == 0) then
        checkActiveFastStream n allowedMask rowLowMask adjBits cliquesTree selectorsTree fuel rest
      else
        false
    else
      false
  | fuel + 1, 1 :: cIdx :: sIdx :: len :: rest =>
    match cliquesTree.get? cIdx, selectorsTree.get? sIdx with
    | some c, some s =>
      let (vars, rest') := takeDropNat len rest
      if vars.length == len && checkRectRow n allowedMask rowLowMask c s vars then
        checkActiveFastStream n allowedMask rowLowMask adjBits cliquesTree selectorsTree fuel rest'
      else
        false
    | _, _ => false
  | _ + 1, _ => false

theorem checkActiveFastStream_sound
    {n mask p q : Nat} {T : Finset Bayonet.Cell}
    (hT : RealizesDivisorGraph n mask p q T)
    {cliques selectors : Array (List Nat)}
    (hFam : checkGraphFamilies n mask p q cliques.toList selectors.toList = true)
    {allowedMask : Nat}
    (hAllowed : ∀ cell ∈ T, allowedMask.testBit (cell.1 * n + cell.2) = true)
    {fuel : Nat} {stream : List Nat}
    (hn : 0 < n)
    (hCheck : checkActiveFastStream n allowedMask ((1 <<< n) - 1) (buildAdjBits n mask)
      (buildTree cliques.toList) (buildTree selectors.toList) fuel stream = true) :
    SatisfiesBits (coordVal n T) (collectActiveClauses fuel stream) := by
  induction fuel generalizing stream with
  | zero =>
    cases stream with
    | nil =>
      intro c hc
      simp [collectActiveClauses] at hc
    | cons x xs =>
      simp [checkActiveFastStream] at hCheck
  | succ f ih =>
    cases stream with
    | nil =>
      intro c hc
      simp [collectActiveClauses] at hc
    | cons tag rest0 =>
      cases tag with
      | zero =>
        cases rest0 with
        | nil => simp [checkActiveFastStream] at hCheck
        | cons v₁ rest1 =>
          cases rest1 with
          | nil => simp [checkActiveFastStream] at hCheck
          | cons v₂ rest =>
            simp only [checkActiveFastStream] at hCheck
            have hpos : (0 < v₁ && 0 < v₂) = true := by
              by_contra h
              rw [Bool.not_eq_true] at h
              rw [h] at hCheck
              simp at hCheck
            rw [if_pos hpos] at hCheck
            have hcond :
                ((v₁ - 1) / n < n && (v₂ - 1) / n < n &&
                  (if (v₁ - 1) / n == (v₂ - 1) / n then (v₁ - 1) % n != (v₂ - 1) % n
                   else ((buildAdjBits n mask >>> modDiffFast n ((v₁ - 1) / n) ((v₂ - 1) / n)) &&& 1 == 1)) &&
                  ((buildAdjBits n mask >>> modDiffFast n ((v₁ - 1) % n) ((v₂ - 1) % n)) &&& 1 == 0)) = true := by
              by_contra h
              rw [Bool.not_eq_true] at h
              rw [h] at hCheck
              simp at hCheck
            rw [if_pos hcond] at hCheck
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos hcond
            rcases hpos with ⟨hv₁, hv₂⟩
            rcases hcond with ⟨⟨⟨hr₁_lt, hr₂_lt⟩, hrow_cond⟩, hcol_zero⟩
            have hrest := ih hCheck
            intro c hc
            simp only [collectActiveClauses, List.mem_cons] at hc
            rcases hc with rfl | hc'
            · let r₁ := (v₁ - 1) / n
              let c₁ := (v₁ - 1) % n
              let r₂ := (v₂ - 1) / n
              let c₂ := (v₂ - 1) % n
              have hc₁_lt : c₁ < n := Nat.mod_lt _ hn
              have hc₂_lt : c₂ < n := Nat.mod_lt _ hn
              have hp_conflict : pairConflict n mask (r₁, c₁) (r₂, c₂) = true := by
                have hcol_tb : (buildAdjBits n mask).testBit (modDiffFast n c₁ c₂) = false := by
                  have h0 : ((buildAdjBits n mask >>> modDiffFast n c₁ c₂) &&& 1) = 0 := by
                    simpa [beq_iff_eq] using hcol_zero
                  rw [Nat.testBit, Nat.and_comm]
                  simp [h0]
                rw [modDiffFast_eq_modDiff hc₁_lt hc₂_lt, adjBits_testBit_modDiff hn] at hcol_tb
                unfold pairConflict
                rw [hcol_tb, Bool.not_false, Bool.and_true]
                by_cases hr_eq : r₁ = r₂
                · simp [hr_eq]
                · have hrb : (r₁ == r₂) = false := beq_false_of_ne hr_eq
                  have hne_r : ((v₁ - 1) / n == (v₂ - 1) / n) = false := hrb
                  rw [if_neg (by simp [hne_r])] at hrow_cond
                  have hrow_tb : (buildAdjBits n mask).testBit (modDiffFast n r₁ r₂) = true := by
                    have h1 : ((buildAdjBits n mask >>> modDiffFast n r₁ r₂) &&& 1) = 1 := by
                      simpa [beq_iff_eq] using hrow_cond
                    rw [Nat.testBit, Nat.and_comm]
                    simp [h1]
                  rw [modDiffFast_eq_modDiff hr₁_lt hr₂_lt, adjBits_testBit_modDiff hn] at hrow_tb
                  simp [hrb]
                  exact hrow_tb
              have hp_ne : (r₁, c₁) ≠ (r₂, c₂) := by
                by_cases hr_eq : r₁ = r₂
                · have hcb : (c₁ != c₂) = true := by simpa [r₁, r₂, c₁, c₂, hr_eq] using hrow_cond
                  have hne_c : c₁ ≠ c₂ := by simpa using hcb
                  intro heq
                  exact hne_c (congrArg Prod.snd heq)
                · intro heq
                  exact hr_eq (congrArg Prod.fst heq)
              by_cases h1 : coordVal n T v₁ = false
              · apply evalClauseBits_of_mem_true (b := 2 * v₁ + 1) (by simp)
                rw [evalLitBit_two_mul_add_one, h1]
                rfl
              · by_cases h2 : coordVal n T v₂ = false
                · apply evalClauseBits_of_mem_true (b := 2 * v₂ + 1) (by simp)
                  rw [evalLitBit_two_mul_add_one, h2]
                  rfl
                · exfalso
                  have h1t : coordVal n T v₁ = true := Bool.eq_true_of_not_eq_false h1
                  have h2t : coordVal n T v₂ = true := Bool.eq_true_of_not_eq_false h2
                  have hp1T : (r₁, c₁) ∈ T := coordVal_pos_mem hv₁ h1t
                  have hp2T : (r₂, c₂) ∈ T := coordVal_pos_mem hv₂ h2t
                  have hno := hT.no_conflict (r₁, c₁) hp1T (r₂, c₂) hp2T hp_ne
                  rw [hno] at hp_conflict
                  cases hp_conflict
            · exact hrest c hc'
      | succ tag' =>
        by_cases htag1 : tag' = 0
        · have htag_eq : tag' + 1 = 1 := by omega
          rw [htag_eq] at hCheck
          rw [htag_eq]
          cases rest0 with
          | nil => simp [checkActiveFastStream] at hCheck
          | cons cIdx rest1 =>
            cases rest1 with
            | nil => simp [checkActiveFastStream] at hCheck
            | cons sIdx rest2 =>
              cases rest2 with
              | nil => simp [checkActiveFastStream] at hCheck
              | cons len rest =>
                simp only [checkActiveFastStream] at hCheck
                cases hcget : (buildTree cliques.toList).get? cIdx with
                | none => rw [hcget] at hCheck; simp at hCheck
                | some c =>
                  cases hsget : (buildTree selectors.toList).get? sIdx with
                  | none => rw [hcget, hsget] at hCheck; simp at hCheck
                  | some s =>
                    rw [hcget, hsget] at hCheck
                    dsimp only at hCheck
                    split_ifs at hCheck with hrect
                    simp only [Bool.and_eq_true, beq_iff_eq] at hrect
                    rcases hrect with ⟨_, hrect_ok⟩
                    have hrest := ih hCheck
                    intro cl hcl
                    simp only [collectActiveClauses, List.mem_cons] at hcl
                    rcases hcl with rfl | hcl'
                    · rw [buildTree_get?] at hcget hsget
                      have hc_lt : cIdx < cliques.size := by
                        by_contra hge
                        have hge' : cliques.toList.length ≤ cIdx := by simpa using hge
                        simp [List.getElem?_eq_none hge'] at hcget
                      have hs_lt : sIdx < selectors.size := by
                        by_contra hge
                        have hge' : selectors.toList.length ≤ sIdx := by simpa using hge
                        simp [List.getElem?_eq_none hge'] at hsget
                      have hc_eq : cliques[cIdx] = c := by
                        have := hcget; rw [List.getElem?_eq_getElem (by simpa using hc_lt)] at this
                        cases this; rfl
                      have hs_eq : selectors[sIdx] = s := by
                        have := hsget; rw [List.getElem?_eq_getElem (by simpa using hs_lt)] at this
                        cases this; rfl
                      have hcard := hT.rect_card_one_array hFam cIdx hc_lt sIdx hs_lt
                      rw [hc_eq, hs_eq] at hcard
                      have hne := Finset.card_pos.mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one hcard.symm)
                      obtain ⟨cell, hcell⟩ := hne
                      rw [Finset.mem_filter] at hcell
                      have hcell_b := hT.in_bounds cell hcell.1
                      have hcell_allow := hAllowed cell hcell.1
                      have hvar_mem := checkRectRow_sound hrect_ok hcell.2.1 hcell.2.2 hcell_b.2 hcell_allow
                      have hbit_mem : 2 * (cell.1 * n + cell.2 + 1) ∈
                          (takeDropNat len rest).1.map (2 * ·) :=
                        List.mem_map.mpr ⟨cell.1 * n + cell.2 + 1, hvar_mem, rfl⟩
                      apply evalClauseBits_of_mem_true hbit_mem
                      rw [evalLitBit_two_mul, coordVal_cell n T hcell_b.2]
                      exact decide_eq_true hcell.1
                    · exact hrest cl hcl'
        · cases tag' with
          | zero => contradiction
          | succ _ => simp [checkActiveFastStream] at hCheck

end FastActiveChecker

section FastLRATChecker

/-- Scan a bit-encoded clause `cl` against `negMask`:
    - `none` if all literals are falsified (conflict),
    - `some (b + 1)` if `b` is the unique unfalsified literal,
    - `some 0` if two or more literals are unfalsified. -/
def scanBitNat (negMask : Nat) : List Nat → Option Nat
  | [] => none
  | b :: bs =>
    if negMask.testBit b then
      scanBitNat negMask bs
    else if bs.all (fun x => negMask.testBit x) then
      some (b + 1)
    else
      some 0

theorem scanBitNat_sound {σ : Nat → Bool} {negMask : Nat} {cl : List Nat}
    (hMask : MaskFalsifiesBits σ negMask)
    (hcl : evalClauseBits σ cl = true) :
    match scanBitNat negMask cl with
    | none => False
    | some 0 => True
    | some (b + 1) => evalLitBit σ b = true := by
  induction cl with
  | nil => simp at hcl
  | cons b bs ih =>
    simp only [scanBitNat]
    split_ifs with hb hall
    · have hb_false : evalLitBit σ b = false := hMask b hb
      rw [evalClauseBits_cons, hb_false, Bool.false_or] at hcl
      exact ih hcl
    · have hbs_false : evalClauseBits σ bs = false := by
        unfold evalClauseBits
        rw [List.any_eq_false]
        intro x hx
        have htx : negMask.testBit x = true := List.all_eq_true.mp hall x hx
        simp [hMask x htx]
      rw [evalClauseBits_cons, hbs_false, Bool.or_false] at hcl
      exact hcl
    · trivial

/-- Replay a single LRAT hint sequence using `OctTree` initial clauses and `Trie8` derived clauses. -/
def runHintsBit (initT : Trie8 (List Nat)) (initShift initSize derDepth : Nat)
    (derived : Trie8 (List Nat)) (negMask : Nat) : List Nat → Bool
  | [] => false
  | h :: hs =>
    let cl? := if h < initSize then initT.getMSB initShift h else derived.get? derDepth (h - initSize)
    match cl? with
    | none => false
    | some cl =>
      match scanBitNat negMask cl with
      | none => true
      | some 0 => false
      | some (u + 1) => runHintsBit initT initShift initSize derDepth derived (negMask ||| (1 <<< (u ^^^ 1))) hs

theorem runHintsBit_sound {σ : Nat → Bool} {initT : Trie8 (List Nat)}
    {initShift initSize derDepth : Nat} {derived : Trie8 (List Nat)}
    (hinit : initT.All (fun cl => evalClauseBits σ cl = true))
    (hder : derived.All (fun cl => evalClauseBits σ cl = true))
    {negMask : Nat} (hMask : MaskFalsifiesBits σ negMask)
    {hints : List Nat} (hok : runHintsBit initT initShift initSize derDepth derived negMask hints = true) :
    False := by
  induction hints generalizing negMask with
  | nil => simp [runHintsBit] at hok
  | cons h hs ih =>
    simp only [runHintsBit] at hok
    cases hget : (if h < initSize then initT.getMSB initShift h else derived.get? derDepth (h - initSize)) with
    | none =>
      rw [hget] at hok
      cases hok
    | some cl =>
      rw [hget] at hok
      dsimp only at hok
      have hcl : evalClauseBits σ cl = true := by
        split_ifs at hget
        · exact Trie8.getMSB_all hinit hget
        · exact Trie8.get?_all hder hget
      have hscan := scanBitNat_sound hMask hcl
      cases hres : scanBitNat negMask cl with
      | none =>
        rw [hres] at hscan
        exact hscan
      | some val =>
        cases val with
        | zero =>
          rw [hres] at hok
          cases hok
        | succ u =>
          rw [hres] at hscan hok
          have hneg : evalLitBit σ (u ^^^ 1) = false := by
            rw [evalLitBit_xor_one, hscan]
            rfl
          exact ih (maskFalsifiesBits_set hMask hneg) hok

/-- Replay a packed LRAT derivation stream `stepsStream`. -/
def checkStepsStream (initT : Trie8 (List Nat)) (initShift initSize derDepth : Nat) :
    Nat → Nat → Trie8 (List Nat) → Bool → List Nat → Bool
  | _, _, _, hasEmpty, [] => hasEmpty
  | 0, _, _, _, _ => false
  | fuel + 1, stepIdx, derived, hasEmpty, clLen :: rest =>
    let (cl, rest1) := takeDropNat clLen rest
    if cl.length != clLen then false
    else
      match rest1 with
      | [] => false
      | hLen :: rest2 =>
        let (hints, rest3) := takeDropNat hLen rest2
        if hints.length != hLen then false
        else if runHintsBit initT initShift initSize derDepth derived (clauseBitMask cl) hints then
          checkStepsStream initT initShift initSize derDepth fuel (stepIdx + 1)
            (derived.set derDepth stepIdx cl) (hasEmpty || cl.isEmpty) rest3
        else
          false

theorem checkStepsStream_sound {σ : Nat → Bool} {initT : Trie8 (List Nat)}
    {initShift initSize derDepth : Nat}
    (hinit : initT.All (fun cl => evalClauseBits σ cl = true))
    {fuel stepIdx : Nat} {derived : Trie8 (List Nat)}
    (hder : derived.All (fun cl => evalClauseBits σ cl = true))
    {hasEmpty : Bool} (hempty : hasEmpty = true → False)
    {stream : List Nat}
    (hok : checkStepsStream initT initShift initSize derDepth fuel stepIdx derived hasEmpty stream = true) :
    False := by
  induction fuel generalizing stepIdx derived hasEmpty stream with
  | zero =>
    cases stream with
    | nil =>
      simp only [checkStepsStream] at hok
      exact hempty hok
    | cons _ _ =>
      simp only [checkStepsStream] at hok
      cases hok
  | succ f ih =>
    cases stream with
    | nil =>
      simp only [checkStepsStream] at hok
      exact hempty hok
    | cons clLen rest =>
      simp only [checkStepsStream] at hok
      split_ifs at hok with hlen1
      · cases rest1_eq : (takeDropNat clLen rest).2 with
        | nil =>
          rw [rest1_eq] at hok
          cases hok
        | cons hLen rest2 =>
          rw [rest1_eq] at hok
          dsimp only at hok
          split_ifs at hok with hlen2 hhints
          · let cl := (takeDropNat clLen rest).1
            have hcl : evalClauseBits σ cl = true := by
              cases hc : evalClauseBits σ cl with
              | true => rfl
              | false =>
                exfalso
                exact runHintsBit_sound hinit hder (clauseBitMask_sound hc) hhints
            have hder' : (derived.set derDepth stepIdx cl).All (fun c => evalClauseBits σ c = true) :=
              Trie8.set_all hder hcl
            have hempty' : (hasEmpty || cl.isEmpty) = true → False := by
              intro h
              rcases Bool.or_eq_true_iff.mp h with h1 | h2
              · exact hempty h1
              · have hnil : cl = [] := List.isEmpty_iff.mp h2
                rw [hnil] at hcl
                simp at hcl
            exact ih hder' hempty' hok

end FastLRATChecker

section MasterSoundness

/-- Master soundness theorem for the split packed active-clause + LRAT refutation checker. -/
theorem realizes_verifyFastSplit_lt
    {n mask p q k target : Nat}
    {cliques selectors : Array (List Nat)}
    {allowedChunks activeChunks stepsChunks : List Nat}
    {numClauses numSteps derDepth : Nat}
    (hfam : checkGraphFamilies n mask p q cliques.toList selectors.toList = true)
    (hn : 0 < n)
    (hActive : checkActiveFastStream n (allowedMaskOfChunks allowedChunks) ((1 <<< n) - 1)
      (buildAdjBits n mask) (buildTree cliques.toList) (buildTree selectors.toList)
      numClauses (unpackChunks activeChunks) = true)
    (hSteps : checkStepsStream
      (buildOctTree (collectActiveClauses numClauses (unpackChunks activeChunks)))
      (octShift (collectActiveClauses numClauses (unpackChunks activeChunks)).length)
      (collectActiveClauses numClauses (unpackChunks activeChunks)).length
      derDepth numSteps 0 .empty false (unpackChunks stepsChunks) = true)
    {T : Finset Bayonet.Cell}
    (hT : RealizesDivisorGraph n mask p q T)
    (hAllowed : ∀ cell ∈ T, cell ∈ decodeCells n allowedChunks) :
    (shortCells k T).card < target := by
  exfalso
  have hMaskAllow : ∀ cell ∈ T,
      (allowedMaskOfChunks allowedChunks).testBit (cell.1 * n + cell.2) = true :=
    fun cell hcell => allowedMaskOfChunks_mem (hAllowed cell hcell)
  have hSat : SatisfiesBits (coordVal n T) (collectActiveClauses numClauses (unpackChunks activeChunks)) :=
    checkActiveFastStream_sound hT hfam hMaskAllow hn hActive
  have hInit : (buildOctTree (collectActiveClauses numClauses (unpackChunks activeChunks))).All
      (fun cl => evalClauseBits (coordVal n T) cl = true) :=
    buildOctTree_all (fun c hc => hSat c hc)
  exact checkStepsStream_sound hInit (by trivial) (fun h => by cases h) hSteps

/-- Direct unpacked proof certificate for coordinate-encoded active clauses. -/
inductive FastClauseProof where
  | rect (cIdx sIdx : Nat)
  | conflict (v₁ v₂ : Nat)
  deriving Repr

/-- Convert an `Int` literal clause to bit-encoded `Nat` literals. -/
def clauseToBits (cl : List Int) : List Nat :=
  cl.map litBit

/-- Unpacked verifier for coordinate-encoded `List (List Int)` clauses and `FastClauseProof`s. -/
def checkFastClauseProof (n allowedMask adjBits : Nat)
    (cliquesTree selectorsTree : BinTree (List Nat))
    (cl : List Int) : FastClauseProof → Bool
  | .rect cIdx sIdx =>
    match cliquesTree.get? cIdx, selectorsTree.get? sIdx with
    | some c, some s =>
      let posVars := cl.filterMap (fun l => if l > 0 then some l.natAbs else none)
      posVars.all (0 < ·) &&
      let clMask := cl.foldl (fun (acc : Nat) (l : Int) => if l > 0 then acc ||| (1 <<< l.natAbs) else acc) 0
      c.all fun r => s.all fun col =>
        !(allowedMask.testBit (r * n + col)) || clMask.testBit (r * n + col + 1)
    | _, _ => false
  | .conflict v₁ v₂ =>
    match cl with
    | [l₁, l₂] =>
      0 < v₁ && 0 < v₂ &&
      l₁ == -(Int.ofNat v₁) && l₂ == -(Int.ofNat v₂) &&
      let r₁ := (v₁ - 1) / n
      let c₁ := (v₁ - 1) % n
      let r₂ := (v₂ - 1) / n
      let c₂ := (v₂ - 1) % n
      r₁ < n && r₂ < n &&
      (if r₁ == r₂ then c₁ != c₂ else adjBits.testBit (modDiffFast n r₁ r₂)) &&
      !(adjBits.testBit (modDiffFast n c₁ c₂))
    | _ => false

/-- Check all unpacked active clauses against their `FastClauseProof`s. -/
def checkFastActiveList (n allowedMask adjBits : Nat)
    (cliquesTree selectorsTree : BinTree (List Nat)) :
    List (List Int) → List FastClauseProof → Bool
  | [], [] => true
  | cl :: cls, pf :: pfs =>
    checkFastClauseProof n allowedMask adjBits cliquesTree selectorsTree cl pf &&
    checkFastActiveList n allowedMask adjBits cliquesTree selectorsTree cls pfs
  | _, _ => false

/-- Verify an unpacked coordinate-encoded active-clause LRAT refutation. -/
def verifyFastLRAT (n mask : Nat) (cliques selectors : Array (List Nat))
    (allowedMask : Nat) (clauses : List (List Int)) (proofs : List FastClauseProof)
    (steps : List (List Int × List Nat)) : Bool :=
  0 < n &&
  checkFastActiveList n allowedMask (buildAdjBits n mask)
    (buildTree cliques.toList) (buildTree selectors.toList) clauses proofs &&
  checkLRATProof clauses steps (if steps.length ≤ 512 then 9 else 16)

private theorem lit_of_pos_mask_foldl {cl : List Int} {init k : Nat}
    (hinit : init.testBit k = false)
    (htrue : (cl.foldl (fun (acc : Nat) (l : Int) => if l > 0 then acc ||| (1 <<< l.natAbs) else acc) init).testBit k = true) :
    ∃ l ∈ cl, l > 0 ∧ l.natAbs = k := by
  induction cl generalizing init with
  | nil => simp [hinit] at htrue
  | cons x xs ih =>
    simp only [List.foldl_cons] at htrue
    by_cases hx : x > 0
    · rw [if_pos hx] at htrue
      by_cases hkx : x.natAbs = k
      · exact ⟨x, by simp, hx, hkx⟩
      · have h0' : (init ||| (1 <<< x.natAbs)).testBit k = false := by
          rw [Nat.testBit_or, hinit, testBit_one_shiftLeft]
          simp [hkx]
        obtain ⟨l, hl_mem, hl_pos, hl_abs⟩ := ih h0' htrue
        exact ⟨l, by simp [hl_mem], hl_pos, hl_abs⟩
    · rw [if_neg hx] at htrue
      obtain ⟨l, hl_mem, hl_pos, hl_abs⟩ := ih hinit htrue
      exact ⟨l, by simp [hl_mem], hl_pos, hl_abs⟩

theorem checkFastClauseProof_sound
    {n mask p q : Nat} {T : Finset Bayonet.Cell}
    (hT : RealizesDivisorGraph n mask p q T)
    {cliques selectors : Array (List Nat)}
    (hFam : checkGraphFamilies n mask p q cliques.toList selectors.toList = true)
    {allowedMask : Nat}
    (hAllowed : ∀ cell ∈ T, allowedMask.testBit (cell.1 * n + cell.2) = true)
    (hn : 0 < n) {cl : List Int} {pf : FastClauseProof}
    (hCheck : checkFastClauseProof n allowedMask (buildAdjBits n mask)
      (buildTree cliques.toList) (buildTree selectors.toList) cl pf = true) :
    evalClause (coordVal n T) cl = true := by
  cases pf with
  | rect cIdx sIdx =>
    simp only [checkFastClauseProof] at hCheck
    cases hcget : (buildTree cliques.toList).get? cIdx with
    | none => rw [hcget] at hCheck; cases hCheck
    | some c =>
      cases hsget : (buildTree selectors.toList).get? sIdx with
      | none => rw [hcget, hsget] at hCheck; cases hCheck
      | some s =>
        rw [hcget, hsget] at hCheck
        dsimp only at hCheck
        rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hCheck
        rcases hCheck with ⟨_, hrect⟩
        rw [buildTree_get?] at hcget hsget
        have hc_lt : cIdx < cliques.size := by
          by_contra hge
          have hge' : cliques.toList.length ≤ cIdx := by simpa using hge
          simp [List.getElem?_eq_none hge'] at hcget
        have hs_lt : sIdx < selectors.size := by
          by_contra hge
          have hge' : selectors.toList.length ≤ sIdx := by simpa using hge
          simp [List.getElem?_eq_none hge'] at hsget
        have hc_eq : cliques[cIdx] = c := by
          have := hcget; rw [List.getElem?_eq_getElem (by simpa using hc_lt)] at this; cases this; rfl
        have hs_eq : selectors[sIdx] = s := by
          have := hsget; rw [List.getElem?_eq_getElem (by simpa using hs_lt)] at this; cases this; rfl
        have hcard := hT.rect_card_one_array hFam cIdx hc_lt sIdx hs_lt
        rw [hc_eq, hs_eq] at hcard
        have hne := Finset.card_pos.mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one hcard.symm)
        obtain ⟨cell, hcell⟩ := hne
        rw [Finset.mem_filter] at hcell
        have hcell_b := hT.in_bounds cell hcell.1
        have hcell_allow := hAllowed cell hcell.1
        have hrow := hrect cell.1 hcell.2.1
        rw [List.all_eq_true] at hrow
        have hcol := hrow cell.2 hcell.2.2
        rw [hcell_allow, Bool.not_true, Bool.false_or] at hcol
        obtain ⟨l, hl_mem, hl_pos, hl_abs⟩ := lit_of_pos_mask_foldl (by simp) hcol
        apply evalClause_of_mem_true hl_mem
        simp only [evalLit, hl_pos, ↓reduceIte, hl_abs]
        rw [coordVal_cell n T hcell_b.2]
        exact decide_eq_true hcell.1
  | conflict v₁ v₂ =>
    cases cl with
    | nil => simp [checkFastClauseProof] at hCheck
    | cons l₁ rest =>
      cases rest with
      | nil => simp [checkFastClauseProof] at hCheck
      | cons l₂ rest2 =>
        cases rest2 with
        | cons _ _ => simp [checkFastClauseProof] at hCheck
        | nil =>
          simp only [checkFastClauseProof, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hCheck
          rcases hCheck with ⟨hv₁, hv₂, hl₁, hl₂, hr₁_lt, hr₂_lt, hrow, hcol⟩
          let r₁ := (v₁ - 1) / n
          let c₁ := (v₁ - 1) % n
          let r₂ := (v₂ - 1) / n
          let c₂ := (v₂ - 1) % n
          have hc₁_lt : c₁ < n := Nat.mod_lt _ hn
          have hc₂_lt : c₂ < n := Nat.mod_lt _ hn
          have hcol_tb : (buildAdjBits n mask).testBit (modDiffFast n c₁ c₂) = false := by
            simpa using hcol
          rw [modDiffFast_eq_modDiff hc₁_lt hc₂_lt, adjBits_testBit_modDiff hn] at hcol_tb
          have hp_conflict : pairConflict n mask (r₁, c₁) (r₂, c₂) = true := by
            unfold pairConflict
            rw [hcol_tb, Bool.not_false, Bool.and_true]
            by_cases hr_eq : r₁ = r₂
            · simp [hr_eq]
            · have hrb : (r₁ == r₂) = false := beq_false_of_ne hr_eq
              rw [if_neg hr_eq] at hrow
              rw [modDiffFast_eq_modDiff hr₁_lt hr₂_lt, adjBits_testBit_modDiff hn] at hrow
              simp [hrb]
              exact hrow
          have hp_ne : (r₁, c₁) ≠ (r₂, c₂) := by
            by_cases hr_eq : r₁ = r₂
            · have hne_c : c₁ ≠ c₂ := by simpa [r₁, r₂, c₁, c₂, hr_eq] using hrow
              intro heq; exact hne_c (congrArg Prod.snd heq)
            · intro heq; exact hr_eq (congrArg Prod.fst heq)
          subst hl₁ hl₂
          by_cases h1 : coordVal n T v₁ = false
          · apply evalClause_of_mem_true (l := -(Int.ofNat v₁)) (by simp)
            simp [evalLit, h1]
          · by_cases h2 : coordVal n T v₂ = false
            · apply evalClause_of_mem_true (l := -(Int.ofNat v₂)) (by simp)
              simp [evalLit, h2]
            · exfalso
              have h1t : coordVal n T v₁ = true := Bool.eq_true_of_not_eq_false h1
              have h2t : coordVal n T v₂ = true := Bool.eq_true_of_not_eq_false h2
              have hp1T : (r₁, c₁) ∈ T := coordVal_pos_mem hv₁ h1t
              have hp2T : (r₂, c₂) ∈ T := coordVal_pos_mem hv₂ h2t
              have hno := hT.no_conflict (r₁, c₁) hp1T (r₂, c₂) hp2T hp_ne
              rw [hno] at hp_conflict
              cases hp_conflict

theorem checkFastActiveList_sound
    {n mask p q : Nat} {T : Finset Bayonet.Cell}
    (hT : RealizesDivisorGraph n mask p q T)
    {cliques selectors : Array (List Nat)}
    (hFam : checkGraphFamilies n mask p q cliques.toList selectors.toList = true)
    {allowedMask : Nat}
    (hAllowed : ∀ cell ∈ T, allowedMask.testBit (cell.1 * n + cell.2) = true)
    (hn : 0 < n) {clauses : List (List Int)} {proofs : List FastClauseProof}
    (hCheck : checkFastActiveList n allowedMask (buildAdjBits n mask)
      (buildTree cliques.toList) (buildTree selectors.toList) clauses proofs = true) :
    Satisfies (coordVal n T) clauses := by
  induction clauses generalizing proofs with
  | nil =>
    intro c hc
    simp at hc
  | cons cl cls ih =>
    cases proofs with
    | nil => simp [checkFastActiveList] at hCheck
    | cons pf pfs =>
      simp only [checkFastActiveList, Bool.and_eq_true] at hCheck
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact checkFastClauseProof_sound hT hFam hAllowed hn hCheck.1
      · exact ih hCheck.2 c hc'

/-- Master soundness theorem for `verifyFastLRAT`. -/
theorem verifyFastLRAT_sound
    {n mask p q : Nat} {T : Finset Bayonet.Cell}
    (hT : RealizesDivisorGraph n mask p q T)
    (cliques selectors : Array (List Nat))
    (hFam : checkGraphFamilies n mask p q cliques.toList selectors.toList = true)
    (allowedMask : Nat)
    (hAllowed : ∀ cell ∈ T, allowedMask.testBit (cell.1 * n + cell.2) = true)
    (clauses : List (List Int))
    (proofs : List FastClauseProof)
    (steps : List (List Int × List Nat))
    (hCheck : verifyFastLRAT n mask cliques selectors allowedMask clauses proofs steps = true) :
    False := by
  unfold verifyFastLRAT at hCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCheck
  rcases hCheck with ⟨⟨hn, hact⟩, hlrat⟩
  have hsat : Satisfies (coordVal n T) clauses :=
    checkFastActiveList_sound hT hFam hAllowed hn hact
  exact checkLRATProof_sound hsat hlrat

end MasterSoundness

section InlineDualMask

/-- Coordinate Boolean valuation without `+ 1` offset: `v` encodes `(v / n, v % n)`. -/
noncomputable def coordVal0 (n : Nat) (T : Finset Bayonet.Cell) (v : Nat) : Bool :=
  decide ((v / n, v % n) ∈ T)

theorem coordVal0_cell (n : Nat) (T : Finset Bayonet.Cell) {r c : Nat} (hc : c < n) :
    coordVal0 n T (r * n + c) = decide ((r, c) ∈ T) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le c) hc
  have hdiv : (r * n + c) / n = r := by
    rw [Nat.mul_comm r n, Nat.mul_add_div hn, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hmod : (r * n + c) % n = c := by
    rw [Nat.mul_comm r n, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  unfold coordVal0
  rw [hdiv, hmod]

/-- A clause represented by `(pm, nm)` bitmasks is satisfied by `σ`. -/
def ClauseMaskTrue (σ : Nat → Bool) (pm nm : Nat) : Prop :=
  ∃ v : Nat, (pm.testBit v = true ∧ σ v = true) ∨ (nm.testBit v = true ∧ σ v = false)

/-- Dual falsified-literal bitmasks: `fp` falsifies `+v`, `fn` falsifies `-v`. -/
def DualMaskFalsifies (σ : Nat → Bool) (fp fn : Nat) : Prop :=
  (∀ v, fp.testBit v = true → σ v = false) ∧
  (∀ v, fn.testBit v = true → σ v = true)

theorem dualMaskFalsifies_of_not_clauseMaskTrue {σ : Nat → Bool} {pm nm : Nat}
    (hnot : ¬ ClauseMaskTrue σ pm nm) : DualMaskFalsifies σ pm nm := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · cases hs : σ v with
    | false => rfl
    | true => exact False.elim (hnot ⟨v, Or.inl ⟨hv, hs⟩⟩)
  · cases hs : σ v with
    | true => rfl
    | false => exact False.elim (hnot ⟨v, Or.inr ⟨hv, hs⟩⟩)

theorem dualMaskFalsifies_setPos {σ : Nat → Bool} {fp fn v : Nat}
    (hMask : DualMaskFalsifies σ fp fn) (hval : σ v = false) :
    DualMaskFalsifies σ (fp ||| (1 <<< v)) fn := by
  refine ⟨fun k hk => ?_, hMask.2⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hk
  rcases hk with h1 | h2
  · exact hMask.1 k h1
  · rw [testBit_one_shiftLeft, decide_eq_true_eq] at h2
    subst h2
    exact hval

theorem dualMaskFalsifies_setPosMask {σ : Nat → Bool} {fp fn m : Nat}
    (hMask : DualMaskFalsifies σ fp fn) (hm : ∀ k, m.testBit k = true → σ k = false) :
    DualMaskFalsifies σ (fp ||| m) fn := by
  refine ⟨fun k hk => ?_, hMask.2⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hk
  rcases hk with h1 | h2
  · exact hMask.1 k h1
  · exact hm k h2

theorem dualMaskFalsifies_setNegMask {σ : Nat → Bool} {fp fn m : Nat}
    (hMask : DualMaskFalsifies σ fp fn) (hm : ∀ k, m.testBit k = true → σ k = true) :
    DualMaskFalsifies σ fp (fn ||| m) := by
  refine ⟨hMask.1, fun k hk => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hk
  rcases hk with h1 | h2
  · exact hMask.2 k h1
  · exact hm k h2

private theorem testBit_mask_diff (a b i : Nat) :
    (a ^^^ (a &&& b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

private theorem odd_and_sub_one_zero_no_hi {r m : Nat}
    (hodd : r % 2 = 1) (hpow : r &&& (r - 1) = 0) :
    r.testBit (m + 1) = false := by
  have hr1 : (r - 1) / 2 = r / 2 := by omega
  have hzero : (r &&& (r - 1)).testBit (m + 1) = false := by
    rw [hpow, Nat.zero_testBit]
  rw [Nat.testBit_and, Nat.testBit_add_one, Nat.testBit_add_one, hr1, Bool.and_self] at hzero
  rw [Nat.testBit_add_one]
  exact hzero

theorem testBit_eq_of_and_sub_one_eq_zero {r v k : Nat}
    (hpow : r &&& (r - 1) = 0)
    (hv : r.testBit v = true) (hk : r.testBit k = true) : k = v := by
  induction v generalizing r k with
  | zero =>
    have hodd : r % 2 = 1 := of_decide_eq_true (by simpa [Nat.testBit_zero] using hv)
    cases k with
    | zero => rfl
    | succ k' =>
      have hf := odd_and_sub_one_zero_no_hi hodd hpow (m := k')
      rw [hf] at hk
      cases hk
  | succ v' ih =>
    rcases Nat.mod_two_eq_zero_or_one r with heven | hodd
    · have hr_ne0 : r ≠ 0 := by
        intro h0
        subst h0
        simp at hv
      have hr2 : 2 ≤ r := by omega
      have hr1 : (r - 1) / 2 = r / 2 - 1 := by omega
      have hpow' : (r / 2) &&& (r / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        have hz : (r &&& (r - 1)).testBit (i + 1) = false := by
          rw [hpow, Nat.zero_testBit]
        rw [Nat.testBit_and, Nat.testBit_add_one, Nat.testBit_add_one, hr1] at hz
        rw [Nat.testBit_and, Nat.zero_testBit]
        exact hz
      cases k with
      | zero =>
        have hodd' : r % 2 = 1 := of_decide_eq_true (by simpa [Nat.testBit_zero] using hk)
        omega
      | succ k' =>
        have hv' : (r / 2).testBit v' = true := by rwa [← Nat.testBit_add_one]
        have hk' : (r / 2).testBit k' = true := by rwa [← Nat.testBit_add_one]
        exact congrArg Nat.succ (ih hpow' hv' hk')
    · have hf := odd_and_sub_one_zero_no_hi hodd hpow (m := v')
      rw [hf] at hv
      cases hv

/-- Unpack 4 x 14-bit (`val + 1`) integers from a 56-bit scalar `Nat`. -/
def unpack4_14 : Nat → List Nat → List Nat
  | 0, acc => acc
  | w, acc =>
    let x0 := (w &&& 16383) - 1
    let w1 := w >>> 14
    if w1 == 0 then x0 :: acc else
    let x1 := (w1 &&& 16383) - 1
    let w2 := w1 >>> 14
    if w2 == 0 then x1 :: x0 :: acc else
    let x2 := (w2 &&& 16383) - 1
    let w3 := w2 >>> 14
    if w3 == 0 then x2 :: x1 :: x0 :: acc else
    ((w3 &&& 16383) - 1) :: x2 :: x1 :: x0 :: acc

def unpack14 (chunks : List Nat) : List Nat :=
  chunks.foldr unpack4_14 []

/-- Unpack 2 x 28-bit (`val + 1`) integers from a 56-bit scalar `Nat`. -/
def unpack2_28 : Nat → List Nat → List Nat
  | 0, acc => acc
  | w, acc =>
    let x0 := (w &&& 268435455) - 1
    let w1 := w >>> 28
    if w1 == 0 then x0 :: acc else
    ((w1 &&& 268435455) - 1) :: x0 :: acc

def unpack28 (chunks : List Nat) : List Nat :=
  chunks.foldr unpack2_28 []

/-- Decode 56-bit packed `(r * n + c)` codes into `List Bayonet.Cell`. -/
def decodeCells56 (n : Nat) (chunks : List Nat) : List Bayonet.Cell :=
  (unpack14 chunks).map (fun code => (code / n, code % n))

def allowedMaskOfChunks56 (chunks : List Nat) : Nat :=
  allowedMaskOfCodes (unpack14 chunks)

theorem allowedMaskOfChunks56_mem {n : Nat} {chunks : List Nat} {cell : Bayonet.Cell}
    (hmem : cell ∈ decodeCells56 n chunks) :
    (allowedMaskOfChunks56 chunks).testBit (cell.1 * n + cell.2) = true := by
  unfold decodeCells56 at hmem
  rcases List.mem_map.mp hmem with ⟨code, hcode, rfl⟩
  have heq : (code / n) * n + code % n = code := by
    rw [Nat.mul_comm (code / n) n]
    exact Nat.div_add_mod code n
  rw [heq]
  exact allowedMaskOfCodes_mem hcode

/-- Tail-recursive bitmask accumulation for `k` variable indices. -/
def takeMaskAcc (acc : Nat) : Nat → List Nat → Option (Nat × List Nat)
  | 0, xs => some (acc, xs)
  | _ + 1, [] => none
  | k + 1, x :: xs => takeMaskAcc (acc ||| (1 <<< x)) k xs

/-- Drop `k` elements from a `List Nat`. -/
def dropNat : Nat → List Nat → List Nat
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, _ :: xs => dropNat k xs

/-- Verify that every allowed cell in `c × s` has its bit set in `posMask`. -/
def checkRectMask (n allowedMask rowLowMask : Nat) (c s : List Nat) (posMask : Nat) : Bool :=
  let colMask := s.foldl (fun (acc : Nat) (col : Nat) => acc ||| (1 <<< col)) 0
  c.all fun r =>
    let base := r * n
    let need := ((allowedMask >>> base) &&& rowLowMask) &&& colMask
    let haveRow := (posMask >>> base) &&& rowLowMask
    (need &&& haveRow) == need

theorem checkRectMask_sound {n allowedMask posMask : Nat} {c s : List Nat}
    (hok : checkRectMask n allowedMask ((1 <<< n) - 1) c s posMask = true)
    {r col : Nat} (hr : r ∈ c) (hcol : col ∈ s) (hcol_lt : col < n)
    (hallow : allowedMask.testBit (r * n + col) = true) :
    posMask.testBit (r * n + col) = true := by
  unfold checkRectMask at hok
  dsimp only at hok
  rw [List.all_eq_true] at hok
  have hrow := hok r hr
  have heq :
      (((allowedMask >>> (r * n)) &&& ((1 <<< n) - 1)) &&&
          s.foldl (fun (acc : Nat) (col : Nat) => acc ||| (1 <<< col)) 0) &&&
        ((posMask >>> (r * n)) &&& ((1 <<< n) - 1)) =
      ((allowedMask >>> (r * n)) &&& ((1 <<< n) - 1)) &&&
        s.foldl (fun (acc : Nat) (col : Nat) => acc ||| (1 <<< col)) 0 := by
    simpa using hrow
  have hneed_col :
      (((allowedMask >>> (r * n)) &&& ((1 <<< n) - 1)) &&&
        s.foldl (fun (acc : Nat) (col : Nat) => acc ||| (1 <<< col)) 0).testBit col = true := by
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
      decide_eq_true hcol_lt, hallow, Bool.true_and]
    simp only [Bool.true_and]
    exact foldl_natMask_testBit (Or.inr hcol)
  have hhave_col : ((posMask >>> (r * n)) &&& ((1 <<< n) - 1)).testBit col = true := by
    have hboth :
        ((((allowedMask >>> (r * n)) &&& ((1 <<< n) - 1)) &&&
            s.foldl (fun (acc : Nat) (col : Nat) => acc ||| (1 <<< col)) 0) &&&
          ((posMask >>> (r * n)) &&& ((1 <<< n) - 1))).testBit col = true := by
      rw [heq]; exact hneed_col
    rw [Nat.testBit_and, Bool.and_eq_true] at hboth
    exact hboth.2
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at hhave_col
  exact hhave_col.1

/-- Build and verify the `Trie8 Nat` of active `.rect` bitmasks. -/
def buildInitRects (n allowedMask rowLowMask initDepth : Nat)
    (clqT selT : BinTree (List Nat)) :
    Nat → Nat → List Nat → Trie8 Nat → Option (Trie8 Nat)
  | _, _, [], acc => some acc
  | 0, _, _, _ => none
  | fuel + 1, idx, ci :: si :: len :: rest, acc =>
    match clqT.get? ci, selT.get? si, takeMaskAcc 0 len rest with
    | some c, some s, some (pm, rest') =>
      if checkRectMask n allowedMask rowLowMask c s pm then
        buildInitRects n allowedMask rowLowMask initDepth clqT selT fuel (idx + 1) rest' (acc.set initDepth idx pm)
      else none
    | _, _, _ => none
  | _ + 1, _, _, _ => none

theorem buildInitRects_sound
    {n mask p q : Nat} {T : Finset Bayonet.Cell}
    (hT : RealizesDivisorGraph n mask p q T)
    {cliques selectors : Array (List Nat)}
    (hFam : checkGraphFamilies n mask p q cliques.toList selectors.toList = true)
    {allowedMask initDepth : Nat}
    (hAllowed : ∀ cell ∈ T, allowedMask.testBit (cell.1 * n + cell.2) = true)
    {fuel idx : Nat} {stream : List Nat} {acc initT : Trie8 Nat}
    (hacc : acc.All (fun pm => ClauseMaskTrue (coordVal0 n T) pm 0))
    (hRes : buildInitRects n allowedMask ((1 <<< n) - 1) initDepth
      (buildTree cliques.toList) (buildTree selectors.toList) fuel idx stream acc = some initT) :
    initT.All (fun pm => ClauseMaskTrue (coordVal0 n T) pm 0) := by
  induction fuel generalizing idx stream acc with
  | zero =>
    cases stream with
    | nil =>
      simp only [buildInitRects] at hRes
      cases hRes
      exact hacc
    | cons _ _ =>
      simp [buildInitRects] at hRes
  | succ f ih =>
    cases stream with
    | nil =>
      simp only [buildInitRects] at hRes
      cases hRes
      exact hacc
    | cons ci rest0 =>
      cases rest0 with
      | nil => simp [buildInitRects] at hRes
      | cons si rest1 =>
        cases rest1 with
        | nil => simp [buildInitRects] at hRes
        | cons len rest2 =>
          simp only [buildInitRects] at hRes
          cases hcget : (buildTree cliques.toList).get? ci with
          | none => rw [hcget] at hRes; simp at hRes
          | some c =>
            cases hsget : (buildTree selectors.toList).get? si with
            | none => rw [hcget, hsget] at hRes; simp at hRes
            | some s =>
              cases htake : takeMaskAcc 0 len rest2 with
              | none => rw [hcget, hsget, htake] at hRes; simp at hRes
              | some pair =>
                rcases pair with ⟨pm, rest'⟩
                rw [hcget, hsget, htake] at hRes
                dsimp only at hRes
                split_ifs at hRes with hrect
                have hpm : ClauseMaskTrue (coordVal0 n T) pm 0 := by
                  rw [buildTree_get?] at hcget hsget
                  have hc_lt : ci < cliques.size := by
                    by_contra hge
                    have hge' : cliques.toList.length ≤ ci := by simpa using hge
                    simp [List.getElem?_eq_none hge'] at hcget
                  have hs_lt : si < selectors.size := by
                    by_contra hge
                    have hge' : selectors.toList.length ≤ si := by simpa using hge
                    simp [List.getElem?_eq_none hge'] at hsget
                  have hc_eq : cliques[ci] = c := by
                    have := hcget; rw [List.getElem?_eq_getElem (by simpa using hc_lt)] at this; cases this; rfl
                  have hs_eq : selectors[si] = s := by
                    have := hsget; rw [List.getElem?_eq_getElem (by simpa using hs_lt)] at this; cases this; rfl
                  have hcard := hT.rect_card_one_array hFam ci hc_lt si hs_lt
                  rw [hc_eq, hs_eq] at hcard
                  have hne := Finset.card_pos.mp (Nat.lt_of_lt_of_eq Nat.zero_lt_one hcard.symm)
                  obtain ⟨cell, hcell⟩ := hne
                  rw [Finset.mem_filter] at hcell
                  have hcell_b := hT.in_bounds cell hcell.1
                  have hcell_allow := hAllowed cell hcell.1
                  have hbit := checkRectMask_sound hrect hcell.2.1 hcell.2.2 hcell_b.2 hcell_allow
                  refine ⟨cell.1 * n + cell.2, Or.inl ⟨hbit, ?_⟩⟩
                  rw [coordVal0_cell n T hcell_b.2]
                  exact decide_eq_true hcell.1
                exact ih (Trie8.set_all hacc hpm) hRes

/-- Replay `rem` hints from `hStream`, checking `.conflict` hints inline and `.rect`/derived
    clauses via O(1) bitmask operations. -/
def runHintsInline (n adjBits numRects initDepth derDepth : Nat)
    (initT : Trie8 Nat) (derived : Trie8 (Nat × Nat))
    (fp fn : Nat) : Nat → List Nat → Option (List Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | rem + 1, hc :: hs =>
    if hc &&& 1 == 1 then
      let p := hc >>> 1
      let v1 := p &&& 8191
      let v2 := p >>> 13
      let r1 := v1 / n
      let c1 := v1 % n
      let r2 := v2 / n
      let c2 := v2 % n
      if r1 < n && r2 < n &&
         (if r1 == r2 then c1 != c2 else adjBits.testBit (modDiffFast n r1 r2)) &&
         !(adjBits.testBit (modDiffFast n c1 c2)) then
        if fn.testBit v1 then
          if fn.testBit v2 then some (dropNat rem hs)
          else runHintsInline n adjBits numRects initDepth derDepth initT derived (fp ||| (1 <<< v2)) fn rem hs
        else if fn.testBit v2 then
          runHintsInline n adjBits numRects initDepth derDepth initT derived (fp ||| (1 <<< v1)) fn rem hs
        else none
      else none
    else
      let h := hc >>> 1
      if h < numRects then
        match initT.get? initDepth h with
        | none => none
        | some pm =>
          let rp := pm ^^^ (pm &&& fp)
          if rp == 0 then some (dropNat rem hs)
          else if (rp &&& (rp - 1)) == 0 then
            runHintsInline n adjBits numRects initDepth derDepth initT derived fp (fn ||| rp) rem hs
          else none
      else
        match derived.get? derDepth (h - numRects) with
        | none => none
        | some (pm, nm) =>
          let rp := pm ^^^ (pm &&& fp)
          let rn := nm ^^^ (nm &&& fn)
          if rp == 0 && rn == 0 then some (dropNat rem hs)
          else if rn == 0 && rp != 0 && (rp &&& (rp - 1)) == 0 then
            runHintsInline n adjBits numRects initDepth derDepth initT derived fp (fn ||| rp) rem hs
          else if rp == 0 && rn != 0 && (rn &&& (rn - 1)) == 0 then
            runHintsInline n adjBits numRects initDepth derDepth initT derived (fp ||| rn) fn rem hs
          else none

private theorem dualMask_conflict_of_rp_rn_zero {σ : Nat → Bool} {pm nm fp fn : Nat}
    (hcl : ClauseMaskTrue σ pm nm)
    (hMask : DualMaskFalsifies σ fp fn)
    (hrp : pm ^^^ (pm &&& fp) = 0)
    (hrn : nm ^^^ (nm &&& fn) = 0) : False := by
  rcases hcl with ⟨v, ⟨hpm, hsig⟩ | ⟨hnm, hsig⟩⟩
  · have h0 : (pm ^^^ (pm &&& fp)).testBit v = false := by rw [hrp, Nat.zero_testBit]
    rw [testBit_mask_diff, hpm, Bool.true_and, Bool.not_eq_false'] at h0
    have hfalse := hMask.1 v h0
    rw [hfalse] at hsig
    cases hsig
  · have h0 : (nm ^^^ (nm &&& fn)).testBit v = false := by rw [hrn, Nat.zero_testBit]
    rw [testBit_mask_diff, hnm, Bool.true_and, Bool.not_eq_false'] at h0
    have htrue := hMask.2 v h0
    rw [htrue] at hsig
    cases hsig

private theorem dualMask_unit_pos {σ : Nat → Bool} {pm nm fp fn : Nat}
    (hcl : ClauseMaskTrue σ pm nm)
    (hMask : DualMaskFalsifies σ fp fn)
    (hrn : nm ^^^ (nm &&& fn) = 0)
    (hpow : (pm ^^^ (pm &&& fp)) &&& ((pm ^^^ (pm &&& fp)) - 1) = 0) :
    DualMaskFalsifies σ fp (fn ||| (pm ^^^ (pm &&& fp))) := by
  rcases hcl with ⟨v, ⟨hpm, hsig⟩ | ⟨hnm, hsig⟩⟩
  · have hfp_v : fp.testBit v = false := by
      cases hf : fp.testBit v with
      | false => rfl
      | true =>
        have := hMask.1 v hf
        rw [this] at hsig
        cases hsig
    have hrp_v : (pm ^^^ (pm &&& fp)).testBit v = true := by
      rw [testBit_mask_diff, hpm, hfp_v]; rfl
    apply dualMaskFalsifies_setNegMask hMask
    intro k hk
    have hkv := testBit_eq_of_and_sub_one_eq_zero hpow hrp_v hk
    subst hkv
    exact hsig
  · exfalso
    have h0 : (nm ^^^ (nm &&& fn)).testBit v = false := by rw [hrn, Nat.zero_testBit]
    rw [testBit_mask_diff, hnm, Bool.true_and, Bool.not_eq_false'] at h0
    have htrue := hMask.2 v h0
    rw [htrue] at hsig
    cases hsig

private theorem dualMask_unit_neg {σ : Nat → Bool} {pm nm fp fn : Nat}
    (hcl : ClauseMaskTrue σ pm nm)
    (hMask : DualMaskFalsifies σ fp fn)
    (hrp : pm ^^^ (pm &&& fp) = 0)
    (hpow : (nm ^^^ (nm &&& fn)) &&& ((nm ^^^ (nm &&& fn)) - 1) = 0) :
    DualMaskFalsifies σ (fp ||| (nm ^^^ (nm &&& fn))) fn := by
  rcases hcl with ⟨v, ⟨hpm, hsig⟩ | ⟨hnm, hsig⟩⟩
  · exfalso
    have h0 : (pm ^^^ (pm &&& fp)).testBit v = false := by rw [hrp, Nat.zero_testBit]
    rw [testBit_mask_diff, hpm, Bool.true_and, Bool.not_eq_false'] at h0
    have hfalse := hMask.1 v h0
    rw [hfalse] at hsig
    cases hsig
  · have hfn_v : fn.testBit v = false := by
      cases hf : fn.testBit v with
      | false => rfl
      | true =>
        have := hMask.2 v hf
        rw [this] at hsig
        cases hsig
    have hrn_v : (nm ^^^ (nm &&& fn)).testBit v = true := by
      rw [testBit_mask_diff, hnm, hfn_v]; rfl
    apply dualMaskFalsifies_setPosMask hMask
    intro k hk
    have hkv := testBit_eq_of_and_sub_one_eq_zero hpow hrn_v hk
    subst hkv
    exact hsig

theorem runHintsInline_sound
    {n mask p q numRects initDepth derDepth : Nat} {T : Finset Bayonet.Cell}
    (hT : RealizesDivisorGraph n mask p q T) (hn : 0 < n)
    {initT : Trie8 Nat} {derived : Trie8 (Nat × Nat)}
    (hinit : initT.All (fun pm => ClauseMaskTrue (coordVal0 n T) pm 0))
    (hder : derived.All (fun pr => ClauseMaskTrue (coordVal0 n T) pr.1 pr.2))
    {fp fn : Nat} (hMask : DualMaskFalsifies (coordVal0 n T) fp fn)
    {rem : Nat} {hs rest : List Nat}
    (hok : runHintsInline n (buildAdjBits n mask) numRects initDepth derDepth
      initT derived fp fn rem hs = some rest) :
    False := by
  induction rem generalizing fp fn hs with
  | zero => simp [runHintsInline] at hok
  | succ rem ih =>
    cases hs with
    | nil => simp [runHintsInline] at hok
    | cons hc hs =>
      simp only [runHintsInline] at hok
      by_cases htag : (hc &&& 1 == 1) = true
      · rw [if_pos htag] at hok
        have hcond :
            ((hc >>> 1 &&& 8191) / n < n && (hc >>> 1 >>> 13) / n < n &&
              (if (hc >>> 1 &&& 8191) / n == (hc >>> 1 >>> 13) / n
               then (hc >>> 1 &&& 8191) % n != (hc >>> 1 >>> 13) % n
               else (buildAdjBits n mask).testBit (modDiffFast n ((hc >>> 1 &&& 8191) / n) ((hc >>> 1 >>> 13) / n))) &&
              !(buildAdjBits n mask).testBit (modDiffFast n ((hc >>> 1 &&& 8191) % n) ((hc >>> 1 >>> 13) % n))) = true := by
          by_contra h
          rw [Bool.not_eq_true] at h
          rw [h] at hok
          simp at hok
        rw [if_pos hcond] at hok
        let v1 := (hc >>> 1) &&& 8191
        let v2 := (hc >>> 1) >>> 13
        let r1 := v1 / n
        let c1 := v1 % n
        let r2 := v2 / n
        let c2 := v2 % n
        have hc1_lt : c1 < n := Nat.mod_lt _ hn
        have hc2_lt : c2 < n := Nat.mod_lt _ hn
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨hr1_lt, hr2_lt⟩, hrow_cond⟩, hcol_zero⟩
        have hp_conflict : pairConflict n mask (r1, c1) (r2, c2) = true := by
          have hcol_tb : (buildAdjBits n mask).testBit (modDiffFast n c1 c2) = false := by
            simpa using hcol_zero
          rw [modDiffFast_eq_modDiff hc1_lt hc2_lt, adjBits_testBit_modDiff hn] at hcol_tb
          unfold pairConflict
          rw [hcol_tb, Bool.not_false, Bool.and_true]
          by_cases hr_eq : r1 = r2
          · simp [hr_eq]
          · have hrb : (r1 == r2) = false := beq_false_of_ne hr_eq
            rw [if_neg (by simpa using hr_eq)] at hrow_cond
            rw [modDiffFast_eq_modDiff hr1_lt hr2_lt, adjBits_testBit_modDiff hn] at hrow_cond
            simp [hrb]
            exact hrow_cond
        have hp_ne : (r1, c1) ≠ (r2, c2) := by
          by_cases hr_eq : r1 = r2
          · have hcb : (c1 != c2) = true := by simpa [v1, v2, r1, r2, c1, c2, hr_eq] using hrow_cond
            have hne_c : c1 ≠ c2 := by simpa using hcb
            intro heq; exact hne_c (congrArg Prod.snd heq)
          · intro heq; exact hr_eq (congrArg Prod.fst heq)
        have hnot_both : ¬ (coordVal0 n T v1 = true ∧ coordVal0 n T v2 = true) := by
          intro ⟨h1, h2⟩
          have hp1 : (r1, c1) ∈ T := of_decide_eq_true (by simpa [coordVal0] using h1)
          have hp2 : (r2, c2) ∈ T := of_decide_eq_true (by simpa [coordVal0] using h2)
          have hno := hT.no_conflict (r1, c1) hp1 (r2, c2) hp2 hp_ne
          rw [hno] at hp_conflict
          cases hp_conflict
        cases hf1 : fn.testBit v1 with
        | true =>
          rw [hf1] at hok
          have hv1_true : coordVal0 n T v1 = true := hMask.2 v1 hf1
          have hv2_false : coordVal0 n T v2 = false := by
            cases h2 : coordVal0 n T v2 with
            | false => rfl
            | true => exact False.elim (hnot_both ⟨hv1_true, h2⟩)
          cases hf2 : fn.testBit v2 with
          | true =>
            have hv2_true : coordVal0 n T v2 = true := hMask.2 v2 hf2
            rw [hv2_true] at hv2_false
            cases hv2_false
          | false =>
            rw [hf2] at hok
            exact ih (dualMaskFalsifies_setPos hMask hv2_false) hok
        | false =>
          rw [hf1] at hok
          cases hf2 : fn.testBit v2 with
          | true =>
            rw [hf2] at hok
            have hv2_true : coordVal0 n T v2 = true := hMask.2 v2 hf2
            have hv1_false : coordVal0 n T v1 = false := by
              cases h1 : coordVal0 n T v1 with
              | false => rfl
              | true => exact False.elim (hnot_both ⟨h1, hv2_true⟩)
            exact ih (dualMaskFalsifies_setPos hMask hv1_false) hok
          | false =>
            rw [hf2] at hok
            simp at hok
      · rw [if_neg htag] at hok
        split_ifs at hok with hlt
        · cases hget : initT.get? initDepth (hc >>> 1) with
          | none => rw [hget] at hok; cases hok
          | some pm =>
            rw [hget] at hok
            have hpm : ClauseMaskTrue (coordVal0 n T) pm 0 := Trie8.get?_all hinit hget
            dsimp only at hok
            split_ifs at hok with hrp0 hpow
            · exact dualMask_conflict_of_rp_rn_zero hpm hMask (beq_iff_eq.mp hrp0) (by simp)
            · exact ih (dualMask_unit_pos hpm hMask (by simp) (beq_iff_eq.mp hpow)) hok
        · cases hget : derived.get? derDepth (hc >>> 1 - numRects) with
          | none => rw [hget] at hok; cases hok
          | some pr =>
            rcases pr with ⟨pm, nm⟩
            rw [hget] at hok
            have hpr : ClauseMaskTrue (coordVal0 n T) pm nm := Trie8.get?_all hder hget
            dsimp only at hok
            split_ifs at hok with hboth hup hun
            · simp only [Bool.and_eq_true, beq_iff_eq] at hboth
              exact dualMask_conflict_of_rp_rn_zero hpr hMask hboth.1 hboth.2
            · simp only [Bool.and_eq_true, beq_iff_eq] at hup
              exact ih (dualMask_unit_pos hpr hMask hup.1.1 hup.2) hok
            · simp only [Bool.and_eq_true, beq_iff_eq] at hun
              exact ih (dualMask_unit_neg hpr hMask hun.1.1 hun.2) hok

/-- Replay all LRAT steps directly from unpacked `litStream` and `hintStream`. -/
def checkStepsInline (n adjBits numRects initDepth derDepth : Nat) (initT : Trie8 Nat) :
    Nat → Nat → Trie8 (Nat × Nat) → Bool → List Nat → List Nat → Bool
  | _, _, _, hasEmpty, [], [] => hasEmpty
  | 0, _, _, _, _, _ => false
  | fuel + 1, stepIdx, derived, hasEmpty, pLen :: rest0, hLen :: hRest0 =>
    match takeMaskAcc 0 pLen rest0 with
    | none => false
    | some (pm, rest1) =>
      match rest1 with
      | [] => false
      | nLen :: rest2 =>
        match takeMaskAcc 0 nLen rest2 with
        | none => false
        | some (nm, rest3) =>
          match runHintsInline n adjBits numRects initDepth derDepth initT derived pm nm hLen hRest0 with
          | none => false
          | some hRest1 =>
            checkStepsInline n adjBits numRects initDepth derDepth initT fuel (stepIdx + 1)
              (derived.set derDepth stepIdx (pm, nm)) (hasEmpty || (pm == 0 && nm == 0)) rest3 hRest1
  | _ + 1, _, _, _, _, _ => false

theorem checkStepsInline_sound
    {n mask p q numRects initDepth derDepth : Nat} {T : Finset Bayonet.Cell}
    (hT : RealizesDivisorGraph n mask p q T) (hn : 0 < n)
    {initT : Trie8 Nat}
    (hinit : initT.All (fun pm => ClauseMaskTrue (coordVal0 n T) pm 0))
    {fuel stepIdx : Nat} {derived : Trie8 (Nat × Nat)}
    (hder : derived.All (fun pr => ClauseMaskTrue (coordVal0 n T) pr.1 pr.2))
    {hasEmpty : Bool} (hempty : hasEmpty = true → False)
    {litStream hintStream : List Nat}
    (hok : checkStepsInline n (buildAdjBits n mask) numRects initDepth derDepth
      initT fuel stepIdx derived hasEmpty litStream hintStream = true) :
    False := by
  induction fuel generalizing stepIdx derived hasEmpty litStream hintStream with
  | zero =>
    cases litStream with
    | nil =>
      cases hintStream with
      | nil => simp only [checkStepsInline] at hok; exact hempty hok
      | cons _ _ => simp [checkStepsInline] at hok
    | cons _ _ => simp [checkStepsInline] at hok
  | succ f ih =>
    cases litStream with
    | nil =>
      cases hintStream with
      | nil => simp only [checkStepsInline] at hok; exact hempty hok
      | cons _ _ => simp [checkStepsInline] at hok
    | cons pLen rest0 =>
      cases hintStream with
      | nil => simp [checkStepsInline] at hok
      | cons hLen hRest0 =>
        simp only [checkStepsInline] at hok
        cases hp : takeMaskAcc 0 pLen rest0 with
        | none => rw [hp] at hok; cases hok
        | some pair1 =>
          rcases pair1 with ⟨pm, rest1⟩
          rw [hp] at hok
          dsimp only at hok
          cases rest1 with
          | nil => cases hok
          | cons nLen rest2 =>
            dsimp only at hok
            cases hn_res : takeMaskAcc 0 nLen rest2 with
            | none => rw [hn_res] at hok; cases hok
            | some pair2 =>
              rcases pair2 with ⟨nm, rest3⟩
              rw [hn_res] at hok
              dsimp only at hok
              cases hrun : runHintsInline n (buildAdjBits n mask) numRects initDepth derDepth
                  initT derived pm nm hLen hRest0 with
              | none => rw [hrun] at hok; cases hok
              | some hRest1 =>
                rw [hrun] at hok
                have hcl : ClauseMaskTrue (coordVal0 n T) pm nm := by
                  by_contra hnot
                  exact runHintsInline_sound hT hn hinit hder
                    (dualMaskFalsifies_of_not_clauseMaskTrue hnot) hrun
                have hder' : (derived.set derDepth stepIdx (pm, nm)).All
                    (fun pr => ClauseMaskTrue (coordVal0 n T) pr.1 pr.2) :=
                  Trie8.set_all hder hcl
                have hempty' : (hasEmpty || (pm == 0 && nm == 0)) = true → False := by
                  intro h
                  rcases Bool.or_eq_true_iff.mp h with h1 | h2
                  · exact hempty h1
                  · simp only [Bool.and_eq_true, beq_iff_eq] at h2
                    rcases h2 with ⟨rfl, rfl⟩
                    rcases hcl with ⟨v, ⟨h0, _⟩ | ⟨h0, _⟩⟩ <;> simp at h0
                exact ih hder' hempty' hok

/-- Combined ultra-fast inline-conflict + dual-mask checker. -/
def verifyFastInline (n mask numRects numSteps initDepth derDepth : Nat)
    (clq sel : List (List Nat)) (allowW rectW litW hintW : List Nat) : Bool :=
  0 < n &&
  let amask := allowedMaskOfChunks56 allowW
  let adjBits := buildAdjBits n mask
  let clqT := buildTree clq
  let selT := buildTree sel
  match buildInitRects n amask ((1 <<< n) - 1) initDepth clqT selT numRects 0 (unpack14 rectW) .empty with
  | none => false
  | some initT =>
    checkStepsInline n adjBits numRects initDepth derDepth initT numSteps 0 .empty false
      (unpack14 litW) (unpack28 hintW)

/-- Master soundness theorem for `verifyFastInline`. -/
theorem realizes_verifyFastInline_lt
    {n mask p q k target numRects numSteps initDepth derDepth : Nat}
    {cliques selectors : Array (List Nat)}
    {allowW rectW litW hintW : List Nat}
    (hfam : checkGraphFamilies n mask p q cliques.toList selectors.toList = true)
    (hCheck : verifyFastInline n mask numRects numSteps initDepth derDepth
      cliques.toList selectors.toList allowW rectW litW hintW = true)
    {T : Finset Bayonet.Cell}
    (hT : RealizesDivisorGraph n mask p q T)
    (hAllowed : ∀ cell ∈ T, cell ∈ decodeCells56 n allowW) :
    (shortCells k T).card < target := by
  exfalso
  unfold verifyFastInline at hCheck
  dsimp only at hCheck
  rw [Bool.and_eq_true, decide_eq_true_eq] at hCheck
  rcases hCheck with ⟨hn, hrest⟩
  have hAllowMask : ∀ cell ∈ T, (allowedMaskOfChunks56 allowW).testBit (cell.1 * n + cell.2) = true :=
    fun cell hcell => allowedMaskOfChunks56_mem (hAllowed cell hcell)
  cases hinit : buildInitRects n (allowedMaskOfChunks56 allowW) ((1 <<< n) - 1) initDepth
      (buildTree cliques.toList) (buildTree selectors.toList) numRects 0 (unpack14 rectW) .empty with
  | none => rw [hinit] at hrest; cases hrest
  | some initT =>
    rw [hinit] at hrest
    dsimp only at hrest
    have hinitAll := buildInitRects_sound hT hfam hAllowMask (by simp [Trie8.All]) hinit
    exact checkStepsInline_sound hT hn hinitAll (by simp [Trie8.All]) (fun h => by cases h) hrest

end InlineDualMask

#print axioms ShorAndStrongTriangle.realizes_verifyFastSplit_lt
#print axioms ShorAndStrongTriangle.verifyFastLRAT_sound
#print axioms ShorAndStrongTriangle.allowedMaskOfList_sound
#print axioms ShorAndStrongTriangle.realizes_verifyFastInline_lt

end ShorAndStrongTriangle
