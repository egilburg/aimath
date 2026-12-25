module

public import FourWordCompletion.Completion
public import FourWordCompletion.Series
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-!
# Li's signed construction (Section 3 of the report)

Noncommutative polynomials over `{a, b}` (`a = false`, `b = true`) are represented by lists
of monomials `(word, coefficient)`; `coeff` turns such a list into a `Series Bool`, and
`coeff_pmul` shows that the list product `pmul` is the Cauchy product of series.

With `B = 1 - a - b`, `R = 1 + a + b + ba`, `L = ab + bb`, `q = aaba`,
`E = (baa + bab)(bb + bab) + baa·ab`, `U = baa + E`, `M = L + bab + U`, `S₀ = 1 + M`,
`Q₀ = R - q + qLR`, the report defines `C = 1 - Q₀ B S₀` and `C₀ = 1 - R B S₀`.

Verified here:
* `one_sub_liCode_eq`: `1 - C = Q₀ B S₀` as series, where `C` is Li's 111-word code
  `liCode` (so the report's `C` is exactly the code proved uniquely decipherable and
  maximal in `FourWordCompletion.Li`);
* `C₀` is characteristic with 41 words, and `1 - RB = aa + ab + bb + baa + bab`;
* `Q₀` has exactly one negative coefficient, `-1` at `q`, and degree eight; `S₀` is
  characteristic with constant term one;
* `liCode_kraft`: `p(C) = Σ_{w ∈ C} 2^{-|w|} = 1`;
* `no_nonneg_factorization`: `1 - C` has no factorization `P (1 - A) S` with nonnegative
  integral series `P, S` of constant term one.
-/

@[expose] public section

namespace FourWordCompletion

namespace LiPoly

open Series

open FourWordCompletion.Li (a b)

/-- A noncommutative polynomial as a list of monomials. -/
abbrev Poly := List (List Bool × ℤ)

/-- The series of coefficients of a polynomial. -/
def coeff (p : Poly) : Series Bool := fun w => (p.map fun m => if m.1 = w then m.2 else 0).sum

/-- Product of polynomials: multiply every pair of monomials. -/
def pmul (p q : Poly) : Poly := p.flatMap fun m => q.map fun n => (m.1 ++ n.1, m.2 * n.2)

/-- Negation of a polynomial. -/
def pneg (p : Poly) : Poly := p.map fun m => (m.1, -m.2)

/-- The sum of the given words, each with coefficient one. -/
def mono (ws : List (List Bool)) : Poly := ws.map fun w => (w, 1)

/-! ### Polynomial algebra -/

theorem coeff_nil : coeff [] = 0 := by funext w; simp [coeff]

theorem coeff_cons (m : List Bool × ℤ) (p : Poly) :
    coeff (m :: p) = (fun w => if m.1 = w then m.2 else 0) + coeff p := by
  funext w; simp [coeff]

theorem coeff_append (p q : Poly) : coeff (p ++ q) = coeff p + coeff q := by
  funext w; simp [coeff, List.sum_append]

theorem coeff_pneg (p : Poly) : coeff (pneg p) = -coeff p := by
  funext w
  induction p with
  | nil => simp [coeff, pneg]
  | cons m p ih =>
    simp only [pneg, coeff, List.map_cons, List.sum_cons, Pi.neg_apply] at ih ⊢
    rw [ih]; split_ifs <;> ring

theorem mul_zero' (f : Series Bool) : f ⋆ 0 = 0 := by
  funext w; simp [Series.mul]

theorem mono_mul_mono (u v : List Bool) (c d : ℤ) :
    (fun w => if u = w then c else 0) ⋆ (fun w => if v = w then d else 0) =
      fun w => if u ++ v = w then c * d else 0 := by
  classical
  funext w
  have : ∀ q ∈ splits w, (if u = q.1 then c else 0) * (if v = q.2 then d else 0) =
      c * d * (if q = (u, v) then 1 else 0) := by
    rintro ⟨q1, q2⟩ _
    by_cases h1 : u = q1 <;> by_cases h2 : v = q2 <;> simp [h1, h2, eq_comm]
  rw [Series.mul, List.map_congr_left this, List.sum_map_mul_left, sum_ite_eq_countP]
  by_cases h : u ++ v = w
  · rw [countP_eq_one_of_unique (splits_nodup w) (mem_splits.mpr h) (Q := fun q => q = (u, v))
      rfl fun t _ ht => ht]
    simp [h]
  · rw [List.countP_eq_zero.mpr]
    · simp [h]
    · intro t ht hQ
      simp only [decide_eq_true_eq] at hQ
      subst hQ
      exact h (mem_splits.mp ht)

theorem coeff_map_shift (m : List Bool × ℤ) (q : Poly) :
    coeff (q.map fun n => (m.1 ++ n.1, m.2 * n.2)) =
      (fun w => if m.1 = w then m.2 else 0) ⋆ coeff q := by
  induction q with
  | nil => simp [coeff_nil, mul_zero']
  | cons n q ih =>
    rw [List.map_cons, coeff_cons, coeff_cons, Series.mul_add, ih, mono_mul_mono]

/-- The list product is the Cauchy product. -/
theorem coeff_pmul (p q : Poly) : coeff (pmul p q) = coeff p ⋆ coeff q := by
  induction p with
  | nil => simp [pmul, coeff_nil, Series.zero_mul]
  | cons m p ih =>
    rw [pmul, List.flatMap_cons, coeff_append, ← pmul, ih, coeff_map_shift, coeff_cons,
      Series.add_mul]

theorem coeff_eq_zero_of_not_mem {p : Poly} {w : List Bool} (h : w ∉ p.map Prod.fst) :
    coeff p w = 0 := by
  unfold coeff
  rw [List.sum_eq_zero]
  intro x hx
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
  have : m.1 ≠ w := fun he => h (List.mem_map.mpr ⟨m, hm, he⟩)
  simp [this]

theorem coeff_mono {ws : List (List Bool)} (hnd : ws.Nodup) (w : List Bool) :
    coeff (mono ws) w = if w ∈ ws then 1 else 0 := by
  induction ws with
  | nil => simp [coeff, mono]
  | cons x ws ih =>
    rw [List.nodup_cons] at hnd
    have h := ih hnd.2
    simp only [mono, coeff, List.map_cons, List.sum_cons] at h ⊢
    rw [h]
    by_cases hx : x = w
    · subst hx; simp [hnd.1]
    · simp [hx, Ne.symm hx]

/-! ### Binary tries with integer labels (for efficient kernel checks) -/

/-- A binary trie storing an integer coefficient at every node. -/
inductive ITrie where
  | nil : ITrie
  | node (c : ℤ) (f t : ITrie) : ITrie

namespace ITrie

/-- The coefficient stored for a word. -/
def get : ITrie → List Bool → ℤ
  | nil, _ => 0
  | node c _ _, [] => c
  | node _ f _, false :: w => f.get w
  | node _ _ t, true :: w => t.get w

/-- Add `d` to the coefficient of `w`. -/
def add : ITrie → List Bool → ℤ → ITrie
  | nil, [], d => node d nil nil
  | nil, false :: w, d => node 0 (nil.add w d) nil
  | nil, true :: w, d => node 0 nil (nil.add w d)
  | node c f t, [], d => node (c + d) f t
  | node c f t, false :: w, d => node c (f.add w d) t
  | node c f t, true :: w, d => node c f (t.add w d)

/-- All stored coefficients vanish. -/
def isZero : ITrie → Bool
  | nil => true
  | node c f t => c == 0 && f.isZero && t.isZero

/-- The two tries store the same coefficients. -/
def beqv : ITrie → ITrie → Bool
  | nil, t₂ => t₂.isZero
  | node c f t, nil => c == 0 && f.isZero && t.isZero
  | node c f t, node c' f' t' => c == c' && beqv f f' && beqv t t'

theorem get_add (t : ITrie) (w : List Bool) (d : ℤ) (v : List Bool) :
    (t.add w d).get v = t.get v + if w = v then d else 0 := by
  induction w generalizing t v with
  | nil => cases t <;> rcases v with _ | ⟨y, v⟩ <;> (try cases y) <;> simp [add, get]
  | cons x w ih =>
    cases t <;> cases x <;> rcases v with _ | ⟨y, v⟩ <;> (try cases y) <;> simp [add, get, ih]

theorem get_of_isZero : ∀ {t : ITrie}, t.isZero = true → ∀ w, t.get w = 0
  | nil, _, w => by simp [get]
  | node c f t, h, w => by
    simp only [isZero, Bool.and_eq_true, beq_iff_eq] at h
    rcases w with _ | ⟨y, w⟩
    · simp [get, h.1.1]
    · cases y
      · exact get_of_isZero h.1.2 w
      · exact get_of_isZero h.2 w

theorem get_of_beqv : ∀ {t₁ t₂ : ITrie}, beqv t₁ t₂ = true → ∀ w, t₁.get w = t₂.get w
  | nil, t₂, h, w => by
    rw [get_of_isZero h w]; simp [get]
  | node c f t, nil, h, w => by
    have h' : (node c f t).isZero = true := h
    rw [get_of_isZero h' w]; simp [get]
  | node c f t, node c' f' t', h, w => by
    simp only [beqv, Bool.and_eq_true, beq_iff_eq] at h
    rcases w with _ | ⟨y, w⟩
    · simp [get, h.1.1]
    · cases y
      · exact get_of_beqv h.1.2 w
      · exact get_of_beqv h.2 w

end ITrie

/-- The trie of a polynomial. -/
def ofPoly (p : Poly) : ITrie := p.foldl (fun t m => t.add m.1 m.2) .nil

theorem get_foldl (p : Poly) (t : ITrie) (v : List Bool) :
    (p.foldl (fun t m => t.add m.1 m.2) t).get v = t.get v + coeff p v := by
  induction p generalizing t with
  | nil => simp [coeff]
  | cons m p ih =>
    rw [List.foldl_cons, ih, ITrie.get_add, coeff_cons]
    simp only [Pi.add_apply]; ring

theorem get_ofPoly (p : Poly) (v : List Bool) : (ofPoly p).get v = coeff p v := by
  rw [ofPoly, get_foldl]; simp [ITrie.get]

/-- Two polynomials with equivalent tries have the same coefficients. -/
theorem coeff_eq_of_beqv {p q : Poly} (h : (ofPoly p).beqv (ofPoly q) = true) :
    coeff p = coeff q := by
  funext v
  rw [← get_ofPoly, ← get_ofPoly]
  exact ITrie.get_of_beqv h v

/-- Decision procedure: `p` is the characteristic polynomial of the word list `ws`. -/
def isCharOf (p : Poly) (ws : List (List Bool)) : Bool :=
  decide ws.Nodup && (ofPoly p).beqv (ofPoly (mono ws))

theorem coeff_eq_of_isCharOf {p : Poly} {ws : List (List Bool)} (h : isCharOf p ws = true)
    (w : List Bool) : coeff p w = if w ∈ ws then 1 else 0 := by
  simp only [isCharOf, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [coeff_eq_of_beqv h.2, coeff_mono h.1]

/-! ### The polynomials of the construction -/

/-- `B = 1 - a - b`. -/
def B : Poly := mono [[]] ++ pneg (mono [[a], [b]])
/-- `R = 1 + a + b + ba`. -/
def R : Poly := mono [[], [a], [b], [b, a]]
/-- `L = ab + bb`. -/
def L : Poly := mono [[a, b], [b, b]]
/-- `q = aaba`. -/
def q : Poly := mono [[a, a, b, a]]
/-- `E = (baa + bab)(bb + bab) + baa·ab`. -/
def E : Poly := pmul (mono [[b, a, a], [b, a, b]]) (mono [[b, b], [b, a, b]]) ++
  pmul (mono [[b, a, a]]) (mono [[a, b]])
/-- `U = baa + E`. -/
def U : Poly := mono [[b, a, a]] ++ E
/-- `M = L + bab + U`. -/
def M : Poly := L ++ mono [[b, a, b]] ++ U
/-- `S₀ = 1 + M`. -/
def S0 : Poly := mono [[]] ++ M
/-- `Q₀ = R - q + qLR`. -/
def Q0 : Poly := R ++ pneg q ++ pmul (pmul q L) R
/-- `C₀ = 1 - R B S₀`. -/
def C0 : Poly := mono [[]] ++ pneg (pmul (pmul R B) S0)
/-- `C = 1 - Q₀ B S₀`. -/
def Cpoly : Poly := mono [[]] ++ pneg (pmul (pmul Q0 B) S0)
/-- `T = 1 - R B`. -/
def T : Poly := mono [[]] ++ pneg (pmul R B)

theorem coeff_mono_nil : coeff (mono [[]]) = one := by
  funext w; cases w <;> simp [coeff, mono, eq_comm]

/-- The 41 words of `C₀`. -/
def c0Words : List (List Bool) :=
  [[a, a], [a, a, a, b], [a, a, b, b], [a, b, a, b], [a, b, b, b], [b, b, a, b], [b, b, b, b],
   [a, a, b, a, a], [a, a, b, a, b], [a, b, b, a, a], [a, b, b, a, b], [b, a, b, a, b],
   [b, b, b, a, a], [b, b, b, a, b], [b, a, a, b, a, a], [b, a, b, b, a, a],
   [a, a, b, a, a, a, b], [a, a, b, a, a, b, b], [a, a, b, a, b, b, b], [a, b, b, a, a, a, b],
   [a, b, b, a, a, b, b], [a, b, b, a, b, b, b], [b, b, b, a, a, a, b], [b, b, b, a, a, b, b],
   [b, b, b, a, b, b, b], [a, a, b, a, a, b, a, b], [a, a, b, a, b, b, a, b],
   [a, b, b, a, a, b, a, b], [a, b, b, a, b, b, a, b], [b, a, a, b, a, a, a, b],
   [b, a, a, b, a, a, b, b], [b, a, a, b, a, b, b, b], [b, a, b, b, a, a, a, b],
   [b, a, b, b, a, a, b, b], [b, a, b, b, a, b, b, b], [b, b, b, a, a, b, a, b],
   [b, b, b, a, b, b, a, b], [b, a, a, b, a, a, b, a, b], [b, a, a, b, a, b, b, a, b],
   [b, a, b, b, a, a, b, a, b], [b, a, b, b, a, b, b, a, b]]

/-- `C = 1 - Q₀ B S₀` is the characteristic polynomial of Li's 111 words. -/
theorem coeff_Cpoly (w : List Bool) : coeff Cpoly w = if w ∈ Li.words then 1 else 0 :=
  coeff_eq_of_isCharOf (by decide +kernel) w

/-- **`1 - C = Q₀ B S₀`** as an identity of noncommutative series, with `C = liCode`. -/
theorem one_sub_liCode_eq : one - chr liCode = coeff Q0 ⋆ coeff B ⋆ coeff S0 := by
  have h1 : coeff Cpoly = chr liCode := by
    funext w
    rw [coeff_Cpoly]
    by_cases hw : w ∈ Li.words
    · rw [ite_eq_left hw, chr_of_mem (L := liCode) hw]
    · rw [ite_eq_right hw, chr_of_not_mem (L := liCode) hw]
  have h2 : coeff Cpoly = one - coeff Q0 ⋆ coeff B ⋆ coeff S0 := by
    rw [Cpoly, coeff_append, coeff_pneg, coeff_pmul, coeff_pmul, coeff_mono_nil, sub_eq_add_neg]
  rw [← h1, h2, sub_sub_cancel]

/-- `B = 1 - a - b` is `1 - A` on the binary alphabet. -/
theorem coeff_B : coeff B = one - letters := by
  rw [B, coeff_append, coeff_pneg, coeff_mono_nil, ← sub_eq_add_neg]
  congr 1
  funext w
  rw [coeff_mono (by decide) w, letters]
  rcases w with _ | ⟨x, _ | ⟨y, w⟩⟩
  · simp
  · cases x <;> simp [Li.a, Li.b]
  · simp

/-- **The factorization of §3 in the form of eq. `(factorization)`:**
`1 - C = Q₀ (1 - A) S₀`. -/
theorem one_sub_liCode_eq_factorization :
    one - chr liCode = coeff Q0 ⋆ (one - letters) ⋆ coeff S0 := by
  rw [one_sub_liCode_eq, coeff_B]

/-- `C₀ = 1 - R B S₀` is characteristic with 41 words. -/
theorem coeff_C0 (w : List Bool) : coeff C0 w = if w ∈ c0Words then 1 else 0 :=
  coeff_eq_of_isCharOf (by decide +kernel) w

theorem c0Words_card : c0Words.Nodup ∧ c0Words.length = 41 := by decide +kernel

/-- `T = 1 - R B = aa + ab + bb + baa + bab`. -/
theorem coeff_T (w : List Bool) :
    coeff T w = if w ∈ [[a, a], [a, b], [b, b], [b, a, a], [b, a, b]] then 1 else 0 :=
  coeff_eq_of_isCharOf (by decide +kernel) w

/-- `S₀` is characteristic, with constant term one (its ten words are listed). -/
theorem coeff_S0 (w : List Bool) :
    coeff S0 w = if w ∈ [[], [a, b], [b, b], [b, a, b], [b, a, a], [b, a, a, b, b],
      [b, a, a, b, a, b], [b, a, b, b, b], [b, a, b, b, a, b], [b, a, a, a, b]] then 1 else 0 :=
  coeff_eq_of_isCharOf (by decide +kernel) w

theorem S0_characteristic : (∀ w, coeff S0 w = 0 ∨ coeff S0 w = 1) ∧ coeff S0 [] = 1 := by
  refine ⟨fun w => ?_, by rw [coeff_S0]; decide⟩
  rw [coeff_S0]; split_ifs <;> simp

/-- The thirteen monomials of `Q₀ = R - q + qLR`. -/
def q0Terms : List (List Bool × ℤ) :=
  [([], 1), ([a], 1), ([b], 1), ([b, a], 1), ([a, a, b, a], -1),
   ([a, a, b, a, a, b], 1), ([a, a, b, a, a, b, a], 1), ([a, a, b, a, a, b, b], 1),
   ([a, a, b, a, a, b, b, a], 1), ([a, a, b, a, b, b], 1), ([a, a, b, a, b, b, a], 1),
   ([a, a, b, a, b, b, b], 1), ([a, a, b, a, b, b, b, a], 1)]

theorem coeff_Q0 (w : List Bool) : coeff Q0 w = coeff q0Terms w := by
  rw [coeff_eq_of_beqv (p := Q0) (q := q0Terms) (by decide +kernel)]

/-- `Q₀` has exactly one negative coefficient, `-1` at `q = aaba`; all its coefficients
lie in `{-1, 0, 1}` and it has degree eight. -/
theorem Q0_signs :
    coeff Q0 [a, a, b, a] = -1 ∧ (∀ w, coeff Q0 w < 0 ↔ w = [a, a, b, a]) ∧
      (∀ w, coeff Q0 w = -1 ∨ coeff Q0 w = 0 ∨ coeff Q0 w = 1) ∧
      (∀ w, coeff Q0 w ≠ 0 → w.length ≤ 8) ∧ coeff Q0 [a, a, b, a, a, b, b, a] ≠ 0 := by
  simp only [coeff_Q0]
  have hsupp : ∀ w, w ∉ q0Terms.map Prod.fst → coeff q0Terms w = 0 :=
    fun w h => coeff_eq_zero_of_not_mem h
  have hall : ∀ w ∈ q0Terms.map Prod.fst, (coeff q0Terms w < 0 ↔ w = [a, a, b, a]) ∧
      (coeff q0Terms w = -1 ∨ coeff q0Terms w = 0 ∨ coeff q0Terms w = 1) ∧
      (coeff q0Terms w ≠ 0 → w.length ≤ 8) := by decide +kernel
  refine ⟨by decide +kernel, fun w => ?_, fun w => ?_, fun w => ?_, by decide +kernel⟩
  · by_cases h : w ∈ q0Terms.map Prod.fst
    · exact (hall w h).1
    · rw [hsupp w h]
      refine ⟨fun h' => absurd h' (lt_irrefl 0), fun he => ?_⟩
      exact absurd (he ▸ (by decide : [a, a, b, a] ∈ q0Terms.map Prod.fst)) h
  · by_cases h : w ∈ q0Terms.map Prod.fst
    · exact (hall w h).2.1
    · rw [hsupp w h]; simp
  · by_cases h : w ∈ q0Terms.map Prod.fst
    · exact (hall w h).2.2
    · rw [hsupp w h]; simp

/-! ### Kraft sum -/

/-- `p(C) = 1` at `a = b = 1/2`: `Σ_{w ∈ C} 2^{-|w|} = 1`. -/
theorem liCode_kraft : (Li.words.map fun w => ((1 : ℚ) / 2) ^ w.length).sum = 1 := by
  have hnat : (Li.words.map fun w => 2 ^ (15 - w.length)).sum = 2 ^ 15 := by decide +kernel
  have hlen : ∀ w ∈ Li.words, w.length ≤ 15 := by decide +kernel
  have hpt : ∀ w ∈ Li.words, ((1 : ℚ) / 2) ^ w.length =
      ((2 ^ (15 - w.length) : ℕ) : ℚ) / 2 ^ 15 := by
    intro w hw
    have h := hlen w hw
    generalize w.length = n at h ⊢
    interval_cases n <;> norm_num
  have hdiv : ∀ L : List (List Bool),
      (L.map fun w => ((2 ^ (15 - w.length) : ℕ) : ℚ) / 2 ^ 15).sum =
        (((L.map fun w => 2 ^ (15 - w.length)).sum : ℕ) : ℚ) / 2 ^ 15 := by
    intro L
    induction L with
    | nil => simp
    | cons x L ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih, add_div]
  rw [List.map_congr_left hpt, hdiv, hnat]
  norm_num

/-! ### No nonnegative factorization -/

/-- **Section 4, signs.** `1 - C` admits no factorization `P (1 - A) S` by nonnegative
integral series with constant term one. Hence one negative coefficient (in `Q₀`) is
minimal for this completion. -/
theorem no_nonneg_factorization :
    ¬ ∃ P S : Series Bool, (∀ w, 0 ≤ P w) ∧ (∀ w, 0 ≤ S w) ∧ P [] = 1 ∧ S [] = 1 ∧
      one - chr liCode = P ⋆ (one - letters) ⋆ S := by
  rintro ⟨P, S, hP, hS, hP0, hS0, hF⟩
  obtain ⟨-, -, hb⟩ := bijective_of_nonneg_factorization liCode_isCode hP hS hP0 hS0 hF
  exact not_bijective_concatMap false true liCode_isCode fourWord_subset_liCode _ _ hb

end LiPoly

end FourWordCompletion
