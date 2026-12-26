module

public import BinaryNonfreeFactorization.Defs
public import BinaryNonfreeFactorization.Binary
public import ReutenauerFactorization.FPS
public import ReutenauerFactorization.Corollaries
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic

/-!
# Binary Reduction Construction and Unique Decipherability (Section 4 & 4.1)

This module formalizes Section 4 (intro) and Section 4.1 of
*Complexity of finite maximal code inclusion*:
1. `BinaryParams` and `chooseBinaryParams`: choosing minimal `r ≥ 4` with
   `Nat.choose (2 * r - 2) (r - 2) ≥ n + m` and prime `p ∈ [6 * r, 12 * r)` via Bertrand's
   postulate, together with the polynomial size bound `2 ^ (2 * r) ≤ 256 * (n + m + 1) ^ 2`.
2. The binary prefix code `X_set k`, its proper prefixes `EX_set k`, the exact `FPS AB ℤ`
   identity `FPS.char (X_set k) - 1 = FPS.char (EX_set k) * (FPS.alpha AB - 1)`,
   special block `zWord k`, and the binomial token pool `tokenPool r`.
3. Baseline maximal code `G_set P` (via `B0_set P`), deleted and added graph words, and the
   input dictionary `D_bin`, with exact cardinality `4 * P.p * 2 ^ (2 * P.r - 1) + 1 - n - 4 * m`,
   cardinality lower bound `2 ^ (2 * P.r) < D_bin.card`, maximum word length
   `L = 2 * P.p + 3 * (2 * P.r) - 1`, and log-size promise `2 ^ L ≤ D_bin.card ^ 15`.
4. Unique decipherability `D_bin_isCode` following Section 4.1.
-/

set_option autoImplicit false


@[expose] public section

namespace ComplexityFMCInclusion

open BinaryNonfreeFactorization BinaryNonfreeFactorization.AB
open ReutenauerFactorization BoundedCodeFactors

/-! ## Section 1: Binary Reduction Parameters (`BinaryParams`) -/

/-- Parameters `(r, p)` for the binary reduction of Section 4, where `k = 2 * r ≥ 8`
and `p` is a prime satisfying `3 * k ≤ p < 6 * k` (hence `p ≥ 29`). -/
structure BinaryParams where
  r : ℕ
  p : ℕ
  hr : 4 ≤ r
  hp_prime : Nat.Prime p
  hp_lo : 6 * r ≤ p
  hp_hi : p < 12 * r

namespace BinaryParams

/-- Block length `k = 2 * r`. -/
def k (P : BinaryParams) : ℕ := 2 * P.r

theorem k_ge_8 (P : BinaryParams) : 8 ≤ P.k := by
  have := P.hr
  dsimp [k]
  omega

theorem three_k_le_p (P : BinaryParams) : 3 * P.k ≤ P.p := by
  have := P.hp_lo
  dsimp [k]
  omega

theorem p_lt_six_k (P : BinaryParams) : P.p < 6 * P.k := by
  have := P.hp_hi
  dsimp [k]
  omega

theorem p_ge_29 (P : BinaryParams) : 29 ≤ P.p := by
  have hlo : 24 ≤ P.p := by
    have := P.hr
    have := P.hp_lo
    omega
  have hp : Nat.Prime P.p := P.hp_prime
  by_contra hlt
  have hle : P.p ≤ 28 := by omega
  interval_cases P.p <;> exact absurd hp (by decide)

end BinaryParams

private theorem two_mul_le_two_pow (s : ℕ) : 2 * s ≤ 2 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    cases s with
    | zero => simp
    | succ s =>
      have ih' : 2 * (s + 1) ≤ 2 ^ (s + 1) := ih
      have h2 : 2 ≤ 2 ^ (s + 1) := by
        calc
          2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      calc
        2 * (s + 1 + 1) = 2 * (s + 1) + 2 := by ring
        _ ≤ 2 ^ (s + 1) + 2 ^ (s + 1) := Nat.add_le_add ih' h2
        _ = 2 ^ (s + 1 + 1) := by ring

private theorem two_pow_le_centralBinom {s : ℕ} (hs : 1 ≤ s) :
    2 ^ s ≤ Nat.centralBinom s := by
  have h4 : 4 ^ s ≤ 2 * s * Nat.centralBinom s :=
    Nat.four_pow_le_two_mul_self_mul_centralBinom s hs
  have h2s : 2 * s ≤ 2 ^ s := two_mul_le_two_pow s
  have h4eq : 4 ^ s = 2 ^ s * 2 ^ s := by
    calc
      4 ^ s = (2 * 2) ^ s := by norm_num
      _ = 2 ^ s * 2 ^ s := Nat.mul_pow 2 2 s
  have hmul : 2 ^ s * 2 ^ s ≤ 2 ^ s * Nat.centralBinom s := by
    calc
      2 ^ s * 2 ^ s = 4 ^ s := h4eq.symm
      _ ≤ 2 * s * Nat.centralBinom s := h4
      _ ≤ 2 ^ s * Nat.centralBinom s := Nat.mul_le_mul_right _ h2s
  have hpos : 0 < 2 ^ s := Nat.pow_pos (by omega)
  exact Nat.le_of_mul_le_mul_left hmul hpos

private theorem choose_le_choose_add_left {a b : ℕ} :
    Nat.choose a b ≤ Nat.choose (a + 1) b := by
  cases b with
  | zero => simp
  | succ b =>
    rw [Nat.choose_succ_succ]
    exact Nat.le_add_left _ _

theorem exists_r_param (n m : ℕ) :
    ∃ r : ℕ, 4 ≤ r ∧ n + m ≤ Nat.choose (2 * r - 2) (r - 2) := by
  refine ⟨n + m + 4, by omega, ?_⟩
  set s := n + m + 2
  have hs1 : 1 ≤ s := by omega
  have hnm_le_s : n + m ≤ s := by omega
  have hs_le_2pow : s ≤ 2 ^ s := by
    have := two_mul_le_two_pow s
    omega
  have h2pow_le_cb : 2 ^ s ≤ Nat.centralBinom s := two_pow_le_centralBinom hs1
  have hcb_eq : Nat.centralBinom s = Nat.choose (2 * s) s :=
    Nat.centralBinom_eq_two_mul_choose s
  have hstep1 : Nat.choose (2 * s) s ≤ Nat.choose (2 * s + 1) s :=
    choose_le_choose_add_left
  have hstep2 : Nat.choose (2 * s + 1) s ≤ Nat.choose (2 * s + 2) s :=
    choose_le_choose_add_left
  have heq1 : 2 * (n + m + 4) - 2 = 2 * s + 2 := by dsimp [s]; omega
  have heq2 : n + m + 4 - 2 = s := by dsimp [s]; omega
  rw [heq1, heq2]
  omega

theorem exists_prime_in_range {r : ℕ} (hr : 4 ≤ r) :
    ∃ p : ℕ, Nat.Prime p ∧ 6 * r ≤ p ∧ p < 12 * r := by
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (6 * r) (by omega)
  have hne : p ≠ 12 * r := by
    intro heq
    have h2 : 2 ∣ p := ⟨6 * r, by rw [heq]; ring⟩
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h21 | h2p
    · omega
    · omega
  exact ⟨p, hp, Nat.le_of_lt hgt, lt_of_le_of_ne (by omega) hne⟩

/-- Choose the minimal `r ≥ 4` with `Nat.choose (2 * r - 2) (r - 2) ≥ n + m`, and the least
prime `p ∈ [6 * r, 12 * r)` via Bertrand's postulate. -/
def chooseBinaryParams (n m : ℕ) : BinaryParams :=
  let r := Nat.find (exists_r_param n m)
  have hr_spec : 4 ≤ r ∧ n + m ≤ Nat.choose (2 * r - 2) (r - 2) :=
    Nat.find_spec (exists_r_param n m)
  let p := Nat.find (exists_prime_in_range hr_spec.1)
  have hp_spec : Nat.Prime p ∧ 6 * r ≤ p ∧ p < 12 * r :=
    Nat.find_spec (exists_prime_in_range hr_spec.1)
  { r := r
    p := p
    hr := hr_spec.1
    hp_prime := hp_spec.1
    hp_lo := hp_spec.2.1
    hp_hi := hp_spec.2.2 }

theorem chooseBinaryParams_r_spec (n m : ℕ) :
    n + m ≤ Nat.choose (2 * (chooseBinaryParams n m).r - 2) ((chooseBinaryParams n m).r - 2) := by
  dsimp [chooseBinaryParams]
  exact (Nat.find_spec (exists_r_param n m)).2

theorem chooseBinaryParams_r_min (n m : ℕ) {r' : ℕ} (hr' : 4 ≤ r')
    (hlt : r' < (chooseBinaryParams n m).r) :
    Nat.choose (2 * r' - 2) (r' - 2) < n + m := by
  dsimp [chooseBinaryParams] at hlt
  have hnot := Nat.find_min (exists_r_param n m) hlt
  push Not at hnot
  exact hnot hr'

/-- Polynomial size bound `2 ^ (2 * r) ≤ 256 * (n + m + 1) ^ 2` from the minimality of `r`
and the central binomial lower bound. -/
theorem two_pow_k_le_poly (n m : ℕ) :
    2 ^ (2 * (chooseBinaryParams n m).r) ≤ 256 * (n + m + 1) ^ 2 := by
  set r := (chooseBinaryParams n m).r
  have hr : 4 ≤ r := (chooseBinaryParams n m).hr
  by_cases hr4 : r = 4
  · rw [hr4, show 2 ^ (2 * 4) = 256 by norm_num]
    have h1 : 1 ≤ (n + m + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    nlinarith
  · have hr5 : 5 ≤ r := by omega
    have hmin : Nat.choose (2 * (r - 1) - 2) ((r - 1) - 2) < n + m :=
      chooseBinaryParams_r_min n m (r' := r - 1) (by omega) (by omega)
    set s := r - 3
    have hs1 : 1 ≤ s := by omega
    have hr_eq : r = s + 3 := by omega
    have heq1 : 2 * (r - 1) - 2 = 2 * s + 2 := by omega
    have heq2 : (r - 1) - 2 = s := by omega
    rw [heq1, heq2] at hmin
    have hcb : Nat.centralBinom s < n + m := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have h1 : Nat.choose (2 * s) s ≤ Nat.choose (2 * s + 1) s := choose_le_choose_add_left
      have h2 : Nat.choose (2 * s + 1) s ≤ Nat.choose (2 * s + 2) s := choose_le_choose_add_left
      omega
    have h2s : 2 ^ s ≤ Nat.centralBinom s := two_pow_le_centralBinom hs1
    have h2s_lt : 2 ^ s < n + m := lt_of_le_of_lt h2s hcb
    have h4s : 4 ^ s ≤ (n + m) ^ 2 := by
      calc
        4 ^ s = 2 ^ s * 2 ^ s := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, Nat.mul_pow]
        _ ≤ (n + m) * (n + m) := Nat.mul_le_mul h2s_lt.le h2s_lt.le
        _ = (n + m) ^ 2 := (sq (n + m)).symm
    have h2r_eq : 2 ^ (2 * r) = 64 * 4 ^ s := by
      rw [hr_eq]
      calc
        2 ^ (2 * (s + 3)) = 2 ^ (6 + 2 * s) := by ring_nf
        _ = 2 ^ 6 * 2 ^ (2 * s) := by rw [pow_add]
        _ = 64 * (2 ^ 2) ^ s := by rw [pow_mul]; norm_num
        _ = 64 * 4 ^ s := by norm_num
    rw [h2r_eq]
    have hsq : (n + m) ^ 2 ≤ (n + m + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith

/-- Build an `edges : List (Fin n × Fin n)` representation for any decidable finite simple graph
`G : SimpleGraph (Fin n)` satisfying `edges.Nodup` and `∀ e ∈ edges, e.1.val < e.2.val`. -/
def simpleGraphEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin n × Fin n) :=
  ((List.finRange n).product (List.finRange n)).filter
    fun e => decide (e.1.val < e.2.val ∧ G.Adj e.1 e.2)

theorem simpleGraphEdges_nodup {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (simpleGraphEdges G).Nodup :=
  (List.Nodup.product (List.nodup_finRange n) (List.nodup_finRange n)).filter _

theorem simpleGraphEdges_mem_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin n × Fin n) :
    e ∈ simpleGraphEdges G ↔ e.1.val < e.2.val ∧ G.Adj e.1 e.2 := by
  rcases e with ⟨u, v⟩
  simp [simpleGraphEdges, List.product, List.mem_finRange, Prod.ext_iff]

/-! ## Section 2: Prefix Code `X`, Proper Prefixes `E_X`, and Special Tokens -/

/-- All binary words of exact length `m` over `AB`. -/
def wordsOfLength : ℕ → Finset (List AB)
  | 0 => {[]}
  | m + 1 => (wordsOfLength m).image (AB.a :: ·) ∪ (wordsOfLength m).image (AB.b :: ·)

@[simp]
theorem mem_wordsOfLength (m : ℕ) (w : List AB) :
    w ∈ wordsOfLength m ↔ w.length = m := by
  induction m generalizing w with
  | zero =>
    simp [wordsOfLength]
  | succ m ih =>
    simp only [wordsOfLength, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [hu]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons c u =>
        cases c
        · left; exact ⟨u, by simpa using hw, rfl⟩
        · right; exact ⟨u, by simpa using hw, rfl⟩

theorem card_wordsOfLength (m : ℕ) : (wordsOfLength m).card = 2 ^ m := by
  induction m with
  | zero => simp [wordsOfLength]
  | succ m ih =>
    rw [wordsOfLength, Finset.card_union_of_disjoint]
    · have ha : ((wordsOfLength m).image (AB.a :: ·)).card = (wordsOfLength m).card :=
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
      have hb : ((wordsOfLength m).image (AB.b :: ·)).card = (wordsOfLength m).card :=
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
      rw [ha, hb, ih, pow_succ']
      ring
    · rw [Finset.disjoint_left]
      intro w hwa hwb
      simp only [Finset.mem_image] at hwa hwb
      rcases hwa with ⟨u₁, _, rfl⟩
      rcases hwb with ⟨u₂, _, h⟩
      cases h

/-- The finite maximal prefix code `X = {a} ∪ b {a, b}^{k - 1}`. -/
def X_set (k : ℕ) : Finset (List AB) :=
  insert [AB.a] ((wordsOfLength (k - 1)).image (AB.b :: ·))

theorem mem_X_set {k : ℕ} {w : List AB} :
    w ∈ X_set k ↔ w = [AB.a] ∨ ∃ u : List AB, u.length = k - 1 ∧ w = AB.b :: u := by
  simp only [X_set, Finset.mem_insert, Finset.mem_image, mem_wordsOfLength]
  constructor
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · left; rfl
    · right; exact ⟨u, hu, rfl⟩
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · left; rfl
    · right; exact ⟨u, hu, rfl⟩

theorem X_set_ne_nil {k : ℕ} {w : List AB} (hw : w ∈ X_set k) : w ≠ [] := by
  rcases mem_X_set.mp hw with rfl | ⟨u, _, rfl⟩ <;> simp

theorem X_set_card (k : ℕ) : (X_set k).card = 2 ^ (k - 1) + 1 := by
  rw [X_set, Finset.card_insert_of_notMem]
  · rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), card_wordsOfLength]
  · intro h
    simp only [Finset.mem_image] at h
    rcases h with ⟨u, _, hu⟩
    cases hu

theorem X_set_isPrefixCode (k : ℕ) : IsPrefixCode (X_set k : Set (List AB)) := by
  refine ⟨fun x hx => X_set_ne_nil hx, ?_⟩
  intro x hx y hy hpre
  rcases mem_X_set.mp hx with rfl | ⟨u, hu, rfl⟩
  · rcases mem_X_set.mp hy with rfl | ⟨v, _, rfl⟩
    · rfl
    · rcases hpre with ⟨s, hs⟩
      cases hs
  · rcases mem_X_set.mp hy with rfl | ⟨v, hv, rfl⟩
    · rcases hpre with ⟨s, hs⟩
      cases hs
    · rcases hpre with ⟨s, hs⟩
      have hlen : (AB.b :: u).length + s.length = (AB.b :: v).length := by
        rw [← List.length_append, hs]
      simp only [List.length_cons, hu, hv] at hlen
      have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hs0, List.append_nil] at hs
      exact hs

theorem X_set_isCode (k : ℕ) : IsCode (X_set k : Set (List AB)) :=
  (X_set_isPrefixCode k).isCode

/-- Proper prefixes of `X_set k`, namely `{[]} ∪ {b :: u | u.length < k - 1}`. -/
def EX_set (k : ℕ) : Finset (List AB) :=
  insert [] ((Finset.range (k - 1)).biUnion fun j => (wordsOfLength j).image (AB.b :: ·))

theorem mem_EX_set {k : ℕ} {w : List AB} :
    w ∈ EX_set k ↔ w = [] ∨ ∃ u : List AB, u.length < k - 1 ∧ w = AB.b :: u := by
  simp only [EX_set, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_image, mem_wordsOfLength]
  constructor
  · rintro (rfl | ⟨j, hj, u, rfl, rfl⟩)
    · left; rfl
    · right; exact ⟨u, hj, rfl⟩
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · left; rfl
    · right; exact ⟨u.length, hu, u, rfl, rfl⟩

theorem mem_EX_set_iff_strict_prefix {k : ℕ} (hk : 1 ≤ k) {w : List AB} :
    w ∈ EX_set k ↔ ∃ x ∈ X_set k, w <+: x ∧ w ≠ x := by
  rw [mem_EX_set]
  constructor
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact ⟨[AB.a], mem_X_set.mpr (Or.inl rfl), List.nil_prefix, by simp⟩
    · refine ⟨AB.b :: (u ++ List.replicate (k - 1 - u.length) AB.a), ?_, ?_, ?_⟩
      · exact mem_X_set.mpr (Or.inr ⟨u ++ List.replicate (k - 1 - u.length) AB.a, by simp; omega, rfl⟩)
      · exact ⟨List.replicate (k - 1 - u.length) AB.a, by simp⟩
      · intro heq
        have hlen := congrArg List.length heq
        simp only [List.length_cons, List.length_append, List.length_replicate] at hlen
        omega
  · rintro ⟨x, hx, ⟨s, hs⟩, hne⟩
    rcases mem_X_set.mp hx with rfl | ⟨u, hu, rfl⟩
    · cases w with
      | nil => left; rfl
      | cons c w' =>
        cases w' with
        | nil =>
          simp only [List.cons_append, List.nil_append] at hs
          cases s with
          | nil => exact absurd (by simpa using hs) hne
          | cons d s' => cases hs
        | cons d w'' =>
          have hlen := congrArg List.length hs
          simp at hlen
    · cases w with
      | nil => left; rfl
      | cons c w' =>
        right
        simp only [List.cons_append, List.cons.injEq] at hs
        rcases hs with ⟨rfl, hs'⟩
        have hlen := congrArg List.length hs'
        rw [List.length_append, hu] at hlen
        have hs_ne : s ≠ [] := by
          intro hs0
          apply hne
          subst hs0
          simp at hs'
          subst hs'
          rfl
        have hs_pos : 0 < s.length := List.length_pos_iff.mpr hs_ne
        exact ⟨w', by omega, rfl⟩

/-- Exact formal power series identity `X - 1 = E_X (A - 1)` in `FPS AB ℤ`. -/
theorem X_set_fps_eq {k : ℕ} (_hk : 1 ≤ k) :
    (FPS.char (X_set k : Set (List AB)) : FPS AB ℤ) - 1 =
      FPS.char (EX_set k : Set (List AB)) * (FPS.alpha AB - 1) := by
  ext w
  rw [ReutenauerFactorization.sub_coeff, mul_sub, mul_one,
    ReutenauerFactorization.sub_coeff, FPS.mul_alpha_coeff]
  cases w with
  | nil =>
    have hX0 : ([] : List AB) ∉ (X_set k : Set (List AB)) := fun h => X_set_ne_nil h rfl
    have hEX0 : ([] : List AB) ∈ (EX_set k : Set (List AB)) := mem_EX_set.mpr (Or.inl rfl)
    simp [hX0, hEX0]
  | cons c u =>
    simp only [ReutenauerFactorization.one_coeff_cons, sub_zero, List.cons_ne_nil, ↓reduceIte]
    cases c
    · cases u with
      | nil =>
        have hX : ([AB.a] : List AB) ∈ (X_set k : Set (List AB)) :=
          mem_X_set.mpr (Or.inl rfl)
        have hEX : ([AB.a] : List AB) ∉ (EX_set k : Set (List AB)) := by
          rw [Finset.mem_coe, mem_EX_set]
          rintro (h | ⟨u, _, h⟩) <;> cases h
        have hdrop : ([] : List AB) ∈ (EX_set k : Set (List AB)) :=
          mem_EX_set.mpr (Or.inl rfl)
        simp [hX, hEX, hdrop]
      | cons d v =>
        have hX : (AB.a :: d :: v) ∉ (X_set k : Set (List AB)) := by
          rw [Finset.mem_coe, mem_X_set]
          rintro (h | ⟨u, _, h⟩) <;> cases h
        have hEX : (AB.a :: d :: v) ∉ (EX_set k : Set (List AB)) := by
          rw [Finset.mem_coe, mem_EX_set]
          rintro (h | ⟨u, _, h⟩) <;> cases h
        have hdrop : AB.a :: (d :: v).dropLast ∉ (EX_set k : Set (List AB)) := by
          rw [Finset.mem_coe, mem_EX_set]
          rintro (h | ⟨u, _, h⟩) <;> cases h
        simp [hX, hEX, hdrop]
    · have hEX_drop : (AB.b :: u).dropLast ∈ (EX_set k : Set (List AB)) ↔ u.length ≤ k - 1 := by
        cases u with
        | nil =>
          simp only [List.dropLast_singleton, Finset.mem_coe, mem_EX_set, List.length_nil]
          exact ⟨fun _ => Nat.zero_le _, fun _ => Or.inl True.intro⟩
        | cons d v =>
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil d v), Finset.mem_coe, mem_EX_set]
          constructor
          · rintro (h | ⟨t, ht, h⟩)
            · cases h
            · cases h
              simp only [List.length_cons, List.length_dropLast] at ht ⊢
              omega
          · intro hle
            right
            refine ⟨(d :: v).dropLast, ?_, rfl⟩
            simp only [List.length_dropLast, List.length_cons] at hle ⊢
            omega
      by_cases hlt : u.length < k - 1
      · have hX : (AB.b :: u) ∉ (X_set k : Set (List AB)) := by
          rw [Finset.mem_coe, mem_X_set]
          rintro (h | ⟨t, ht, h⟩)
          · cases h
          · cases h
            omega
        have hEX : (AB.b :: u) ∈ (EX_set k : Set (List AB)) :=
          mem_EX_set.mpr (Or.inr ⟨u, hlt, rfl⟩)
        have hdrop : (AB.b :: u).dropLast ∈ (EX_set k : Set (List AB)) :=
          hEX_drop.mpr (by omega)
        simp [hX, hEX, hdrop]
      · by_cases heq : u.length = k - 1
        · have hX : (AB.b :: u) ∈ (X_set k : Set (List AB)) :=
            mem_X_set.mpr (Or.inr ⟨u, heq, rfl⟩)
          have hEX : (AB.b :: u) ∉ (EX_set k : Set (List AB)) := by
            rw [Finset.mem_coe, mem_EX_set]
            rintro (h | ⟨t, ht, h⟩)
            · cases h
            · cases h
              omega
          have hdrop : (AB.b :: u).dropLast ∈ (EX_set k : Set (List AB)) :=
            hEX_drop.mpr (by omega)
          simp [hX, hEX, hdrop]
        · have hgt : k - 1 < u.length := by omega
          have hX : (AB.b :: u) ∉ (X_set k : Set (List AB)) := by
            rw [Finset.mem_coe, mem_X_set]
            rintro (h | ⟨t, ht, h⟩)
            · cases h
            · cases h
              omega
          have hEX : (AB.b :: u) ∉ (EX_set k : Set (List AB)) := by
            rw [Finset.mem_coe, mem_EX_set]
            rintro (h | ⟨t, ht, h⟩)
            · cases h
            · cases h
              omega
          have hdrop : (AB.b :: u).dropLast ∉ (EX_set k : Set (List AB)) := by
            rw [hEX_drop]
            omega
          simp [hX, hEX, hdrop]

theorem X_set_isMaximalCode {k : ℕ} (hk : 1 ≤ k) :
    IsMaximalCode (X_set k : Set (List AB)) := by
  have h0 : ([] : List AB) ∉ (X_set k : Set (List AB)) := fun h => X_set_ne_nil h rfl
  have hPfin : (wsSupport (FPS.char (EX_set k : Set (List AB)) : FPS AB ℤ).coeff).Finite :=
    FPS.isPoly_char_of_finite (EX_set k).finite_toSet
  have hQfin : (wsSupport (1 : FPS AB ℤ).coeff).Finite := FPS.isPoly_one
  have heq_fps : (FPS.char (X_set k : Set (List AB)) : FPS AB ℤ) - 1 =
      FPS.char (EX_set k : Set (List AB)) * ((FPS.alpha AB - 1) * 1) := by
    rw [mul_one]
    exact X_set_fps_eq hk
  have heq := congrArg FPS.coeff heq_fps
  exact (reutenauer_converse_char h0 hPfin hQfin heq).2.1

/-- The special `k`-bit block `z = b a^{k - 1} ∈ X_set k`. -/
def zWord (k : ℕ) : List AB :=
  AB.b :: List.replicate (k - 1) AB.a

theorem zWord_length {k : ℕ} (hk : 1 ≤ k) : (zWord k).length = k := by
  simp [zWord]
  omega

theorem zWord_mem_X_set (k : ℕ) : zWord k ∈ X_set k :=
  mem_X_set.mpr (Or.inr ⟨List.replicate (k - 1) AB.a, by simp, rfl⟩)

theorem zWord_ne_a (k : ℕ) : zWord k ≠ [AB.a] := by
  simp [zWord]

/-- Words of length `len` with exactly `bCount` occurrences of `AB.b`. -/
def exactBWords : ℕ → ℕ → List (List AB)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | len + 1, bCount =>
    (exactBWords len bCount).map (AB.a :: ·) ++
      match bCount with
      | 0 => []
      | c + 1 => (exactBWords len c).map (AB.b :: ·)

theorem mem_exactBWords (len bCount : ℕ) (w : List AB) :
    w ∈ exactBWords len bCount ↔ w.length = len ∧ w.count AB.b = bCount := by
  induction len generalizing bCount w with
  | zero =>
    cases bCount with
    | zero =>
      simp only [exactBWords, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
    | succ c =>
      simp only [exactBWords, List.not_mem_nil, false_iff, not_and]
      intro hlen hc
      rw [List.eq_nil_of_length_eq_zero hlen] at hc
      simp at hc
  | succ len ih =>
    cases bCount with
    | zero =>
      simp only [exactBWords, List.append_nil, List.mem_map, ih]
      constructor
      · rintro ⟨u, ⟨hu_len, hu_b⟩, rfl⟩
        simp [hu_len, hu_b]
      · rintro ⟨hlen, hb⟩
        cases w with
        | nil => simp at hlen
        | cons ch u =>
          cases ch
          · exact ⟨u, ⟨by simpa using hlen, by simpa using hb⟩, rfl⟩
          · simp at hb
    | succ c =>
      simp only [exactBWords, List.mem_append, List.mem_map, ih]
      constructor
      · rintro (⟨u, ⟨hu_len, hu_b⟩, rfl⟩ | ⟨u, ⟨hu_len, hu_b⟩, rfl⟩)
        · simp [hu_len, hu_b]
        · simp [hu_len, hu_b]
      · rintro ⟨hlen, hb⟩
        cases w with
        | nil => simp at hlen
        | cons ch u =>
          cases ch
          · left; exact ⟨u, ⟨by simpa using hlen, by simpa using hb⟩, rfl⟩
          · right; exact ⟨u, ⟨by simpa using hlen, by simpa [List.count_cons] using hb⟩, rfl⟩

theorem exactBWords_nodup (len bCount : ℕ) : (exactBWords len bCount).Nodup := by
  induction len generalizing bCount with
  | zero =>
    cases bCount <;> simp [exactBWords]
  | succ len ih =>
    cases bCount with
    | zero =>
      simpa [exactBWords] using (ih 0).map (fun _ _ h => (List.cons.inj h).2)
    | succ c =>
      rw [exactBWords, List.nodup_append]
      refine ⟨(ih (c + 1)).map (fun _ _ h => (List.cons.inj h).2),
        (ih c).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      intro x hx₁ y hy₂ hxy
      simp only [List.mem_map] at hx₁ hy₂
      rcases hx₁ with ⟨u, _, rfl⟩
      rcases hy₂ with ⟨v, _, rfl⟩
      cases hxy

theorem exactBWords_length (len bCount : ℕ) :
    (exactBWords len bCount).length = Nat.choose len bCount := by
  induction len generalizing bCount with
  | zero =>
    cases bCount <;> simp [exactBWords]
  | succ len ih =>
    cases bCount with
    | zero =>
      simp [exactBWords, ih 0]
    | succ c =>
      simp only [exactBWords, List.length_append, List.length_map, ih, Nat.choose_succ_succ]
      ring

/-- Pool of `2 * r`-bit words starting and ending with `AB.b` and containing `r` occurrences of `AB.b`. -/
def tokenPool (r : ℕ) : List (List AB) :=
  (exactBWords (2 * r - 2) (r - 2)).map (fun w => AB.b :: (w ++ [AB.b]))

theorem tokenPool_nodup (r : ℕ) : (tokenPool r).Nodup := by
  refine (exactBWords_nodup (2 * r - 2) (r - 2)).map ?_
  intro u v h
  simp only [List.cons.injEq, List.append_cancel_right_eq, true_and] at h
  exact h

theorem tokenPool_length (r : ℕ) :
    (tokenPool r).length = Nat.choose (2 * r - 2) (r - 2) := by
  simp [tokenPool, exactBWords_length]

theorem tokenPool_mem_spec {r : ℕ} (hr : 1 ≤ r) {t : List AB} (ht : t ∈ tokenPool r) :
    t ∈ X_set (2 * r) ∧ t ≠ zWord (2 * r) ∧ t ≠ [AB.a] := by
  simp only [tokenPool, List.mem_map, mem_exactBWords] at ht
  rcases ht with ⟨w, ⟨hw_len, _⟩, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · apply mem_X_set.mpr
    right
    refine ⟨w ++ [AB.b], ?_, rfl⟩
    simp [hw_len]
    omega
  · intro heq
    have hlast : (AB.b :: (w ++ [AB.b])).getLast? = some AB.b := by
      rw [List.getLast?_cons_of_ne_nil (by simp)]
      simp
    have hzlast : (zWord (2 * r)).getLast? = some AB.a := by
      have hpos : 0 < 2 * r - 1 := by omega
      have hne : List.replicate (2 * r - 1) AB.a ≠ [] := by
        simp [Nat.ne_of_gt hpos]
      rw [zWord, List.getLast?_cons_of_ne_nil hne]
      rw [List.getLast?_eq_getLast_of_ne_nil hne]
      simp [List.getLast_replicate]
    rw [heq, hzlast] at hlast
    cases hlast
  · intro heq
    cases heq

theorem tokenPool_length_eq {r : ℕ} (hr : 1 ≤ r) {t : List AB} (ht : t ∈ tokenPool r) :
    t.length = 2 * r := by
  simp only [tokenPool, List.mem_map, mem_exactBWords] at ht
  rcases ht with ⟨w, ⟨hw_len, _⟩, rfl⟩
  simp [hw_len]
  omega

/-! ## Section 3: Baseline Code `G` and Input Dictionary `D(G)` -/

/-- Canonical parser into blocks of `X_set k` (for `1 ≤ k`). -/
def parseX (k : ℕ) : List AB → List (List AB)
  | [] => []
  | AB.a :: rest => [AB.a] :: parseX k rest
  | AB.b :: rest => (AB.b :: rest.take (k - 1)) :: parseX k (rest.drop (k - 1))
termination_by w => w.length

@[simp]
theorem parseX_nil (k : ℕ) : parseX k [] = [] := by
  simp [parseX]

theorem parseX_cons_a (k : ℕ) (rest : List AB) :
    parseX k (AB.a :: rest) = [AB.a] :: parseX k rest := by
  simp [parseX]

theorem parseX_append_of_mem {k : ℕ} {x rest : List AB} (hx : x ∈ X_set k) :
    parseX k (x ++ rest) = x :: parseX k rest := by
  rcases mem_X_set.mp hx with rfl | ⟨u, hu, rfl⟩
  · simp [parseX]
  · simp [parseX, hu]

@[simp]
theorem parseX_of_mem {k : ℕ} {x : List AB} (hx : x ∈ X_set k) :
    parseX k x = [x] := by
  simpa using parseX_append_of_mem (rest := []) hx

theorem parseX_replicate_a_append (k j : ℕ) (rest : List AB) :
    parseX k (List.replicate j AB.a ++ rest) = List.replicate j [AB.a] ++ parseX k rest := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, parseX_cons_a, ih, List.replicate_succ,
      List.cons_append]

@[simp]
theorem parseX_replicate_a (k j : ℕ) :
    parseX k (List.replicate j AB.a) = List.replicate j [AB.a] := by
  simpa using parseX_replicate_a_append k j []

theorem parseX_flatten (k : ℕ) (w : List AB) : (parseX k w).flatten = w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    cases w with
    | nil => simp
    | cons c rest =>
      cases c
      · rw [parseX_cons_a, List.flatten_cons, ih rest.length (by simp) rest rfl]
        simp
      · rw [parseX, List.flatten_cons, ih (rest.drop (k - 1)).length (by simp) _ rfl]
        simp

theorem parseX_eq_nil_iff (k : ℕ) {w : List AB} : parseX k w = [] ↔ w = [] := by
  constructor
  · intro h
    have hf := congrArg List.flatten h
    rw [parseX_flatten] at hf
    simpa using hf
  · rintro rfl
    simp

theorem parseX_flatten_of_mem {k : ℕ} {bs : List (List AB)} (hbs : ∀ b ∈ bs, b ∈ X_set k) :
    parseX k bs.flatten = bs := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatten_cons, parseX_append_of_mem (hbs b (by simp)),
      ih (fun x hx => hbs x (by simp [hx]))]

theorem parseX_flatten_append_of_mem {k : ℕ} {bs : List (List AB)}
    (hbs : ∀ b ∈ bs, b ∈ X_set k) (rest : List AB) :
    parseX k (bs.flatten ++ rest) = bs ++ parseX k rest := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatten_cons, List.append_assoc, parseX_append_of_mem (hbs b (by simp)),
      ih (fun x hx => hbs x (by simp [hx]))]
    simp

theorem parseX_append_of_blocks {k : ℕ} {u v : List AB}
    (hu : ∀ b ∈ parseX k u, b ∈ X_set k) :
    parseX k (u ++ v) = parseX k u ++ parseX k v := by
  conv_lhs => rw [← parseX_flatten k u]
  exact parseX_flatten_append_of_mem hu v

/-- The separator word `h = a^p z`. -/
def hWord (P : BinaryParams) : List AB :=
  List.replicate P.p AB.a ++ zWord (2 * P.r)

theorem parseX_hWord_append (P : BinaryParams) (rest : List AB) :
    parseX (2 * P.r) (hWord P ++ rest) =
      List.replicate P.p [AB.a] ++ [zWord (2 * P.r)] ++ parseX (2 * P.r) rest := by
  rw [hWord, List.append_assoc, parseX_replicate_a_append,
    parseX_append_of_mem (zWord_mem_X_set (2 * P.r))]
  simp [List.append_assoc]

theorem hWord_length (P : BinaryParams) : (hWord P).length = P.p + 2 * P.r := by
  have hr : 1 ≤ 2 * P.r := by have := P.hr; omega
  simp [hWord, zWord_length hr]

def b0Word (P : BinaryParams) : (List AB × ℕ) × Bool → List AB
  | ((x, j), false) => x ++ List.replicate j AB.a
  | ((x, j), true) => x ++ List.replicate j AB.a ++ zWord (2 * P.r)

private theorem b0Word_parseX (P : BinaryParams) {x : List AB} (hx : x ∈ X_set (2 * P.r))
    (j : ℕ) (b : Bool) :
    parseX (2 * P.r) (b0Word P ((x, j), b)) =
      if b then [x] ++ List.replicate j [AB.a] ++ [zWord (2 * P.r)]
      else [x] ++ List.replicate j [AB.a] := by
  cases b with
  | false =>
    simp [b0Word, parseX_append_of_mem hx]
  | true =>
    simp [b0Word, List.append_assoc, parseX_append_of_mem hx, parseX_replicate_a_append,
      parseX_of_mem (zWord_mem_X_set (2 * P.r))]

private theorem b0Word_inj (P : BinaryParams) :
    Set.InjOn (b0Word P)
      ((((X_set (2 * P.r)).erase [AB.a] ×ˢ Finset.range P.p) ×ˢ ({false, true} : Finset Bool) :
        Finset ((List AB × ℕ) × Bool)) : Set ((List AB × ℕ) × Bool)) := by
  rintro ⟨⟨x₁, j₁⟩, b₁⟩ h₁ ⟨⟨x₂, j₂⟩, b₂⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_erase,
    Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  have hx₁ : x₁ ∈ X_set (2 * P.r) := h₁.1.1.2
  have hx₂ : x₂ ∈ X_set (2 * P.r) := h₂.1.1.2
  have hpx := congrArg (parseX (2 * P.r)) heq
  rw [b0Word_parseX P hx₁ j₁ b₁, b0Word_parseX P hx₂ j₂ b₂] at hpx
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpx
  · have hcons := List.cons.inj hpx
    have hj : j₁ = j₂ := by
      have hlen := congrArg List.length hcons.2
      simpa using hlen
    rw [hcons.1, hj]
  · exfalso
    have hcons := List.cons.inj hpx
    change x₁ = x₂ ∧ List.replicate j₁ [AB.a] = List.replicate j₂ [AB.a] ++ [zWord (2 * P.r)] at hcons
    cases j₁ with
    | zero =>
      have hlen := congrArg List.length hcons.2
      simp at hlen
    | succ j₁' =>
      have hlast := congrArg List.getLast? hcons.2
      have hl : (List.replicate (j₁' + 1) [AB.a]).getLast? = some [AB.a] := by
        simp [List.getLast?_eq_getLast_of_ne_nil, List.getLast_replicate]
      have hr : (List.replicate j₂ [AB.a] ++ [zWord (2 * P.r)]).getLast? =
          some (zWord (2 * P.r)) := by
        simp
      rw [hl, hr] at hlast
      have hza := (Option.some.inj hlast).symm
      exact zWord_ne_a (2 * P.r) hza
  · exfalso
    have hcons := List.cons.inj hpx
    change x₁ = x₂ ∧ List.replicate j₁ [AB.a] ++ [zWord (2 * P.r)] = List.replicate j₂ [AB.a] at hcons
    cases j₂ with
    | zero =>
      have hlen := congrArg List.length hcons.2
      simp at hlen
    | succ j₂' =>
      have hlast := congrArg List.getLast? hcons.2
      have hl : (List.replicate j₁ [AB.a] ++ [zWord (2 * P.r)]).getLast? =
          some (zWord (2 * P.r)) := by
        simp
      have hr : (List.replicate (j₂' + 1) [AB.a]).getLast? = some [AB.a] := by
        simp [List.getLast?_eq_getLast_of_ne_nil, List.getLast_replicate]
      rw [hl, hr] at hlast
      have hza := Option.some.inj hlast
      exact zWord_ne_a (2 * P.r) hza
  · have hcons := List.cons.inj hpx
    have hj : j₁ = j₂ := by
      have hlen := congrArg List.length hcons.2
      simpa using hlen
    rw [hcons.1, hj]

/-- The `X \ {a}`-initial part of `B₀`: words `x a^j` and `x a^j z` for `x ∈ X \ {a}`, `j < p`. -/
def B0_xWords (P : BinaryParams) : Finset (List AB) :=
  (((X_set (2 * P.r)).erase [AB.a] ×ˢ Finset.range P.p) ×ˢ ({false, true} : Finset Bool)).image
    (b0Word P)

/-- The intermediate block-code `B₀ = a^p(1+z) + (X - a)[p]_a(1+z) - z`. -/
def B0_set (P : BinaryParams) : Finset (List AB) :=
  (insert (List.replicate P.p AB.a) (insert (hWord P) (B0_xWords P))).erase (zWord (2 * P.r))

/-- The baseline finite maximal code `G = B₀ + h B₀ - h = (B₀ \ {h}) ∪ h B₀`. -/
def G_set (P : BinaryParams) : Finset (List AB) :=
  (B0_set P).erase (hWord P) ∪ (B0_set P).image (hWord P ++ ·)

theorem mem_B0_xWords {P : BinaryParams} {w : List AB} :
    w ∈ B0_xWords P ↔
      ∃ x ∈ (X_set (2 * P.r)).erase [AB.a], ∃ j < P.p,
        w = x ++ List.replicate j AB.a ∨ w = x ++ List.replicate j AB.a ++ zWord (2 * P.r) := by
  simp only [B0_xWords, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨⟨x, j⟩, b⟩, ⟨⟨hx, hj⟩, hb⟩, rfl⟩
    refine ⟨x, hx, j, hj, ?_⟩
    rcases hb with rfl | rfl <;> simp [b0Word]
  · rintro ⟨x, hx, j, hj, rfl | rfl⟩
    · exact ⟨((x, j), false), ⟨⟨hx, hj⟩, Or.inl rfl⟩, rfl⟩
    · exact ⟨((x, j), true), ⟨⟨hx, hj⟩, Or.inr rfl⟩, rfl⟩

theorem B0_xWords_head_b {P : BinaryParams} {w : List AB} (hw : w ∈ B0_xWords P) :
    ∃ u : List AB, w = AB.b :: u := by
  rcases mem_B0_xWords.mp hw with ⟨x, hx, j, _, rfl | rfl⟩
  · rcases Finset.mem_erase.mp hx with ⟨hne, hxX⟩
    rcases mem_X_set.mp hxX with rfl | ⟨u, _, rfl⟩
    · exact absurd rfl hne
    · exact ⟨u ++ List.replicate j AB.a, rfl⟩
  · rcases Finset.mem_erase.mp hx with ⟨hne, hxX⟩
    rcases mem_X_set.mp hxX with rfl | ⟨u, _, rfl⟩
    · exact absurd rfl hne
    · exact ⟨u ++ List.replicate j AB.a ++ zWord (2 * P.r), by simp⟩

theorem B0_xWords_card (P : BinaryParams) :
    (B0_xWords P).card = 2 * P.p * 2 ^ (2 * P.r - 1) := by
  rw [B0_xWords, Finset.card_image_of_injOn (b0Word_inj P)]
  rw [Finset.card_product, Finset.card_product]
  have ha : [AB.a] ∈ X_set (2 * P.r) := mem_X_set.mpr (Or.inl rfl)
  rw [Finset.card_erase_of_mem ha, X_set_card, Finset.card_range]
  have hbool : ({false, true} : Finset Bool).card = 2 := by decide
  rw [hbool]
  simp only [Nat.add_sub_cancel]
  ring

theorem zWord_mem_B0_xWords (P : BinaryParams) : zWord (2 * P.r) ∈ B0_xWords P := by
  apply mem_B0_xWords.mpr
  refine ⟨zWord (2 * P.r), Finset.mem_erase.mpr ⟨zWord_ne_a _, zWord_mem_X_set _⟩, 0,
    by have := P.p_ge_29; omega, Or.inl (by simp)⟩

theorem replicate_p_not_mem_B0_xWords (P : BinaryParams) :
    List.replicate P.p AB.a ∉ B0_xWords P := by
  intro h
  obtain ⟨u, hu⟩ := B0_xWords_head_b h
  have hp : 0 < P.p := by have := P.p_ge_29; omega
  rcases Nat.exists_eq_succ_of_ne_zero hp.ne' with ⟨m, hm⟩
  rw [hm, List.replicate_succ] at hu
  cases hu

theorem hWord_not_mem_B0_xWords (P : BinaryParams) : hWord P ∉ B0_xWords P := by
  intro h
  obtain ⟨u, hu⟩ := B0_xWords_head_b h
  have hp : 0 < P.p := by have := P.p_ge_29; omega
  rcases Nat.exists_eq_succ_of_ne_zero hp.ne' with ⟨m, hm⟩
  rw [hWord, hm, List.replicate_succ, List.cons_append] at hu
  cases hu

theorem replicate_p_ne_hWord (P : BinaryParams) : List.replicate P.p AB.a ≠ hWord P := by
  intro h
  have hlen := congrArg List.length h
  have hr : 1 ≤ 2 * P.r := by have := P.hr; omega
  rw [List.length_replicate, hWord_length] at hlen
  omega

theorem replicate_p_ne_zWord (P : BinaryParams) : List.replicate P.p AB.a ≠ zWord (2 * P.r) := by
  intro h
  have hp : 0 < P.p := by have := P.p_ge_29; omega
  rcases Nat.exists_eq_succ_of_ne_zero hp.ne' with ⟨m, hm⟩
  rw [hm, List.replicate_succ, zWord] at h
  cases h

theorem hWord_ne_zWord (P : BinaryParams) : hWord P ≠ zWord (2 * P.r) := by
  intro h
  have hp : 0 < P.p := by have := P.p_ge_29; omega
  rcases Nat.exists_eq_succ_of_ne_zero hp.ne' with ⟨m, hm⟩
  rw [hWord, hm, List.replicate_succ, List.cons_append, zWord] at h
  cases h

theorem B0_set_card (P : BinaryParams) :
    (B0_set P).card = 2 * P.p * 2 ^ (2 * P.r - 1) + 1 := by
  have hz_mem : zWord (2 * P.r) ∈
      insert (List.replicate P.p AB.a) (insert (hWord P) (B0_xWords P)) := by
    simp [zWord_mem_B0_xWords]
  rw [B0_set, Finset.card_erase_of_mem hz_mem]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
  · rw [B0_xWords_card]
    omega
  · exact hWord_not_mem_B0_xWords P
  · simp [replicate_p_ne_hWord P, replicate_p_not_mem_B0_xWords P]

theorem mem_B0_set {P : BinaryParams} {w : List AB} :
    w ∈ B0_set P ↔
      w = List.replicate P.p AB.a ∨ w = hWord P ∨
        (w ∈ B0_xWords P ∧ w ≠ zWord (2 * P.r)) := by
  simp only [B0_set, Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨hne, rfl | rfl | hw⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hw, hne⟩)
  · rintro (rfl | rfl | ⟨hw, hne⟩)
    · exact ⟨replicate_p_ne_zWord P, Or.inl rfl⟩
    · exact ⟨hWord_ne_zWord P, Or.inr (Or.inl rfl)⟩
    · exact ⟨hne, Or.inr (Or.inr hw)⟩

theorem B0_set_ne_nil {P : BinaryParams} {w : List AB} (hw : w ∈ B0_set P) : w ≠ [] := by
  rcases mem_B0_set.mp hw with rfl | rfl | ⟨hx, _⟩
  · have hp : 0 < P.p := by have := P.p_ge_29; omega
    simp [Nat.ne_of_gt hp]
  · have hp : 0 < P.p := by have := P.p_ge_29; omega
    simp [hWord, Nat.ne_of_gt hp]
  · obtain ⟨u, rfl⟩ := B0_xWords_head_b hx
    simp

theorem hWord_mem_B0_set (P : BinaryParams) : hWord P ∈ B0_set P :=
  mem_B0_set.mpr (Or.inr (Or.inl rfl))

theorem hWord_append_not_mem_B0_set (P : BinaryParams) {w : List AB} (hw : w ∈ B0_set P) :
    hWord P ++ w ∉ B0_set P := by
  intro hmem
  have hne : w ≠ [] := B0_set_ne_nil hw
  have hlen_gt : (hWord P).length < (hWord P ++ w).length := by
    simp [List.length_pos_iff.mpr hne]
  rcases mem_B0_set.mp hmem with heq | heq | ⟨hx, _⟩
  · have h1 := congrArg List.length heq
    rw [List.length_append, hWord_length, List.length_replicate] at h1
    have hr : 1 ≤ 2 * P.r := by have := P.hr; omega
    omega
  · rw [heq] at hlen_gt
    omega
  · obtain ⟨u, hu⟩ := B0_xWords_head_b hx
    have hp : 0 < P.p := by have := P.p_ge_29; omega
    rcases Nat.exists_eq_succ_of_ne_zero hp.ne' with ⟨m, hm⟩
    rw [hWord, hm, List.replicate_succ, List.cons_append, List.cons_append] at hu
    cases hu

theorem G_set_disjoint (P : BinaryParams) :
    Disjoint ((B0_set P).erase (hWord P)) ((B0_set P).image (hWord P ++ ·)) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  simp only [Finset.mem_erase, Finset.mem_image] at hu₁ hu₂
  rcases hu₂ with ⟨w, hw, rfl⟩
  exact hWord_append_not_mem_B0_set P hw hu₁.2

theorem G_set_card (P : BinaryParams) :
    (G_set P).card = 4 * P.p * 2 ^ (2 * P.r - 1) + 1 := by
  rw [G_set, Finset.card_union_of_disjoint (G_set_disjoint P)]
  rw [Finset.card_erase_of_mem (hWord_mem_B0_set P)]
  rw [Finset.card_image_of_injective _ (fun _ _ h => List.append_cancel_left h)]
  rw [B0_set_card]
  set t := 2 ^ (2 * P.r - 1)
  have h4 : 4 * P.p * t = 2 * (2 * P.p * t) := by ring
  omega

theorem G_set_ne_nil {P : BinaryParams} {w : List AB} (hw : w ∈ G_set P) : w ≠ [] := by
  rw [G_set, Finset.mem_union] at hw
  rcases hw with hw | hw
  · exact B0_set_ne_nil (Finset.mem_erase.mp hw).2
  · simp only [Finset.mem_image] at hw
    rcases hw with ⟨u, hu, rfl⟩
    simp [B0_set_ne_nil hu]

private theorem char_image_eq_sum_single {α : Type*} (s : Finset α) (f : α → List AB)
    (hf : Set.InjOn f (s : Set α)) :
    (FPS.char ((s.image f : Finset (List AB)) : Set (List AB)) : FPS AB ℤ) =
      ∑ a ∈ s, FPS.single (f a) 1 := by
  ext w
  rw [ReutenauerFactorization.sum_coeff]
  classical
  rw [FPS.char_coeff]
  by_cases hw : w ∈ (s.image f : Finset (List AB))
  · have hw_coe : w ∈ ((s.image f : Finset (List AB)) : Set (List AB)) := hw
    rw [ite_eq_left hw_coe]
    simp only [Finset.mem_image] at hw
    rcases hw with ⟨a, ha, rfl⟩
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hne
      have hne' : f a ≠ f b := fun heq => hne (hf hb ha heq.symm)
      simp [hne']
    · intro hna; exact absurd ha hna
  · have hw_coe : w ∉ ((s.image f : Finset (List AB)) : Set (List AB)) := hw
    rw [ite_eq_right hw_coe]
    rw [Finset.sum_eq_zero]
    intro a ha
    have hne : w ≠ f a := fun heq => hw (Finset.mem_image.mpr ⟨a, ha, heq.symm⟩)
    simp [hne]

private theorem B0_xWords_fps_eq (P : BinaryParams) :
    (FPS.char (B0_xWords P : Set (List AB)) : FPS AB ℤ) =
      FPS.char (((X_set (2 * P.r)).erase [AB.a] : Finset (List AB)) : Set (List AB)) *
        (∑ j ∈ Finset.range P.p, FPS.single (List.replicate j AB.a) 1) *
        (1 + FPS.single (zWord (2 * P.r)) 1) := by
  have h1 : (FPS.char (B0_xWords P : Set (List AB)) : FPS AB ℤ) =
      ∑ p ∈ ((X_set (2 * P.r)).erase [AB.a] ×ˢ Finset.range P.p) ×ˢ ({false, true} : Finset Bool),
        FPS.single (b0Word P p) 1 := by
    rw [B0_xWords]
    exact char_image_eq_sum_single _ _ (b0Word_inj P)
  rw [h1]
  have hX' : (FPS.char (((X_set (2 * P.r)).erase [AB.a] : Finset (List AB)) : Set (List AB)) :
      FPS AB ℤ) = ∑ x ∈ (X_set (2 * P.r)).erase [AB.a], FPS.single x 1 := by
    have heq := char_image_eq_sum_single ((X_set (2 * P.r)).erase [AB.a]) id
      (fun _ _ _ _ h => h)
    simpa using heq
  rw [hX', Finset.sum_mul, Finset.sum_mul]
  rw [Finset.sum_product_right]
  have hbool : ∀ (g : Bool → FPS AB ℤ), (∑ b ∈ ({false, true} : Finset Bool), g b) =
      g false + g true := by
    intro g
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  simp_rw [hbool, Finset.sum_product]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, mul_add, mul_one, Finset.sum_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [b0Word, FPS.single_mul_single]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [b0Word, FPS.single_mul_single, List.append_assoc]

private theorem sub_a_mul_pa (p : ℕ) :
    (FPS.single [AB.a] (1 : ℤ) - 1 : FPS AB ℤ) *
        (∑ j ∈ Finset.range p, FPS.single (List.replicate j AB.a) 1) =
      FPS.single (List.replicate p AB.a) 1 - 1 := by
  rw [Finset.mul_sum]
  have hstep : ∀ j : ℕ,
      (FPS.single [AB.a] (1 : ℤ) - 1) * FPS.single (List.replicate j AB.a) 1 =
        FPS.single (List.replicate (j + 1) AB.a) 1 - FPS.single (List.replicate j AB.a) 1 := by
    intro j
    rw [sub_mul, one_mul, FPS.single_mul_single, mul_one]
    have heq : [AB.a] ++ List.replicate j AB.a = List.replicate (j + 1) AB.a := by
      simp [List.replicate_succ]
    rw [heq]
  simp_rw [hstep]
  rw [Finset.sum_range_sub (fun j => (FPS.single (List.replicate j AB.a) (1 : ℤ) : FPS AB ℤ)) p]
  simp

theorem B0_set_fps_eq (P : BinaryParams) :
    (FPS.char (B0_set P : Set (List AB)) : FPS AB ℤ) =
      1 + (FPS.char (X_set (2 * P.r) : Set (List AB)) - 1) *
        (∑ j ∈ Finset.range P.p, FPS.single (List.replicate j AB.a) 1) *
        (1 + FPS.single (zWord (2 * P.r)) 1) := by
  set k := 2 * P.r
  set pa : FPS AB ℤ := ∑ j ∈ Finset.range P.p, FPS.single (List.replicate j AB.a) 1
  have hXsplit : (FPS.char (X_set k : Set (List AB)) : FPS AB ℤ) - 1 =
      FPS.char (((X_set k).erase [AB.a] : Finset (List AB)) : Set (List AB)) +
        (FPS.single [AB.a] 1 - 1) := by
    ext w
    have ha : ([AB.a] : List AB) ∈ X_set k := mem_X_set.mpr (Or.inl rfl)
    classical
    simp only [ReutenauerFactorization.sub_coeff, ReutenauerFactorization.add_coeff,
      FPS.char_coeff, Finset.mem_coe, Finset.mem_erase, ne_eq,
      ReutenauerFactorization.one_coeff, FPS.single_coeff]
    by_cases hwa : w = [AB.a]
    · subst hwa; simp [ha]
    · by_cases hw0 : w = []
      · subst hw0
        have hX0 : ([] : List AB) ∉ X_set k := fun h => X_set_ne_nil h rfl
        simp [hX0, hwa]
      · simp [hwa, hw0]
  rw [hXsplit, add_mul, add_mul]
  have hB0x : FPS.char (((X_set k).erase [AB.a] : Finset (List AB)) : Set (List AB)) * pa *
      (1 + FPS.single (zWord k) 1) = FPS.char (B0_xWords P : Set (List AB)) :=
    (B0_xWords_fps_eq P).symm
  rw [hB0x, sub_a_mul_pa P.p]
  have hterm : (FPS.single (List.replicate P.p AB.a) (1 : ℤ) - 1) *
      (1 + FPS.single (zWord k) 1) =
      FPS.single (List.replicate P.p AB.a) 1 + FPS.single (hWord P) 1 - 1 -
        FPS.single (zWord k) 1 := by
    rw [sub_mul, mul_add, mul_one, one_mul, FPS.single_mul_single, mul_one, hWord]
    dsimp [k]
    noncomm_ring
  rw [hterm]
  ext w
  simp only [ReutenauerFactorization.add_coeff, ReutenauerFactorization.sub_coeff]
  classical
  have hz : zWord k ∈ B0_xWords P := zWord_mem_B0_xWords P
  have ha_not : List.replicate P.p AB.a ∉ B0_xWords P := replicate_p_not_mem_B0_xWords P
  have hh_not : hWord P ∉ B0_xWords P := hWord_not_mem_B0_xWords P
  have hne1 : List.replicate P.p AB.a ≠ hWord P := replicate_p_ne_hWord P
  have hne2 : List.replicate P.p AB.a ≠ zWord k := replicate_p_ne_zWord P
  have hne3 : hWord P ≠ zWord k := hWord_ne_zWord P
  by_cases hw_a : w = List.replicate P.p AB.a
  · subst hw_a
    have hmem : List.replicate P.p AB.a ∈ B0_set P := mem_B0_set.mpr (Or.inl rfl)
    simp [hmem, ha_not, hne1, hne2]
  · by_cases hw_h : w = hWord P
    · subst hw_h
      have hmem : hWord P ∈ B0_set P := hWord_mem_B0_set P
      simp [hmem, hh_not, hne1.symm, hne3]
    · by_cases hw_z : w = zWord k
      · subst hw_z
        have hnot : zWord k ∉ B0_set P := by
          intro h
          rcases mem_B0_set.mp h with h1 | h1 | ⟨_, h1⟩
          · exact hne2 h1.symm
          · exact hne3 h1.symm
          · exact h1 rfl
        simp [hnot, hz, hw_a, hw_h]
      · by_cases hw_x : w ∈ B0_xWords P
        · have hmem : w ∈ B0_set P := mem_B0_set.mpr (Or.inr (Or.inr ⟨hw_x, hw_z⟩))
          simp [hmem, hw_x, hw_a, hw_h, hw_z]
        · have hnot : w ∉ B0_set P := by
            intro h
            rcases mem_B0_set.mp h with h1 | h1 | ⟨h1, _⟩
            · exact hw_a h1
            · exact hw_h h1
            · exact hw_x h1
          simp [hnot, hw_x, hw_a, hw_h, hw_z]

theorem G_set_fps_eq (P : BinaryParams) :
    (FPS.char (G_set P : Set (List AB)) : FPS AB ℤ) - 1 =
      ((1 + FPS.single (hWord P) 1) * FPS.char (EX_set (2 * P.r) : Set (List AB))) *
        ((FPS.alpha AB - 1) *
          ((∑ j ∈ Finset.range P.p, FPS.single (List.replicate j AB.a) 1) *
            (1 + FPS.single (zWord (2 * P.r)) 1))) := by
  set k := 2 * P.r
  set pa : FPS AB ℤ := ∑ j ∈ Finset.range P.p, FPS.single (List.replicate j AB.a) 1
  have hr : 1 ≤ k := by have := P.hr; omega
  have hX := X_set_fps_eq hr
  have hB0 := B0_set_fps_eq P
  have hG_char : (FPS.char (G_set P : Set (List AB)) : FPS AB ℤ) =
      FPS.char (B0_set P : Set (List AB)) - FPS.single (hWord P) 1 +
        FPS.single (hWord P) 1 * FPS.char (B0_set P : Set (List AB)) := by
    have himg : (FPS.char (((B0_set P).image (hWord P ++ ·) : Finset (List AB)) : Set (List AB)) :
        FPS AB ℤ) = FPS.single (hWord P) 1 * FPS.char (B0_set P : Set (List AB)) := by
      ext w
      rw [FPS.single_mul_coeff]
      classical
      rw [FPS.char_coeff]
      by_cases hpre : hWord P <+: w
      · rw [ite_eq_left hpre]
        rcases hpre with ⟨s, rfl⟩
        simp only [List.drop_left, Finset.mem_coe, Finset.mem_image, List.append_cancel_left_eq,
          exists_eq_right, one_mul]
        rw [FPS.char_coeff]
        congr 1
      · rw [ite_eq_right hpre]
        rw [ite_eq_right]
        intro hmem
        simp only [Finset.mem_coe, Finset.mem_image] at hmem
        rcases hmem with ⟨u, _, rfl⟩
        exact hpre (List.prefix_append _ _)
    ext w
    rw [ReutenauerFactorization.add_coeff, ReutenauerFactorization.sub_coeff]
    have himg_w := congrArg (fun F : FPS AB ℤ => F.coeff w) himg
    classical
    simp only [FPS.char_coeff, Finset.mem_coe] at himg_w ⊢
    rw [← himg_w]
    have hdisj := G_set_disjoint P
    have hh_mem : hWord P ∈ B0_set P := hWord_mem_B0_set P
    by_cases hw1 : w ∈ (B0_set P).erase (hWord P)
    · have hw2 : w ∉ (B0_set P).image (hWord P ++ ·) :=
        Finset.disjoint_left.mp hdisj hw1
      have hwB : w ∈ B0_set P := (Finset.mem_erase.mp hw1).2
      have hne : w ≠ hWord P := (Finset.mem_erase.mp hw1).1
      have hwG : w ∈ G_set P := Finset.mem_union_left _ hw1
      simp [hwG, hw2, hwB, hne]
    · by_cases hw2 : w ∈ (B0_set P).image (hWord P ++ ·)
      · have hwB : w ∉ B0_set P := by
          simp only [Finset.mem_image] at hw2
          rcases hw2 with ⟨u, hu, rfl⟩
          exact hWord_append_not_mem_B0_set P hu
        have hne : w ≠ hWord P := by
          intro heq
          rw [heq] at hwB
          exact hwB hh_mem
        have hwG : w ∈ G_set P := Finset.mem_union_right _ hw2
        simp [hwG, hw2, hwB, hne]
      · have hwG : w ∉ G_set P := by
          rw [G_set, Finset.mem_union]
          rintro (h | h) <;> contradiction
        by_cases hwh : w = hWord P
        · subst hwh
          simp [hwG, hw2, hh_mem]
        · have hwB : w ∉ B0_set P := by
            intro hb
            exact hw1 (Finset.mem_erase.mpr ⟨hwh, hb⟩)
          simp [hwG, hw2, hwB, hwh]
  rw [hG_char, hB0]
  calc
    1 + (FPS.char (X_set k : Set (List AB)) - 1) * pa * (1 + FPS.single (zWord k) 1) -
        FPS.single (hWord P) 1 +
        FPS.single (hWord P) 1 *
          (1 + (FPS.char (X_set k : Set (List AB)) - 1) * pa * (1 + FPS.single (zWord k) 1)) - 1
      = (1 + FPS.single (hWord P) 1) *
          ((FPS.char (X_set k : Set (List AB)) - 1) * pa * (1 + FPS.single (zWord k) 1)) := by
        noncomm_ring
    _ = (1 + FPS.single (hWord P) 1) *
          ((FPS.char (EX_set k : Set (List AB)) * (FPS.alpha AB - 1)) * pa *
            (1 + FPS.single (zWord k) 1)) := by
        rw [hX]
    _ = ((1 + FPS.single (hWord P) 1) * FPS.char (EX_set k : Set (List AB))) *
          ((FPS.alpha AB - 1) * (pa * (1 + FPS.single (zWord k) 1))) := by
        simp only [mul_assoc]

theorem G_set_isMaximalCode (P : BinaryParams) :
    IsMaximalCode (G_set P : Set (List AB)) := by
  have h0 : ([] : List AB) ∉ (G_set P : Set (List AB)) := fun h => G_set_ne_nil h rfl
  let P_fps : FPS AB ℤ :=
    (1 + FPS.single (hWord P) 1) * FPS.char (EX_set (2 * P.r) : Set (List AB))
  let Q_fps : FPS AB ℤ :=
    (∑ j ∈ Finset.range P.p, FPS.single (List.replicate j AB.a) 1) *
      (1 + FPS.single (zWord (2 * P.r)) 1)
  have hPfin : (wsSupport P_fps.coeff).Finite :=
    (FPS.isPoly_one.add (FPS.isPoly_single _ _)).mul
      (FPS.isPoly_char_of_finite (EX_set (2 * P.r)).finite_toSet)
  have hQfin : (wsSupport Q_fps.coeff).Finite :=
    (FPS.isPoly_sum _ fun _ _ => FPS.isPoly_single _ _).mul
      (FPS.isPoly_one.add (FPS.isPoly_single _ _))
  have heq := congrArg FPS.coeff (G_set_fps_eq P)
  exact (reutenauer_converse_char h0 hPfin hQfin heq).2.1

theorem G_set_isCode (P : BinaryParams) :
    IsCode (G_set P : Set (List AB)) :=
  (G_set_isMaximalCode P).isCode

/-! ### Token Assignment and Input Dictionary `D_bin` -/

/-- Injective, disjoint assignment of vertex tokens `d : Fin n → tokenPool P.r` and
edge tokens `e : Fin m → tokenPool P.r`. -/
structure TokenAssignment (P : BinaryParams) (n m : ℕ) where
  d : Fin n → List AB
  e : Fin m → List AB
  hd_pool : ∀ v, d v ∈ tokenPool P.r
  he_pool : ∀ i, e i ∈ tokenPool P.r
  hd_inj : Function.Injective d
  he_inj : Function.Injective e
  hde_disj : ∀ v i, d v ≠ e i

/-- Construct a `TokenAssignment P n m` whenever `n + m ≤ (tokenPool P.r).length`. -/
def chooseTokenAssignment (P : BinaryParams) (n m : ℕ)
    (hnm : n + m ≤ (tokenPool P.r).length) : TokenAssignment P n m where
  d v := (tokenPool P.r)[v.val]'(by omega)
  e i := (tokenPool P.r)[n + i.val]'(by omega)
  hd_pool v := List.getElem_mem (by omega)
  he_pool i := List.getElem_mem (by omega)
  hd_inj v₁ v₂ h := by
    have hnodup := tokenPool_nodup P.r
    rw [List.nodup_iff_injective_getElem] at hnodup
    have heq := Fin.mk.inj (hnodup (a₁ := ⟨v₁.val, by omega⟩) (a₂ := ⟨v₂.val, by omega⟩) h)
    exact Fin.ext heq
  he_inj i₁ i₂ h := by
    have hnodup := tokenPool_nodup P.r
    rw [List.nodup_iff_injective_getElem] at hnodup
    have heq := Fin.mk.inj (hnodup (a₁ := ⟨n + i₁.val, by omega⟩) (a₂ := ⟨n + i₂.val, by omega⟩) h)
    exact Fin.ext (by omega)
  hde_disj v i h := by
    have hnodup := tokenPool_nodup P.r
    rw [List.nodup_iff_injective_getElem] at hnodup
    have heq := Fin.mk.inj (hnodup (a₁ := ⟨v.val, by omega⟩) (a₂ := ⟨n + i.val, by omega⟩) h)
    omega

/-- Deleted words `(1 + h) d_v` and `(1 + h) e_i a^j` (`0 ≤ j ≤ 2`). -/
def delWords (P : BinaryParams) {n m : ℕ}
    (d : Fin n → List AB) (e : Fin m → List AB) : Finset (List AB) :=
  (Finset.univ.biUnion fun v : Fin n => {d v, hWord P ++ d v}) ∪
    (Finset.univ.biUnion fun i : Fin m =>
      (Finset.range 3).biUnion fun j =>
        {e i ++ List.replicate j AB.a, hWord P ++ e i ++ List.replicate j AB.a})

/-- Added vertex word `V_v = h z a^{p-3} d_v`. -/
def VWord (P : BinaryParams) (dv : List AB) : List AB :=
  hWord P ++ zWord (2 * P.r) ++ List.replicate (P.p - 3) AB.a ++ dv

/-- Added first edge word `U_i = a^{p-3} e_i a^p d_{u_i}`. -/
def UWord (P : BinaryParams) (ei du : List AB) : List AB :=
  List.replicate (P.p - 3) AB.a ++ ei ++ List.replicate P.p AB.a ++ du

/-- Added second edge word `W_i = a^{p-2} e_i a^p d_{v_i}`. -/
def WWord (P : BinaryParams) (ei dv : List AB) : List AB :=
  List.replicate (P.p - 2) AB.a ++ ei ++ List.replicate P.p AB.a ++ dv

/-- Added graph words `V_v`, `U_i`, `W_i`. -/
def addWords (P : BinaryParams) {n m : ℕ}
    (d : Fin n → List AB) (e : Fin m → List AB)
    (src dst : Fin m → Fin n) : Finset (List AB) :=
  (Finset.univ.image fun v : Fin n => VWord P (d v)) ∪
    (Finset.univ.image fun i : Fin m => UWord P (e i) (d (src i))) ∪
    (Finset.univ.image fun i : Fin m => WWord P (e i) (d (dst i)))

/-- The binary input dictionary `D(G) = (G_base \ delWords) ∪ addWords`. -/
def D_bin (P : BinaryParams) {n m : ℕ}
    (d : Fin n → List AB) (e : Fin m → List AB)
    (src dst : Fin m → Fin n) : Finset (List AB) :=
  (G_set P \ delWords P d e) ∪ addWords P d e src dst

theorem n_add_m_le_choose {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r)
    (hd_inj : Function.Injective d) (he_inj : Function.Injective e)
    (hde_disj : ∀ v i, d v ≠ e i) :
    n + m ≤ Nat.choose (2 * P.r - 2) (P.r - 2) := by
  let S₁ : Finset (List AB) := Finset.univ.image d
  let S₂ : Finset (List AB) := Finset.univ.image e
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and] at hx₁ hx₂
    rcases hx₁ with ⟨v, rfl⟩
    rcases hx₂ with ⟨i, hi⟩
    exact hde_disj v i hi.symm
  have hsub : S₁ ∪ S₂ ⊆ (tokenPool P.r).toFinset := by
    intro x hx
    rw [List.mem_toFinset]
    rcases Finset.mem_union.mp hx with hx₁ | hx₂
    · simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hx₁
      rcases hx₁ with ⟨v, rfl⟩
      exact hd_pool v
    · simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hx₂
      rcases hx₂ with ⟨i, rfl⟩
      exact he_pool i
  have hcard_le : (S₁ ∪ S₂).card ≤ (tokenPool P.r).toFinset.card := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hd_inj,
    Finset.card_image_of_injective _ he_inj, Finset.card_fin, Finset.card_fin,
    List.toFinset_card_of_nodup (tokenPool_nodup P.r), tokenPool_length] at hcard_le
  exact hcard_le

private theorem mem_G_set_of_B0_xWords {P : BinaryParams} {x : List AB}
    (hx : x ∈ (X_set (2 * P.r)).erase [AB.a]) {j : ℕ} (hj : j < P.p)
    (hxz : ¬ (x = zWord (2 * P.r) ∧ j = 0)) :
    x ++ List.replicate j AB.a ∈ G_set P ∧
      hWord P ++ (x ++ List.replicate j AB.a) ∈ G_set P := by
  have hx_mem : x ++ List.replicate j AB.a ∈ B0_xWords P :=
    mem_B0_xWords.mpr ⟨x, hx, j, hj, Or.inl rfl⟩
  have hne_z : x ++ List.replicate j AB.a ≠ zWord (2 * P.r) := by
    intro heq
    have hpx := congrArg (parseX (2 * P.r)) heq
    have hxX : x ∈ X_set (2 * P.r) := (Finset.mem_erase.mp hx).2
    rw [parseX_append_of_mem hxX, parseX_replicate_a,
      parseX_of_mem (zWord_mem_X_set (2 * P.r))] at hpx
    have hcons := List.cons.inj hpx
    have hlen := congrArg List.length hcons.2
    simp only [List.length_replicate, List.length_nil] at hlen
    exact hxz ⟨hcons.1, hlen⟩
  have hwB : x ++ List.replicate j AB.a ∈ B0_set P :=
    mem_B0_set.mpr (Or.inr (Or.inr ⟨hx_mem, hne_z⟩))
  have hne_h : x ++ List.replicate j AB.a ≠ hWord P := by
    intro heq
    rw [heq] at hx_mem
    exact hWord_not_mem_B0_xWords P hx_mem
  refine ⟨?_, ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne_h, hwB⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hwB, rfl⟩)

theorem delWords_subset_G_set {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r) :
    delWords P d e ⊆ G_set P := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hp29 : 29 ≤ P.p := P.p_ge_29
  intro w hw
  simp only [delWords, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with ⟨v, rfl | rfl⟩ | ⟨i, j, hj, rfl | rfl⟩
  · obtain ⟨hdX, hdz, hda⟩ := tokenPool_mem_spec hr1 (hd_pool v)
    have h := (mem_G_set_of_B0_xWords (Finset.mem_erase.mpr ⟨hda, hdX⟩)
      (by omega : 0 < P.p) (by simp [hdz])).1
    simpa using h
  · obtain ⟨hdX, hdz, hda⟩ := tokenPool_mem_spec hr1 (hd_pool v)
    have h := (mem_G_set_of_B0_xWords (Finset.mem_erase.mpr ⟨hda, hdX⟩)
      (by omega : 0 < P.p) (by simp [hdz])).2
    simpa using h
  · obtain ⟨heX, hez, hea⟩ := tokenPool_mem_spec hr1 (he_pool i)
    exact (mem_G_set_of_B0_xWords (Finset.mem_erase.mpr ⟨hea, heX⟩)
      (by omega : j < P.p) (by simp [hez])).1
  · obtain ⟨heX, hez, hea⟩ := tokenPool_mem_spec hr1 (he_pool i)
    have h := (mem_G_set_of_B0_xWords (Finset.mem_erase.mpr ⟨hea, heX⟩)
      (by omega : j < P.p) (by simp [hez])).2
    simpa [List.append_assoc] using h

def delWordCode {n m : ℕ} (P : BinaryParams) (d : Fin n → List AB) (e : Fin m → List AB) :
    (Fin n × Bool) ⊕ ((Fin m × Fin 3) × Bool) → List AB
  | Sum.inl (v, false) => d v
  | Sum.inl (v, true) => hWord P ++ d v
  | Sum.inr ((i, j), false) => e i ++ List.replicate j.val AB.a
  | Sum.inr ((i, j), true) => hWord P ++ e i ++ List.replicate j.val AB.a

private theorem delWordCode_parseX {n m : ℕ} (P : BinaryParams)
    {d : Fin n → List AB} {e : Fin m → List AB}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r) :
    ∀ c, parseX (2 * P.r) (delWordCode P d e c) = match c with
      | Sum.inl (v, false) => [d v]
      | Sum.inl (v, true) => List.replicate P.p [AB.a] ++ [zWord (2 * P.r), d v]
      | Sum.inr ((i, j), false) => [e i] ++ List.replicate j.val [AB.a]
      | Sum.inr ((i, j), true) =>
          List.replicate P.p [AB.a] ++ [zWord (2 * P.r), e i] ++ List.replicate j.val [AB.a] := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  rintro (⟨v, b⟩ | ⟨⟨i, j⟩, b⟩)
  · obtain ⟨hdX, _, _⟩ := tokenPool_mem_spec hr1 (hd_pool v)
    cases b with
    | false => simp [delWordCode, hdX]
    | true => simp [delWordCode, parseX_hWord_append, hdX, List.append_assoc]
  · obtain ⟨heX, _, _⟩ := tokenPool_mem_spec hr1 (he_pool i)
    cases b with
    | false => simp [delWordCode, parseX_append_of_mem heX]
    | true => simp [delWordCode, List.append_assoc, parseX_hWord_append, parseX_append_of_mem heX]

private theorem delWordCode_inj {n m : ℕ} (P : BinaryParams)
    {d : Fin n → List AB} {e : Fin m → List AB}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r)
    (hd_inj : Function.Injective d) (he_inj : Function.Injective e)
    (hde_disj : ∀ v i, d v ≠ e i) :
    Function.Injective (delWordCode P d e) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hp29 : 29 ≤ P.p := P.p_ge_29
  intro c₁ c₂ heq
  have hpx := congrArg (parseX (2 * P.r)) heq
  rw [delWordCode_parseX P hd_pool he_pool c₁, delWordCode_parseX P hd_pool he_pool c₂] at hpx
  have hd_ne_a : ∀ v, d v ≠ [AB.a] := fun v => (tokenPool_mem_spec hr1 (hd_pool v)).2.2
  have he_ne_a : ∀ i, e i ≠ [AB.a] := fun i => (tokenPool_mem_spec hr1 (he_pool i)).2.2
  rcases c₁ with ⟨v₁, b₁⟩ | ⟨⟨i₁, j₁⟩, b₁⟩ <;> rcases c₂ with ⟨v₂, b₂⟩ | ⟨⟨i₂, j₂⟩, b₂⟩
  · cases b₁ <;> cases b₂
    · simp only [List.cons.injEq, and_true] at hpx
      rw [hd_inj hpx]
    · exfalso
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m, hm⟩
      rw [hm, List.replicate_succ] at hpx
      simp only [List.cons_append] at hpx
      exact hd_ne_a v₁ (List.cons.inj hpx).1
    · exfalso
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m, hm⟩
      rw [hm, List.replicate_succ] at hpx
      simp only [List.cons_append] at hpx
      exact hd_ne_a v₂ (List.cons.inj hpx).1.symm
    · have hdrop := congrArg (List.drop P.p) hpx
      rw [List.drop_left' (by simp), List.drop_left' (by simp)] at hdrop
      have hv : d v₁ = d v₂ := (List.cons.inj (List.cons.inj hdrop).2).1
      rw [hd_inj hv]
  · cases b₁ <;> cases b₂
    · exfalso
      exact hde_disj v₁ i₂ (List.cons.inj hpx).1
    · exfalso
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m, hm⟩
      rw [hm, List.replicate_succ] at hpx
      simp only [List.cons_append] at hpx
      exact hd_ne_a v₁ (List.cons.inj hpx).1
    · exfalso
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m, hm⟩
      rw [hm, List.replicate_succ] at hpx
      simp only [List.cons_append] at hpx
      exact he_ne_a i₂ (List.cons.inj hpx).1.symm
    · exfalso
      have hdrop := congrArg (List.drop P.p) hpx
      simp only [List.append_assoc] at hdrop
      rw [List.drop_left' (by simp), List.drop_left' (by simp)] at hdrop
      have h1 := (List.cons.inj (List.cons.inj hdrop).2).1
      exact hde_disj v₁ i₂ h1
  · cases b₁ <;> cases b₂
    · exfalso
      exact hde_disj v₂ i₁ (List.cons.inj hpx).1.symm
    · exfalso
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m, hm⟩
      rw [hm, List.replicate_succ] at hpx
      simp only [List.cons_append] at hpx
      exact he_ne_a i₁ (List.cons.inj hpx).1
    · exfalso
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m, hm⟩
      rw [hm, List.replicate_succ] at hpx
      simp only [List.cons_append] at hpx
      exact hd_ne_a v₂ (List.cons.inj hpx).1.symm
    · exfalso
      have hdrop := congrArg (List.drop P.p) hpx
      simp only [List.append_assoc] at hdrop
      rw [List.drop_left' (by simp), List.drop_left' (by simp)] at hdrop
      have h1 := (List.cons.inj (List.cons.inj hdrop).2).1
      exact hde_disj v₂ i₁ h1.symm
  · cases b₁ <;> cases b₂
    · have hcons := List.cons.inj hpx
      have hj : j₁ = j₂ := by
        have hlen := congrArg List.length hcons.2
        simp at hlen
        exact Fin.ext hlen
      rw [he_inj hcons.1, hj]
    · exfalso
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m, hm⟩
      rw [hm, List.replicate_succ] at hpx
      simp only [List.cons_append] at hpx
      exact he_ne_a i₁ (List.cons.inj hpx).1
    · exfalso
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m, hm⟩
      rw [hm, List.replicate_succ] at hpx
      simp only [List.cons_append] at hpx
      exact he_ne_a i₂ (List.cons.inj hpx).1.symm
    · have hdrop := congrArg (List.drop P.p) hpx
      simp only [List.append_assoc] at hdrop
      rw [List.drop_left' (by simp), List.drop_left' (by simp)] at hdrop
      have h1 := List.cons.inj (List.cons.inj hdrop).2
      have hj : j₁ = j₂ := by
        have hlen := congrArg List.length h1.2
        simp at hlen
        exact Fin.ext hlen
      rw [he_inj h1.1, hj]

theorem delWords_card {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r)
    (hd_inj : Function.Injective d) (he_inj : Function.Injective e)
    (hde_disj : ∀ v i, d v ≠ e i) :
    (delWords P d e).card = 2 * n + 6 * m := by
  have heq : delWords P d e = Finset.univ.image (delWordCode P d e) := by
    ext w
    simp only [delWords, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Sum.exists, Prod.exists, Bool.exists_bool]
    constructor
    · rintro (⟨v, rfl | rfl⟩ | ⟨i, j, hj, rfl | rfl⟩)
      · left; exact ⟨v, Or.inl rfl⟩
      · left; exact ⟨v, Or.inr rfl⟩
      · right; exact ⟨i, ⟨j, hj⟩, Or.inl rfl⟩
      · right; exact ⟨i, ⟨j, hj⟩, Or.inr rfl⟩
    · rintro (⟨v, rfl | rfl⟩ | ⟨i, j, rfl | rfl⟩)
      · left; exact ⟨v, Or.inl rfl⟩
      · left; exact ⟨v, Or.inr rfl⟩
      · right; exact ⟨i, j.val, j.isLt, Or.inl rfl⟩
      · right; exact ⟨i, j.val, j.isLt, Or.inr rfl⟩
  rw [heq, Finset.card_image_of_injective _ (delWordCode_inj P hd_pool he_pool hd_inj he_inj hde_disj)]
  simp [Fintype.card_sum, Fintype.card_prod]
  ring

def addWordCode {n m : ℕ} (P : BinaryParams) (d : Fin n → List AB) (e : Fin m → List AB)
    (src dst : Fin m → Fin n) : Fin n ⊕ Fin m ⊕ Fin m → List AB
  | Sum.inl v => VWord P (d v)
  | Sum.inr (Sum.inl i) => UWord P (e i) (d (src i))
  | Sum.inr (Sum.inr i) => WWord P (e i) (d (dst i))

private theorem addWordCode_parseX {n m : ℕ} (P : BinaryParams)
    {d : Fin n → List AB} {e : Fin m → List AB} {src dst : Fin m → Fin n}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r) :
    ∀ c, parseX (2 * P.r) (addWordCode P d e src dst c) = match c with
      | Sum.inl v =>
          List.replicate P.p [AB.a] ++ [zWord (2 * P.r), zWord (2 * P.r)] ++
            List.replicate (P.p - 3) [AB.a] ++ [d v]
      | Sum.inr (Sum.inl i) =>
          List.replicate (P.p - 3) [AB.a] ++ [e i] ++ List.replicate P.p [AB.a] ++ [d (src i)]
      | Sum.inr (Sum.inr i) =>
          List.replicate (P.p - 2) [AB.a] ++ [e i] ++ List.replicate P.p [AB.a] ++ [d (dst i)] := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  rintro (v | i | i)
  · obtain ⟨hdX, _, _⟩ := tokenPool_mem_spec hr1 (hd_pool v)
    simp only [addWordCode, VWord, List.append_assoc, parseX_hWord_append,
      parseX_append_of_mem (zWord_mem_X_set (2 * P.r)), parseX_replicate_a_append,
      parseX_of_mem hdX]
    simp
  · obtain ⟨hdX, _, _⟩ := tokenPool_mem_spec hr1 (hd_pool (src i))
    obtain ⟨heX, _, _⟩ := tokenPool_mem_spec hr1 (he_pool i)
    simp only [addWordCode, UWord, List.append_assoc, parseX_replicate_a_append,
      parseX_append_of_mem heX, parseX_of_mem hdX]
    simp
  · obtain ⟨hdX, _, _⟩ := tokenPool_mem_spec hr1 (hd_pool (dst i))
    obtain ⟨heX, _, _⟩ := tokenPool_mem_spec hr1 (he_pool i)
    simp only [addWordCode, WWord, List.append_assoc, parseX_replicate_a_append,
      parseX_append_of_mem heX, parseX_of_mem hdX]
    simp

private theorem addWordCode_inj {n m : ℕ} (P : BinaryParams)
    {d : Fin n → List AB} {e : Fin m → List AB} {src dst : Fin m → Fin n}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r)
    (hd_inj : Function.Injective d) (he_inj : Function.Injective e) :
    Function.Injective (addWordCode P d e src dst) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hd_ne_a : ∀ v, d v ≠ [AB.a] := fun v => (tokenPool_mem_spec hr1 (hd_pool v)).2.2
  have he_ne_a : ∀ i, e i ≠ [AB.a] := fun i => (tokenPool_mem_spec hr1 (he_pool i)).2.2
  intro c₁ c₂ heq
  have hpx := congrArg (parseX (2 * P.r)) heq
  rw [addWordCode_parseX P hd_pool he_pool c₁, addWordCode_parseX P hd_pool he_pool c₂] at hpx
  rcases c₁ with v₁ | i₁ | i₁ <;> rcases c₂ with v₂ | i₂ | i₂
  · have hdrop := congrArg (List.drop (P.p + 2 + (P.p - 3))) hpx
    rw [List.drop_left' (by simp; omega), List.drop_left' (by simp; omega)] at hdrop
    rw [hd_inj (List.cons.inj hdrop).1]
  · exfalso
    have hpeq : P.p = (P.p - 3) + 3 := by omega
    rw [hpeq, List.replicate_add] at hpx
    simp only [List.append_assoc] at hpx
    have hdrop := congrArg (List.drop (P.p - 3)) hpx
    rw [List.drop_left' (by simp), List.drop_left' (by simp)] at hdrop
    exact he_ne_a i₂ (List.cons.inj hdrop).1.symm
  · exfalso
    have hpeq : P.p = (P.p - 2) + 2 := by omega
    rw [hpeq, List.replicate_add] at hpx
    simp only [List.append_assoc] at hpx
    have hdrop := congrArg (List.drop (P.p - 2)) hpx
    rw [List.drop_left' (by simp), List.drop_left' (by simp)] at hdrop
    exact he_ne_a i₂ (List.cons.inj hdrop).1.symm
  · exfalso
    have hpeq : P.p = (P.p - 3) + 3 := by omega
    rw [hpeq, List.replicate_add] at hpx
    simp only [List.append_assoc] at hpx
    have hdrop := congrArg (List.drop (P.p - 3)) hpx
    rw [List.drop_left' (by simp), List.drop_left' (by simp)] at hdrop
    exact he_ne_a i₁ (List.cons.inj hdrop).1
  · simp only [List.append_assoc] at hpx
    have hdrop := congrArg (List.drop (P.p - 3)) hpx
    rw [List.drop_left' (by simp), List.drop_left' (by simp)] at hdrop
    rw [he_inj (List.cons.inj hdrop).1]
  · exfalso
    have hpeq : P.p - 2 = (P.p - 3) + 1 := by omega
    rw [hpeq, List.replicate_add] at hpx
    simp only [List.append_assoc] at hpx
    have hdrop := congrArg (List.drop (P.p - 3)) hpx
    rw [List.drop_left' (by simp), List.drop_left' (by simp)] at hdrop
    exact he_ne_a i₁ (List.cons.inj hdrop).1
  · exfalso
    have hpeq : P.p = (P.p - 2) + 2 := by omega
    rw [hpeq, List.replicate_add] at hpx
    simp only [List.append_assoc] at hpx
    have hdrop := congrArg (List.drop (P.p - 2)) hpx
    rw [List.drop_left' (by simp), List.drop_left' (by simp)] at hdrop
    exact he_ne_a i₁ (List.cons.inj hdrop).1
  · exfalso
    have hpeq : P.p - 2 = (P.p - 3) + 1 := by omega
    rw [hpeq, List.replicate_add] at hpx
    simp only [List.append_assoc] at hpx
    have hdrop := congrArg (List.drop (P.p - 3)) hpx
    rw [List.drop_left' (by simp), List.drop_left' (by simp)] at hdrop
    exact he_ne_a i₂ (List.cons.inj hdrop).1.symm
  · simp only [List.append_assoc] at hpx
    have hdrop := congrArg (List.drop (P.p - 2)) hpx
    rw [List.drop_left' (by simp), List.drop_left' (by simp)] at hdrop
    rw [he_inj (List.cons.inj hdrop).1]

theorem addWords_card {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB} {src dst : Fin m → Fin n}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r)
    (hd_inj : Function.Injective d) (he_inj : Function.Injective e) :
    (addWords P d e src dst).card = n + 2 * m := by
  have heq : addWords P d e src dst = Finset.univ.image (addWordCode P d e src dst) := by
    ext w
    simp only [addWords, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Sum.exists]
    constructor
    · rintro ((⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · left; exact ⟨v, rfl⟩
      · right; left; exact ⟨i, rfl⟩
      · right; right; exact ⟨i, rfl⟩
    · rintro (⟨v, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · left; left; exact ⟨v, rfl⟩
      · left; right; exact ⟨i, rfl⟩
      · right; exact ⟨i, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (addWordCode_inj P hd_pool he_pool hd_inj he_inj)]
  simp [Fintype.card_sum]
  ring

private theorem parseX_B0_set {P : BinaryParams} {w : List AB} (hw : w ∈ B0_set P) :
    (parseX (2 * P.r) w = List.replicate P.p [AB.a]) ∨
    (parseX (2 * P.r) w = List.replicate P.p [AB.a] ++ [zWord (2 * P.r)]) ∨
    (∃ x ∈ (X_set (2 * P.r)).erase [AB.a], ∃ j < P.p,
      parseX (2 * P.r) w = [x] ++ List.replicate j [AB.a] ∨
      parseX (2 * P.r) w = [x] ++ List.replicate j [AB.a] ++ [zWord (2 * P.r)]) := by
  rcases mem_B0_set.mp hw with rfl | rfl | ⟨hx, _⟩
  · left; simp
  · right; left
    rw [hWord, parseX_replicate_a_append, parseX_of_mem (zWord_mem_X_set (2 * P.r))]
  · right; right
    rcases mem_B0_xWords.mp hx with ⟨x, hxX, j, hj, rfl | rfl⟩
    · refine ⟨x, hxX, j, hj, Or.inl ?_⟩
      simp [parseX_append_of_mem (Finset.mem_erase.mp hxX).2]
    · refine ⟨x, hxX, j, hj, Or.inr ?_⟩
      simp [List.append_assoc, parseX_append_of_mem (Finset.mem_erase.mp hxX).2,
        parseX_replicate_a_append, parseX_of_mem (zWord_mem_X_set (2 * P.r))]

private theorem parseX_G_set {P : BinaryParams} {w : List AB} (hw : w ∈ G_set P) :
    ∃ bs₀ : List (List AB),
      ((bs₀ = List.replicate P.p [AB.a]) ∨
       (bs₀ = List.replicate P.p [AB.a] ++ [zWord (2 * P.r)]) ∨
       (∃ x ∈ (X_set (2 * P.r)).erase [AB.a], ∃ j < P.p,
         bs₀ = [x] ++ List.replicate j [AB.a] ∨
         bs₀ = [x] ++ List.replicate j [AB.a] ++ [zWord (2 * P.r)])) ∧
      (parseX (2 * P.r) w = bs₀ ∨
        parseX (2 * P.r) w = List.replicate P.p [AB.a] ++ [zWord (2 * P.r)] ++ bs₀) := by
  rw [G_set, Finset.mem_union] at hw
  rcases hw with hw | hw
  · have hwB := (Finset.mem_erase.mp hw).2
    exact ⟨parseX (2 * P.r) w, parseX_B0_set hwB, Or.inl rfl⟩
  · simp only [Finset.mem_image] at hw
    rcases hw with ⟨u, huB, rfl⟩
    refine ⟨parseX (2 * P.r) u, parseX_B0_set huB, Or.inr ?_⟩
    rw [parseX_hWord_append]

theorem addWords_disjoint_G_set {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB} {src dst : Fin m → Fin n}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r) :
    Disjoint (G_set P) (addWords P d e src dst) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hp29 : 29 ≤ P.p := P.p_ge_29
  rw [Finset.disjoint_left]
  intro w hwG hwA
  obtain ⟨bs₀, hbs₀, hparse⟩ := parseX_G_set hwG
  have hnot_add : ∀ c : Fin n ⊕ Fin m ⊕ Fin m, w ≠ addWordCode P d e src dst c := by
    intro c heq
    have hpx := congrArg (parseX (2 * P.r)) heq
    rw [addWordCode_parseX P hd_pool he_pool c] at hpx
    rcases c with v | i | i
    · have hdz : d v ≠ zWord (2 * P.r) := (tokenPool_mem_spec hr1 (hd_pool v)).2.1
      have hda : d v ≠ [AB.a] := (tokenPool_mem_spec hr1 (hd_pool v)).2.2
      rcases hparse with h0 | h0
      · rw [h0] at hpx
        rcases hbs₀ with rfl | rfl | ⟨x, hx, j, hj, rfl | rfl⟩
        · have hlen := congrArg List.length hpx; simp at hlen
        · have hlen := congrArg List.length hpx; simp at hlen
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m, hm⟩
          rw [hm, List.replicate_succ] at hpx
          simp only [List.cons_append] at hpx
          exact (Finset.mem_erase.mp hx).1 (List.cons.inj hpx).1
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m, hm⟩
          rw [hm, List.replicate_succ] at hpx
          simp only [List.cons_append] at hpx
          exact (Finset.mem_erase.mp hx).1 (List.cons.inj hpx).1
      · rw [h0] at hpx
        simp only [List.append_assoc] at hpx
        have hdrop := congrArg (List.drop P.p) hpx
        rw [List.drop_left' (by simp), List.drop_left' (by simp)] at hdrop
        have hdrop2 := (List.cons.inj hdrop).2
        rcases hbs₀ with rfl | rfl | ⟨x, hx, j, hj, rfl | rfl⟩
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m, hm⟩
          rw [hm, List.replicate_succ] at hdrop2
          exact zWord_ne_a (2 * P.r) (List.cons.inj hdrop2).1.symm
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m, hm⟩
          rw [hm, List.replicate_succ] at hdrop2
          exact zWord_ne_a (2 * P.r) (List.cons.inj hdrop2).1.symm
        · have hlen := congrArg List.length hdrop2
          simp at hlen
          have hj_eq : j = P.p - 2 := by omega
          subst hj_eq
          have hlast := congrArg List.getLast? hdrop2
          change ([x] ++ List.replicate (P.p - 2) [AB.a]).getLast? =
              (zWord (2 * P.r) :: (List.replicate (P.p - 3) [AB.a] ++ [d v])).getLast? at hlast
          have hl1 : ([x] ++ List.replicate (P.p - 2) [AB.a]).getLast? = some [AB.a] := by
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p - 2 ≠ 0) with ⟨m, hm⟩
            rw [hm, List.replicate_succ', ← List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp)]
            rfl
          have hr1' : (zWord (2 * P.r) :: (List.replicate (P.p - 3) [AB.a] ++ [d v])).getLast? =
              some (d v) := by
            rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append_of_ne_nil _ (by simp)]
            rfl
          rw [hl1, hr1'] at hlast
          exact hda (Option.some.inj hlast).symm
        · have hlen := congrArg List.length hdrop2
          simp at hlen
          have hj_eq : j = P.p - 3 := by omega
          subst hj_eq
          have hlast := congrArg List.getLast? hdrop2
          change ([x] ++ List.replicate (P.p - 3) [AB.a] ++ [zWord (2 * P.r)]).getLast? =
              (zWord (2 * P.r) :: (List.replicate (P.p - 3) [AB.a] ++ [d v])).getLast? at hlast
          have hl1 : ([x] ++ List.replicate (P.p - 3) [AB.a] ++ [zWord (2 * P.r)]).getLast? =
              some (zWord (2 * P.r)) := by
            rw [List.getLast?_append_of_ne_nil _ (by simp)]
            rfl
          have hr1' : (zWord (2 * P.r) :: (List.replicate (P.p - 3) [AB.a] ++ [d v])).getLast? =
              some (d v) := by
            rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_append_of_ne_nil _ (by simp)]
            rfl
          rw [hl1, hr1'] at hlast
          exact hdz (Option.some.inj hlast).symm
    · have hea : e i ≠ [AB.a] := (tokenPool_mem_spec hr1 (he_pool i)).2.2
      rcases hparse with h0 | h0
      · rw [h0] at hpx
        have hstart_a : ∀ u, bs₀ = List.replicate P.p [AB.a] ++ u → False := by
          intro u hu
          rw [hu] at hpx
          have hpeq : P.p = (P.p - 3) + 3 := by omega
          rw [hpeq, List.replicate_add] at hpx
          simp only [List.append_assoc] at hpx
          have hdrop := congrArg (List.drop (P.p - 3)) hpx
          rw [List.drop_left' (by simp), List.drop_left' (by simp)] at hdrop
          exact hea (List.cons.inj hdrop).1.symm
        rcases hbs₀ with rfl | rfl | ⟨x, hx, j, hj, rfl | rfl⟩
        · exact hstart_a [] (by simp)
        · exact hstart_a [zWord (2 * P.r)] rfl
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p - 3 ≠ 0) with ⟨m, hm⟩
          rw [hm, List.replicate_succ] at hpx
          simp only [List.cons_append, List.nil_append] at hpx
          exact (Finset.mem_erase.mp hx).1 (List.cons.inj hpx).1
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p - 3 ≠ 0) with ⟨m, hm⟩
          rw [hm, List.replicate_succ] at hpx
          simp only [List.cons_append, List.nil_append] at hpx
          exact (Finset.mem_erase.mp hx).1 (List.cons.inj hpx).1
      · rw [h0] at hpx
        have hpeq : P.p = (P.p - 3) + 3 := by omega
        rw [hpeq, List.replicate_add] at hpx
        simp only [List.append_assoc] at hpx
        have hdrop := congrArg (List.drop (P.p - 3)) hpx
        rw [List.drop_left' (by simp), List.drop_left' (by simp)] at hdrop
        exact hea (List.cons.inj hdrop).1.symm
    · have hea : e i ≠ [AB.a] := (tokenPool_mem_spec hr1 (he_pool i)).2.2
      rcases hparse with h0 | h0
      · rw [h0] at hpx
        have hstart_a : ∀ u, bs₀ = List.replicate P.p [AB.a] ++ u → False := by
          intro u hu
          rw [hu] at hpx
          have hpeq : P.p = (P.p - 2) + 2 := by omega
          rw [hpeq, List.replicate_add] at hpx
          simp only [List.append_assoc] at hpx
          have hdrop := congrArg (List.drop (P.p - 2)) hpx
          rw [List.drop_left' (by simp), List.drop_left' (by simp)] at hdrop
          exact hea (List.cons.inj hdrop).1.symm
        rcases hbs₀ with rfl | rfl | ⟨x, hx, j, hj, rfl | rfl⟩
        · exact hstart_a [] (by simp)
        · exact hstart_a [zWord (2 * P.r)] rfl
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p - 2 ≠ 0) with ⟨m, hm⟩
          rw [hm, List.replicate_succ] at hpx
          simp only [List.cons_append, List.nil_append] at hpx
          exact (Finset.mem_erase.mp hx).1 (List.cons.inj hpx).1
        · rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p - 2 ≠ 0) with ⟨m, hm⟩
          rw [hm, List.replicate_succ] at hpx
          simp only [List.cons_append, List.nil_append] at hpx
          exact (Finset.mem_erase.mp hx).1 (List.cons.inj hpx).1
      · rw [h0] at hpx
        have hpeq : P.p = (P.p - 2) + 2 := by omega
        rw [hpeq, List.replicate_add] at hpx
        simp only [List.append_assoc] at hpx
        have hdrop := congrArg (List.drop (P.p - 2)) hpx
        rw [List.drop_left' (by simp), List.drop_left' (by simp)] at hdrop
        exact hea (List.cons.inj hdrop).1.symm
  simp only [addWords, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hwA
  rcases hwA with (⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact hnot_add (Sum.inl v) rfl
  · exact hnot_add (Sum.inr (Sum.inl i)) rfl
  · exact hnot_add (Sum.inr (Sum.inr i)) rfl

theorem D_bin_card {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB} {src dst : Fin m → Fin n}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r)
    (hd_inj : Function.Injective d) (he_inj : Function.Injective e)
    (hde_disj : ∀ v i, d v ≠ e i) :
    (D_bin P d e src dst).card = 4 * P.p * 2 ^ (2 * P.r - 1) + 1 - n - 4 * m := by
  have hsub : delWords P d e ⊆ G_set P := delWords_subset_G_set hd_pool he_pool
  have hdisj : Disjoint (G_set P \ delWords P d e) (addWords P d e src dst) :=
    (addWords_disjoint_G_set hd_pool he_pool).mono_left Finset.sdiff_subset
  rw [D_bin, Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsub]
  rw [G_set_card, delWords_card hd_pool he_pool hd_inj he_inj hde_disj,
    addWords_card hd_pool he_pool hd_inj he_inj]
  have hnm : n + m ≤ Nat.choose (2 * P.r - 2) (P.r - 2) :=
    n_add_m_le_choose hd_pool he_pool hd_inj he_inj hde_disj
  have hchoose_le : Nat.choose (2 * P.r - 2) (P.r - 2) ≤ 2 ^ (2 * P.r - 2) :=
    Nat.choose_le_two_pow _ _
  have hr : 4 ≤ P.r := P.hr
  have hpow : 2 ^ (2 * P.r - 1) = 2 * 2 ^ (2 * P.r - 2) := by
    rw [show 2 * P.r - 1 = (2 * P.r - 2) + 1 by omega, pow_succ']
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hdel_le : 2 * n + 6 * m ≤ 4 * P.p * 2 ^ (2 * P.r - 1) + 1 := by
    have h1 : 2 * n + 6 * m ≤ 6 * (n + m) := by omega
    have h2 : 6 * (n + m) ≤ 6 * 2 ^ (2 * P.r - 2) := Nat.mul_le_mul_left 6 (le_trans hnm hchoose_le)
    have h3 : 6 * 2 ^ (2 * P.r - 2) = 3 * 2 ^ (2 * P.r - 1) := by rw [hpow]; ring
    have h4 : 3 * 2 ^ (2 * P.r - 1) ≤ 4 * P.p * 2 ^ (2 * P.r - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  omega

theorem D_bin_card_gt_two_pow_k {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB} {src dst : Fin m → Fin n}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r)
    (hd_inj : Function.Injective d) (he_inj : Function.Injective e)
    (hde_disj : ∀ v i, d v ≠ e i) :
    2 ^ (2 * P.r) < (D_bin P d e src dst).card := by
  rw [D_bin_card hd_pool he_pool hd_inj he_inj hde_disj]
  have hnm : n + m ≤ Nat.choose (2 * P.r - 2) (P.r - 2) :=
    n_add_m_le_choose hd_pool he_pool hd_inj he_inj hde_disj
  have hchoose_le : Nat.choose (2 * P.r - 2) (P.r - 2) ≤ 2 ^ (2 * P.r - 2) :=
    Nat.choose_le_two_pow _ _
  have hr : 4 ≤ P.r := P.hr
  have hpow1 : 2 ^ (2 * P.r - 1) = 2 * 2 ^ (2 * P.r - 2) := by
    rw [show 2 * P.r - 1 = (2 * P.r - 2) + 1 by omega, pow_succ']
  have hpow2 : 2 ^ (2 * P.r) = 4 * 2 ^ (2 * P.r - 2) := by
    have heq : 2 * P.r = 2 + (2 * P.r - 2) := by omega
    conv_lhs => rw [heq, pow_add]
    norm_num
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hnm4 : n + 4 * m ≤ 2 ^ (2 * P.r) := by
    calc
      n + 4 * m ≤ 4 * (n + m) := by omega
      _ ≤ 4 * 2 ^ (2 * P.r - 2) := Nat.mul_le_mul_left 4 (le_trans hnm hchoose_le)
      _ = 2 ^ (2 * P.r) := hpow2.symm
  have hmain : 2 * 2 ^ (2 * P.r) ≤ 4 * P.p * 2 ^ (2 * P.r - 1) := by
    rw [hpow1, hpow2]
    nlinarith [Nat.one_le_pow (2 * P.r - 2) 2 (by omega)]
  omega

theorem D_bin_max_length {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB} {src dst : Fin m → Fin n}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r) :
    (∀ w ∈ D_bin P d e src dst, w.length ≤ 2 * P.p + 3 * (2 * P.r) - 1) ∧
    ∃ w ∈ D_bin P d e src dst, w.length = 2 * P.p + 3 * (2 * P.r) - 1 := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hrk : 8 ≤ 2 * P.r := P.k_ge_8
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hz_len : (zWord (2 * P.r)).length = 2 * P.r := zWord_length (by omega)
  have hh_len : (hWord P).length = P.p + 2 * P.r := hWord_length P
  have hB0_len : ∀ u ∈ B0_set P, u.length ≤ P.p + 2 * (2 * P.r) - 1 := by
    intro u hu
    rcases mem_B0_set.mp hu with rfl | rfl | ⟨hx, _⟩
    · simp; omega
    · rw [hh_len]; omega
    · rcases mem_B0_xWords.mp hx with ⟨x, hxX, j, hj, rfl | rfl⟩
      · have hx_len : x.length = 2 * P.r := by
          rcases Finset.mem_erase.mp hxX with ⟨hne, hx_mem⟩
          rcases mem_X_set.mp hx_mem with rfl | ⟨v, hv, rfl⟩
          · exact absurd rfl hne
          · simp [hv]; omega
        simp [hx_len]; omega
      · have hx_len : x.length = 2 * P.r := by
          rcases Finset.mem_erase.mp hxX with ⟨hne, hx_mem⟩
          rcases mem_X_set.mp hx_mem with rfl | ⟨v, hv, rfl⟩
          · exact absurd rfl hne
          · simp [hv]; omega
        simp [hx_len, hz_len]; omega
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [D_bin, Finset.mem_union] at hw
    rcases hw with hwG | hwA
    · have hwG' := (Finset.mem_sdiff.mp hwG).1
      rw [G_set, Finset.mem_union] at hwG'
      rcases hwG' with hw1 | hw2
      · have := hB0_len w (Finset.mem_erase.mp hw1).2
        omega
      · simp only [Finset.mem_image] at hw2
        rcases hw2 with ⟨u, hu, rfl⟩
        have := hB0_len u hu
        simp [hh_len]
        omega
    · simp only [addWords, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hwA
      rcases hwA with (⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · have hd_len := tokenPool_length_eq hr1 (hd_pool v)
        simp [VWord, hh_len, hz_len, hd_len]
        omega
      · have hd_len := tokenPool_length_eq hr1 (hd_pool (src i))
        have he_len := tokenPool_length_eq hr1 (he_pool i)
        simp [UWord, he_len, hd_len]
        omega
      · have hd_len := tokenPool_length_eq hr1 (hd_pool (dst i))
        have he_len := tokenPool_length_eq hr1 (he_pool i)
        simp [WWord, he_len, hd_len]
        omega
  · let u := zWord (2 * P.r) ++ List.replicate (P.p - 1) AB.a ++ zWord (2 * P.r)
    have hu_x : u ∈ B0_xWords P :=
      mem_B0_xWords.mpr ⟨zWord (2 * P.r),
        Finset.mem_erase.mpr ⟨zWord_ne_a _, zWord_mem_X_set _⟩,
        P.p - 1, by omega, Or.inr rfl⟩
    have hu_nez : u ≠ zWord (2 * P.r) := by
      intro heq
      have hlen := congrArg List.length heq
      simp [u, hz_len] at hlen
      omega
    have huB : u ∈ B0_set P := mem_B0_set.mpr (Or.inr (Or.inr ⟨hu_x, hu_nez⟩))
    let w := hWord P ++ u
    have hwG : w ∈ G_set P := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, huB, rfl⟩)
    have hw_len : w.length = 2 * P.p + 3 * (2 * P.r) - 1 := by
      simp [w, u, hh_len, hz_len]
      omega
    have hw_not_del : w ∉ delWords P d e := by
      intro hdel
      have hdel_len : w.length ≤ P.p + 2 * (2 * P.r) + 2 := by
        simp only [delWords, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hdel
        rcases hdel with ⟨v, hv | hv⟩ | ⟨i, j, hj, hi | hi⟩
        · rw [hv]; have := tokenPool_length_eq hr1 (hd_pool v); omega
        · rw [hv]; have := tokenPool_length_eq hr1 (hd_pool v); simp [hh_len, this]; omega
        · rw [hi]; have := tokenPool_length_eq hr1 (he_pool i); simp [this]; omega
        · rw [hi]; have := tokenPool_length_eq hr1 (he_pool i); simp [hh_len, this]; omega
      omega
    exact ⟨w, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hwG, hw_not_del⟩), hw_len⟩

theorem D_bin_log_bound {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB} {src dst : Fin m → Fin n}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r)
    (hd_inj : Function.Injective d) (he_inj : Function.Injective e)
    (hde_disj : ∀ v i, d v ≠ e i) :
    2 ^ (2 * P.p + 3 * (2 * P.r) - 1) ≤ (D_bin P d e src dst).card ^ 15 := by
  have hlt := D_bin_card_gt_two_pow_k (src := src) (dst := dst) hd_pool he_pool hd_inj he_inj hde_disj
  have hL : 2 * P.p + 3 * (2 * P.r) - 1 ≤ 15 * (2 * P.r) := by
    have := P.p_lt_six_k
    dsimp [BinaryParams.k] at this
    omega
  calc
    2 ^ (2 * P.p + 3 * (2 * P.r) - 1) ≤ 2 ^ (15 * (2 * P.r)) :=
      Nat.pow_le_pow_right (by omega) hL
    _ = (2 ^ (2 * P.r)) ^ 15 := by rw [mul_comm, pow_mul]
    _ ≤ (D_bin P d e src dst).card ^ 15 := Nat.pow_le_pow_left hlt.le 15

/-! ## Section 4: Unique Decipherability of `D_bin` -/

private theorem flatten_split_at {α : Type*} (xss : List (List α)) {pos : ℕ}
    (hpos : pos < xss.flatten.length) :
    ∃ pre : List (List α), ∃ x : List α, ∃ suf : List (List α), ∃ p₁ p₂ : List α,
      xss = pre ++ [x] ++ suf ∧ x = p₁ ++ p₂ ∧ p₂ ≠ [] ∧
      pre.flatten.length + p₁.length = pos ∧
      xss.flatten.drop pos = p₂ ++ suf.flatten := by
  induction xss generalizing pos with
  | nil => simp at hpos
  | cons x xs ih =>
    simp only [List.flatten_cons, List.length_append] at hpos
    by_cases hlt : pos < x.length
    · refine ⟨[], x, xs, x.take pos, x.drop pos, by simp, (List.take_append_drop pos x).symm,
        ?_, by simp [hlt.le], ?_⟩
      · intro hnil
        have hlen := congrArg List.length hnil
        simp only [List.length_drop, List.length_nil] at hlen
        omega
      · rw [List.flatten_cons, List.drop_append_of_le_length hlt.le]
    · have hge : x.length ≤ pos := Nat.le_of_not_gt hlt
      obtain ⟨pre, y, suf, p₁, p₂, hxs, hy, hp₂, hlen, hdrop⟩ :=
        ih (pos := pos - x.length) (by omega)
      refine ⟨x :: pre, y, suf, p₁, p₂, by simp [hxs], hy, hp₂, ?_, ?_⟩
      · simp only [List.flatten_cons, List.length_append]
        omega
      · rw [List.flatten_cons, List.drop_append]
        rw [List.drop_of_length_le hge, List.nil_append]
        exact hdrop

private theorem list_map_split {α β : Type*} {f : α → β} {xs : List α}
    {preB sufB : List β} {b : β} (h : xs.map f = preB ++ [b] ++ sufB) :
    ∃ preA sufA : List α, ∃ a : α,
      xs = preA ++ [a] ++ sufA ∧ preA.map f = preB ∧ f a = b ∧ sufA.map f = sufB := by
  have h1 : xs.map f = preB ++ (b :: sufB) := by simpa [List.append_assoc] using h
  obtain ⟨preA, rest, hxs, hpre, hrest⟩ := List.map_eq_append_iff.mp h1
  cases rest with
  | nil => simp at hrest
  | cons a sufA =>
    simp only [List.map_cons, List.cons.injEq] at hrest
    exact ⟨preA, sufA, a, by simpa [List.append_assoc] using hxs, hpre, hrest.1, hrest.2⟩

private theorem D_bin_ne_nil {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB} {src dst : Fin m → Fin n}
    {w : List AB} (hw : w ∈ D_bin P d e src dst) : w ≠ [] := by
  have hp29 : 29 ≤ P.p := P.p_ge_29
  rw [D_bin, Finset.mem_union] at hw
  rcases hw with hwG | hwA
  · exact G_set_ne_nil (Finset.mem_sdiff.mp hwG).1
  · simp only [addWords, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hwA
    rcases hwA with (⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · intro h
      have hlen := congrArg List.length h
      simp [VWord, hWord] at hlen
      omega
    · intro h
      have hlen := congrArg List.length h
      simp [UWord] at hlen
      omega
    · intro h
      have hlen := congrArg List.length h
      simp [WWord] at hlen
      omega

private theorem parseX_D_bin_mem {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB} {src dst : Fin m → Fin n}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r)
    {w : List AB} (hw : w ∈ D_bin P d e src dst) :
    ∀ b ∈ parseX (2 * P.r) w, b ∈ X_set (2 * P.r) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hX_a : ([AB.a] : List AB) ∈ X_set (2 * P.r) := mem_X_set.mpr (Or.inl rfl)
  have hX_z : zWord (2 * P.r) ∈ X_set (2 * P.r) := zWord_mem_X_set (2 * P.r)
  have hbs₀_mem : ∀ bs₀,
      ((bs₀ = List.replicate P.p [AB.a]) ∨
       (bs₀ = List.replicate P.p [AB.a] ++ [zWord (2 * P.r)]) ∨
       (∃ x ∈ (X_set (2 * P.r)).erase [AB.a], ∃ j < P.p,
         bs₀ = [x] ++ List.replicate j [AB.a] ∨
         bs₀ = [x] ++ List.replicate j [AB.a] ++ [zWord (2 * P.r)])) →
      ∀ b ∈ bs₀, b ∈ X_set (2 * P.r) := by
    intro bs₀ hbs₀ b hb
    rcases hbs₀ with rfl | rfl | ⟨x, hx, j, _, rfl | rfl⟩
    · rw [(List.mem_replicate.mp hb).2]; exact hX_a
    · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hb
      rcases hb with ⟨_, rfl⟩ | rfl <;> assumption
    · simp only [List.singleton_append, List.mem_cons, List.mem_replicate] at hb
      rcases hb with rfl | ⟨_, rfl⟩
      · exact (Finset.mem_erase.mp hx).2
      · exact hX_a
    · simp only [List.singleton_append, List.mem_cons, List.mem_append,
        List.mem_replicate, List.mem_nil_iff, or_false] at hb
      rcases hb with (rfl | ⟨_, rfl⟩) | rfl
      · exact (Finset.mem_erase.mp hx).2
      · exact hX_a
      · exact hX_z
  rw [D_bin, Finset.mem_union] at hw
  rcases hw with hwG | hwA
  · obtain ⟨bs₀, hbs₀, hparse⟩ := parseX_G_set (Finset.mem_sdiff.mp hwG).1
    rcases hparse with h0 | h0
    · rw [h0]; exact hbs₀_mem bs₀ hbs₀
    · rw [h0]
      intro b hb
      simp only [List.append_assoc, List.mem_append, List.mem_replicate, List.mem_cons,
        List.mem_nil_iff, or_false] at hb
      rcases hb with ⟨_, rfl⟩ | rfl | hb'
      · exact hX_a
      · exact hX_z
      · exact hbs₀_mem bs₀ hbs₀ b hb'
  · simp only [addWords, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hwA
    rcases hwA with (⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · have hp := @addWordCode_parseX n m P d e src dst hd_pool he_pool (Sum.inl v)
      dsimp [addWordCode] at hp
      rw [hp]
      intro b hb
      simp only [List.append_assoc, List.mem_append, List.mem_replicate, List.mem_cons,
        List.mem_nil_iff, or_false, or_self] at hb
      rcases hb with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | rfl
      · exact hX_a
      · exact hX_z
      · exact hX_a
      · exact (tokenPool_mem_spec hr1 (hd_pool v)).1
    · have hp := @addWordCode_parseX n m P d e src dst hd_pool he_pool (Sum.inr (Sum.inl i))
      dsimp [addWordCode] at hp
      rw [hp]
      intro b hb
      simp only [List.append_assoc, List.mem_append, List.mem_replicate, List.mem_cons,
        List.mem_nil_iff, or_false] at hb
      rcases hb with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | rfl
      · exact hX_a
      · exact (tokenPool_mem_spec hr1 (he_pool i)).1
      · exact hX_a
      · exact (tokenPool_mem_spec hr1 (hd_pool (src i))).1
    · have hp := @addWordCode_parseX n m P d e src dst hd_pool he_pool (Sum.inr (Sum.inr i))
      dsimp [addWordCode] at hp
      rw [hp]
      intro b hb
      simp only [List.append_assoc, List.mem_append, List.mem_replicate, List.mem_cons,
        List.mem_nil_iff, or_false] at hb
      rcases hb with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | rfl
      · exact hX_a
      · exact (tokenPool_mem_spec hr1 (he_pool i)).1
      · exact hX_a
      · exact (tokenPool_mem_spec hr1 (hd_pool (dst i))).1

private theorem parseX_map_flatten {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB} {src dst : Fin m → Fin n}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r)
    {ws : List (List AB)} (hws : ∀ w ∈ ws, w ∈ D_bin P d e src dst) :
    parseX (2 * P.r) ws.flatten = (ws.map (parseX (2 * P.r))).flatten := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatten_cons, parseX_append_of_blocks
      (parseX_D_bin_mem hd_pool he_pool (hws w (by simp)))]
    rw [List.map_cons, List.flatten_cons, ih (fun u hu => hws u (by simp [hu]))]

private theorem mem_D_bin_classify {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB} {src dst : Fin m → Fin n}
    {w : List AB} (hw : w ∈ D_bin P d e src dst) :
    (w ∈ G_set P ∧ w ∉ delWords P d e) ∨
    (∃ v : Fin n, w = VWord P (d v)) ∨
    (∃ i : Fin m, w = UWord P (e i) (d (src i))) ∨
    (∃ i : Fin m, w = WWord P (e i) (d (dst i))) := by
  rw [D_bin, Finset.mem_union] at hw
  rcases hw with hwG | hwA
  · left; exact Finset.mem_sdiff.mp hwG
  · right
    simp only [addWords, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hwA
    rcases hwA with (⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · left; exact ⟨v, rfl⟩
    · right; left; exact ⟨i, rfl⟩
    · right; right; exact ⟨i, rfl⟩

private theorem not_edgeWord_in_collision {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB} {src dst : Fin m → Fin n}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r)
    (hd_inj : Function.Injective d) (he_inj : Function.Injective e)
    (hde_disj : ∀ v i, d v ≠ e i) (hsrc_dst : ∀ i, src i ≠ dst i)
    {ws₁ ws₂ : List (List AB)}
    (h₁ : ∀ w ∈ ws₁, w ∈ D_bin P d e src dst)
    (h₂ : ∀ w ∈ ws₂, w ∈ D_bin P d e src dst)
    (hflat : ws₁.flatten = ws₂.flatten)
    (hno_shared : ∀ p₁ q₁ p₂ q₂ : List (List AB),
      ws₁ = p₁ ++ q₁ → ws₂ = p₂ ++ q₂ → p₁ ≠ [] → q₁ ≠ [] → p₁.flatten ≠ p₂.flatten)
    (hne_head : ws₁.head? ≠ ws₂.head?) :
    ∀ w ∈ ws₁,
      (∀ i : Fin m, w ≠ UWord P (e i) (d (src i))) ∧
      (∀ i : Fin m, w ≠ WWord P (e i) (d (dst i))) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hea : ∀ i, e i ≠ [AB.a] := fun i => (tokenPool_mem_spec hr1 (he_pool i)).2.2
  have hez : ∀ i, e i ≠ zWord (2 * P.r) := fun i => (tokenPool_mem_spec hr1 (he_pool i)).2.1
  have hda : ∀ v, d v ≠ [AB.a] := fun v => (tokenPool_mem_spec hr1 (hd_pool v)).2.2
  have hdz : ∀ v, d v ≠ zWord (2 * P.r) := fun v => (tokenPool_mem_spec hr1 (hd_pool v)).2.1
  have hSigma : (ws₁.map (parseX (2 * P.r))).flatten = (ws₂.map (parseX (2 * P.r))).flatten := by
    rw [← parseX_map_flatten hd_pool he_pool h₁, ← parseX_map_flatten hd_pool he_pool h₂, hflat]
  intro ew hew
  suffices hgen : ∀ (isU : Bool) (i : Fin m),
      ew = (if isU then UWord P (e i) (d (src i)) else WWord P (e i) (d (dst i))) → False by
    exact ⟨fun i h => hgen true i h, fun i h => hgen false i h⟩
  intro isU i hew_eq
  obtain ⟨pre₁, suf₁, hws₁⟩ := List.append_of_mem hew
  let aLen := if isU then P.p - 3 else P.p - 2
  let xEnd := if isU then src i else dst i
  have he_mem : e i ∈ X_set (2 * P.r) := (tokenPool_mem_spec hr1 (he_pool i)).1
  have hd_mem : d xEnd ∈ X_set (2 * P.r) := (tokenPool_mem_spec hr1 (hd_pool xEnd)).1
  have hew_parse : parseX (2 * P.r) ew =
      List.replicate aLen [AB.a] ++ [e i] ++ List.replicate P.p [AB.a] ++ [d xEnd] := by
    cases isU
    · simp only [Bool.false_eq_true, ↓reduceIte] at hew_eq
      dsimp [aLen, xEnd] at *
      rw [hew_eq, WWord]
      simp only [List.append_assoc, parseX_replicate_a_append, parseX_append_of_mem he_mem,
        parseX_of_mem hd_mem]
      simp
    · simp only [↓reduceIte] at hew_eq
      dsimp [aLen, xEnd] at *
      rw [hew_eq, UWord]
      simp only [List.append_assoc, parseX_replicate_a_append, parseX_append_of_mem he_mem,
        parseX_of_mem hd_mem]
      simp
  let pos := (pre₁.map (parseX (2 * P.r))).flatten.length + aLen
  have hSigma_drop : (ws₁.map (parseX (2 * P.r))).flatten.drop pos =
      e i :: (List.replicate P.p [AB.a] ++ [d xEnd] ++ (suf₁.map (parseX (2 * P.r))).flatten) := by
    have hmap : ws₁.map (parseX (2 * P.r)) =
        pre₁.map (parseX (2 * P.r)) ++ [parseX (2 * P.r) ew] ++ suf₁.map (parseX (2 * P.r)) := by
      rw [hws₁]
      simp [List.append_assoc]
    rw [hmap, List.flatten_append, List.flatten_append, List.flatten_singleton, hew_parse]
    simp only [List.append_assoc]
    rw [← List.append_assoc ((pre₁.map (parseX (2 * P.r))).flatten)]
    rw [List.drop_left' (by simp [pos])]
    simp
  have hpos_lt : pos < (ws₂.map (parseX (2 * P.r))).flatten.length := by
    rw [← hSigma]
    have hlen := congrArg List.length hSigma_drop
    rw [List.length_drop] at hlen
    simp only [List.length_cons] at hlen
    omega
  obtain ⟨preB, b, sufB, p₁, p₂, hws₂B, hb_eq, hp₂_ne, hp₁_len, hdrop₂⟩ :=
    flatten_split_at (ws₂.map (parseX (2 * P.r))) hpos_lt
  obtain ⟨pre₂, suf₂, w₂, hws₂, hpreB, hb, hsufB⟩ := list_map_split hws₂B
  subst hpreB hb hsufB
  have hw₂_mem : w₂ ∈ D_bin P d e src dst := h₂ w₂ (by rw [hws₂]; simp)
  rw [← hSigma, hSigma_drop] at hdrop₂
  -- `p₂` starts with `e i`
  rcases List.exists_cons_of_ne_nil hp₂_ne with ⟨b₀, p₂', hp₂_cons⟩
  rw [hp₂_cons, List.cons_append] at hdrop₂
  have hb₀ : b₀ = e i := (List.cons.inj hdrop₂).1.symm
  subst hb₀
  have htail : p₂' ++ (suf₂.map (parseX (2 * P.r))).flatten =
      List.replicate P.p [AB.a] ++ [d xEnd] ++ (suf₁.map (parseX (2 * P.r))).flatten :=
    (List.cons.inj hdrop₂).2.symm
  have hei_in_w₂ : e i ∈ parseX (2 * P.r) w₂ := by
    rw [hb_eq, hp₂_cons]
    simp
  -- Helper: given `parseX w₂ = pref ++ e i :: post` with `pref.length = p₁.length`, `p₁ = pref` and `p₂ = e i :: post`
  rcases mem_D_bin_classify hw₂_mem with ⟨hw₂G, hw₂_ndel⟩ | ⟨v, rfl⟩ | ⟨i', rfl⟩ | ⟨i', rfl⟩
  · -- `w₂ ∈ G_set P \ delWords`
    obtain ⟨bs₀, hbs₀, hparse⟩ := parseX_G_set hw₂G
    have hei_in_bs₀ : e i ∈ bs₀ := by
      rcases hparse with h0 | h0
      · rwa [h0] at hei_in_w₂
      · rw [h0] at hei_in_w₂
        simp only [List.append_assoc, List.mem_append, List.mem_replicate, List.mem_cons,
          List.mem_nil_iff, or_false] at hei_in_w₂
        rcases hei_in_w₂ with ⟨_, h⟩ | h | h
        · exact absurd h (hea i)
        · exact absurd h (hez i)
        · exact h
    have hx_eq : ∃ j < P.p,
        bs₀ = [e i] ++ List.replicate j [AB.a] ∨
        bs₀ = [e i] ++ List.replicate j [AB.a] ++ [zWord (2 * P.r)] := by
      rcases hbs₀ with rfl | rfl | ⟨x, hx, j, hj, rfl | rfl⟩
      · exact absurd (List.mem_replicate.mp hei_in_bs₀).2 (hea i)
      · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hei_in_bs₀
        rcases hei_in_bs₀ with ⟨_, h⟩ | h
        · exact absurd h (hea i)
        · exact absurd h (hez i)
      · simp only [List.singleton_append, List.mem_cons, List.mem_replicate] at hei_in_bs₀
        rcases hei_in_bs₀ with rfl | ⟨_, h⟩
        · exact ⟨j, hj, Or.inl rfl⟩
        · exact absurd h (hea i)
      · simp only [List.singleton_append, List.mem_cons, List.mem_append,
          List.mem_replicate, List.mem_nil_iff, or_false] at hei_in_bs₀
        rcases hei_in_bs₀ with (rfl | ⟨_, h⟩) | h
        · exact ⟨j, hj, Or.inr rfl⟩
        · exact absurd h (hea i)
        · exact absurd h (hez i)
    rcases hx_eq with ⟨j, hj, hbs₀_eq | hbs₀_eq⟩
    · -- No `z` suffix: `bs₀ = [e i] ++ replicate j [a]`.
      -- Determine `p₁` length vs prefix before `e i`
      have hj3 : 3 ≤ j := by
        by_contra hjlt
        apply hw₂_ndel
        have hj' : j < 3 := by omega
        have hw₂_eq : w₂ = e i ++ List.replicate j AB.a ∨
            w₂ = hWord P ++ e i ++ List.replicate j AB.a := by
          rcases hparse with h0 | h0
          · left
            rw [← parseX_flatten (2 * P.r) w₂, h0, hbs₀_eq]
            simp
          · right
            rw [← parseX_flatten (2 * P.r) w₂, h0, hbs₀_eq]
            simp [hWord, List.flatten_replicate_singleton]
        simp only [delWords, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        right
        exact ⟨i, j, hj', hw₂_eq⟩
      -- Check `p₁` cannot contain `e i`, so `p₂' = List.replicate j [AB.a]`
      have hp₂'_eq : p₂' = List.replicate j [AB.a] := by
        rcases hparse with h0 | h0
        · rw [h0, hbs₀_eq] at hb_eq
          cases p₁ with
          | nil =>
            simp only [List.nil_append, List.singleton_append, hp₂_cons, List.cons.injEq,
              true_and] at hb_eq
            exact hb_eq.symm
          | cons a₁ p₁' =>
            exfalso
            simp only [List.cons_append, List.nil_append] at hb_eq
            have hmem_rep : e i ∈ List.replicate j [AB.a] := by
              rw [(List.cons.inj hb_eq).2]
              exact List.mem_append_right _ (by rw [hp₂_cons]; simp)
            exact hea i (List.mem_replicate.mp hmem_rep).2
        · rw [h0, hbs₀_eq] at hb_eq
          -- `hb_eq : List.replicate P.p [a] ++ [zWord] ++ ([e i] ++ replicate j [a]) = p₁ ++ e i :: p₂'`
          -- Since `e i` only occurs at index `P.p + 1`, `p₁.length = P.p + 1`, so `p₂' = replicate j [a]`
          have hlen_p₁ : p₁.length = P.p + 1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hget := congrArg (fun l : List (List AB) => l[p₁.length]?) hb_eq
              have hr : (p₁ ++ p₂)[p₁.length]? = some (e i) := by rw [hp₂_cons]; simp
              rw [hr] at hget
              have hl : (List.replicate P.p [AB.a] ++ [zWord (2 * P.r)] ++
                  ([e i] ++ List.replicate j [AB.a]))[p₁.length]? =
                  if p₁.length < P.p then some [AB.a] else some (zWord (2 * P.r)) := by
                simp only [List.append_assoc]
                split_ifs with hltp
                · rw [List.getElem?_append_left (by simp; omega)]
                  simp [hltp]
                · have heq_p : p₁.length = P.p := by omega
                  rw [heq_p, List.getElem?_append_right (by simp)]
                  simp
              rw [hget] at hl
              split_ifs at hl
              · exact hea i (Option.some.inj hl)
              · exact hez i (Option.some.inj hl)
            · have hlt_len : p₁.length < (List.replicate P.p [AB.a] ++ [zWord (2 * P.r)] ++
                  ([e i] ++ List.replicate j [AB.a])).length := by
                rw [hb_eq, hp₂_cons]; simp
              have hget := congrArg (fun l : List (List AB) => l[p₁.length]?) hb_eq
              have hr : (p₁ ++ p₂)[p₁.length]? = some (e i) := by rw [hp₂_cons]; simp
              rw [hr] at hget
              have hl_len : (List.replicate P.p [AB.a] ++ [zWord (2 * P.r)] ++ [e i]).length ≤ p₁.length := by
                simp; omega
              simp only [List.append_assoc] at hget hl_len ⊢
              rw [List.getElem?_append_right (by simp; omega)] at hget
              simp only [List.length_replicate, List.singleton_append] at hget
              rw [show p₁.length - P.p = (p₁.length - P.p - 1) + 1 by omega,
                List.getElem?_cons_succ,
                show p₁.length - P.p - 1 = (p₁.length - P.p - 2) + 1 by omega,
                List.getElem?_cons_succ] at hget
              have hmem_rep : e i ∈ List.replicate j [AB.a] :=
                List.mem_iff_getElem?.mpr ⟨p₁.length - P.p - 2, hget⟩
              exact hea i (List.mem_replicate.mp hmem_rep).2
          have hdrop_p₁ := congrArg (List.drop (P.p + 1)) hb_eq
          have hl1 : (List.replicate P.p [AB.a] ++ [zWord (2 * P.r)]).length = P.p + 1 := by simp
          rw [List.drop_left' hl1, List.drop_left' hlen_p₁, hp₂_cons] at hdrop_p₁
          exact (List.cons.inj hdrop_p₁).2.symm
      rw [hp₂'_eq] at htail
      -- `List.replicate j [AB.a] ++ suf₂.flatten = List.replicate P.p [AB.a] ++ d xEnd :: suf₁.flatten`
      have hsuf₂_ne : suf₂ ≠ [] := by
        intro hs0
        rw [hs0] at htail
        have hlen := congrArg List.length htail
        simp at hlen
        omega
      rcases List.exists_cons_of_ne_nil hsuf₂_ne with ⟨w₂', suf₂', hsuf₂_cons⟩
      rw [hsuf₂_cons, List.map_cons, List.flatten_cons] at htail
      have hpeq : P.p = j + (P.p - j) := by omega
      rw [hpeq, List.replicate_add] at htail
      simp only [List.append_assoc] at htail
      have htail' := List.append_cancel_left htail
      have hw₂'_mem : w₂' ∈ D_bin P d e src dst := by
        apply h₂ w₂'
        rw [hws₂, hsuf₂_cons]
        simp
      have hrem_pos : 0 < P.p - j := by omega
      have hrem_le : P.p - j ≤ P.p - 3 := by omega
      -- `parseX w₂'` must start with `[AB.a]` (since `0 < P.p - j`) and match `replicate (P.p - j) [a] ++ d xEnd :: ...`
      have hw₂'_parse_ne : parseX (2 * P.r) w₂' ≠ [] := by
        rw [ne_eq, parseX_eq_nil_iff]
        exact D_bin_ne_nil hw₂'_mem
      have hhead_w₂' : (parseX (2 * P.r) w₂').head? = some [AB.a] := by
        have h1 := congrArg List.head? htail'
        rcases Nat.exists_eq_succ_of_ne_zero hrem_pos.ne' with ⟨r', hr'⟩
        rw [hr', List.replicate_succ, List.cons_append, List.head?_cons] at h1
        rwa [List.head?_append_of_ne_nil _ hw₂'_parse_ne] at h1
      -- Check directly by `mem_D_bin_classify hw₂'_mem`:
      have hidx_dx : ∀ (pref : List (List AB)),
          pref ++ (suf₂'.map (parseX (2 * P.r))).flatten =
            List.replicate (P.p - j) [AB.a] ++ d xEnd :: (suf₁.map (parseX (2 * P.r))).flatten →
          (∀ pLen, List.replicate pLen [AB.a] <+: pref → pLen ≤ P.p - j) := by
        intro pref hpref pLen hp
        by_contra hgt
        have hge : P.p - j + 1 ≤ pLen := by omega
        rcases hp with ⟨s, hs⟩
        have heq_p := congrArg (fun l => l[P.p - j]?) hpref
        have hl_pref : pref[P.p - j]? = some [AB.a] := by
          rw [← hs, List.getElem?_append_left (by simp; omega)]
          simp [show P.p - j < pLen by omega]
        rw [List.getElem?_append_left (by
          have := congrArg List.length hs; simp at this; omega), hl_pref] at heq_p
        have hr_dx : (List.replicate (P.p - j) [AB.a] ++ d xEnd ::
            (suf₁.map (parseX (2 * P.r))).flatten)[P.p - j]? = some (d xEnd) := by
          rw [List.getElem?_append_right (by simp)]
          simp
        rw [hr_dx] at heq_p
        exact hda xEnd (Option.some.inj heq_p).symm
      rcases mem_D_bin_classify hw₂'_mem with ⟨hw₂'G, _⟩ | ⟨v', rfl⟩ | ⟨i', rfl⟩ | ⟨i', rfl⟩
      · obtain ⟨bs₀', hbs₀', hparse'⟩ := parseX_G_set hw₂'G
        have hstart_p : List.replicate P.p [AB.a] <+: parseX (2 * P.r) w₂' := by
          rcases hparse' with h0' | h0'
          · rw [h0']
            rcases hbs₀' with rfl | rfl | ⟨x, hx, j', hj', rfl | rfl⟩
            · exact ⟨[], by simp⟩
            · exact ⟨[zWord (2 * P.r)], rfl⟩
            · exfalso
              rw [h0'] at hhead_w₂'
              simp only [List.singleton_append, List.head?_cons, Option.some.injEq] at hhead_w₂'
              exact (Finset.mem_erase.mp hx).1 hhead_w₂'
            · exfalso
              rw [h0'] at hhead_w₂'
              simp only [List.append_assoc, List.cons_append,
                List.head?_cons, Option.some.injEq] at hhead_w₂'
              exact (Finset.mem_erase.mp hx).1 hhead_w₂'
          · rw [h0']
            exact ⟨[zWord (2 * P.r)] ++ bs₀', by simp [List.append_assoc]⟩
        have hle := hidx_dx _ htail' P.p hstart_p
        omega
      · have hpv := @addWordCode_parseX n m P d e src dst hd_pool he_pool (Sum.inl v')
        dsimp [addWordCode] at hpv
        have hstart_p : List.replicate P.p [AB.a] <+: parseX (2 * P.r) (VWord P (d v')) := by
          rw [hpv]
          simp only [List.append_assoc]
          exact ⟨_, rfl⟩
        have hle := hidx_dx _ htail' P.p hstart_p
        omega
      · have hp := @addWordCode_parseX n m P d e src dst hd_pool he_pool (Sum.inr (Sum.inl i'))
        dsimp [addWordCode] at hp
        have hstart_p3 : List.replicate (P.p - 3) [AB.a] <+:
            parseX (2 * P.r) (UWord P (e i') (d (src i'))) := by
          rw [hp]
          simp only [List.append_assoc]
          exact ⟨_, rfl⟩
        have hle := hidx_dx _ htail' (P.p - 3) hstart_p3
        have hj3' : j = 3 := by omega
        have hrem_eq : P.p - j = P.p - 3 := by omega
        rw [hp, hrem_eq] at htail'
        simp only [List.append_assoc] at htail'
        have htail'' := List.append_cancel_left htail'
        exact (hde_disj xEnd i' (List.cons.inj htail'').1.symm)
      · have hp := @addWordCode_parseX n m P d e src dst hd_pool he_pool (Sum.inr (Sum.inr i'))
        dsimp [addWordCode] at hp
        have hstart_p2 : List.replicate (P.p - 2) [AB.a] <+:
            parseX (2 * P.r) (WWord P (e i') (d (dst i'))) := by
          rw [hp]
          simp only [List.append_assoc]
          exact ⟨_, rfl⟩
        have hle := hidx_dx _ htail' (P.p - 2) hstart_p2
        omega
    · -- Has `z` suffix: `bs₀ = [e i] ++ replicate j [a] ++ [zWord]`, contradiction at index `j`
      have hz_in_p₂' : ∀ post, p₂' = List.replicate j [AB.a] ++ [zWord (2 * P.r)] ++ post → False := by
        intro post hpost
        rw [hpost] at htail
        have hget := congrArg (fun l : List (List AB) => l[j]?) htail
        have hl : (List.replicate j [AB.a] ++ [zWord (2 * P.r)] ++ post ++
            (suf₂.map (parseX (2 * P.r))).flatten)[j]? = some (zWord (2 * P.r)) := by
          simp only [List.append_assoc]
          rw [List.getElem?_append_right (by simp)]
          simp
        have hr : (List.replicate P.p [AB.a] ++ [d xEnd] ++
            (suf₁.map (parseX (2 * P.r))).flatten)[j]? = some [AB.a] := by
          simp only [List.append_assoc]
          rw [List.getElem?_append_left (by simp; omega)]
          simp [hj]
        rw [hl, hr] at hget
        exact zWord_ne_a (2 * P.r) (Option.some.inj hget)
      rcases hparse with h0 | h0
      · rw [h0, hbs₀_eq] at hb_eq
        cases p₁ with
        | nil =>
          rw [List.nil_append, hp₂_cons] at hb_eq
          exact hz_in_p₂' [] (by simpa using (List.cons.inj hb_eq).2.symm)
        | cons a₁ p₁' =>
          have hget := congrArg (fun l : List (List AB) => l[(a₁ :: p₁').length]?) hb_eq
          have hr : ((a₁ :: p₁') ++ p₂)[(a₁ :: p₁').length]? = some (e i) := by
            rw [hp₂_cons]; simp
          rw [hr] at hget
          have hl : ([e i] ++ List.replicate j [AB.a] ++ [zWord (2 * P.r)])[(a₁ :: p₁').length]? =
              if p₁'.length < j then some [AB.a]
              else if p₁'.length = j then some (zWord (2 * P.r))
              else none := by
            rw [List.append_assoc]
            simp only [List.singleton_append, List.length_cons, List.getElem?_cons_succ]
            split_ifs with hlt1 heq1
            · rw [List.getElem?_append_left (by simp; omega)]
              simp [hlt1]
            · rw [heq1, List.getElem?_append_right (by simp)]
              simp
            · rw [List.getElem?_append_right (by simp; omega)]
              simp only [List.length_replicate]
              rw [show p₁'.length - j = (p₁'.length - j - 1) + 1 by omega,
                List.getElem?_cons_succ]
              simp
          rw [hget] at hl
          split_ifs at hl
          · exact hea i (Option.some.inj hl)
          · exact hez i (Option.some.inj hl)
      · rw [h0, hbs₀_eq] at hb_eq
        have hlen_p₁ : p₁.length = P.p + 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hget := congrArg (fun l : List (List AB) => l[p₁.length]?) hb_eq
            have hr : (p₁ ++ p₂)[p₁.length]? = some (e i) := by rw [hp₂_cons]; simp
            rw [hr] at hget
            have hl : (List.replicate P.p [AB.a] ++ [zWord (2 * P.r)] ++
                ([e i] ++ List.replicate j [AB.a] ++ [zWord (2 * P.r)]))[p₁.length]? =
                if p₁.length < P.p then some [AB.a] else some (zWord (2 * P.r)) := by
              simp only [List.append_assoc]
              split_ifs with hltp
              · rw [List.getElem?_append_left (by simp; omega)]
                simp [hltp]
              · have heq_p : p₁.length = P.p := by omega
                rw [heq_p, List.getElem?_append_right (by simp)]
                simp
            rw [hget] at hl
            split_ifs at hl
            · exact hea i (Option.some.inj hl)
            · exact hez i (Option.some.inj hl)
          · have hlt_len : p₁.length < (List.replicate P.p [AB.a] ++ [zWord (2 * P.r)] ++
                ([e i] ++ List.replicate j [AB.a] ++ [zWord (2 * P.r)])).length := by
              rw [hb_eq, hp₂_cons]; simp
            have hget := congrArg (fun l : List (List AB) => l[p₁.length]?) hb_eq
            have hr : (p₁ ++ p₂)[p₁.length]? = some (e i) := by rw [hp₂_cons]; simp
            rw [hr] at hget
            have hl : (List.replicate P.p [AB.a] ++ [zWord (2 * P.r)] ++
                ([e i] ++ List.replicate j [AB.a] ++ [zWord (2 * P.r)]))[p₁.length]? =
                if p₁.length - (P.p + 2) < j then some [AB.a]
                else some (zWord (2 * P.r)) := by
              simp only [List.append_assoc] at hlt_len ⊢
              rw [List.getElem?_append_right (by simp; omega)]
              simp only [List.length_replicate, List.singleton_append]
              rw [show p₁.length - P.p = (p₁.length - P.p - 1) + 1 by omega,
                List.getElem?_cons_succ,
                show p₁.length - P.p - 1 = (p₁.length - P.p - 2) + 1 by omega,
                List.getElem?_cons_succ]
              have hlt' : p₁.length < P.p + 2 + j + 1 := by simp at hlt_len; omega
              have hsub2 : p₁.length - P.p - 2 = p₁.length - (P.p + 2) := by omega
              rw [hsub2]
              split_ifs with hltj
              · rw [List.getElem?_append_left (by simp; omega)]
                simp [hltj]
              · have heq_j : p₁.length - (P.p + 2) = j := by omega
                rw [heq_j, List.getElem?_append_right (by simp)]
                simp
            rw [hget] at hl
            split_ifs at hl
            · exact hea i (Option.some.inj hl)
            · exact hez i (Option.some.inj hl)
        have hdrop_p₁ := congrArg (List.drop (P.p + 1)) hb_eq
        have hl1 : (List.replicate P.p [AB.a] ++ [zWord (2 * P.r)]).length = P.p + 1 := by simp
        rw [List.drop_left' hl1, List.drop_left' hlen_p₁, hp₂_cons] at hdrop_p₁
        exact hz_in_p₂' [] (by simpa using (List.cons.inj hdrop_p₁).2.symm)
  · -- `w₂ = VWord P (d v)`
    have hp := @addWordCode_parseX n m P d e src dst hd_pool he_pool (Sum.inl v)
    dsimp [addWordCode] at hp
    rw [hp] at hei_in_w₂
    simp only [List.append_assoc, List.mem_append, List.mem_replicate, List.mem_cons,
      List.mem_nil_iff, or_false] at hei_in_w₂
    rcases hei_in_w₂ with ⟨_, h⟩ | (h | h) | ⟨_, h⟩ | h
    · exact hea i h
    · exact hez i h
    · exact hez i h
    · exact hea i h
    · exact hde_disj v i h.symm
  · -- `w₂ = UWord P (e i') (d (src i'))`
    have hp := @addWordCode_parseX n m P d e src dst hd_pool he_pool (Sum.inr (Sum.inl i'))
    dsimp [addWordCode] at hp
    rw [hp] at hei_in_w₂ hb_eq
    have hi_eq : i' = i := by
      simp only [List.append_assoc, List.mem_append, List.mem_replicate, List.mem_cons,
        List.mem_nil_iff, or_false] at hei_in_w₂
      rcases hei_in_w₂ with ⟨_, h⟩ | h | ⟨_, h⟩ | h
      · exact absurd h (hea i)
      · exact (he_inj h).symm
      · exact absurd h (hea i)
      · exact absurd h.symm (hde_disj (src i') i)
    subst i'
    -- `p₁.length = P.p - 3` because `e i` only occurs at index `P.p - 3` in `UWord`
    have hp₁_eq : p₁.length = P.p - 3 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hget := congrArg (fun l : List (List AB) => l[p₁.length]?) hb_eq
        have hr : (p₁ ++ p₂)[p₁.length]? = some (e i) := by rw [hp₂_cons]; simp
        rw [hr] at hget
        simp only [List.append_assoc] at hget
        rw [List.getElem?_append_left (by simp; omega)] at hget
        simp [hlt] at hget
        exact hea i hget.symm
      · have hlt_len : p₁.length < (List.replicate (P.p - 3) [AB.a] ++ [e i] ++
            List.replicate P.p [AB.a] ++ [d (src i)]).length := by
          rw [hb_eq, hp₂_cons]; simp
        have hget := congrArg (fun l : List (List AB) => l[p₁.length]?) hb_eq
        have hr : (p₁ ++ p₂)[p₁.length]? = some (e i) := by rw [hp₂_cons]; simp
        rw [hr] at hget
        simp only [List.append_assoc] at hlt_len ⊢
        rw [List.append_assoc (List.replicate (P.p - 3) [AB.a] ++ [e i])] at hget
        rw [List.getElem?_append_right (by simp; omega)] at hget
        simp only [List.length_append, List.length_replicate, List.length_singleton] at hget
        have hl_idx : p₁.length - (P.p - 3 + 1) ≤ P.p := by
          simp at hlt_len; omega
        by_cases hltp : p₁.length - (P.p - 3 + 1) < P.p
        · rw [List.getElem?_append_left (by simp; omega)] at hget
          simp [hltp] at hget
          exact hea i hget.symm
        · have heqp : p₁.length - (P.p - 3 + 1) = P.p := by omega
          rw [heqp, List.getElem?_append_right (by simp)] at hget
          simp at hget
          exact hde_disj (src i) i hget
    have hdrop_u := congrArg (List.drop (P.p - 3)) hb_eq
    simp only [List.append_assoc] at hdrop_u
    rw [List.drop_left' (by simp), List.drop_left' hp₁_eq, hp₂_cons, List.singleton_append] at hdrop_u
    have hp₂'_eq := (List.cons.inj hdrop_u).2.symm
    rw [hp₂'_eq] at htail
    simp only [List.append_assoc] at htail
    have htail_dx := List.append_cancel_left htail
    have hdx_eq : d (src i) = d xEnd := (List.cons.inj htail_dx).1
    have hx_eq : src i = xEnd := hd_inj hdx_eq
    have hisU : isU = true := by
      cases isU
      · exact absurd hx_eq (hsrc_dst i)
      · rfl
    subst hisU
    -- Now `aLen = P.p - 3 = p₁.length`, so `pre₁` and `pre₂` have equal `parseX`-flatten length!
    have hlen_pre : (pre₁.map (parseX (2 * P.r))).flatten.length =
        (pre₂.map (parseX (2 * P.r))).flatten.length := by
      dsimp [pos, aLen] at hp₁_len
      omega
    have hpref₁ : (pre₁.map (parseX (2 * P.r))).flatten <+: (ws₁.map (parseX (2 * P.r))).flatten := by
      rw [hws₁]; simp
    have hpref₂ : (pre₂.map (parseX (2 * P.r))).flatten <+: (ws₁.map (parseX (2 * P.r))).flatten := by
      rw [hSigma, hws₂]; simp [List.append_assoc]
    have hpre_parse_eq : (pre₁.map (parseX (2 * P.r))).flatten =
        (pre₂.map (parseX (2 * P.r))).flatten := by
      rcases hpref₁ with ⟨s₁, hs₁⟩
      rcases hpref₂ with ⟨s₂, hs₂⟩
      have h := hs₁.trans hs₂.symm
      exact (List.append_inj h hlen_pre).1
    have hpre_flat : pre₁.flatten = pre₂.flatten := by
      have hf := congrArg List.flatten hpre_parse_eq
      rw [← parseX_map_flatten hd_pool he_pool (fun w hw => h₁ w (by rw [hws₁]; simp [hw])),
        ← parseX_map_flatten hd_pool he_pool (fun w hw => h₂ w (by rw [hws₂]; simp [hw])),
        parseX_flatten, parseX_flatten] at hf
      exact hf
    cases pre₁ with
    | nil =>
      have hpre₂_nil : pre₂ = [] := by
        cases pre₂ with
        | nil => rfl
        | cons u us =>
          exfalso
          simp only [List.flatten_nil, List.flatten_cons] at hpre_flat
          exact D_bin_ne_nil (h₂ u (by rw [hws₂]; simp)) (List.append_eq_nil_iff.mp hpre_flat.symm).1
      subst hpre₂_nil
      simp only [List.nil_append, List.singleton_append] at hws₁ hws₂
      rw [hws₁, hws₂] at hne_head
      simp only [List.head?_cons, ne_eq, Option.some.injEq] at hne_head
      exact hne_head hew_eq
    | cons u us =>
      exact hno_shared (u :: us) (ew :: suf₁) pre₂ (UWord P (e i) (d (src i)) :: suf₂)
        (by simpa [List.append_assoc] using hws₁)
        (by simpa [List.append_assoc] using hws₂)
        (by simp) (by simp) hpre_flat
  · -- `w₂ = WWord P (e i') (d (dst i'))`
    have hp := @addWordCode_parseX n m P d e src dst hd_pool he_pool (Sum.inr (Sum.inr i'))
    dsimp [addWordCode] at hp
    rw [hp] at hei_in_w₂ hb_eq
    have hi_eq : i' = i := by
      simp only [List.append_assoc, List.mem_append, List.mem_replicate, List.mem_cons,
        List.mem_nil_iff, or_false] at hei_in_w₂
      rcases hei_in_w₂ with ⟨_, h⟩ | h | ⟨_, h⟩ | h
      · exact absurd h (hea i)
      · exact (he_inj h).symm
      · exact absurd h (hea i)
      · exact absurd h.symm (hde_disj (dst i') i)
    subst i'
    have hp₁_eq : p₁.length = P.p - 2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hget := congrArg (fun l : List (List AB) => l[p₁.length]?) hb_eq
        have hr : (p₁ ++ p₂)[p₁.length]? = some (e i) := by rw [hp₂_cons]; simp
        rw [hr] at hget
        simp only [List.append_assoc] at hget
        rw [List.getElem?_append_left (by simp; omega)] at hget
        simp [hlt] at hget
        exact hea i hget.symm
      · have hlt_len : p₁.length < (List.replicate (P.p - 2) [AB.a] ++ [e i] ++
            List.replicate P.p [AB.a] ++ [d (dst i)]).length := by
          rw [hb_eq, hp₂_cons]; simp
        have hget := congrArg (fun l : List (List AB) => l[p₁.length]?) hb_eq
        have hr : (p₁ ++ p₂)[p₁.length]? = some (e i) := by rw [hp₂_cons]; simp
        rw [hr] at hget
        simp only [List.append_assoc] at hlt_len ⊢
        rw [List.append_assoc (List.replicate (P.p - 2) [AB.a] ++ [e i])] at hget
        rw [List.getElem?_append_right (by simp; omega)] at hget
        simp only [List.length_append, List.length_replicate, List.length_singleton] at hget
        by_cases hltp : p₁.length - (P.p - 2 + 1) < P.p
        · rw [List.getElem?_append_left (by simp; omega)] at hget
          simp [hltp] at hget
          exact hea i hget.symm
        · have heqp : p₁.length - (P.p - 2 + 1) = P.p := by
            simp at hlt_len; omega
          rw [heqp, List.getElem?_append_right (by simp)] at hget
          simp at hget
          exact hde_disj (dst i) i hget
    have hdrop_w := congrArg (List.drop (P.p - 2)) hb_eq
    simp only [List.append_assoc] at hdrop_w
    rw [List.drop_left' (by simp), List.drop_left' hp₁_eq, hp₂_cons, List.singleton_append] at hdrop_w
    have hp₂'_eq := (List.cons.inj hdrop_w).2.symm
    rw [hp₂'_eq] at htail
    simp only [List.append_assoc] at htail
    have htail_dx := List.append_cancel_left htail
    have hdx_eq : d (dst i) = d xEnd := (List.cons.inj htail_dx).1
    have hx_eq : dst i = xEnd := hd_inj hdx_eq
    have hisU : isU = false := by
      cases isU
      · rfl
      · exact absurd hx_eq.symm (hsrc_dst i)
    subst hisU
    have hlen_pre : (pre₁.map (parseX (2 * P.r))).flatten.length =
        (pre₂.map (parseX (2 * P.r))).flatten.length := by
      dsimp [pos, aLen] at hp₁_len
      omega
    have hpref₁ : (pre₁.map (parseX (2 * P.r))).flatten <+: (ws₁.map (parseX (2 * P.r))).flatten := by
      rw [hws₁]; simp
    have hpref₂ : (pre₂.map (parseX (2 * P.r))).flatten <+: (ws₁.map (parseX (2 * P.r))).flatten := by
      rw [hSigma, hws₂]; simp [List.append_assoc]
    have hpre_parse_eq : (pre₁.map (parseX (2 * P.r))).flatten =
        (pre₂.map (parseX (2 * P.r))).flatten := by
      rcases hpref₁ with ⟨s₁, hs₁⟩
      rcases hpref₂ with ⟨s₂, hs₂⟩
      have h := hs₁.trans hs₂.symm
      exact (List.append_inj h hlen_pre).1
    have hpre_flat : pre₁.flatten = pre₂.flatten := by
      have hf := congrArg List.flatten hpre_parse_eq
      rw [← parseX_map_flatten hd_pool he_pool (fun w hw => h₁ w (by rw [hws₁]; simp [hw])),
        ← parseX_map_flatten hd_pool he_pool (fun w hw => h₂ w (by rw [hws₂]; simp [hw])),
        parseX_flatten, parseX_flatten] at hf
      exact hf
    cases pre₁ with
    | nil =>
      have hpre₂_nil : pre₂ = [] := by
        cases pre₂ with
        | nil => rfl
        | cons u us =>
          exfalso
          simp only [List.flatten_nil, List.flatten_cons] at hpre_flat
          exact D_bin_ne_nil (h₂ u (by rw [hws₂]; simp)) (List.append_eq_nil_iff.mp hpre_flat.symm).1
      subst hpre₂_nil
      simp only [List.nil_append, List.singleton_append] at hws₁ hws₂
      rw [hws₁, hws₂] at hne_head
      simp only [List.head?_cons, ne_eq, Option.some.injEq] at hne_head
      exact hne_head hew_eq
    | cons u us =>
      exact hno_shared (u :: us) (ew :: suf₁) pre₂ (WWord P (e i) (d (dst i)) :: suf₂)
        (by simpa [List.append_assoc] using hws₁)
        (by simpa [List.append_assoc] using hws₂)
        (by simp) (by simp) hpre_flat

def PureWord (P : BinaryParams) {n m : ℕ} (d : Fin n → List AB) (e : Fin m → List AB)
    (w : List AB) : Prop :=
  (w ∈ G_set P ∧ w ∉ delWords P d e) ∨ ∃ v : Fin n, w = VWord P (d v)

def leadingRun {α : Type*} [DecidableEq α] (target : α) : List α → ℕ
  | [] => 0
  | x :: xs => if x = target then leadingRun target xs + 1 else 0

private theorem leadingRun_eq_zero_iff {α : Type*} [DecidableEq α] (target : α) (bs : List α) :
    leadingRun target bs = 0 ↔ bs.head? ≠ some target := by
  cases bs with
  | nil => simp [leadingRun]
  | cons x xs =>
    simp only [leadingRun, List.head?_cons, ne_eq, Option.some.injEq]
    split_ifs with h
    · simp [h]
    · simp [h]

private theorem leadingRun_replicate_add {α : Type*} [DecidableEq α] (target : α) (j : ℕ)
    (bs : List α) :
    leadingRun target (List.replicate j target ++ bs) = j + leadingRun target bs := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, leadingRun, ite_eq_left rfl, ih]
    omega

private theorem leadingRun_append_of_head_ne {α : Type*} [DecidableEq α] {target y : α}
    (hyt : y ≠ target) (j : ℕ) (bs : List α) :
    leadingRun target (List.replicate j target ++ y :: bs) = j := by
  rw [leadingRun_replicate_add, leadingRun, ite_eq_right hyt, add_zero]

private theorem drop_leadingRun {α : Type*} [DecidableEq α] (target : α) (bs : List α) :
    (bs.drop (leadingRun target bs)).head? ≠ some target ∧
      bs = List.replicate (leadingRun target bs) target ++ bs.drop (leadingRun target bs) := by
  induction bs with
  | nil => simp [leadingRun]
  | cons x xs ih =>
    by_cases hxt : x = target
    · subst hxt
      simp only [leadingRun, ↓reduceIte, List.drop_succ_cons]
      refine ⟨ih.1, ?_⟩
      conv_lhs => rw [ih.2]
      rw [List.replicate_succ, List.cons_append]
    · simp [leadingRun, hxt]

private theorem VWord_parseX (P : BinaryParams) {dv : List AB} (hdv : dv ∈ X_set (2 * P.r)) :
    parseX (2 * P.r) (VWord P dv) =
      List.replicate P.p [AB.a] ++ [zWord (2 * P.r), zWord (2 * P.r)] ++
        List.replicate (P.p - 3) [AB.a] ++ [dv] := by
  simp only [VWord, List.append_assoc, parseX_hWord_append,
    parseX_append_of_mem (zWord_mem_X_set (2 * P.r)), parseX_replicate_a_append,
    parseX_of_mem hdv]
  simp

private theorem pureWord_a_prefix {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r)
    {w : List AB} (hw : PureWord P d e w)
    (hhead : (parseX (2 * P.r) w).head? = some [AB.a]) :
    parseX (2 * P.r) w = List.replicate P.p [AB.a] ∨
      ∃ tail : List (List AB),
        parseX (2 * P.r) w = List.replicate P.p [AB.a] ++ zWord (2 * P.r) :: tail := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  rcases hw with ⟨hwG, _⟩ | ⟨v, rfl⟩
  · obtain ⟨bs₀, hbs₀, hparse⟩ := parseX_G_set hwG
    rcases hparse with h0 | h0
    · rw [h0]
      rcases hbs₀ with rfl | rfl | ⟨x, hx, j, hj, rfl | rfl⟩
      · left; rfl
      · right; exact ⟨[], rfl⟩
      · exfalso
        rw [h0] at hhead
        simp only [List.singleton_append, List.head?_cons, Option.some.injEq] at hhead
        exact (Finset.mem_erase.mp hx).1 hhead
      · exfalso
        rw [h0] at hhead
        simp only [List.append_assoc, List.cons_append, List.head?_cons,
          Option.some.injEq] at hhead
        exact (Finset.mem_erase.mp hx).1 hhead
    · right
      rw [h0]
      exact ⟨bs₀, by simp [List.append_assoc]⟩
  · right
    have hdX := (tokenPool_mem_spec hr1 (hd_pool v)).1
    rw [VWord_parseX P hdX]
    exact ⟨zWord (2 * P.r) :: (List.replicate (P.p - 3) [AB.a] ++ [d v]),
      by simp [List.append_assoc]⟩

private theorem pureWord_ne_nil {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB}
    {w : List AB} (hw : PureWord P d e w) : parseX (2 * P.r) w ≠ [] := by
  have hp29 : 29 ≤ P.p := P.p_ge_29
  rw [ne_eq, parseX_eq_nil_iff]
  rcases hw with ⟨hwG, _⟩ | ⟨v, rfl⟩
  · exact G_set_ne_nil hwG
  · intro h
    have hlen := congrArg List.length h
    simp [VWord, hWord] at hlen
    omega

private theorem leadingARun_pureParse {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r)
    {ws : List (List AB)} (hws : ∀ w ∈ ws, PureWord P d e w) :
    leadingRun [AB.a] ((ws.map (parseX (2 * P.r))).flatten) % P.p = 0 := by
  induction ws with
  | nil => simp [leadingRun]
  | cons w ws ih =>
    have hw : PureWord P d e w := hws w (by simp)
    have hws' : ∀ u ∈ ws, PureWord P d e u := fun u hu => hws u (by simp [hu])
    rw [List.map_cons, List.flatten_cons]
    by_cases hhead : (parseX (2 * P.r) w).head? = some [AB.a]
    · rcases pureWord_a_prefix hd_pool hw hhead with hrep | ⟨tail, htail⟩
      · rw [hrep, leadingRun_replicate_add, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
        exact ih hws'
      · rw [htail, List.append_assoc, List.cons_append,
          leadingRun_append_of_head_ne (zWord_ne_a (2 * P.r)) P.p _]
        simp
    · rcases List.exists_cons_of_ne_nil (pureWord_ne_nil hw) with ⟨c, cs, hcons⟩
      have hca : c ≠ [AB.a] := by
        intro heq
        apply hhead
        rw [hcons, heq]
        rfl
      rw [hcons, List.cons_append, leadingRun, ite_eq_right hca]
      simp

private theorem pureWord_z_prefix {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r)
    {w : List AB} (hw : PureWord P d e w)
    (hhead : (parseX (2 * P.r) w).head? = some (zWord (2 * P.r))) :
    parseX (2 * P.r) w = [zWord (2 * P.r), zWord (2 * P.r)] ∨
      ∃ j : ℕ, 1 ≤ j ∧ j < P.p ∧
        (parseX (2 * P.r) w = [zWord (2 * P.r)] ++ List.replicate j [AB.a] ∨
         parseX (2 * P.r) w = [zWord (2 * P.r)] ++ List.replicate j [AB.a] ++ [zWord (2 * P.r)]) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hp29 : 29 ≤ P.p := P.p_ge_29
  rcases hw with ⟨hwG, _⟩ | ⟨v, rfl⟩
  · obtain ⟨bs₀, hbs₀, hparse⟩ := parseX_G_set hwG
    rcases hparse with h0 | h0
    · rw [h0] at hhead ⊢
      rcases hbs₀ with rfl | rfl | ⟨x, hx, j, hj, rfl | rfl⟩
      · exfalso
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m', hm'⟩
        rw [hm', List.replicate_succ] at hhead
        simp only [List.head?_cons, Option.some.injEq] at hhead
        exact zWord_ne_a (2 * P.r) hhead.symm
      · exfalso
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m', hm'⟩
        rw [hm', List.replicate_succ, List.cons_append] at hhead
        simp only [List.head?_cons, Option.some.injEq] at hhead
        exact zWord_ne_a (2 * P.r) hhead.symm
      · have hxz : x = zWord (2 * P.r) := by
          simp at hhead
          exact hhead
        subst hxz
        have hj1 : 1 ≤ j := by
          by_contra hj0
          have hj_eq : j = 0 := by omega
          subst hj_eq
          have hw_eq : w = zWord (2 * P.r) := by
            rw [← parseX_flatten (2 * P.r) w, h0]
            simp
          rw [G_set, Finset.mem_union] at hwG
          rcases hwG with hw1 | hw2
          · exact (mem_B0_set.mp (Finset.mem_erase.mp hw1).2).elim
              (fun h => by rw [hw_eq] at h; exact replicate_p_ne_zWord P h.symm)
              (fun h => h.elim
                (fun h' => by rw [hw_eq] at h'; exact hWord_ne_zWord P h'.symm)
                (fun h' => h'.2 hw_eq))
          · simp only [Finset.mem_image] at hw2
            rcases hw2 with ⟨u, huB, hu_eq⟩
            have hlen := congrArg List.length hu_eq
            rw [hw_eq, List.length_append, hWord_length, zWord_length (by omega)] at hlen
            omega
        right; exact ⟨j, hj1, hj, Or.inl rfl⟩
      · have hxz : x = zWord (2 * P.r) := by
          simp at hhead
          exact hhead
        subst hxz
        by_cases hj0 : j = 0
        · subst hj0
          left; simp
        · right; exact ⟨j, by omega, hj, Or.inr rfl⟩
    · exfalso
      rw [h0] at hhead
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m', hm'⟩
      rw [hm', List.replicate_succ, List.cons_append, List.cons_append] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      exact zWord_ne_a (2 * P.r) hhead.symm
  · exfalso
    have hdX := (tokenPool_mem_spec hr1 (hd_pool v)).1
    rw [VWord_parseX P hdX] at hhead
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m', hm'⟩
    rw [hm', List.replicate_succ, List.cons_append, List.cons_append, List.cons_append] at hhead
    simp only [List.head?_cons, Option.some.injEq] at hhead
    exact zWord_ne_a (2 * P.r) hhead.symm

private theorem zRun_parity_contradiction {P : BinaryParams} {n m_e : ℕ}
    {d : Fin n → List AB} {e : Fin m_e → List AB}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) :
    ∀ (m : ℕ) (ws₁ ws₂ : List (List AB)) (S' : List (List AB)),
      (∀ w ∈ ws₁, PureWord P d e w) →
      (∀ w ∈ ws₂, PureWord P d e w) →
      (ws₁.map (parseX (2 * P.r))).flatten = List.replicate m (zWord (2 * P.r)) ++ S' →
      (ws₂.map (parseX (2 * P.r))).flatten = List.replicate (m + 1) (zWord (2 * P.r)) ++ S' →
      S'.head? ≠ some (zWord (2 * P.r)) →
      False := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro ws₁ ws₂ S' hws₁ hws₂ h₁ h₂ hS'
    have hzero_case : ∀ (wa wb : List (List AB)) (T : List (List AB)),
        (∀ w ∈ wa, PureWord P d e w) →
        (∀ w ∈ wb, PureWord P d e w) →
        (wa.map (parseX (2 * P.r))).flatten = T →
        (wb.map (parseX (2 * P.r))).flatten = zWord (2 * P.r) :: T →
        T.head? ≠ some (zWord (2 * P.r)) →
        False := by
      intro wa wb T hwa hwb ha hb hT
      cases wb with
      | nil => simp at hb
      | cons w wb' =>
        have hw : PureWord P d e w := hwb w (by simp)
        have hwb' : ∀ u ∈ wb', PureWord P d e u := fun u hu => hwb u (by simp [hu])
        rw [List.map_cons, List.flatten_cons] at hb
        have hhead_w : (parseX (2 * P.r) w).head? = some (zWord (2 * P.r)) := by
          rcases List.exists_cons_of_ne_nil (pureWord_ne_nil hw) with ⟨c, cs, hcons⟩
          rw [hcons, List.cons_append] at hb
          rw [hcons, (List.cons.inj hb).1]
          rfl
        rcases pureWord_z_prefix hd_pool hw hhead_w with hzz | ⟨j, hj1, hjp, hj | hj⟩
        · rw [hzz] at hb
          have h2nd := (List.cons.inj hb).2
          have hT_head : T.head? = some (zWord (2 * P.r)) := by
            have := congrArg List.head? h2nd
            simpa using this.symm
          exact hT hT_head
        · rw [hj] at hb
          have hT_eq : T = List.replicate j [AB.a] ++ (wb'.map (parseX (2 * P.r))).flatten := by
            have := (List.cons.inj hb).2
            simpa [List.append_assoc] using this.symm
          have hrun₁ : leadingRun [AB.a] T % P.p = 0 := by
            rw [← ha]
            exact leadingARun_pureParse hd_pool hwa
          have hrun₂ : leadingRun [AB.a] ((wb'.map (parseX (2 * P.r))).flatten) % P.p = 0 :=
            leadingARun_pureParse hd_pool hwb'
          rw [hT_eq, leadingRun_replicate_add] at hrun₁
          have hmod_add : (j + leadingRun [AB.a] ((wb'.map (parseX (2 * P.r))).flatten)) % P.p =
              (j % P.p + leadingRun [AB.a] ((wb'.map (parseX (2 * P.r))).flatten) % P.p) % P.p :=
            Nat.add_mod _ _ _
          rw [hmod_add, hrun₂, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hjp] at hrun₁
          omega
        · rw [hj] at hb
          have hT_eq : T = List.replicate j [AB.a] ++
              zWord (2 * P.r) :: (wb'.map (parseX (2 * P.r))).flatten := by
            have := (List.cons.inj hb).2
            simpa [List.append_assoc] using this.symm
          have hrun₁ : leadingRun [AB.a] T % P.p = 0 := by
            rw [← ha]
            exact leadingARun_pureParse hd_pool hwa
          rw [hT_eq, leadingRun_append_of_head_ne (zWord_ne_a (2 * P.r)) j _] at hrun₁
          rw [Nat.mod_eq_of_lt hjp] at hrun₁
          omega
    rcases m with _ | _ | m'
    · exact hzero_case ws₁ ws₂ S' hws₁ hws₂ (by simpa using h₁) (by simpa using h₂) hS'
    · cases ws₂ with
      | nil => simp at h₂
      | cons w₂ ws₂' =>
        have hw₂ : PureWord P d e w₂ := hws₂ w₂ (by simp)
        have hws₂' : ∀ u ∈ ws₂', PureWord P d e u := fun u hu => hws₂ u (by simp [hu])
        rw [List.map_cons, List.flatten_cons] at h₂
        have hhead₂ : (parseX (2 * P.r) w₂).head? = some (zWord (2 * P.r)) := by
          rcases List.exists_cons_of_ne_nil (pureWord_ne_nil hw₂) with ⟨c, cs, hcons⟩
          rw [hcons, List.cons_append] at h₂
          rw [hcons, (List.cons.inj h₂).1]
          rfl
        have hzz : parseX (2 * P.r) w₂ = [zWord (2 * P.r), zWord (2 * P.r)] := by
          rcases pureWord_z_prefix hd_pool hw₂ hhead₂ with hzz | ⟨j, hj1, _, hj | hj⟩
          · exact hzz
          · exfalso
            rw [hj] at h₂
            have h2nd := (List.cons.inj h₂).2
            change List.replicate j [AB.a] ++ (ws₂'.map (parseX (2 * P.r))).flatten = _ at h2nd
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', hj'⟩
            rw [hj', List.replicate_succ] at h2nd
            exact zWord_ne_a (2 * P.r) (List.cons.inj h2nd).1.symm
          · exfalso
            rw [hj] at h₂
            have h2nd := (List.cons.inj h₂).2
            change (List.replicate j [AB.a] ++ [zWord (2 * P.r)]) ++
              (ws₂'.map (parseX (2 * P.r))).flatten = _ at h2nd
            rw [List.append_assoc] at h2nd
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', hj'⟩
            rw [hj', List.replicate_succ] at h2nd
            exact zWord_ne_a (2 * P.r) (List.cons.inj h2nd).1.symm
        rw [hzz] at h₂
        have h₂' : (ws₂'.map (parseX (2 * P.r))).flatten = S' := by
          have := (List.cons.inj (List.cons.inj h₂).2).2
          simpa using this
        exact hzero_case ws₂' ws₁ S' hws₂' hws₁ h₂' (by simpa using h₁) hS'
    · have strip_zz : ∀ wa, (∀ w ∈ wa, PureWord P d e w) →
          ∀ rest, (wa.map (parseX (2 * P.r))).flatten = zWord (2 * P.r) :: zWord (2 * P.r) :: rest →
          ∃ w wa', wa = w :: wa' ∧ (wa'.map (parseX (2 * P.r))).flatten = rest := by
        intro wa hwa rest hflat
        cases wa with
        | nil => simp at hflat
        | cons w wa' =>
          have hw := hwa w (by simp)
          rw [List.map_cons, List.flatten_cons] at hflat
          have hhead : (parseX (2 * P.r) w).head? = some (zWord (2 * P.r)) := by
            rcases List.exists_cons_of_ne_nil (pureWord_ne_nil hw) with ⟨c, cs, hcons⟩
            rw [hcons, List.cons_append] at hflat
            rw [hcons, (List.cons.inj hflat).1]
            rfl
          rcases pureWord_z_prefix hd_pool hw hhead with hzz | ⟨j, hj1, _, hj | hj⟩
          · rw [hzz] at hflat
            exact ⟨w, wa', rfl, (List.cons.inj (List.cons.inj hflat).2).2⟩
          · exfalso
            rw [hj] at hflat
            have h2nd := (List.cons.inj hflat).2
            change List.replicate j [AB.a] ++ (wa'.map (parseX (2 * P.r))).flatten = _ at h2nd
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', hj'⟩
            rw [hj', List.replicate_succ] at h2nd
            exact zWord_ne_a (2 * P.r) (List.cons.inj h2nd).1.symm
          · exfalso
            rw [hj] at hflat
            have h2nd := (List.cons.inj hflat).2
            change (List.replicate j [AB.a] ++ [zWord (2 * P.r)]) ++
              (wa'.map (parseX (2 * P.r))).flatten = _ at h2nd
            rw [List.append_assoc] at h2nd
            rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨j', hj'⟩
            rw [hj', List.replicate_succ] at h2nd
            exact zWord_ne_a (2 * P.r) (List.cons.inj h2nd).1.symm
      rw [List.replicate_succ, List.replicate_succ] at h₁ h₂
      simp only [List.cons_append] at h₁ h₂
      obtain ⟨w₁, ws₁', hws₁_eq, h₁'⟩ := strip_zz ws₁ hws₁ _ h₁
      obtain ⟨w₂, ws₂', hws₂_eq, h₂'⟩ := strip_zz ws₂ hws₂ _ h₂
      refine ih m' (by omega) ws₁' ws₂' S'
        (fun u hu => hws₁ u (by rw [hws₁_eq]; simp [hu]))
        (fun u hu => hws₂ u (by rw [hws₂_eq]; simp [hu]))
        h₁' h₂' hS'

private theorem not_VWord_in_collision {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB} {src dst : Fin m → Fin n}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r)
    (hd_inj : Function.Injective d)
    {ws₁ ws₂ : List (List AB)}
    (h₁ : ∀ w ∈ ws₁, PureWord P d e w)
    (h₂ : ∀ w ∈ ws₂, PureWord P d e w)
    (h₁_D : ∀ w ∈ ws₁, w ∈ D_bin P d e src dst)
    (h₂_D : ∀ w ∈ ws₂, w ∈ D_bin P d e src dst)
    (hflat : ws₁.flatten = ws₂.flatten)
    (hno_shared : ∀ p₁ q₁ p₂ q₂ : List (List AB),
      ws₁ = p₁ ++ q₁ → ws₂ = p₂ ++ q₂ → p₁ ≠ [] → q₁ ≠ [] → p₁.flatten ≠ p₂.flatten)
    (hne_head : ws₁.head? ≠ ws₂.head?) :
    ∀ w ∈ ws₁, ∀ v : Fin n, w ≠ VWord P (d v) := by
  have hr1 : 1 ≤ P.r := by have := P.hr; omega
  have hp29 : 29 ≤ P.p := P.p_ge_29
  have hda : ∀ v, d v ≠ [AB.a] := fun v => (tokenPool_mem_spec hr1 (hd_pool v)).2.2
  have hdz : ∀ v, d v ≠ zWord (2 * P.r) := fun v => (tokenPool_mem_spec hr1 (hd_pool v)).2.1
  have hSigma : (ws₁.map (parseX (2 * P.r))).flatten = (ws₂.map (parseX (2 * P.r))).flatten := by
    rw [← parseX_map_flatten hd_pool he_pool h₁_D, ← parseX_map_flatten hd_pool he_pool h₂_D, hflat]
  intro vw hvw v hvw_eq
  obtain ⟨pre₁, suf₁, hws₁⟩ := List.append_of_mem hvw
  have hvw_parse : parseX (2 * P.r) vw =
      List.replicate P.p [AB.a] ++ [zWord (2 * P.r), zWord (2 * P.r)] ++
        List.replicate (P.p - 3) [AB.a] ++ [d v] := by
    rw [hvw_eq]
    exact VWord_parseX P (tokenPool_mem_spec hr1 (hd_pool v)).1
  let pos := (pre₁.map (parseX (2 * P.r))).flatten.length + (P.p + 2 + (P.p - 3))
  have hSigma_drop : (ws₁.map (parseX (2 * P.r))).flatten.drop pos =
      d v :: (suf₁.map (parseX (2 * P.r))).flatten := by
    have hmap : ws₁.map (parseX (2 * P.r)) =
        pre₁.map (parseX (2 * P.r)) ++ [parseX (2 * P.r) vw] ++ suf₁.map (parseX (2 * P.r)) := by
      rw [hws₁]
      simp [List.append_assoc]
    have hsplit : (pre₁.map (parseX (2 * P.r))).flatten ++ parseX (2 * P.r) vw ++
        (suf₁.map (parseX (2 * P.r))).flatten =
        ((pre₁.map (parseX (2 * P.r))).flatten ++ List.replicate P.p [AB.a] ++
          [zWord (2 * P.r), zWord (2 * P.r)] ++ List.replicate (P.p - 3) [AB.a]) ++
          d v :: (suf₁.map (parseX (2 * P.r))).flatten := by
      rw [hvw_parse]
      simp [List.append_assoc]
    rw [hmap, List.flatten_append, List.flatten_append, List.flatten_singleton, hsplit]
    rw [List.drop_left' (by simp [pos]; omega)]
  have hpos_lt : pos < (ws₂.map (parseX (2 * P.r))).flatten.length := by
    rw [← hSigma]
    have hlen := congrArg List.length hSigma_drop
    rw [List.length_drop] at hlen
    simp only [List.length_cons] at hlen
    omega
  obtain ⟨preB, b, sufB, p₁, p₂, hws₂B, hb_eq, hp₂_ne, hp₁_len, hdrop₂⟩ :=
    flatten_split_at (ws₂.map (parseX (2 * P.r))) hpos_lt
  obtain ⟨pre₂, suf₂, w₂, hws₂, hpreB, hb, hsufB⟩ := list_map_split hws₂B
  subst hpreB hb hsufB
  have hw₂_pure : PureWord P d e w₂ := h₂ w₂ (by rw [hws₂]; simp)
  rw [← hSigma, hSigma_drop] at hdrop₂
  rcases List.exists_cons_of_ne_nil hp₂_ne with ⟨b₀, p₂', hp₂_cons⟩
  rw [hp₂_cons, List.cons_append] at hdrop₂
  have hb₀ : b₀ = d v := (List.cons.inj hdrop₂).1.symm
  subst hb₀
  have htail : p₂' ++ (suf₂.map (parseX (2 * P.r))).flatten =
      (suf₁.map (parseX (2 * P.r))).flatten := (List.cons.inj hdrop₂).2.symm
  have hdv_in_w₂ : d v ∈ parseX (2 * P.r) w₂ := by
    rw [hb_eq, hp₂_cons]; simp
  rcases hw₂_pure with ⟨hw₂G, hw₂_ndel⟩ | ⟨v', rfl⟩
  · obtain ⟨bs₀, hbs₀, hparse⟩ := parseX_G_set hw₂G
    have hdv_in_bs₀ : d v ∈ bs₀ := by
      rcases hparse with h0 | h0
      · rwa [h0] at hdv_in_w₂
      · rw [h0] at hdv_in_w₂
        simp only [List.append_assoc, List.mem_append, List.mem_replicate, List.mem_cons,
          List.mem_nil_iff, or_false] at hdv_in_w₂
        rcases hdv_in_w₂ with ⟨_, h⟩ | h | h
        · exact absurd h (hda v)
        · exact absurd h (hdz v)
        · exact h
    have hx_eq : ∃ j < P.p,
        bs₀ = [d v] ++ List.replicate j [AB.a] ∨
        bs₀ = [d v] ++ List.replicate j [AB.a] ++ [zWord (2 * P.r)] := by
      rcases hbs₀ with rfl | rfl | ⟨x, hx, j, hj, rfl | rfl⟩
      · exact absurd (List.mem_replicate.mp hdv_in_bs₀).2 (hda v)
      · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hdv_in_bs₀
        rcases hdv_in_bs₀ with ⟨_, h⟩ | h
        · exact absurd h (hda v)
        · exact absurd h (hdz v)
      · simp only [List.singleton_append, List.mem_cons, List.mem_replicate] at hdv_in_bs₀
        rcases hdv_in_bs₀ with rfl | ⟨_, h⟩
        · exact ⟨j, hj, Or.inl rfl⟩
        · exact absurd h (hda v)
      · simp only [List.singleton_append, List.mem_cons, List.mem_append,
          List.mem_replicate, List.mem_nil_iff, or_false] at hdv_in_bs₀
        rcases hdv_in_bs₀ with (rfl | ⟨_, h⟩) | h
        · exact ⟨j, hj, Or.inr rfl⟩
        · exact absurd h (hda v)
        · exact absurd h (hdz v)
    rcases hx_eq with ⟨j, hj, hbs₀_eq | hbs₀_eq⟩
    · -- `bs₀ = [d v] ++ replicate j [a]`. First check `p₁` cannot be `hWord`!
      have hp₁_nil : p₁ = [] := by
        rcases hparse with h0 | h0
        · rw [h0, hbs₀_eq] at hb_eq
          cases p₁ with
          | nil => rfl
          | cons a₁ p₁' =>
            exfalso
            simp only [List.cons_append, List.nil_append] at hb_eq
            have hmem_rep : d v ∈ List.replicate j [AB.a] := by
              rw [(List.cons.inj hb_eq).2]
              exact List.mem_append_right _ (by rw [hp₂_cons]; simp)
            exact hda v (List.mem_replicate.mp hmem_rep).2
        · exfalso
          rw [h0, hbs₀_eq] at hb_eq
          have hlen_p₁ : p₁.length = P.p + 1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hget := congrArg (fun l : List (List AB) => l[p₁.length]?) hb_eq
              have hr : (p₁ ++ p₂)[p₁.length]? = some (d v) := by rw [hp₂_cons]; simp
              rw [hr] at hget
              simp only [List.append_assoc] at hget
              by_cases hltp : p₁.length < P.p
              · rw [List.getElem?_append_left (by simp; omega)] at hget
                simp [hltp] at hget
                exact hda v hget.symm
              · have heqp : p₁.length = P.p := by omega
                rw [heqp, List.getElem?_append_right (by simp)] at hget
                simp at hget
                exact hdz v hget.symm
            · have hlt_len : p₁.length < (List.replicate P.p [AB.a] ++ [zWord (2 * P.r)] ++
                  ([d v] ++ List.replicate j [AB.a])).length := by
                rw [hb_eq, hp₂_cons]; simp
              have hget := congrArg (fun l : List (List AB) => l[p₁.length]?) hb_eq
              have hr : (p₁ ++ p₂)[p₁.length]? = some (d v) := by rw [hp₂_cons]; simp
              rw [hr] at hget
              simp only [List.append_assoc] at hget hlt_len ⊢
              rw [List.getElem?_append_right (by simp; omega)] at hget
              simp only [List.length_replicate, List.singleton_append] at hget
              rw [show p₁.length - P.p = (p₁.length - P.p - 1) + 1 by omega,
                List.getElem?_cons_succ,
                show p₁.length - P.p - 1 = (p₁.length - P.p - 2) + 1 by omega,
                List.getElem?_cons_succ] at hget
              have hmem_rep : d v ∈ List.replicate j [AB.a] :=
                List.mem_iff_getElem?.mpr ⟨p₁.length - P.p - 2, hget⟩
              exact hda v (List.mem_replicate.mp hmem_rep).2
          -- Compare index `pos - 1` in `Σword`!
          have hget₁ : ((ws₁.map (parseX (2 * P.r))).flatten)[pos - 1]? = some [AB.a] := by
            have hmap : ws₁.map (parseX (2 * P.r)) =
                pre₁.map (parseX (2 * P.r)) ++ [parseX (2 * P.r) vw] ++
                  suf₁.map (parseX (2 * P.r)) := by
              rw [hws₁]; simp [List.append_assoc]
            rw [hmap, List.flatten_append, List.flatten_append, List.flatten_singleton, hvw_parse]
            simp only [List.append_assoc]
            rw [List.getElem?_append_right (by simp [pos]; omega)]
            have hidx : pos - 1 - (pre₁.map (parseX (2 * P.r))).flatten.length = P.p + 2 + (P.p - 4) := by
              dsimp [pos]; omega
            rw [hidx]
            rw [List.getElem?_append_right (by simp; omega)]
            simp only [List.length_replicate, List.cons_append, List.nil_append]
            rw [show P.p + 2 + (P.p - 4) - P.p = (P.p - 4) + 1 + 1 by omega]
            rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
            rw [List.getElem?_append_left (by simp; omega)]
            simp [show P.p - 4 < P.p - 3 by omega]
          have hget₂ : ((ws₂.map (parseX (2 * P.r))).flatten)[pos - 1]? = some (zWord (2 * P.r)) := by
            have hmap : ws₂.map (parseX (2 * P.r)) =
                pre₂.map (parseX (2 * P.r)) ++ [parseX (2 * P.r) w₂] ++
                  suf₂.map (parseX (2 * P.r)) := by
              rw [hws₂]; simp [List.append_assoc]
            rw [hmap, List.flatten_append, List.flatten_append, List.flatten_singleton, h0, hbs₀_eq]
            simp only [List.append_assoc]
            have hge2 : (pre₂.map (parseX (2 * P.r))).flatten.length + P.p = pos - 1 := by
              omega
            rw [List.getElem?_append_right (by omega)]
            rw [show pos - 1 - (pre₂.map (parseX (2 * P.r))).flatten.length = P.p by omega]
            rw [List.getElem?_append_right (by simp)]
            simp
          rw [hSigma, hget₂] at hget₁
          exact zWord_ne_a (2 * P.r) (Option.some.inj hget₁)
      subst hp₁_nil
      have h0' : parseX (2 * P.r) w₂ = [d v] ++ List.replicate j [AB.a] := by
        rcases hparse with h0 | h0
        · rw [h0, hbs₀_eq]
        · exfalso
          rw [h0, hbs₀_eq] at hb_eq
          simp only [List.nil_append, hp₂_cons, List.append_assoc] at hb_eq
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m', hm'⟩
          rw [hm', List.replicate_succ, List.cons_append] at hb_eq
          exact hda v (List.cons.inj hb_eq).1.symm
      have hp₂'_eq : p₂' = List.replicate j [AB.a] := by
        rw [h0', hp₂_cons] at hb_eq
        simpa using (List.cons.inj hb_eq).2.symm
      rw [hp₂'_eq] at htail
      have hj1 : 1 ≤ j := by
        by_contra hj0
        have hj_eq : j = 0 := by omega
        subst hj_eq
        apply hw₂_ndel
        have hw₂_eq : w₂ = d v := by
          rw [← parseX_flatten (2 * P.r) w₂, h0']
          simp
        simp only [delWords, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        left
        exact ⟨v, Or.inl hw₂_eq⟩
      have hsuf₂_pure : ∀ u ∈ suf₂, PureWord P d e u := fun u hu => h₂ u (by rw [hws₂]; simp [hu])
      have hsuf₁_pure : ∀ u ∈ suf₁, PureWord P d e u := fun u hu => h₁ u (by rw [hws₁]; simp [hu])
      have hrun₁ := leadingARun_pureParse hd_pool hsuf₁_pure
      have hrun₂ := leadingARun_pureParse hd_pool hsuf₂_pure
      rw [← htail, leadingRun_replicate_add, Nat.add_mod, hrun₂, add_zero, Nat.mod_mod,
        Nat.mod_eq_of_lt hj] at hrun₁
      omega
    · -- `bs₀ = [d v] ++ replicate j [a] ++ [zWord]`
      have hp₁_nil : p₁ = [] := by
        rcases hparse with h0 | h0
        · rw [h0, hbs₀_eq] at hb_eq
          cases p₁ with
          | nil => rfl
          | cons a₁ p₁' =>
            exfalso
            have hget := congrArg (fun l : List (List AB) => l[(a₁ :: p₁').length]?) hb_eq
            have hr : ((a₁ :: p₁') ++ p₂)[(a₁ :: p₁').length]? = some (d v) := by
              rw [hp₂_cons]; simp
            rw [hr] at hget
            rw [List.append_assoc] at hget
            simp only [List.singleton_append, List.length_cons,
              List.getElem?_cons_succ] at hget
            by_cases hltj : p₁'.length < j
            · rw [List.getElem?_append_left (by simp; omega)] at hget
              simp [hltj] at hget
              exact hda v hget.symm
            · rw [List.getElem?_append_right (by simp; omega)] at hget
              simp only [List.length_replicate] at hget
              by_cases heqj : p₁'.length - j = 0
              · rw [heqj] at hget; simp at hget; exact hdz v hget.symm
              · rw [show p₁'.length - j = (p₁'.length - j - 1) + 1 by omega,
                  List.getElem?_cons_succ] at hget
                simp at hget
        · exfalso
          rw [h0, hbs₀_eq] at hb_eq
          have hlen_p₁ : p₁.length = P.p + 1 := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hget := congrArg (fun l : List (List AB) => l[p₁.length]?) hb_eq
              have hr : (p₁ ++ p₂)[p₁.length]? = some (d v) := by rw [hp₂_cons]; simp
              rw [hr] at hget
              simp only [List.append_assoc] at hget
              by_cases hltp : p₁.length < P.p
              · rw [List.getElem?_append_left (by simp; omega)] at hget
                simp [hltp] at hget
                exact hda v hget.symm
              · have heqp : p₁.length = P.p := by omega
                rw [heqp, List.getElem?_append_right (by simp)] at hget
                simp at hget
                exact hdz v hget.symm
            · have hlt_len : p₁.length < (List.replicate P.p [AB.a] ++ [zWord (2 * P.r)] ++
                  ([d v] ++ List.replicate j [AB.a] ++ [zWord (2 * P.r)])).length := by
                rw [hb_eq, hp₂_cons]; simp
              have hget := congrArg (fun l : List (List AB) => l[p₁.length]?) hb_eq
              have hr : (p₁ ++ p₂)[p₁.length]? = some (d v) := by rw [hp₂_cons]; simp
              rw [hr] at hget
              simp only [List.append_assoc] at hget hlt_len ⊢
              rw [List.getElem?_append_right (by simp; omega)] at hget
              simp only [List.length_replicate, List.singleton_append] at hget
              rw [show p₁.length - P.p = (p₁.length - P.p - 1) + 1 by omega,
                List.getElem?_cons_succ,
                show p₁.length - P.p - 1 = (p₁.length - P.p - 2) + 1 by omega,
                List.getElem?_cons_succ] at hget
              have hlt' : p₁.length - (P.p + 2) ≤ j := by simp at hlt_len; omega
              have hsub2 : p₁.length - P.p - 2 = p₁.length - (P.p + 2) := by omega
              rw [hsub2] at hget
              by_cases hltj : p₁.length - (P.p + 2) < j
              · rw [List.getElem?_append_left (by simp; omega)] at hget
                simp [hltj] at hget
                exact hda v hget.symm
              · have heqj : p₁.length - (P.p + 2) = j := by omega
                rw [heqj, List.getElem?_append_right (by simp)] at hget
                simp at hget
                exact hdz v hget.symm
          have hget₁ : ((ws₁.map (parseX (2 * P.r))).flatten)[pos - 1]? = some [AB.a] := by
            have hmap : ws₁.map (parseX (2 * P.r)) =
                pre₁.map (parseX (2 * P.r)) ++ [parseX (2 * P.r) vw] ++
                  suf₁.map (parseX (2 * P.r)) := by
              rw [hws₁]; simp [List.append_assoc]
            rw [hmap, List.flatten_append, List.flatten_append, List.flatten_singleton, hvw_parse]
            simp only [List.append_assoc]
            rw [List.getElem?_append_right (by simp [pos]; omega)]
            have hidx : pos - 1 - (pre₁.map (parseX (2 * P.r))).flatten.length = P.p + 2 + (P.p - 4) := by
              dsimp [pos]; omega
            rw [hidx, List.getElem?_append_right (by simp; omega)]
            simp only [List.length_replicate, List.cons_append, List.nil_append]
            rw [show P.p + 2 + (P.p - 4) - P.p = (P.p - 4) + 1 + 1 by omega]
            rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
            rw [List.getElem?_append_left (by simp; omega)]
            simp [show P.p - 4 < P.p - 3 by omega]
          have hget₂ : ((ws₂.map (parseX (2 * P.r))).flatten)[pos - 1]? = some (zWord (2 * P.r)) := by
            have hmap : ws₂.map (parseX (2 * P.r)) =
                pre₂.map (parseX (2 * P.r)) ++ [parseX (2 * P.r) w₂] ++
                  suf₂.map (parseX (2 * P.r)) := by
              rw [hws₂]; simp [List.append_assoc]
            rw [hmap, List.flatten_append, List.flatten_append, List.flatten_singleton, h0, hbs₀_eq]
            simp only [List.append_assoc]
            have hge2 : (pre₂.map (parseX (2 * P.r))).flatten.length + P.p = pos - 1 := by omega
            rw [List.getElem?_append_right (by omega)]
            rw [show pos - 1 - (pre₂.map (parseX (2 * P.r))).flatten.length = P.p by omega]
            rw [List.getElem?_append_right (by simp)]
            simp
          rw [hSigma, hget₂] at hget₁
          exact zWord_ne_a (2 * P.r) (Option.some.inj hget₁)
      subst hp₁_nil
      have h0' : parseX (2 * P.r) w₂ = [d v] ++ List.replicate j [AB.a] ++ [zWord (2 * P.r)] := by
        rcases hparse with h0 | h0
        · rw [h0, hbs₀_eq]
        · exfalso
          rw [h0, hbs₀_eq] at hb_eq
          simp only [List.nil_append, hp₂_cons, List.append_assoc] at hb_eq
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : P.p ≠ 0) with ⟨m', hm'⟩
          rw [hm', List.replicate_succ, List.cons_append] at hb_eq
          exact hda v (List.cons.inj hb_eq).1.symm
      have hp₂'_eq : p₂' = List.replicate j [AB.a] ++ [zWord (2 * P.r)] := by
        rw [h0', hp₂_cons] at hb_eq
        simpa [List.append_assoc] using (List.cons.inj hb_eq).2.symm
      rw [hp₂'_eq] at htail
      have hsuf₁_pure : ∀ u ∈ suf₁, PureWord P d e u := fun u hu => h₁ u (by rw [hws₁]; simp [hu])
      have hsuf₂_pure : ∀ u ∈ suf₂, PureWord P d e u := fun u hu => h₂ u (by rw [hws₂]; simp [hu])
      by_cases hj0 : j = 0
      · subst hj0
        simp only [List.replicate_zero, List.nil_append, List.singleton_append] at htail
        set suf₂_flat := (suf₂.map (parseX (2 * P.r))).flatten
        obtain ⟨hS'_head, hS'_eq⟩ := drop_leadingRun (zWord (2 * P.r)) suf₂_flat
        set m := leadingRun (zWord (2 * P.r)) suf₂_flat
        set S' := suf₂_flat.drop m
        have hflat₂ : (suf₂.map (parseX (2 * P.r))).flatten =
            List.replicate m (zWord (2 * P.r)) ++ S' := hS'_eq
        have hflat₁ : (suf₁.map (parseX (2 * P.r))).flatten =
            List.replicate (m + 1) (zWord (2 * P.r)) ++ S' := by
          rw [← htail]
          rw [hS'_eq, List.replicate_succ, List.cons_append]
        exact zRun_parity_contradiction hd_pool m suf₂ suf₁ S' hsuf₂_pure hsuf₁_pure
          hflat₂ hflat₁ hS'_head
      · have hj1 : 1 ≤ j := by omega
        have hrun₁ := leadingARun_pureParse hd_pool hsuf₁_pure
        rw [← htail, List.append_assoc, List.cons_append,
          leadingRun_append_of_head_ne (zWord_ne_a (2 * P.r)) j _] at hrun₁
        have : j % P.p = j := Nat.mod_eq_of_lt hj
        omega
  · -- `w₂ = VWord P (d v')`
    have hdX' := (tokenPool_mem_spec hr1 (hd_pool v')).1
    rw [VWord_parseX P hdX'] at hdv_in_w₂ hb_eq
    have hv_eq : v' = v := by
      simp only [List.append_assoc, List.mem_append, List.mem_replicate, List.mem_cons,
        List.mem_nil_iff, or_false, or_self] at hdv_in_w₂
      rcases hdv_in_w₂ with ⟨_, h⟩ | h | ⟨_, h⟩ | h
      · exact absurd h (hda v)
      · exact absurd h (hdz v)
      · exact absurd h (hda v)
      · exact (hd_inj h).symm
    subst v'
    have hp₁_eq : p₁.length = P.p + 2 + (P.p - 3) := by
      by_contra hne
      have hlt : p₁.length < P.p + 2 + (P.p - 3) := by
        have hlt_len : p₁.length < (List.replicate P.p [AB.a] ++ [zWord (2 * P.r), zWord (2 * P.r)] ++
            List.replicate (P.p - 3) [AB.a] ++ [d v]).length := by
          rw [hb_eq, hp₂_cons]; simp
        simp at hlt_len
        omega
      have hget := congrArg (fun l : List (List AB) => l[p₁.length]?) hb_eq
      have hr : (p₁ ++ p₂)[p₁.length]? = some (d v) := by rw [hp₂_cons]; simp
      rw [hr] at hget
      simp only [List.append_assoc] at hget
      by_cases h1 : p₁.length < P.p
      · rw [List.getElem?_append_left (by simp; omega)] at hget
        simp [h1] at hget
        exact hda v hget.symm
      · by_cases h2' : p₁.length < P.p + 2
        · rw [List.getElem?_append_right (by simp; omega)] at hget
          simp only [List.length_replicate] at hget
          have hidx : p₁.length - P.p = 0 ∨ p₁.length - P.p = 1 := by omega
          rcases hidx with h0 | h1'
          · rw [h0] at hget; simp at hget; exact hdz v hget.symm
          · rw [h1'] at hget; simp at hget; exact hdz v hget.symm
        · rw [List.getElem?_append_right (by simp; omega)] at hget
          simp only [List.length_replicate, List.cons_append, List.nil_append] at hget
          rw [show p₁.length - P.p = (p₁.length - P.p - 2) + 1 + 1 by omega,
            List.getElem?_cons_succ, List.getElem?_cons_succ] at hget
          rw [List.getElem?_append_left (by simp; omega)] at hget
          simp [show p₁.length - P.p - 2 < P.p - 3 by omega] at hget
          exact hda v hget.symm
    have hlen_pre : (pre₁.map (parseX (2 * P.r))).flatten.length =
        (pre₂.map (parseX (2 * P.r))).flatten.length := by
      dsimp [pos] at hp₁_len
      omega
    have hpref₁ : (pre₁.map (parseX (2 * P.r))).flatten <+: (ws₁.map (parseX (2 * P.r))).flatten := by
      rw [hws₁]; simp
    have hpref₂ : (pre₂.map (parseX (2 * P.r))).flatten <+: (ws₁.map (parseX (2 * P.r))).flatten := by
      rw [hSigma, hws₂]; simp [List.append_assoc]
    have hpre_parse_eq : (pre₁.map (parseX (2 * P.r))).flatten =
        (pre₂.map (parseX (2 * P.r))).flatten := by
      rcases hpref₁ with ⟨s₁, hs₁⟩
      rcases hpref₂ with ⟨s₂, hs₂⟩
      exact (List.append_inj (hs₁.trans hs₂.symm) hlen_pre).1
    have hpre_flat : pre₁.flatten = pre₂.flatten := by
      have hf := congrArg List.flatten hpre_parse_eq
      rw [← parseX_map_flatten hd_pool he_pool (fun w hw => h₁_D w (by rw [hws₁]; simp [hw])),
        ← parseX_map_flatten hd_pool he_pool (fun w hw => h₂_D w (by rw [hws₂]; simp [hw])),
        parseX_flatten, parseX_flatten] at hf
      exact hf
    cases pre₁ with
    | nil =>
      have hpre₂_nil : pre₂ = [] := by
        cases pre₂ with
        | nil => rfl
        | cons u us =>
          exfalso
          simp only [List.flatten_nil, List.flatten_cons] at hpre_flat
          exact D_bin_ne_nil (h₂_D u (by rw [hws₂]; simp))
            (List.append_eq_nil_iff.mp hpre_flat.symm).1
      subst hpre₂_nil
      simp only [List.nil_append, List.singleton_append] at hws₁ hws₂
      rw [hws₁, hws₂] at hne_head
      simp only [List.head?_cons, ne_eq, Option.some.injEq] at hne_head
      exact hne_head hvw_eq
    | cons u us =>
      exact hno_shared (u :: us) (vw :: suf₁) pre₂ (VWord P (d v) :: suf₂)
        (by simpa [List.append_assoc] using hws₁)
        (by simpa [List.append_assoc] using hws₂)
        (by simp) (by simp) hpre_flat

/-- Unique decipherability of `D_bin` (`IsCode (D_bin : Set (List AB))`), Section 4.1. -/
theorem D_bin_isCode {P : BinaryParams} {n m : ℕ}
    {d : Fin n → List AB} {e : Fin m → List AB} {src dst : Fin m → Fin n}
    (hd_pool : ∀ v, d v ∈ tokenPool P.r) (he_pool : ∀ i, e i ∈ tokenPool P.r)
    (hd_inj : Function.Injective d) (he_inj : Function.Injective e)
    (hde_disj : ∀ v i, d v ≠ e i) (hsrc_dst : ∀ i, src i ≠ dst i) :
    IsCode (D_bin P d e src dst : Set (List AB)) := by
  refine ⟨fun w hw => D_bin_ne_nil hw, ?_⟩
  intro ws₁ ws₂ h₁ h₂ hflat
  induction hlen : ws₁.flatten.length using Nat.strong_induction_on generalizing ws₁ ws₂ with
  | _ N ih =>
    subst hlen
    cases ws₁ with
    | nil =>
      cases ws₂ with
      | nil => rfl
      | cons w₂ rest₂ =>
        exfalso
        simp only [List.flatten_nil, List.flatten_cons] at hflat
        exact D_bin_ne_nil (h₂ w₂ (by simp)) (List.append_eq_nil_iff.mp hflat.symm).1
    | cons w₁ rest₁ =>
      cases ws₂ with
      | nil =>
        exfalso
        simp only [List.flatten_cons, List.flatten_nil] at hflat
        exact D_bin_ne_nil (h₁ w₁ (by simp)) (List.append_eq_nil_iff.mp hflat).1
      | cons w₂ rest₂ =>
        by_cases hw_eq : w₁ = w₂
        · subst hw_eq
          have htail_flat : rest₁.flatten = rest₂.flatten := List.append_cancel_left hflat
          have hlt : rest₁.flatten.length < (w₁ :: rest₁).flatten.length := by
            have hne := D_bin_ne_nil (h₁ w₁ (by simp))
            have hpos := List.length_pos_iff.mpr hne
            simp [List.flatten_cons]
            omega
          have hrest := ih rest₁.flatten.length hlt rest₁ rest₂
            (fun w hw => h₁ w (by simp [hw])) (fun w hw => h₂ w (by simp [hw])) htail_flat rfl
          rw [hrest]
        · exfalso
          have hno_shared : ∀ p₁ q₁ p₂ q₂ : List (List AB),
              w₁ :: rest₁ = p₁ ++ q₁ → w₂ :: rest₂ = p₂ ++ q₂ → p₁ ≠ [] → q₁ ≠ [] →
              p₁.flatten ≠ p₂.flatten := by
            intro p₁ q₁ p₂ q₂ hp₁ hp₂ hp₁_ne hq₁_ne hp_flat
            have hq₁_pos : 0 < q₁.flatten.length := by
              rcases List.exists_cons_of_ne_nil hq₁_ne with ⟨q, qs, rfl⟩
              have hq_mem : q ∈ w₁ :: rest₁ := by rw [hp₁]; simp
              have hq_ne := D_bin_ne_nil (h₁ q hq_mem)
              simp [List.length_pos_iff.mpr hq_ne]
            have hp₁_lt : p₁.flatten.length < (w₁ :: rest₁).flatten.length := by
              have hlen_eq : (w₁ :: rest₁).flatten.length = p₁.flatten.length + q₁.flatten.length := by
                rw [hp₁, List.flatten_append, List.length_append]
              omega
            have hp_eq := ih p₁.flatten.length hp₁_lt p₁ p₂
              (fun w hw => h₁ w (by rw [hp₁]; simp [hw]))
              (fun w hw => h₂ w (by rw [hp₂]; simp [hw]))
              hp_flat rfl
            rcases List.exists_cons_of_ne_nil hp₁_ne with ⟨a, as, rfl⟩
            have hp₂_ne : p₂ ≠ [] := by
              intro hnil
              rw [hnil] at hp_eq
              cases hp_eq
            rcases List.exists_cons_of_ne_nil hp₂_ne with ⟨b, bs, rfl⟩
            have hw₁a : w₁ = a := by
              have := congrArg List.head? hp₁
              simpa using this
            have hw₂b : w₂ = b := by
              have := congrArg List.head? hp₂
              simpa using this
            have hab : a = b := (List.cons.inj hp_eq).1
            exact hw_eq (hw₁a.trans (hab.trans hw₂b.symm))
          have hno_shared_sym : ∀ p₂ q₂ p₁ q₁ : List (List AB),
              w₂ :: rest₂ = p₂ ++ q₂ → w₁ :: rest₁ = p₁ ++ q₁ → p₂ ≠ [] → q₂ ≠ [] →
              p₂.flatten ≠ p₁.flatten := by
            intro p₂ q₂ p₁ q₁ hp₂ hp₁ hp₂_ne hq₂_ne hp_flat
            have hq₁_ne : q₁ ≠ [] := by
              intro hnil
              rw [hnil, List.append_nil] at hp₁
              have hlen1 : p₁.flatten.length = (w₁ :: rest₁).flatten.length := by rw [hp₁]
              have hq₂_pos : 0 < q₂.flatten.length := by
                rcases List.exists_cons_of_ne_nil hq₂_ne with ⟨q, qs, rfl⟩
                have hq_mem : q ∈ w₂ :: rest₂ := by rw [hp₂]; simp
                have hq_ne := D_bin_ne_nil (h₂ q hq_mem)
                simp [List.length_pos_iff.mpr hq_ne]
              have hlen2 : p₂.flatten.length < (w₂ :: rest₂).flatten.length := by
                rw [hp₂, List.flatten_append, List.length_append]
                omega
              rw [← hflat, ← hlen1, ← hp_flat] at hlen2
              exact lt_irrefl _ hlen2
            have hp₁_ne : p₁ ≠ [] := by
              intro hnil
              rw [hnil] at hp_flat
              rcases List.exists_cons_of_ne_nil hp₂_ne with ⟨b, bs, rfl⟩
              have hb_mem : b ∈ w₂ :: rest₂ := by rw [hp₂]; simp
              exact D_bin_ne_nil (h₂ b hb_mem) (List.append_eq_nil_iff.mp hp_flat).1
            exact hno_shared p₁ q₁ p₂ q₂ hp₁ hp₂ hp₁_ne hq₁_ne hp_flat.symm
          have hne_head : (w₁ :: rest₁).head? ≠ (w₂ :: rest₂).head? := by
            simp [hw_eq]
          have hne_head_sym : (w₂ :: rest₂).head? ≠ (w₁ :: rest₁).head? := by
            simp [Ne.symm hw_eq]
          have hno_e₁ := not_edgeWord_in_collision hd_pool he_pool hd_inj he_inj hde_disj hsrc_dst
            h₁ h₂ hflat hno_shared hne_head
          have hno_e₂ := not_edgeWord_in_collision hd_pool he_pool hd_inj he_inj hde_disj hsrc_dst
            h₂ h₁ hflat.symm hno_shared_sym hne_head_sym
          have hpure₁ : ∀ w ∈ w₁ :: rest₁, PureWord P d e w := by
            intro w hw
            rcases mem_D_bin_classify (h₁ w hw) with hG | hV | ⟨i, hU⟩ | ⟨i, hW⟩
            · exact Or.inl hG
            · exact Or.inr hV
            · exact absurd hU ((hno_e₁ w hw).1 i)
            · exact absurd hW ((hno_e₁ w hw).2 i)
          have hpure₂ : ∀ w ∈ w₂ :: rest₂, PureWord P d e w := by
            intro w hw
            rcases mem_D_bin_classify (h₂ w hw) with hG | hV | ⟨i, hU⟩ | ⟨i, hW⟩
            · exact Or.inl hG
            · exact Or.inr hV
            · exact absurd hU ((hno_e₂ w hw).1 i)
            · exact absurd hW ((hno_e₂ w hw).2 i)
          have hno_v₁ := not_VWord_in_collision hd_pool he_pool hd_inj hpure₁ hpure₂ h₁ h₂ hflat
            hno_shared hne_head
          have hno_v₂ := not_VWord_in_collision hd_pool he_pool hd_inj hpure₂ hpure₁ h₂ h₁ hflat.symm
            hno_shared_sym hne_head_sym
          have hG₁ : ∀ w ∈ w₁ :: rest₁, w ∈ (G_set P : Set (List AB)) := by
            intro w hw
            rcases hpure₁ w hw with ⟨hG, _⟩ | ⟨v, hV⟩
            · exact hG
            · exact absurd hV (hno_v₁ w hw v)
          have hG₂ : ∀ w ∈ w₂ :: rest₂, w ∈ (G_set P : Set (List AB)) := by
            intro w hw
            rcases hpure₂ w hw with ⟨hG, _⟩ | ⟨v, hV⟩
            · exact hG
            · exact absurd hV (hno_v₂ w hw v)
          have hws_eq := (G_set_isCode P).unique hG₁ hG₂ hflat
          exact hw_eq (List.cons.inj hws_eq).1

end ComplexityFMCInclusion

