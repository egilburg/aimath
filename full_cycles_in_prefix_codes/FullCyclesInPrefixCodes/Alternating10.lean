module

public import FullCyclesInPrefixCodes.Defs
public import FullCyclesInPrefixCodes.CodeFoundations
public import FullCyclesInPrefixCodes.ThreeCycleGen
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

set_option autoImplicit false

/-!
# Degree-10 binary prefix code with simultaneous letter-order equality `m_a = m_b = 20` (§14)

Formalizes the explicit 74-state complete binary DFA (`alternating10.csv`, states `0..73`):
- All tables are encoded as two-level `q / 10, q % 10` matches so kernel reduction is shallow
  and fast across all independent kernels.
- Complete, `sorry`-free Vandermonde proof of `invSignFn_comp_perm`.
- Accessibility of all 74 states, acyclicity of `Q \ {0}` (max edge path `26`),
  `EventuallyReturns` (`N = 28`), finite maximal prefix code property.
- Both letters `a` (`0`) and `b` (`1`) have exact order `20 = 2d`.
- Exact 22-image closure and parity gauge proving `d = 10` and `G(X) ≤ Alt_{10}`.
- Words `ba` and `(aabbababa)^7` induce `(0 5 21 19 46)(1 9 30 50 59)` and `(5 46 30)`,
  whose 5 conjugates connect all 10 points, hence `G(X) = Alt_{10}` (no 10-cycle).
-/

namespace FullCyclesInPrefixCodes

open Equiv Equiv.Perm

/-! ### Reusable inversion-sign lemma via Vandermonde determinant -/

/-- Inversion parity of a list of natural numbers as a sign in `ℤˣ`. -/
def invSignList : List ℕ → ℤˣ
  | [] => 1
  | x :: xs => (-1 : ℤˣ) ^ (xs.countP (fun y => decide (y < x))) * invSignList xs

/-- Ordered-pair inversion sign of `f : Fin n → ℕ`. -/
def invSignFn {n : ℕ} (f : Fin n → ℕ) : ℤˣ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, if f j < f i then (-1 : ℤˣ) else 1

/-- Multiplicative sign of a nonzero integer in `ℤˣ`. -/
private def intSignU (z : ℤ) : ℤˣ := if z < 0 then -1 else 1

private theorem intSignU_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    intSignU (a * b) = intSignU a * intSignU b := by
  dsimp [intSignU]
  have ha' : a < 0 ∨ 0 < a := lt_or_gt_of_ne ha
  have hb' : b < 0 ∨ 0 < b := lt_or_gt_of_ne hb
  rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2
  · rw [ite_eq_right (not_lt_of_gt (mul_pos_of_neg_of_neg h1 h2)), ite_eq_left h1, ite_eq_left h2]; decide
  · rw [ite_eq_left (mul_neg_of_neg_of_pos h1 h2), ite_eq_left h1, ite_eq_right (not_lt_of_gt h2)]; decide
  · rw [ite_eq_left (mul_neg_of_pos_of_neg h1 h2), ite_eq_right (not_lt_of_gt h1), ite_eq_left h2]; decide
  · rw [ite_eq_right (not_lt_of_gt (mul_pos h1 h2)), ite_eq_right (not_lt_of_gt h1), ite_eq_right (not_lt_of_gt h2)]; decide

private theorem intSignU_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    intSignU (∏ i ∈ s, f i) = ∏ i ∈ s, intSignU (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intSignU]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hps : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [intSignU_mul hfa hps, ih hfs]

theorem invSignFn_comp_perm {n : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f)
    (g : Perm (Fin n)) :
    invSignFn (f ∘ g) = invSignFn f * Perm.sign g := by
  let v : Fin n → ℤ := fun i => (f i : ℤ)
  have hv_inj : Function.Injective v := fun a b h => hf (Int.ofNat.inj h)
  have hdet_eq : Matrix.det (Matrix.vandermonde (v ∘ g)) =
      (Perm.sign g : ℤ) * Matrix.det (Matrix.vandermonde v) := by
    have : Matrix.vandermonde (v ∘ g) = (Matrix.vandermonde v).submatrix g id := rfl
    rw [this, Matrix.det_permute g (Matrix.vandermonde v)]; rfl
  have hdet_sign : ∀ u : Fin n → ℕ, Function.Injective u →
      intSignU (Matrix.det (Matrix.vandermonde (fun i => (u i : ℤ)))) = invSignFn u := by
    intro u hu
    rw [Matrix.det_vandermonde]
    rw [intSignU_prod _ _ fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (fun he : (u j : ℤ) = (u i : ℤ) =>
        (Finset.mem_Ioi.mp hj).ne' (hu (Int.ofNat.inj he)))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [intSignU_prod _ _ fun j hj => sub_ne_zero.mpr (fun he : (u j : ℤ) = (u i : ℤ) =>
      (Finset.mem_Ioi.mp hj).ne' (hu (Int.ofNat.inj he)))]
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp [intSignU]
    have : (u j : ℤ) - (u i : ℤ) < 0 ↔ u j < u i := by omega
    simp [this]
  have hne : Matrix.det (Matrix.vandermonde v) ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact hv_inj
  have hfg_inj : Function.Injective (f ∘ g) := hf.comp g.injective
  have hlhs := hdet_sign (f ∘ g) hfg_inj
  have hrhs := hdet_sign f hf
  have hs := congrArg intSignU hdet_eq
  rw [show (fun i => ((f ∘ g) i : ℤ)) = v ∘ g from rfl] at hlhs
  rw [hlhs, intSignU_mul (Units.ne_zero _) hne, hrhs] at hs
  have hsign_u : intSignU (Perm.sign g : ℤ) = Perm.sign g := by
    rcases Int.units_eq_one_or (Perm.sign g) with h | h <;> simp [h, intSignU]
  rw [hsign_u, mul_comm] at hs
  exact hs

theorem invSignList_ofFn {n : ℕ} (f : Fin n → ℕ) :
    invSignList (List.ofFn f) = invSignFn f := by
  induction n with
  | zero => simp [invSignList, invSignFn]
  | succ n ih =>
    rw [List.ofFn_succ, invSignList, ih (fun i => f i.succ)]
    unfold invSignFn
    rw [Fin.prod_univ_succ]
    congr 1
    · have h1 : Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.image Fin.succ := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun hj => Fin.cases (fun h => absurd h (by simp)) (fun k _ => ⟨k, rfl⟩) j hj,
          fun ⟨k, hk⟩ => hk ▸ Fin.succ_pos k⟩
      rw [h1, Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
      rw [← Finset.prod_filter (s := Finset.univ) (p := fun j : Fin n => f j.succ < f 0)
        (f := fun _ => (-1 : ℤˣ)), Finset.prod_const]
      congr 1
      rw [List.countP_ofFn]
      have hcard : ((Finset.univ.filter (fun j : Fin n => f j.succ < f 0)).card) =
          (List.finRange n |>.countP (fun j => decide (f j.succ < f 0))) := by
        rw [List.countP_eq_length_filter]
        have : ∀ l : List (Fin n), l.Nodup →
            (l.filter (fun j => decide (f j.succ < f 0))).length =
            (l.toFinset.filter (fun j => f j.succ < f 0)).card := fun l hl => by
          rw [← List.toFinset_card_of_nodup (hl.filter _)]
          congr 1; ext j; simp
        rw [this (List.finRange n) (List.nodup_finRange n)]
        congr 1; ext j; simp
      rw [hcard]
      simp only [List.countP_eq_length_filter]
      rfl
    · refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : Finset.Ioi i.succ = (Finset.Ioi i).image Fin.succ := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_image]
        exact ⟨fun hj => Fin.cases (fun h => absurd h (by simp)) (fun k hk =>
            ⟨k, by simpa using hk, rfl⟩) j hj,
          fun ⟨k, hk, heq⟩ => heq ▸ by simpa using hk⟩
      rw [h1, Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective _ h)]

/-- Corollary for `List.map`: if `l` is strictly sorted (`Nodup`, length `n`) and `g : Perm (Fin n)`
sends `l` to a reordered list via `f : ℕ → ℕ`, then `invSignList (l.map f) = Perm.sign g`! -/
theorem invSignList_map_perm_of_sorted {n : ℕ} {l : List ℕ} (hlen : l.length = n)
    (hsort : l.Pairwise (· < ·)) (f : ℕ → ℕ) (g : Perm (Fin n))
    (hact : ∀ i : Fin n, f (l[i.val]'(by omega)) = l[(g i).val]'(by omega)) :
    invSignList (l.map f) = Perm.sign g := by
  let e : Fin n → ℕ := fun i => l[i.val]'(by omega)
  have he_strict : StrictMono e := fun i j hij =>
    List.pairwise_iff_getElem.mp hsort i.val j.val (by omega) (by omega) hij
  have he_inj : Function.Injective e := he_strict.injective
  have he_sign : invSignFn e = 1 := by
    unfold invSignFn
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
    have : ¬ e j < e i := not_lt.mpr (he_strict (Finset.mem_Ioi.mp hj)).le
    simp [this]
  have hmap_eq : l.map f = List.ofFn (e ∘ g) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, e]
      exact hact ⟨i, hlen ▸ (by simpa using h1)⟩
  rw [hmap_eq, invSignList_ofFn, invSignFn_comp_perm he_inj g, he_sign, one_mul]

/-- Generalized sign lemma for a map between two length-`n` lists with strictly sorted target `l₂`. -/
theorem invSignList_map_perm_to_sorted {n : ℕ} {l₁ l₂ : List ℕ}
    (hlen₁ : l₁.length = n) (hlen₂ : l₂.length = n)
    (hsort₂ : l₂.Pairwise (· < ·)) (f : ℕ → ℕ) (g : Perm (Fin n))
    (hact : ∀ i : Fin n, f (l₁[i.val]'(by omega)) = l₂[(g i).val]'(by omega)) :
    invSignList (l₁.map f) = Perm.sign g := by
  let e : Fin n → ℕ := fun i => l₂[i.val]'(by omega)
  have he_strict : StrictMono e := fun i j hij =>
    List.pairwise_iff_getElem.mp hsort₂ i.val j.val (by omega) (by omega) hij
  have he_inj : Function.Injective e := he_strict.injective
  have he_sign : invSignFn e = 1 := by
    unfold invSignFn
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
    have : ¬ e j < e i := not_lt.mpr (he_strict (Finset.mem_Ioi.mp hj)).le
    simp [this]
  have hmap_eq : l₁.map f = List.ofFn (e ∘ g) := by
    apply List.ext_getElem
    · simp [hlen₁]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, e]
      exact hact ⟨i, hlen₁ ▸ (by simpa using h1)⟩
  rw [hmap_eq, invSignList_ofFn, invSignFn_comp_perm he_inj g, he_sign, one_mul]

/-! ### The 74-state complete binary DFA of Section 14 (`alternating10.csv`) -/

def alt10AVal (q : ℕ) : ℕ :=
  match q / 10, q % 10 with
  | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 5 | 0, 3 => 7 | 0, 4 => 9
  | 0, 5 => 9 | 0, 6 => 12 | 0, 7 => 14 | 0, 8 => 15 | 0, 9 => 17
  | 1, 0 => 19 | 1, 1 => 21 | 1, 2 => 5 | 1, 3 => 5 | 1, 4 => 24
  | 1, 5 => 24 | 1, 6 => 26 | 1, 7 => 28 | 1, 8 => 30 | 1, 9 => 31
  | 2, 0 => 33 | 2, 1 => 35 | 2, 2 => 9 | 2, 3 => 26 | 2, 4 => 17
  | 2, 5 => 19 | 2, 6 => 17 | 2, 7 => 40 | 2, 8 => 41 | 2, 9 => 42
  | 3, 0 => 44 | 3, 1 => 45 | 3, 2 => 46 | 3, 3 => 47 | 3, 4 => 40
  | 3, 5 => 44 | 3, 6 => 40 | 3, 7 => 50 | 3, 8 => 51 | 3, 9 => 53
  | 4, 0 => 35 | 4, 1 => 55 | 4, 2 => 55 | 4, 3 => 56 | 4, 4 => 57
  | 4, 5 => 58 | 4, 6 => 59 | 4, 7 => 31 | 4, 8 => 53 | 4, 9 => 50
  | 5, 0 => 45 | 5, 1 => 62 | 5, 2 => 19 | 5, 3 => 44 | 5, 4 => 66
  | 5, 5 => 44 | 5, 6 => 44 | 5, 7 => 37 | 5, 8 => 46 | 5, 9 => 68
  | 6, 0 => 0 | 6, 1 => 46 | 6, 2 => 35 | 6, 3 => 69 | 6, 4 => 56
  | 6, 5 => 59 | 6, 6 => 31 | 6, 7 => 69 | 6, 8 => 72 | 6, 9 => 45
  | 7, 0 => 19 | 7, 1 => 50 | 7, 2 => 0 | 7, 3 => 46 | _, _ => 0

def alt10BVal (q : ℕ) : ℕ :=
  match q / 10, q % 10 with
  | 0, 0 => 2 | 0, 1 => 4 | 0, 2 => 6 | 0, 3 => 8 | 0, 4 => 10
  | 0, 5 => 11 | 0, 6 => 13 | 0, 7 => 4 | 0, 8 => 16 | 0, 9 => 18
  | 1, 0 => 20 | 1, 1 => 20 | 1, 2 => 22 | 1, 3 => 23 | 1, 4 => 25
  | 1, 5 => 11 | 1, 6 => 27 | 1, 7 => 29 | 1, 8 => 27 | 1, 9 => 32
  | 2, 0 => 34 | 2, 1 => 25 | 2, 2 => 36 | 2, 3 => 36 | 2, 4 => 37
  | 2, 5 => 38 | 2, 6 => 39 | 2, 7 => 38 | 2, 8 => 18 | 2, 9 => 43
  | 3, 0 => 37 | 3, 1 => 37 | 3, 2 => 45 | 3, 3 => 48 | 3, 4 => 49
  | 3, 5 => 46 | 3, 6 => 20 | 3, 7 => 32 | 3, 8 => 52 | 3, 9 => 27
  | 4, 0 => 54 | 4, 1 => 11 | 4, 2 => 25 | 4, 3 => 10 | 4, 4 => 57
  | 4, 5 => 58 | 4, 6 => 60 | 4, 7 => 25 | 4, 8 => 61 | 4, 9 => 61
  | 5, 0 => 46 | 5, 1 => 63 | 5, 2 => 64 | 5, 3 => 65 | 5, 4 => 38
  | 5, 5 => 18 | 5, 6 => 67 | 5, 7 => 37 | 5, 8 => 46 | 5, 9 => 0
  | 6, 0 => 68 | 6, 1 => 38 | 6, 2 => 32 | 6, 3 => 70 | 6, 4 => 70
  | 6, 5 => 32 | 6, 6 => 71 | 6, 7 => 32 | 6, 8 => 72 | 6, 9 => 73
  | 7, 0 => 45 | 7, 1 => 45 | 7, 2 => 0 | 7, 3 => 60 | _, _ => 0

def alt10HeightVal (q : ℕ) : ℕ :=
  match q / 10, q % 10 with
  | 0, 0 => 28 | 0, 1 => 27 | 0, 2 => 27 | 0, 3 => 26 | 0, 4 => 24
  | 0, 5 => 24 | 0, 6 => 26 | 0, 7 => 25 | 0, 8 => 25 | 0, 9 => 23
  | 1, 0 => 19 | 1, 1 => 19 | 1, 2 => 25 | 1, 3 => 25 | 1, 4 => 24
  | 1, 5 => 24 | 1, 6 => 24 | 1, 7 => 22 | 1, 8 => 18 | 1, 9 => 10
  | 2, 0 => 18 | 2, 1 => 16 | 2, 2 => 24 | 2, 3 => 24 | 2, 4 => 23
  | 2, 5 => 15 | 2, 6 => 23 | 2, 7 => 17 | 2, 8 => 21 | 2, 9 => 21
  | 3, 0 => 11 | 3, 1 => 9 | 3, 2 => 7 | 3, 3 => 17 | 3, 4 => 17
  | 3, 5 => 11 | 3, 6 => 19 | 3, 7 => 8 | 3, 8 => 14 | 3, 9 => 18
  | 4, 0 => 16 | 4, 1 => 20 | 4, 2 => 20 | 4, 3 => 20 | 4, 4 => 10
  | 4, 5 => 6 | 4, 6 => 4 | 4, 7 => 16 | 4, 8 => 16 | 4, 9 => 16
  | 5, 0 => 7 | 5, 1 => 13 | 5, 2 => 13 | 5, 3 => 11 | 5, 4 => 15
  | 5, 5 => 19 | 5, 6 => 11 | 5, 7 => 9 | 5, 8 => 5 | 5, 9 => 3
  | 6, 0 => 3 | 6, 1 => 15 | 6, 2 => 12 | 6, 3 => 12 | 6, 4 => 12
  | 6, 5 => 8 | 6, 6 => 10 | 6, 7 => 8 | 6, 8 => 2 | 6, 9 => 7
  | 7, 0 => 11 | 7, 1 => 8 | 7, 2 => 1 | 7, 3 => 5 | _, _ => 0

theorem alt10AVal_lt (q : ℕ) (hq : q < 74) : alt10AVal q < 74 := by
  have : (List.range 74).all (fun i => decide (alt10AVal i < 74)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp this q (List.mem_range.mpr hq))

theorem alt10BVal_lt (q : ℕ) (hq : q < 74) : alt10BVal q < 74 := by
  have : (List.range 74).all (fun i => decide (alt10BVal i < 74)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp this q (List.mem_range.mpr hq))

def alt10A (q : Fin 74) : Fin 74 := ⟨alt10AVal q.val, alt10AVal_lt q.val q.isLt⟩
def alt10B (q : Fin 74) : Fin 74 := ⟨alt10BVal q.val, alt10BVal_lt q.val q.isLt⟩

/-- The 74-state complete binary DFA of Section 14 (`0 = a`, `1 = b`). -/
def alt10DFA : CompleteDFA (Fin 2) (Fin 74) where
  root := 0
  step q c := if c = 0 then alt10A q else alt10B q

def alt10StepVal (q : ℕ) (c : Fin 2) : ℕ :=
  if c = 0 then alt10AVal q else alt10BVal q

def alt10RunVal (q : ℕ) : List (Fin 2) → ℕ
  | [] => q
  | c :: w => alt10RunVal (alt10StepVal q c) w

theorem alt10DFA_run_val (q : Fin 74) (w : List (Fin 2)) :
    (alt10DFA.run q w).val = alt10RunVal q.val w := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih =>
    simp only [CompleteDFA.run, alt10RunVal, alt10DFA, alt10StepVal]
    exact (ih _).trans (by congr 1; dsimp only [alt10A, alt10B]; split_ifs <;> rfl)

theorem alt10_height_step (q : Fin 74) (c : Fin 2) :
    alt10DFA.step q c = 0 ∨ alt10HeightVal (alt10DFA.step q c).val < alt10HeightVal q.val := by
  have h : (List.range 74).all (fun i =>
      let j := alt10StepVal i c
      decide (j = 0 ∨ alt10HeightVal j < alt10HeightVal i)) = true := by
    fin_cases c <;> decide
  have hi := of_decide_eq_true (List.all_eq_true.mp h q.val (List.mem_range.mpr q.isLt))
  have hstep : (alt10DFA.step q c).val = alt10StepVal q.val c := by
    simp only [alt10DFA, alt10StepVal]; split_ifs <;> rfl
  rw [← hstep] at hi
  rcases hi with h0 | hlt
  · exact Or.inl (Fin.ext h0)
  · exact Or.inr hlt

theorem alt10_height_le (q : Fin 74) : alt10HeightVal q.val ≤ 28 := by
  have h : (List.range 74).all (fun i => decide (alt10HeightVal i ≤ 28)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h q.val (List.mem_range.mpr q.isLt))

theorem alt10_height_pos_le (q : Fin 74) (hq : q ≠ 0) : alt10HeightVal q.val ≤ 27 := by
  have h : (List.range 74).all (fun i => decide (i = 0 ∨ alt10HeightVal i ≤ 27)) = true := by decide
  rcases of_decide_eq_true (List.all_eq_true.mp h q.val (List.mem_range.mpr q.isLt)) with h0 | hle
  · exact absurd (Fin.ext h0) hq
  · exact hle

theorem alt10DFA_eventuallyReturns : EventuallyReturns alt10DFA := by
  refine ⟨28, ?_⟩
  have haux : ∀ (n : ℕ) (q : Fin 74) (w : List (Fin 2)),
      alt10HeightVal q.val ≤ n → n ≤ w.length →
      ∃ v : List (Fin 2), v ≠ [] ∧ v <+: w ∧ alt10DFA.run q v = 0 := by
    intro n
    induction n with
    | zero =>
      intro q _ hq _
      have hpos : (List.range 74).all (fun i => decide (0 < alt10HeightVal i)) = true := by decide
      have := of_decide_eq_true (List.all_eq_true.mp hpos q.val (List.mem_range.mpr q.isLt))
      omega
    | succ n ih =>
      intro q w hq hw
      cases w with
      | nil => simp at hw
      | cons c rest =>
        rcases alt10_height_step q c with h0 | hdec
        · exact ⟨[c], by simp, ⟨rest, rfl⟩, by simpa [CompleteDFA.run] using h0⟩
        · obtain ⟨v, hvne, hvpref, hvret⟩ := ih (alt10DFA.step q c) rest (by omega) (by simp at hw; omega)
          refine ⟨c :: v, by simp, ?_, by simpa [CompleteDFA.run] using hvret⟩
          obtain ⟨t, ht⟩ := hvpref
          exact ⟨t, by simp [ht]⟩
  intro q w hw
  exact haux 28 q w (alt10_height_le q) hw

theorem alt10_letter_orders :
    alt10DFA.run 0 (List.replicate 20 (0 : Fin 2)) = 0 ∧
    (∀ i : ℕ, 0 < i → i < 20 → alt10DFA.run 0 (List.replicate i (0 : Fin 2)) ≠ 0) ∧
    alt10DFA.run 0 (List.replicate 20 (1 : Fin 2)) = 0 ∧
    (∀ i : ℕ, 0 < i → i < 20 → alt10DFA.run 0 (List.replicate i (1 : Fin 2)) ≠ 0) := by
  refine ⟨Fin.ext (by rw [alt10DFA_run_val]; decide), ?_,
    Fin.ext (by rw [alt10DFA_run_val]; decide), ?_⟩
  · intro i hi0 hi20 h
    have hv : alt10RunVal 0 (List.replicate i 0) = 0 := by
      have := congrArg Fin.val h; rwa [alt10DFA_run_val] at this
    have hall : (List.range 20).all (fun k => decide (k = 0 ∨ alt10RunVal 0 (List.replicate k 0) ≠ 0)) = true := by
      decide
    rcases of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_range.mpr hi20)) with h0 | hne
    · omega
    · exact hne hv
  · intro i hi0 hi20 h
    have hv : alt10RunVal 0 (List.replicate i 1) = 0 := by
      have := congrArg Fin.val h; rwa [alt10DFA_run_val] at this
    have hall : (List.range 20).all (fun k => decide (k = 0 ∨ alt10RunVal 0 (List.replicate k 1) ≠ 0)) = true := by
      decide
    rcases of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_range.mpr hi20)) with h0 | hne
    · omega
    · exact hne hv

/-- The 22 sorted 10-element minimal images of `alt10DFA` (two-level match for fast reduction). -/
def alt10ImgNat (k : ℕ) : List ℕ :=
  match k / 8, k % 8 with
  | 0, 0 => [0, 1, 5, 9, 19, 21, 30, 46, 50, 59]
  | 0, 1 => [1, 3, 9, 17, 31, 35, 44, 45, 59, 68]
  | 0, 2 => [0, 2, 4, 11, 18, 25, 32, 37, 46, 60]
  | 0, 3 => [3, 7, 17, 28, 44, 45, 57, 58, 68, 72]
  | 0, 4 => [0, 4, 8, 18, 29, 37, 46, 57, 58, 72]
  | 0, 5 => [2, 6, 10, 20, 27, 32, 38, 45, 60, 68]
  | 0, 6 => [0, 7, 14, 28, 37, 41, 46, 57, 58, 72]
  | 0, 7 => [0, 1, 9, 15, 30, 37, 42, 46, 50, 59]
  | 1, 0 => [0, 2, 10, 16, 27, 32, 37, 43, 46, 60]
  | 1, 1 => [0, 5, 12, 19, 33, 40, 46, 51, 58, 72]
  | 1, 2 => [6, 13, 20, 34, 38, 45, 52, 58, 68, 72]
  | 1, 3 => [0, 1, 14, 24, 37, 41, 46, 50, 55, 59]
  | 1, 4 => [1, 3, 17, 24, 44, 45, 50, 55, 59, 68]
  | 1, 5 => [0, 1, 5, 19, 26, 40, 46, 50, 56, 59]
  | 1, 6 => [0, 1, 5, 9, 31, 35, 46, 47, 59, 62]
  | 1, 7 => [0, 2, 11, 22, 32, 46, 48, 54, 60, 63]
  | 2, 0 => [0, 13, 23, 34, 46, 49, 52, 58, 64, 72]
  | 2, 1 => [0, 2, 4, 11, 32, 39, 46, 54, 60, 67]
  | 2, 2 => [0, 1, 5, 9, 21, 46, 53, 59, 66, 69]
  | 2, 3 => [2, 6, 20, 36, 38, 45, 60, 61, 68, 70]
  | 2, 4 => [0, 2, 23, 36, 46, 49, 60, 61, 64, 70]
  | _, _ => [0, 2, 4, 11, 18, 25, 60, 65, 71, 73]

def alt10NextANat (k : ℕ) : ℕ :=
  match k / 8, k % 8 with
  | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 0 | 0, 3 => 6
  | 0, 4 => 7 | 0, 5 => 9 | 0, 6 => 11 | 0, 7 => 12
  | 1, 0 => 13 | 1, 1 => 14 | 1, 2 => 9 | 1, 3 => 12
  | 1, 4 => 3 | 1, 5 => 1 | 1, 6 => 1 | 1, 7 => 18
  | 2, 0 => 13 | 2, 1 => 18 | 2, 2 => 1 | 2, 3 => 9
  | 2, 4 => 13 | _, _ => 0

def alt10NextBNat (k : ℕ) : ℕ :=
  match k / 8, k % 8 with
  | 0, 0 => 2 | 0, 1 => 4 | 0, 2 => 5 | 0, 3 => 4
  | 0, 4 => 8 | 0, 5 => 10 | 0, 6 => 2 | 0, 7 => 2
  | 1, 0 => 5 | 1, 1 => 15 | 1, 2 => 16 | 1, 3 => 2
  | 1, 4 => 4 | 1, 5 => 17 | 1, 6 => 2 | 1, 7 => 19
  | 2, 0 => 20 | 2, 1 => 5 | 2, 2 => 21 | 2, 3 => 10
  | 2, 4 => 19 | _, _ => 5

def alt10GaugeNat (k : ℕ) : ℤˣ :=
  match k with
  | 1 | 2 | 4 | 5 | 7 | 9 | 10 | 13 | 14 | 19 | 20 | 21 => -1
  | _ => 1

def alt10Marker : List (Fin 2) := [1, 1, 0, 1, 0, 1, 0]
def alt10MarkerPre : List ℕ := [1, 19, 24, 45, 2, 35, 0, 14, 8, 3]

theorem alt10_marker_fwd :
    (List.range 74).all (fun i => (alt10ImgNat 0).contains (alt10RunVal i alt10Marker)) = true := by
  decide

theorem alt10_marker_bwd :
    alt10MarkerPre.map (fun i => alt10RunVal i alt10Marker) = alt10ImgNat 0 := by
  decide


/-- Fast boolean inversion parity (`true` iff odd number of inversions). -/
def invParityB : List ℕ → Bool
  | [] => false
  | x :: xs => xor (xs.countP (fun y => decide (y < x)) % 2 == 1) (invParityB xs)

theorem invSignList_eq_invParityB (l : List ℕ) :
    invSignList l = if invParityB l then -1 else 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [invSignList, invParityB, ih]
    have hpow : (-1 : ℤˣ) ^ (xs.countP (fun y => decide (y < x))) =
        if xs.countP (fun y => decide (y < x)) % 2 == 1 then -1 else 1 := by
      set m := xs.countP (fun y => decide (y < x))
      rw [← Nat.div_add_mod m 2, pow_add, pow_mul, show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow, one_mul]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    rw [hpow]
    cases (xs.countP (fun y => decide (y < x)) % 2 == 1) <;> cases (invParityB xs) <;> decide

def alt10GaugeB (k : ℕ) : Bool :=
  match k / 8, k % 8 with
  | 0, 1 | 0, 2 | 0, 4 | 0, 5 | 0, 7 => true
  | 1, 1 | 1, 2 | 1, 5 | 1, 6 => true
  | 2, 3 | 2, 4 | 2, 5 => true
  | _, _ => false

theorem alt10GaugeNat_eq_B (k : ℕ) (hk : k < 22) :
    alt10GaugeNat k = if alt10GaugeB k then -1 else 1 := by
  interval_cases k <;> decide

theorem alt10_img_step_check_B (k : Fin 22) :
    let img := alt10ImgNat k.val
    let nextA := alt10NextANat k.val
    let nextB := alt10NextBNat k.val
    let imgA := img.map (fun q => alt10StepVal q 0)
    let imgB := img.map (fun q => alt10StepVal q 1)
    img.length = 10 ∧ img.Pairwise (· < ·) ∧
      imgA.all (fun x => (alt10ImgNat nextA).contains x) = true ∧
      (alt10ImgNat nextA).all (fun x => imgA.contains x) = true ∧
      imgB.all (fun x => (alt10ImgNat nextB).contains x) = true ∧
      (alt10ImgNat nextB).all (fun x => imgB.contains x) = true ∧
      invParityB imgA = xor (alt10GaugeB k.val) (alt10GaugeB nextA) ∧
      invParityB imgB = xor (alt10GaugeB k.val) (alt10GaugeB nextB) := by
  fin_cases k <;> decide

theorem alt10_img_step_check (k : Fin 22) :
    let img := alt10ImgNat k.val
    let nextA := alt10NextANat k.val
    let nextB := alt10NextBNat k.val
    let imgA := img.map (fun q => alt10StepVal q 0)
    let imgB := img.map (fun q => alt10StepVal q 1)
    img.length = 10 ∧ img.Pairwise (· < ·) ∧
      imgA.all (fun x => (alt10ImgNat nextA).contains x) = true ∧
      (alt10ImgNat nextA).all (fun x => imgA.contains x) = true ∧
      imgB.all (fun x => (alt10ImgNat nextB).contains x) = true ∧
      (alt10ImgNat nextB).all (fun x => imgB.contains x) = true ∧
      invSignList imgA = alt10GaugeNat k.val * alt10GaugeNat nextA ∧
      invSignList imgB = alt10GaugeNat k.val * alt10GaugeNat nextB := by
  have h := alt10_img_step_check_B k
  have hnA : alt10NextANat k.val < 22 := by fin_cases k <;> decide
  have hnB : alt10NextBNat k.val < 22 := by fin_cases k <;> decide
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, ?_, ?_⟩
  · rw [invSignList_eq_invParityB, h.2.2.2.2.2.2.1,
      alt10GaugeNat_eq_B k.val k.isLt, alt10GaugeNat_eq_B _ hnA]
    cases alt10GaugeB k.val <;> cases alt10GaugeB (alt10NextANat k.val) <;> decide
  · rw [invSignList_eq_invParityB, h.2.2.2.2.2.2.2,
      alt10GaugeNat_eq_B k.val k.isLt, alt10GaugeNat_eq_B _ hnB]
    cases alt10GaugeB k.val <;> cases alt10GaugeB (alt10NextBNat k.val) <;> decide

def alt10GenG : List (Fin 2) := [1, 0]
def alt10GenH : List (Fin 2) :=
  (List.replicate 7 ([0, 0, 1, 1, 0, 1, 0, 1, 0] : List (Fin 2))).flatten

theorem alt10RunVal_append (q : ℕ) (u v : List (Fin 2)) :
    alt10RunVal q (u ++ v) = alt10RunVal (alt10RunVal q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons c u ih => exact ih (alt10StepVal q c)

/-- `ba` induces `(0 5 21 19 46)(1 9 30 50 59)` and `(aabbababa)^7` induces `(5 46 30)`. -/
theorem alt10_gen_actions :
    (alt10ImgNat 0).map (fun q => alt10RunVal q alt10GenG) =
      [5, 9, 21, 30, 46, 19, 50, 0, 59, 1] ∧
    (alt10ImgNat 0).map (fun q => alt10RunVal q alt10GenH) =
      [0, 1, 46, 9, 19, 21, 5, 30, 50, 59] := by
  constructor
  · decide
  · let w9 : List (Fin 2) := [0, 0, 1, 1, 0, 1, 0, 1, 0]
    have hstep : ∀ q : ℕ, alt10RunVal q alt10GenH = (fun x => alt10RunVal x w9)^[7] q := fun q => by
      simp only [alt10GenH, List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, alt10RunVal_append, Function.iterate_succ_apply,
        Function.iterate_zero_apply]
      rfl
    have h1 : alt10RunVal 0 w9 = 59 ∧ alt10RunVal 1 w9 = 0 ∧ alt10RunVal 5 w9 = 46 ∧
        alt10RunVal 9 w9 = 50 ∧ alt10RunVal 19 w9 = 9 ∧ alt10RunVal 21 w9 = 1 ∧
        alt10RunVal 30 w9 = 5 ∧ alt10RunVal 46 w9 = 30 ∧ alt10RunVal 50 w9 = 21 ∧
        alt10RunVal 59 w9 = 19 := by decide
    simp only [alt10ImgNat, List.map_cons, List.map_nil, hstep, Function.iterate_succ_apply,
      Function.iterate_zero_apply, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1,
      h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2]

theorem alt10ImgNat_lt (k : Fin 22) : (alt10ImgNat k.val).all (fun x => decide (x < 74)) = true := by
  fin_cases k <;> decide

/-- Convert `alt10ImgNat k.val` to a `Finset (Fin 74)`. -/
def alt10ImgSet (k : Fin 22) : Finset (Fin 74) :=
  Finset.univ.filter (fun q : Fin 74 => (alt10ImgNat k.val).contains q.val)

theorem alt10ImgSet_card (k : Fin 22) : (alt10ImgSet k).card = 10 := by
  have ⟨hlen, hpw, _, _, _, _, _, _⟩ := alt10_img_step_check k
  have hnodup : (alt10ImgNat k.val).Nodup := hpw.imp ne_of_lt
  have hbij : (alt10ImgSet k).card = (alt10ImgNat k.val).toFinset.card :=
    Finset.card_bij (fun q _ => q.val)
      (fun q hq => by
        simp only [alt10ImgSet, Finset.mem_filter, Finset.mem_univ, true_and, List.contains_iff_mem] at hq
        exact List.mem_toFinset.mpr hq)
      (fun _ _ _ _ h => Fin.ext h)
      (fun n hn => by
        have hmem := List.mem_toFinset.mp hn
        have hlt := of_decide_eq_true (List.all_eq_true.mp (alt10ImgNat_lt k) n hmem)
        exact ⟨⟨n, hlt⟩, by simp [alt10ImgSet, hmem], rfl⟩)
  rw [hbij, List.toFinset_card_of_nodup hnodup, hlen]

theorem alt10_marker_image : dfaImage alt10DFA Finset.univ alt10Marker = alt10ImgSet 0 := by
  ext q
  simp only [dfaImage, Finset.mem_image, Finset.mem_univ, true_and, alt10ImgSet,
    Finset.mem_filter, List.contains_iff_mem]
  constructor
  · rintro ⟨p, rfl⟩
    have := List.all_eq_true.mp alt10_marker_fwd p.val (List.mem_range.mpr p.isLt)
    rw [← alt10DFA_run_val] at this
    exact List.contains_iff_mem.mp this
  · intro hq
    have hmem : q.val ∈ alt10MarkerPre.map (fun i => alt10RunVal i alt10Marker) := by
      rw [alt10_marker_bwd]; exact hq
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
    have hplt : p < 74 := by
      have : alt10MarkerPre.all (fun i => decide (i < 74)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp this p hp)
    exact ⟨⟨p, hplt⟩, Fin.ext (by rw [alt10DFA_run_val]; exact hpeq)⟩

theorem alt10_imgSet_step (k : Fin 22) (c : Fin 2) :
    let next : Fin 22 :=
      if c = 0 then ⟨alt10NextANat k.val, by fin_cases k <;> decide⟩
      else ⟨alt10NextBNat k.val, by fin_cases k <;> decide⟩
    dfaImage alt10DFA (alt10ImgSet k) [c] = alt10ImgSet next := by
  have h := alt10_img_step_check k
  ext q
  simp only [dfaImage, Finset.mem_image, alt10ImgSet, Finset.mem_filter, Finset.mem_univ,
    true_and, List.contains_iff_mem, CompleteDFA.run]
  have hstep_val : ∀ p : Fin 74, (alt10DFA.step p c).val = alt10StepVal p.val c := fun p => by
    simp only [alt10DFA, alt10StepVal, alt10A, alt10B]; split_ifs <;> rfl
  fin_cases c
  · simp only
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hstep_val]
      exact List.contains_iff_mem.mp
        (List.all_eq_true.mp h.2.2.1 _ (List.mem_map.mpr ⟨p.val, hp, rfl⟩))
    · intro hq
      have hmem := List.contains_iff_mem.mp (List.all_eq_true.mp h.2.2.2.1 q.val hq)
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
      have hplt := of_decide_eq_true (List.all_eq_true.mp (alt10ImgNat_lt k) p hp)
      exact ⟨⟨p, hplt⟩, hp, Fin.ext ((hstep_val ⟨p, hplt⟩).trans hpeq)⟩
  · simp only
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hstep_val]
      exact List.contains_iff_mem.mp
        (List.all_eq_true.mp h.2.2.2.2.1 _ (List.mem_map.mpr ⟨p.val, hp, rfl⟩))
    · intro hq
      have hmem := List.contains_iff_mem.mp (List.all_eq_true.mp h.2.2.2.2.2.1 q.val hq)
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
      have hplt := of_decide_eq_true (List.all_eq_true.mp (alt10ImgNat_lt k) p hp)
      exact ⟨⟨p, hplt⟩, hp, Fin.ext ((hstep_val ⟨p, hplt⟩).trans hpeq)⟩

/-- `alt10ImgSet 0` is a minimal image of `alt10DFA` (degree `d = 10`). -/
private def alt10Next (k : Fin 22) (c : Fin 2) : Fin 22 :=
  if c = 0 then ⟨alt10NextANat k.val, by fin_cases k <;> decide⟩
  else ⟨alt10NextBNat k.val, by fin_cases k <;> decide⟩

private theorem alt10_walk_set (w : List (Fin 2)) (k : Fin 22) :
    ∃ k' : Fin 22, dfaImage alt10DFA (alt10ImgSet k) w = alt10ImgSet k' := by
  induction w generalizing k with
  | nil => exact ⟨k, by ext q; simp [dfaImage, CompleteDFA.run]⟩
  | cons c rest ih =>
    rw [show c :: rest = [c] ++ rest from rfl, dfaImage_append, alt10_imgSet_step k c]
    exact ih (alt10Next k c)

/-- `alt10ImgSet 0` is a minimal image of `alt10DFA` (degree `d = 10`). -/
theorem alt10_isMinImage : IsMinImage alt10DFA (alt10ImgSet 0) := by
  refine ⟨⟨alt10Marker, alt10_marker_image⟩, fun w => ?_⟩
  obtain ⟨k', hk'⟩ := alt10_walk_set w 0
  calc (alt10ImgSet 0).card = 10 := alt10ImgSet_card 0
    _ = (alt10ImgSet k').card := (alt10ImgSet_card k').symm
    _ = (dfaImage alt10DFA (alt10ImgSet 0) w).card := by rw [hk']
    _ = (dfaImage alt10DFA (dfaImage alt10DFA Finset.univ alt10Marker) w).card := by
        rw [alt10_marker_image]
    _ ≤ (dfaImage alt10DFA Finset.univ w).card :=
        Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))

/-- Unique sorted indexing `Fin 10 ≃ {q // q ∈ alt10ImgSet k}`. -/
def alt10IdxElem (k : Fin 22) (i : Fin 10) : {q : Fin 74 // q ∈ alt10ImgSet k} :=
  have hlen : (alt10ImgNat k.val).length = 10 := by fin_cases k <;> decide
  let n := (alt10ImgNat k.val)[i.val]'(by omega)
  have hmem : n ∈ alt10ImgNat k.val := List.getElem_mem _
  have hlt := of_decide_eq_true (List.all_eq_true.mp (alt10ImgNat_lt k) n hmem)
  ⟨⟨n, hlt⟩, by simp [alt10ImgSet, hmem]⟩

theorem alt10IdxElem_strictMono (k : Fin 22) :
    StrictMono (fun i : Fin 10 => (alt10IdxElem k i).1.val) := by
  intro i j hij
  have ⟨hlen, hpw, _, _, _, _, _, _⟩ := alt10_img_step_check k
  exact List.pairwise_iff_getElem.mp hpw i.val j.val (by omega) (by omega) hij

noncomputable def alt10Equiv (k : Fin 22) : Fin 10 ≃ {q : Fin 74 // q ∈ alt10ImgSet k} :=
  Equiv.ofBijective (alt10IdxElem k)
    ((Fintype.bijective_iff_injective_and_card (alt10IdxElem k)).mpr
      ⟨fun i j h => (alt10IdxElem_strictMono k).injective (congrArg (fun x => x.1.val) h),
       by rw [Fintype.card_fin, Fintype.card_coe, alt10ImgSet_card k]⟩)

/-- No `alt10ImgSet k` (`k ≠ 0`) equals `alt10ImgSet 0`. -/
private theorem alt10ImgSet_ne_zero (k : Fin 22) (hk : k ≠ 0) :
    alt10ImgSet k ≠ alt10ImgSet 0 := by
  have hdiff : ∀ j : Fin 22, j ≠ 0 →
      (alt10ImgNat j.val).all (fun x => (alt10ImgNat 0).contains x) = false := by
    intro j hj; fin_cases j <;> simp_all [alt10ImgNat]
  intro heq
  have htrue : (alt10ImgNat k.val).all (fun x => (alt10ImgNat 0).contains x) = true := by
    rw [List.all_eq_true]; intro x hx
    have hlt := of_decide_eq_true (List.all_eq_true.mp (alt10ImgNat_lt k) x hx)
    have hmem : (⟨x, hlt⟩ : Fin 74) ∈ alt10ImgSet k := by
      simp [alt10ImgSet, hx]
    rw [heq] at hmem
    simp only [alt10ImgSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem
  rw [hdiff k hk] at htrue
  exact Bool.false_ne_true htrue

/-- Every word mapping `alt10ImgSet 0` onto itself induces an even permutation (`G ≤ Alt_{10}`). -/
theorem alt10_group_le_alternating :
    dfaGroup alt10DFA (alt10ImgSet 0) alt10_isMinImage ≤
      alternatingGroup {q : Fin 74 // q ∈ alt10ImgSet 0} := by
  have hwalk : ∀ (w : List (Fin 2)) (k : Fin 22),
      ∃ (k' : Fin 22) (σ : Perm (Fin 10)),
        (∀ i : Fin 10, alt10DFA.run (alt10Equiv k i).1 w = (alt10Equiv k' (σ i)).1) ∧
        Perm.sign σ = alt10GaugeNat k.val * alt10GaugeNat k'.val := by
    intro w
    induction w with
    | nil =>
      intro k
      refine ⟨k, 1, fun _ => rfl, ?_⟩
      simp only [map_one]
      rw [alt10GaugeNat_eq_B k.val k.isLt]; cases alt10GaugeB k.val <;> decide
    | cons c rest ih =>
      intro k
      let next := alt10Next k c
      have hstep_mem : ∀ i : Fin 10, alt10DFA.step (alt10Equiv k i).1 c ∈ alt10ImgSet next := fun i => by
        have hs := alt10_imgSet_step k c
        change dfaImage alt10DFA (alt10ImgSet k) [c] = alt10ImgSet next at hs
        rw [← hs]
        exact Finset.mem_image.mpr ⟨(alt10Equiv k i).1, (alt10Equiv k i).2, rfl⟩
      let f₁ : Fin 10 → Fin 10 := fun i =>
        (alt10Equiv next).symm ⟨alt10DFA.step (alt10Equiv k i).1 c, hstep_mem i⟩
      have hcard_eq : (dfaImage alt10DFA (alt10ImgSet k) [c]).card = (alt10ImgSet k).card := by
        have hs := alt10_imgSet_step k c
        change dfaImage alt10DFA (alt10ImgSet k) [c] = alt10ImgSet next at hs
        rw [hs, alt10ImgSet_card next, alt10ImgSet_card k]
      have hinjOn : Set.InjOn (fun q => alt10DFA.run q [c]) (alt10ImgSet k : Set (Fin 74)) :=
        Finset.injOn_of_card_image_eq hcard_eq
      have hf₁_inj : Function.Injective f₁ := fun i j hij => by
        have hstep_eq := congrArg Subtype.val ((alt10Equiv next).symm.injective hij)
        exact (alt10Equiv k).injective (Subtype.ext (hinjOn (alt10Equiv k i).2 (alt10Equiv k j).2 hstep_eq))
      let σ₁ : Perm (Fin 10) := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁_inj)
      have ⟨hlen, _, _, _, _, _, hsgA, hsgB⟩ := alt10_img_step_check k
      have ⟨hlen_next, hpw_next, _, _, _, _, _, _⟩ := alt10_img_step_check next
      have hσ₁_act : ∀ i : Fin 10,
          alt10StepVal ((alt10ImgNat k.val)[i.val]'(by omega)) c =
          (alt10ImgNat next.val)[(σ₁ i).val]'(by omega) := fun i => by
        have h1 := congrArg (fun x => x.1.val) ((alt10Equiv next).apply_symm_apply
          ⟨alt10DFA.step (alt10Equiv k i).1 c, hstep_mem i⟩)
        have hstep_v : (alt10DFA.step (alt10Equiv k i).1 c).val = alt10StepVal (alt10Equiv k i).1.val c := by
          simp only [alt10DFA, alt10StepVal, alt10A, alt10B]; split_ifs <;> rfl
        rw [hstep_v] at h1
        exact h1.symm
      have hσ₁_sign : Perm.sign σ₁ = alt10GaugeNat k.val * alt10GaugeNat next.val := by
        have hsign_eq := invSignList_map_perm_to_sorted hlen hlen_next hpw_next
          (fun q => alt10StepVal q c) σ₁ hσ₁_act
        rw [← hsign_eq]
        fin_cases c
        · exact hsgA
        · exact hsgB
      obtain ⟨k', σ₂, hσ₂_act, hσ₂_sign⟩ := ih next
      refine ⟨k', σ₂ * σ₁, fun i => ?_, ?_⟩
      · rw [CompleteDFA.run]
        have h1 : (alt10Equiv next (σ₁ i)).1 = alt10DFA.step (alt10Equiv k i).1 c :=
          congrArg Subtype.val ((alt10Equiv next).apply_symm_apply
            ⟨alt10DFA.step (alt10Equiv k i).1 c, hstep_mem i⟩)
        rw [← h1, hσ₂_act (σ₁ i), Perm.mul_apply]
      · rw [map_mul, hσ₂_sign, hσ₁_sign]
        have hsq : alt10GaugeNat next.val * alt10GaugeNat next.val = 1 := by
          rw [alt10GaugeNat_eq_B next.val next.isLt]; cases alt10GaugeB next.val <;> decide
        have hcomm : ∀ a b c : ℤˣ, a * b * (c * a) = c * b * (a * a) := fun a b c => by
          ac_rfl
        rw [hcomm, hsq, mul_one]
  intro g hg
  obtain ⟨w, hw⟩ := hg
  obtain ⟨k', σ, hact, hsign⟩ := hwalk w 0
  have heq_set : alt10ImgSet k' = alt10ImgSet 0 := by
    ext q
    constructor
    · intro hq
      let i := σ⁻¹ ((alt10Equiv k').symm ⟨q, hq⟩)
      have hi : alt10DFA.run (alt10Equiv 0 i).1 w = q := by
        rw [hact i]; simp [i]
      rw [← hi, hw (alt10Equiv 0 i)]
      exact (g (alt10Equiv 0 i)).2
    · intro hq
      let i := (alt10Equiv 0).symm (g⁻¹ ⟨q, hq⟩)
      have hi : (alt10Equiv k' (σ i)).1 = q := by
        rw [← hact i, hw (alt10Equiv 0 i)]
        have : alt10Equiv 0 i = g⁻¹ ⟨q, hq⟩ := (alt10Equiv 0).apply_symm_apply _
        rw [this, Equiv.Perm.inv_def]; exact congrArg Subtype.val (g.apply_symm_apply ⟨q, hq⟩)
      rw [← hi]; exact (alt10Equiv k' (σ i)).2
  have hk0 : k' = 0 := by
    by_contra hne
    exact alt10ImgSet_ne_zero k' hne heq_set
  subst hk0
  have hconj : (alt10Equiv 0).permCongr σ = g := by
    ext x
    have h1 := hact ((alt10Equiv 0).symm x)
    rw [(alt10Equiv 0).apply_symm_apply x] at h1
    exact congrArg Fin.val (h1.symm.trans (hw x))
  rw [mem_alternatingGroup, ← hconj, Equiv.Perm.sign_permCongr, hsign]
  decide

/-- The explicit permutations induced by `ba` and `(aabbababa)^7` on `Fin 10` (indexed by `alt10Equiv 0`). -/
def alt10PermG : Perm (Fin 10) :=
  c3 0 2 5 * c3 0 4 7 * c3 1 3 6 * c3 1 8 9

/-- Exact permutation induced by `ba`: `(0 5 21 19 46)(1 9 30 50 59)` in `Fin 10` indices
is `(0 2 5 4 7)(1 3 6 8 9)`. -/
def alt10PermG' : Perm (Fin 10) :=
  ⟨fun i => match i.val with
    | 0 => 2 | 1 => 3 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 4 | 6 => 8 | 7 => 0 | 8 => 9 | _ => 1,
   fun i => match i.val with
    | 2 => 0 | 3 => 1 | 5 => 2 | 6 => 3 | 7 => 4 | 4 => 5 | 8 => 6 | 0 => 7 | 9 => 8 | _ => 9,
   by decide, by decide⟩

/-- Exact permutation induced by `(aabbababa)^7`: `(5 46 30)` in `Fin 10` indices is `(2 7 6)`. -/
def alt10PermH' : Perm (Fin 10) := c3 2 7 6

/-- **§14 Main Theorem**: `firstReturns alt10DFA` is a finite maximal prefix code of degree `10`,
both letters `a` and `b` have exact order `20 = 2d`, and its Suschkewitch group on `alt10ImgSet 0`
is `alternatingGroup` (hence primitive, simple, order `10!/2 = 1814400`, no `10`-cycle)! -/
theorem alt10_group_eq_alternating :
    dfaGroup alt10DFA (alt10ImgSet 0) alt10_isMinImage =
      alternatingGroup {q : Fin 74 // q ∈ alt10ImgSet 0} := by
  apply le_antisymm alt10_group_le_alternating
  let e := alt10Equiv 0
  let G := dfaGroup alt10DFA (alt10ImgSet 0) alt10_isMinImage
  have hg_mem : e.permCongr alt10PermG' ∈ G := by
    refine ⟨alt10GenG, fun x => ?_⟩
    have hact := alt10_gen_actions.1
    apply Fin.ext
    rw [alt10DFA_run_val]
    have hx : x = e (e.symm x) := (e.apply_symm_apply x).symm
    rw [hx, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    generalize e.symm x = i
    have hlen0 : (alt10ImgNat 0).length = 10 := by decide
    change alt10RunVal ((alt10ImgNat 0)[i.val]'(by omega)) alt10GenG =
      (alt10ImgNat 0)[(alt10PermG' i).val]'(by omega)
    have hl := congrArg (fun l => l[i.val]?) hact
    rw [List.getElem?_map] at hl
    have hl' : alt10RunVal ((alt10ImgNat 0)[i.val]'(by omega)) alt10GenG =
        ([5, 9, 21, 30, 46, 19, 50, 0, 59, 1] : List ℕ)[i.val]'(by simp) := by
      simpa [alt10ImgNat] using hl
    rw [hl']
    fin_cases i <;> rfl
  have hh_mem : e.permCongr alt10PermH' ∈ G := by
    refine ⟨alt10GenH, fun x => ?_⟩
    have hact := alt10_gen_actions.2
    apply Fin.ext
    rw [alt10DFA_run_val]
    have hx : x = e (e.symm x) := (e.apply_symm_apply x).symm
    rw [hx, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    generalize e.symm x = i
    have hlen0 : (alt10ImgNat 0).length = 10 := by decide
    change alt10RunVal ((alt10ImgNat 0)[i.val]'(by omega)) alt10GenH =
      (alt10ImgNat 0)[(alt10PermH' i).val]'(by omega)
    have hl := congrArg (fun l => l[i.val]?) hact
    rw [List.getElem?_map] at hl
    have hl' : alt10RunVal ((alt10ImgNat 0)[i.val]'(by omega)) alt10GenH =
        ([0, 1, 46, 9, 19, 21, 5, 30, 50, 59] : List ℕ)[i.val]'(by simp) := by
      simpa [alt10ImgNat] using hl
    rw [hl']
    fin_cases i <;> rfl
  -- Transport `G` to `G' ≤ Perm (Fin 10)` via `e.symm`, apply `alternating_le_of_connected_c3`!
  let G' : Subgroup (Perm (Fin 10)) :=
    { carrier := {σ | e.permCongr σ ∈ G}
      one_mem' := by
        change e.permCongr 1 ∈ G
        have : e.permCongr 1 = 1 := map_one e.permCongrHom
        rw [this]; exact G.one_mem
      mul_mem' := fun {a b} ha hb => by
        change e.permCongr (a * b) ∈ G
        have : e.permCongr (a * b) = e.permCongr a * e.permCongr b := map_mul e.permCongrHom a b
        rw [this]; exact G.mul_mem ha hb
      inv_mem' := fun {a} ha => by
        change e.permCongr a⁻¹ ∈ G
        have : e.permCongr a⁻¹ = (e.permCongr a)⁻¹ := map_inv e.permCongrHom a
        rw [this]; exact G.inv_mem ha }
  have hc3_mem : ∀ n : ℕ, c3 ((alt10PermG' ^ n) 2) ((alt10PermG' ^ n) 7) ((alt10PermG' ^ n) 6) ∈ G' := fun n => by
    have hconj := G'.mul_mem (G'.mul_mem (G'.pow_mem hg_mem n) hh_mem) (G'.inv_mem (G'.pow_mem hg_mem n))
    change (alt10PermG' ^ n) * c3 2 7 6 * (alt10PermG' ^ n)⁻¹ ∈ G' at hconj
    rwa [c3_conj (alt10PermG' ^ n) (by decide) (by decide) (by decide)] at hconj
  let T : Set (Finset (Fin 10)) :=
    {{2, 7, 6}, {5, 0, 8}, {4, 2, 9}, {7, 5, 1}, {0, 4, 3}}
  have hAlt_le : alternatingGroup (Fin 10) ≤ G' := by
    refine alternating_le_of_connected_c3 T ?_ ?_ ?_
    · intro t ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro t ht a b c ht_eq
      have hT0 : c3 2 7 6 ∈ G' := by simpa using hc3_mem 0
      have hT1 : c3 5 0 8 ∈ G' := by
        have h := hc3_mem 1
        have : (alt10PermG' ^ 1) 2 = 5 ∧ (alt10PermG' ^ 1) 7 = 0 ∧ (alt10PermG' ^ 1) 6 = 8 := by decide
        rwa [this.1, this.2.1, this.2.2] at h
      have hT2 : c3 4 2 9 ∈ G' := by
        have h := hc3_mem 2
        have : (alt10PermG' ^ 2) 2 = 4 ∧ (alt10PermG' ^ 2) 7 = 2 ∧ (alt10PermG' ^ 2) 6 = 9 := by decide
        rwa [this.1, this.2.1, this.2.2] at h
      have hT3 : c3 7 5 1 ∈ G' := by
        have h := hc3_mem 3
        have : (alt10PermG' ^ 3) 2 = 7 ∧ (alt10PermG' ^ 3) 7 = 5 ∧ (alt10PermG' ^ 3) 6 = 1 := by decide
        rwa [this.1, this.2.1, this.2.2] at h
      have hT4 : c3 0 4 3 ∈ G' := by
        have h := hc3_mem 4
        have : (alt10PermG' ^ 4) 2 = 0 ∧ (alt10PermG' ^ 4) 7 = 4 ∧ (alt10PermG' ^ 4) 6 = 3 := by decide
        rwa [this.1, this.2.1, this.2.2] at h
      have hrot_inv : ∀ x y z : Fin 10, x ≠ y → x ≠ z → y ≠ z → c3 x y z ∈ G' →
          ∀ u v w : Fin 10, ({x, y, z} : Finset (Fin 10)) = {u, v, w} → c3 u v w ∈ G' := by
        intro x y z hxy hxz hyz hmem u v w hset
        have hmem_i : c3 x z y ∈ G' := (c3_inv hxy hxz hyz) ▸ G'.inv_mem hmem
        have hdu : u ∈ ({x, y, z} : Finset (Fin 10)) := hset ▸ by simp
        have hdv : v ∈ ({x, y, z} : Finset (Fin 10)) := hset ▸ by simp
        have hdw : w ∈ ({x, y, z} : Finset (Fin 10)) := hset ▸ by simp
        have hnd : u ≠ v ∧ u ≠ w ∧ v ≠ w := by
          have hc : ({x, y, z} : Finset (Fin 10)).card = 3 := by simp [hxy, hxz, hyz]
          rw [hset] at hc
          refine ⟨?_, ?_, ?_⟩
          · intro he; subst he
            have h1 : ({u, u, w} : Finset (Fin 10)) = {u, w} := by ext q; simp
            rw [h1] at hc
            have h2 : ({u, w} : Finset (Fin 10)).card ≤ 2 :=
              (Finset.card_insert_le u {w}).trans (by simp)
            omega
          · intro he; subst he
            have h1 : ({u, v, u} : Finset (Fin 10)) = {u, v} := by ext q; simp [or_comm]
            rw [h1] at hc
            have h2 : ({u, v} : Finset (Fin 10)).card ≤ 2 :=
              (Finset.card_insert_le u {v}).trans (by simp)
            omega
          · intro he; subst he
            have h1 : ({u, v, v} : Finset (Fin 10)) = {u, v} := by ext q; simp
            rw [h1] at hc
            have h2 : ({u, v} : Finset (Fin 10)).card ≤ 2 :=
              (Finset.card_insert_le u {v}).trans (by simp)
            omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdu hdv hdw
        rcases hdu with rfl | rfl | rfl <;> rcases hdv with rfl | rfl | rfl <;>
          rcases hdw with rfl | rfl | rfl
        all_goals try exact absurd rfl hnd.1
        all_goals try exact absurd rfl hnd.2.1
        all_goals try exact absurd rfl hnd.2.2
        all_goals
          first
          | exact hmem
          | exact hmem_i
          | (have h1 := hmem; rw [c3_rot hxy hxz hyz] at h1; exact h1)
          | (have h1 := hmem; rw [c3_rot hxy hxz hyz, c3_rot hyz hxy.symm hxz.symm] at h1; exact h1)
          | (have h1 := hmem_i; rw [c3_rot hxz hxy hyz.symm] at h1; exact h1)
          | (have h1 := hmem_i; rw [c3_rot hxz hxy hyz.symm, c3_rot hyz.symm hxz.symm hxy.symm] at h1; exact h1)
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact hrot_inv 2 7 6 (by decide) (by decide) (by decide) hT0 a b c ht_eq
      · exact hrot_inv 5 0 8 (by decide) (by decide) (by decide) hT1 a b c ht_eq
      · exact hrot_inv 4 2 9 (by decide) (by decide) (by decide) hT2 a b c ht_eq
      · exact hrot_inv 7 5 1 (by decide) (by decide) (by decide) hT3 a b c ht_eq
      · exact hrot_inv 0 4 3 (by decide) (by decide) (by decide) hT4 a b c ht_eq
    · -- All 10 points connect via `T0 = {2,7,6}`, `T2 = {4,2,9}`, `T4 = {0,4,3}`, `T1 = {5,0,8}`, `T3 = {7,5,1}`!
      let adj (u v : Fin 10) : Prop := ∃ t ∈ T, u ∈ t ∧ v ∈ t
      have hstep : ∀ u v : Fin 10, adj u v → Relation.ReflTransGen adj u v :=
        fun _ _ h => Relation.ReflTransGen.single h
      have hto2 : ∀ x : Fin 10, Relation.ReflTransGen adj x 2 := fun x => by
        fin_cases x
        · exact (hstep 0 4 ⟨{0, 4, 3}, by simp [T], by decide, by decide⟩).trans
            (hstep 4 2 ⟨{4, 2, 9}, by simp [T], by decide, by decide⟩)
        · exact (hstep 1 7 ⟨{7, 5, 1}, by simp [T], by decide, by decide⟩).trans
            (hstep 7 2 ⟨{2, 7, 6}, by simp [T], by decide, by decide⟩)
        · exact Relation.ReflTransGen.refl
        · exact (hstep 3 4 ⟨{0, 4, 3}, by simp [T], by decide, by decide⟩).trans
            (hstep 4 2 ⟨{4, 2, 9}, by simp [T], by decide, by decide⟩)
        · exact hstep 4 2 ⟨{4, 2, 9}, by simp [T], by decide, by decide⟩
        · exact (hstep 5 7 ⟨{7, 5, 1}, by simp [T], by decide, by decide⟩).trans
            (hstep 7 2 ⟨{2, 7, 6}, by simp [T], by decide, by decide⟩)
        · exact hstep 6 2 ⟨{2, 7, 6}, by simp [T], by decide, by decide⟩
        · exact hstep 7 2 ⟨{2, 7, 6}, by simp [T], by decide, by decide⟩
        · exact (hstep 8 0 ⟨{5, 0, 8}, by simp [T], by decide, by decide⟩).trans
            ((hstep 0 4 ⟨{0, 4, 3}, by simp [T], by decide, by decide⟩).trans
              (hstep 4 2 ⟨{4, 2, 9}, by simp [T], by decide, by decide⟩))
        · exact hstep 9 2 ⟨{4, 2, 9}, by simp [T], by decide, by decide⟩
      have hsym : ∀ u v : Fin 10, Relation.ReflTransGen adj u v → Relation.ReflTransGen adj v u := by
        intro u v h; induction h with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ih =>
          obtain ⟨t, ht, h1, h2⟩ := hs
          exact (Relation.ReflTransGen.single ⟨t, ht, h2, h1⟩).trans ih
      intro x y
      exact (hto2 x).trans (hsym y 2 (hto2 y))
  intro g hg
  have hmem : e.symm.permCongr g ∈ alternatingGroup (Fin 10) := by
    rw [mem_alternatingGroup, Equiv.Perm.sign_permCongr]
    exact mem_alternatingGroup.mp hg
  have hG' : e.permCongr (e.symm.permCongr g) ∈ G := hAlt_le hmem
  have heq : e.permCongr (e.symm.permCongr g) = g := by
    ext x; simp
  exact heq ▸ hG'

end FullCyclesInPrefixCodes
