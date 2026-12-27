module

public import ReutenauerFactorization.FPS
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# Flower Automaton for Finite Uniquely Decipherable Codes

Given a finite code `C ⊆ A⁺` (as a `Finset (List A)` `Cfin`), the flower automaton has:
- a distinguished base state `Sum.inl ()`, and
- for each codeword `c ∈ Cfin`, interior states `Sum.inr ⟨c, i⟩` for `i : Fin (c.1.length - 1)`,
  representing positions `i + 1` strictly inside `c` (`1 ≤ i + 1 < c.1.length`).

We define the step matrix and word transition matrix `flowerMat Cfin : List A → Matrix ... ℕ`,
prove the monoid homomorphism laws `flowerMat_nil` and `flowerMat_append`, and establish
an exact closed-form characterization `flowerMat_eq_expected` by direct induction on words,
from which `flowerMat_base_base`, `flowerMat_le_one`, and `flowerMat_series_decomp` follow
immediately.
-/

set_option autoImplicit false

namespace ReutenauerFactorization

open BoundedCodeFactors BinaryNonfreeFactorization

section Definitions

/-- States of the flower automaton of a finite word set `Cfin`:
the base state `Sum.inl ()` and interior positions `i + 1` of each codeword `c ∈ Cfin`. -/
abbrev FlowerState {A : Type*} (Cfin : Finset (List A)) : Type _ :=
  Unit ⊕ (Σ c : Cfin, Fin (c.1.length - 1))

/-- Prefix of the codeword already read upon reaching state `p` from the base state. -/
def statePref {A : Type*} {Cfin : Finset (List A)} : FlowerState Cfin → List A
  | Sum.inl () => []
  | Sum.inr ⟨c, i⟩ => c.1.take (i.1 + 1)

/-- Suffix of the codeword remaining to be read from state `p` back to the base state. -/
def stateSuff {A : Type*} {Cfin : Finset (List A)} : FlowerState Cfin → List A
  | Sum.inl () => []
  | Sum.inr ⟨c, i⟩ => c.1.drop (i.1 + 1)

/-- Transition relation on `FlowerState Cfin` on letter `a : A`. -/
def flowerStep {A : Type*} [DecidableEq A] (Cfin : Finset (List A)) (a : A) :
    FlowerState Cfin → FlowerState Cfin → Prop
  | Sum.inl (), Sum.inl () => [a] ∈ Cfin
  | Sum.inl (), Sum.inr ⟨c, i⟩ => i.1 = 0 ∧ c.1.take 1 = [a]
  | Sum.inr ⟨c, i⟩, Sum.inl () => c.1.drop (i.1 + 1) = [a]
  | Sum.inr ⟨c₁, i₁⟩, Sum.inr ⟨c₂, i₂⟩ =>
      c₁ = c₂ ∧ i₂.1 = i₁.1 + 1 ∧ c₁.1[i₁.1 + 1]? = some a

instance instDecidableFlowerStep {A : Type*} [DecidableEq A] (Cfin : Finset (List A))
    (a : A) (p q : FlowerState Cfin) : Decidable (flowerStep Cfin a p q) :=
  match p, q with
  | Sum.inl (), Sum.inl () => inferInstanceAs (Decidable ([a] ∈ Cfin))
  | Sum.inl (), Sum.inr ⟨c, i⟩ => inferInstanceAs (Decidable (i.1 = 0 ∧ c.1.take 1 = [a]))
  | Sum.inr ⟨c, i⟩, Sum.inl () => inferInstanceAs (Decidable (c.1.drop (i.1 + 1) = [a]))
  | Sum.inr ⟨c₁, i₁⟩, Sum.inr ⟨c₂, i₂⟩ =>
      inferInstanceAs (Decidable (c₁ = c₂ ∧ i₂.1 = i₁.1 + 1 ∧ c₁.1[i₁.1 + 1]? = some a))

/-- Transition matrix of a single letter `a : A` in the flower automaton. -/
def flowerStepMat {A : Type*} [DecidableEq A] (Cfin : Finset (List A)) (a : A) :
    Matrix (FlowerState Cfin) (FlowerState Cfin) ℕ :=
  Matrix.of (fun p q => if flowerStep Cfin a p q then 1 else 0)

/-- Transition matrix of a word `w : List A` in the flower automaton. -/
def flowerMat {A : Type*} [DecidableEq A] (Cfin : Finset (List A)) :
    List A → Matrix (FlowerState Cfin) (FlowerState Cfin) ℕ
  | [] => 1
  | a :: w => flowerStepMat Cfin a * flowerMat Cfin w

theorem flowerMat_nil {A : Type*} [DecidableEq A] (Cfin : Finset (List A)) :
    flowerMat Cfin [] = 1 := rfl

theorem flowerMat_cons {A : Type*} [DecidableEq A] (Cfin : Finset (List A))
    (a : A) (w : List A) :
    flowerMat Cfin (a :: w) = flowerStepMat Cfin a * flowerMat Cfin w := rfl

theorem flowerMat_append {A : Type*} [DecidableEq A] (Cfin : Finset (List A)) (u v : List A) :
    flowerMat Cfin (u ++ v) = flowerMat Cfin u * flowerMat Cfin v := by
  induction u with
  | nil => simp [flowerMat_nil]
  | cons a u ih => simp [flowerMat_cons, ih, Matrix.mul_assoc]

end Definitions

section ClosedForm

private noncomputable def noBaseVal {A : Type*} (Cfin : Finset (List A))
    (p q : FlowerState Cfin) (w : List A) : ℕ :=
  open Classical in
  match p, q with
  | Sum.inr ⟨c₁, i₁⟩, Sum.inr ⟨c₂, i₂⟩ =>
      if c₁ = c₂ ∧ i₁.1 ≤ i₂.1 ∧ w = (c₁.1.drop (i₁.1 + 1)).take (i₂.1 - i₁.1)
      then 1 else 0
  | _, _ => 0

private noncomputable def baseVisitVal {A : Type*} (C : Set (List A)) {Cfin : Finset (List A)}
    (p q : FlowerState Cfin) (w : List A) : ℕ :=
  open Classical in
  if ∃ m ∈ WordMonoid C, w = stateSuff p ++ m ++ statePref q then 1 else 0

private noncomputable def expectedVal {A : Type*} (C : Set (List A)) (Cfin : Finset (List A))
    (p q : FlowerState Cfin) (w : List A) : ℕ :=
  noBaseVal Cfin p q w + baseVisitVal C p q w

private lemma statePref_inr_length {A : Type*} {Cfin : Finset (List A)}
    (c : Cfin) (i : Fin (c.1.length - 1)) :
    (statePref (Sum.inr ⟨c, i⟩)).length = i.1 + 1 := by
  have hi : i.1 + 1 < c.1.length := by omega
  simp [statePref, List.length_take_of_le (le_of_lt hi)]

private lemma stateSuff_inr_length {A : Type*} {Cfin : Finset (List A)}
    (c : Cfin) (i : Fin (c.1.length - 1)) :
    (stateSuff (Sum.inr ⟨c, i⟩)).length = c.1.length - (i.1 + 1) := by
  simp [stateSuff]

private lemma stateSuff_inr_ne_nil {A : Type*} {Cfin : Finset (List A)}
    (c : Cfin) (i : Fin (c.1.length - 1)) :
    stateSuff (Sum.inr ⟨c, i⟩) ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [stateSuff_inr_length, List.length_nil] at hlen
  omega

private lemma statePref_inr_ne_nil {A : Type*} {Cfin : Finset (List A)}
    (c : Cfin) (i : Fin (c.1.length - 1)) :
    statePref (Sum.inr ⟨c, i⟩) ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [statePref_inr_length, List.length_nil] at hlen
  omega

private lemma flowerMat_eq_expected_aux {A : Type*} [DecidableEq A] {C : Set (List A)}
    (hC : IsCode C) (Cfin : Finset (List A)) (hCfin : ∀ x, x ∈ Cfin ↔ x ∈ C)
    (w : List A) :
    ∀ p q : FlowerState Cfin, flowerMat Cfin w p q = expectedVal C Cfin p q w := by
  classical
  induction w with
  | nil =>
    intro p q
    rw [flowerMat_nil, Matrix.one_apply]
    change (if p = q then 1 else 0) = noBaseVal Cfin p q [] + baseVisitVal C p q []
    cases p with
    | inl u =>
      cases u
      cases q with
      | inl v =>
        cases v
        dsimp only [noBaseVal, baseVisitVal]
        rw [ite_eq_left rfl, zero_add]
        split_ifs with h
        · rfl
        · exact absurd ⟨[], nil_mem_wordMonoid C, rfl⟩ h
      | inr q' =>
        rcases q' with ⟨c, i⟩
        have hne : statePref (Sum.inr ⟨c, i⟩) ≠ [] := statePref_inr_ne_nil c i
        have hbv : baseVisitVal C (Sum.inl ()) (Sum.inr ⟨c, i⟩) [] = 0 := by
          dsimp only [baseVisitVal]
          split_ifs with h
          · rcases h with ⟨m, _, hm⟩
            simp only [stateSuff, List.nil_append] at hm
            have hnil : m ++ statePref (Sum.inr ⟨c, i⟩) = [] := hm.symm
            exact absurd (List.append_eq_nil_iff.mp hnil).2 hne
          · rfl
        rw [hbv, add_zero]
        simp [noBaseVal]
    | inr p' =>
      rcases p' with ⟨c₁, i₁⟩
      have hne_p : stateSuff (Sum.inr ⟨c₁, i₁⟩) ≠ [] := stateSuff_inr_ne_nil c₁ i₁
      have hbv : baseVisitVal C (Sum.inr ⟨c₁, i₁⟩) q [] = 0 := by
        dsimp only [baseVisitVal]
        split_ifs with h
        · rcases h with ⟨m, _, hm⟩
          have hnil : stateSuff (Sum.inr ⟨c₁, i₁⟩) ++ m ++ statePref q = [] := hm.symm
          exact absurd (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hnil).1).1 hne_p
        · rfl
      cases q with
      | inl v =>
        cases v
        rw [hbv, add_zero]
        simp [noBaseVal]
      | inr q' =>
        rcases q' with ⟨c₂, i₂⟩
        rw [hbv, add_zero]
        dsimp only [noBaseVal]
        by_cases hpq : (Sum.inr ⟨c₁, i₁⟩ : FlowerState Cfin) = Sum.inr ⟨c₂, i₂⟩
        · have hc : c₁ = c₂ := congrArg (fun x => match x with | Sum.inr s => s.1 | Sum.inl () => c₁) hpq
          subst hc
          have hi : i₁ = i₂ := by
            have := Sum.inr.inj hpq
            exact eq_of_heq (Sigma.ext_iff.mp this).2
          subst hi
          rw [ite_eq_left rfl, ite_eq_left ⟨rfl, le_rfl, by simp⟩]
        · rw [ite_eq_right hpq, ite_eq_right]
          rintro ⟨hc, hle, htake⟩
          subst hc
          have hlen := congrArg List.length htake
          have hi2 : i₂.1 < c₁.1.length - 1 := i₂.isLt
          have hlen_drop : (c₁.1.drop (i₁.1 + 1)).length = c₁.1.length - (i₁.1 + 1) :=
            List.length_drop
          have hle_drop : i₂.1 - i₁.1 ≤ (c₁.1.drop (i₁.1 + 1)).length := by omega
          rw [List.length_nil, List.length_take_of_le hle_drop] at hlen
          have hi_eq : i₁ = i₂ := Fin.ext (by omega)
          exact hpq (by rw [hi_eq])
  | cons a u ih =>
    intro p q
    rw [flowerMat_cons, Matrix.mul_apply]
    simp_rw [flowerStepMat, Matrix.of_apply, ih]
    cases p with
    | inr p' =>
      rcases p' with ⟨c, i⟩
      have hi_lt : i.1 < c.1.length - 1 := i.isLt
      by_cases hlast : i.1 + 2 = c.1.length
      · -- Last interior position of `c`: only possible outgoing step is to `Sum.inl ()`
        have hstep_inr : ∀ c₂ i₂, ¬ flowerStep Cfin a (Sum.inr ⟨c, i⟩) (Sum.inr ⟨c₂, i₂⟩) := by
          intro c₂ i₂ ⟨hc, hi₂, _⟩
          subst hc
          omega
        have hsum_eq :
            (∑ r : FlowerState Cfin,
              (if flowerStep Cfin a (Sum.inr ⟨c, i⟩) r then 1 else 0) * expectedVal C Cfin r q u) =
              (if flowerStep Cfin a (Sum.inr ⟨c, i⟩) (Sum.inl ()) then 1 else 0) *
                expectedVal C Cfin (Sum.inl ()) q u := by
          refine Finset.sum_eq_single (Sum.inl ()) (fun r _ hr => ?_)
            (fun h => absurd (Finset.mem_univ _) h)
          cases r with
          | inl v => exact absurd (congrArg Sum.inl (Subsingleton.elim v ())) hr
          | inr r' =>
            rcases r' with ⟨c₂, i₂⟩
            rw [ite_eq_right (hstep_inr c₂ i₂), zero_mul]
        rw [hsum_eq]
        have hnb_lhs : noBaseVal Cfin (Sum.inr ⟨c, i⟩) q (a :: u) = 0 := by
          cases q with
          | inl _ => rfl
          | inr q' =>
            rcases q' with ⟨c₂, i₂⟩
            dsimp only [noBaseVal]
            rw [ite_eq_right]
            rintro ⟨hc, hle, htake⟩
            subst hc
            have hi2 : i₂.1 < c.1.length - 1 := i₂.isLt
            have h0 : i₂.1 - i.1 = 0 := by omega
            rw [h0, List.take_zero] at htake
            simp at htake
        have hstep_inl : flowerStep Cfin a (Sum.inr ⟨c, i⟩) (Sum.inl ()) ↔
            stateSuff (Sum.inr ⟨c, i⟩) = [a] := Iff.rfl
        simp only [hstep_inl]
        by_cases hsuff : stateSuff (Sum.inr ⟨c, i⟩) = [a]
        · rw [ite_eq_left hsuff, one_mul]
          dsimp only [expectedVal]
          have hnb0 : noBaseVal Cfin (Sum.inl ()) q u = 0 := by cases q <;> rfl
          rw [hnb0, zero_add, hnb_lhs, zero_add]
          dsimp only [baseVisitVal]
          have hsuff_eq : c.1.drop (i.1 + 1) = [a] := hsuff
          have heq_iff : (∃ m ∈ WordMonoid C, u = stateSuff (Sum.inl () : FlowerState Cfin) ++ m ++ statePref q) ↔
              ∃ m ∈ WordMonoid C, a :: u = stateSuff (Sum.inr ⟨c, i⟩) ++ m ++ statePref q := by
            simp only [stateSuff, List.nil_append, hsuff_eq]
            constructor
            · rintro ⟨m, hm, rfl⟩
              exact ⟨m, hm, rfl⟩
            · rintro ⟨m, hm, hm_eq⟩
              refine ⟨m, hm, ?_⟩
              simpa using hm_eq
          by_cases h1 : ∃ m ∈ WordMonoid C, u = stateSuff (Sum.inl () : FlowerState Cfin) ++ m ++ statePref q
          · rw [ite_eq_left h1, ite_eq_left (heq_iff.mp h1)]
          · rw [ite_eq_right h1, ite_eq_right (mt heq_iff.mpr h1)]
        · rw [ite_eq_right hsuff, zero_mul]
          symm
          dsimp only [expectedVal]
          rw [hnb_lhs, zero_add]
          dsimp only [baseVisitVal]
          rw [ite_eq_right]
          rintro ⟨m, _, hm⟩
          apply hsuff
          change c.1.drop (i.1 + 1) = [a]
          have hlen1 : (c.1.drop (i.1 + 1)).length = 1 := by
            rw [List.length_drop]
            omega
          have htake1 := congrArg (List.take 1) hm
          have hpre1 : (stateSuff (Sum.inr ⟨c, i⟩) ++ m ++ statePref q).take 1 = c.1.drop (i.1 + 1) := by
            change (c.1.drop (i.1 + 1) ++ m ++ statePref q).take 1 = c.1.drop (i.1 + 1)
            rw [List.append_assoc, List.take_append_of_le_length (by omega),
              List.take_of_length_le (by omega)]
          rw [hpre1] at htake1
          simpa using htake1.symm
      · -- Non-last interior position: `i.1 + 2 < c.1.length`
        have hlt2 : i.1 + 2 < c.1.length := by omega
        have hlt1 : i.1 + 1 < c.1.length := by omega
        have hstep_inl : ¬ flowerStep Cfin a (Sum.inr ⟨c, i⟩) (Sum.inl ()) := by
          intro h
          have hlen := congrArg List.length h
          rw [List.length_drop, List.length_singleton] at hlen
          omega
        let i' : Fin (c.1.length - 1) := ⟨i.1 + 1, by omega⟩
        let r₀ : FlowerState Cfin := Sum.inr ⟨c, i'⟩
        have hsum_eq :
            (∑ r : FlowerState Cfin,
              (if flowerStep Cfin a (Sum.inr ⟨c, i⟩) r then 1 else 0) * expectedVal C Cfin r q u) =
              (if flowerStep Cfin a (Sum.inr ⟨c, i⟩) r₀ then 1 else 0) *
                expectedVal C Cfin r₀ q u := by
          refine Finset.sum_eq_single r₀ (fun r _ hr => ?_)
            (fun h => absurd (Finset.mem_univ _) h)
          cases r with
          | inl v =>
            cases v
            rw [ite_eq_right hstep_inl, zero_mul]
          | inr r' =>
            rcases r' with ⟨c₂, i₂⟩
            by_cases hstep : flowerStep Cfin a (Sum.inr ⟨c, i⟩) (Sum.inr ⟨c₂, i₂⟩)
            · exfalso
              rcases hstep with ⟨hc, hi₂, _⟩
              subst hc
              apply hr
              have : i₂ = i' := Fin.ext hi₂
              rw [this]
            · rw [ite_eq_right hstep, zero_mul]
        rw [hsum_eq]
        have hdrop_cons : c.1.drop (i.1 + 1) = c.1[i.1 + 1] :: c.1.drop (i.1 + 2) :=
          List.drop_eq_getElem_cons hlt1
        have hstep_r₀ : flowerStep Cfin a (Sum.inr ⟨c, i⟩) r₀ ↔ c.1[i.1 + 1] = a := by
          simp only [flowerStep, r₀, i', true_and, List.getElem?_eq_getElem hlt1, Option.some.injEq]
        simp only [hstep_r₀]
        by_cases ha : c.1[i.1 + 1] = a
        · rw [ite_eq_left ha, one_mul]
          have hbv_eq : baseVisitVal C r₀ q u = baseVisitVal C (Sum.inr ⟨c, i⟩) q (a :: u) := by
            dsimp only [baseVisitVal]
            have hdrop_a : c.1.drop (i.1 + 1) = a :: c.1.drop (i.1 + 2) := by
              rw [hdrop_cons, ha]
            have hsuff_r0 : stateSuff r₀ = c.1.drop (i.1 + 2) := rfl
            have hsuff_p : stateSuff (Sum.inr ⟨c, i⟩) = a :: c.1.drop (i.1 + 2) := by
              change c.1.drop (i.1 + 1) = _
              exact hdrop_a
            have heq_iff : (∃ m ∈ WordMonoid C, u = stateSuff r₀ ++ m ++ statePref q) ↔
                ∃ m ∈ WordMonoid C, a :: u = stateSuff (Sum.inr ⟨c, i⟩) ++ m ++ statePref q := by
              rw [hsuff_r0, hsuff_p]
              constructor
              · rintro ⟨m, hm, hu⟩
                refine ⟨m, hm, ?_⟩
                simp [hu]
              · rintro ⟨m, hm, hm_eq⟩
                refine ⟨m, hm, ?_⟩
                simpa using hm_eq
            by_cases h1 : ∃ m ∈ WordMonoid C, u = stateSuff r₀ ++ m ++ statePref q
            · rw [ite_eq_left h1, ite_eq_left (heq_iff.mp h1)]
            · rw [ite_eq_right h1, ite_eq_right (mt heq_iff.mpr h1)]
          have hnb_eq : noBaseVal Cfin r₀ q u = noBaseVal Cfin (Sum.inr ⟨c, i⟩) q (a :: u) := by
            cases q with
            | inl _ => rfl
            | inr q' =>
              rcases q' with ⟨c₂, i₂⟩
              dsimp only [noBaseVal, r₀, i']
              have hdrop_a : c.1.drop (i.1 + 1) = a :: c.1.drop (i.1 + 2) := by
                rw [hdrop_cons, ha]
              have heq_iff :
                  (c = c₂ ∧ i.1 + 1 ≤ i₂.1 ∧ u = (c.1.drop (i.1 + 1 + 1)).take (i₂.1 - (i.1 + 1))) ↔
                  (c = c₂ ∧ i.1 ≤ i₂.1 ∧ a :: u = (c.1.drop (i.1 + 1)).take (i₂.1 - i.1)) := by
                constructor
                · rintro ⟨rfl, hle, hu⟩
                  refine ⟨rfl, by omega, ?_⟩
                  have hsub : i₂.1 - i.1 = (i₂.1 - (i.1 + 1)) + 1 := by omega
                  rw [hsub, hdrop_a, List.take_succ_cons, hu]
                · rintro ⟨rfl, hle, htake⟩
                  have hne0 : i₂.1 - i.1 ≠ 0 := by
                    intro h0
                    rw [h0, List.take_zero] at htake
                    simp at htake
                  have hle1 : i.1 + 1 ≤ i₂.1 := by omega
                  refine ⟨rfl, hle1, ?_⟩
                  have hsub : i₂.1 - i.1 = (i₂.1 - (i.1 + 1)) + 1 := by omega
                  rw [hsub, hdrop_a, List.take_succ_cons] at htake
                  exact (List.cons.inj htake).2
              by_cases h1 : c = c₂ ∧ i.1 + 1 ≤ i₂.1 ∧
                  u = (c.1.drop (i.1 + 1 + 1)).take (i₂.1 - (i.1 + 1))
              · rw [ite_eq_left h1, ite_eq_left (heq_iff.mp h1)]
              · rw [ite_eq_right h1, ite_eq_right (mt heq_iff.mpr h1)]
          dsimp only [expectedVal]
          rw [hbv_eq, hnb_eq]
        · rw [ite_eq_right ha, zero_mul]
          symm
          have hbv0 : baseVisitVal C (Sum.inr ⟨c, i⟩) q (a :: u) = 0 := by
            dsimp only [baseVisitVal]
            rw [ite_eq_right]
            rintro ⟨m, _, hm⟩
            change a :: u = c.1.drop (i.1 + 1) ++ m ++ statePref q at hm
            rw [hdrop_cons, List.cons_append, List.cons_append] at hm
            exact ha (List.cons.inj hm).1.symm
          have hnb0 : noBaseVal Cfin (Sum.inr ⟨c, i⟩) q (a :: u) = 0 := by
            cases q with
            | inl _ => rfl
            | inr q' =>
              rcases q' with ⟨c₂, i₂⟩
              dsimp only [noBaseVal]
              rw [ite_eq_right]
              rintro ⟨_, hle, htake⟩
              by_cases h0 : i₂.1 - i.1 = 0
              · rw [h0, List.take_zero] at htake
                simp at htake
              · have hsub : i₂.1 - i.1 = (i₂.1 - (i.1 + 1)) + 1 := by omega
                rw [hsub, hdrop_cons, List.take_succ_cons] at htake
                exact ha (List.cons.inj htake).1.symm
          simp [expectedVal, hbv0, hnb0]
    | inl v =>
      cases v
      -- Base state `Sum.inl ()`:
      have hnb_rhs : noBaseVal Cfin (Sum.inl ()) q (a :: u) = 0 := by
        cases q <;> rfl
      simp only [expectedVal, mul_add]
      rw [Finset.sum_add_distrib]
      -- First sum: `S₁ = ∑ r, step(r) * noBaseVal Cfin r q u`
      have hS1 : (∑ r : FlowerState Cfin,
          (if flowerStep Cfin a (Sum.inl ()) r then 1 else 0) * noBaseVal Cfin r q u) =
          if a :: u = statePref q then 1 else 0 := by
        cases q with
        | inl v' =>
          cases v'
          have h0 : ∀ r : FlowerState Cfin, noBaseVal Cfin r (Sum.inl ()) u = 0 := by
            intro r; cases r <;> rfl
          simp [h0, statePref]
        | inr q' =>
          rcases q' with ⟨c₂, i₂⟩
          have hc₂_pos : 0 < c₂.1.length - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) i₂.isLt
          let i₀ : Fin (c₂.1.length - 1) := ⟨0, hc₂_pos⟩
          let r₀ : FlowerState Cfin := Sum.inr ⟨c₂, i₀⟩
          have hsum : (∑ r : FlowerState Cfin,
              (if flowerStep Cfin a (Sum.inl ()) r then 1 else 0) *
                noBaseVal Cfin r (Sum.inr ⟨c₂, i₂⟩) u) =
              (if flowerStep Cfin a (Sum.inl ()) r₀ then 1 else 0) *
                noBaseVal Cfin r₀ (Sum.inr ⟨c₂, i₂⟩) u := by
            refine Finset.sum_eq_single r₀ (fun r _ hr => ?_)
              (fun h => absurd (Finset.mem_univ _) h)
            cases r with
            | inl _ => simp [noBaseVal]
            | inr r' =>
              rcases r' with ⟨c₁, i₁⟩
              by_cases hterm : flowerStep Cfin a (Sum.inl ()) (Sum.inr ⟨c₁, i₁⟩) ∧
                  noBaseVal Cfin (Sum.inr ⟨c₁, i₁⟩) (Sum.inr ⟨c₂, i₂⟩) u ≠ 0
              · exfalso
                rcases hterm with ⟨⟨hi₁, _⟩, hnb_ne⟩
                dsimp only [noBaseVal] at hnb_ne
                split_ifs at hnb_ne with hcond
                · rcases hcond with ⟨hc, _, _⟩
                  subst hc
                  apply hr
                  have : i₁ = i₀ := Fin.ext hi₁
                  rw [this]
                · exact hnb_ne rfl
              · rw [not_and_or] at hterm
                rcases hterm with h1 | h2
                · rw [ite_eq_right h1, zero_mul]
                · rw [not_not.mp h2, mul_zero]
          rw [hsum]
          have hcond_iff : (c₂.1.take 1 = [a] ∧ u = (c₂.1.drop 1).take i₂.1) ↔
              a :: u = statePref (Sum.inr ⟨c₂, i₂⟩) := by
            simp only [statePref]
            have hc₂_len : 1 ≤ c₂.1.length := by omega
            constructor
            · rintro ⟨htake1, hu⟩
              have hc₂_eq : c₂.1 = a :: c₂.1.drop 1 := by
                have h := List.take_append_drop 1 c₂.1
                rw [htake1] at h
                simpa using h.symm
              conv_rhs => arg 2; rw [hc₂_eq]
              rw [List.take_succ_cons, hu]
            · intro h
              have htake1 : c₂.1.take 1 = [a] := by
                have h1 := congrArg (List.take 1) h
                rw [List.take_take, Nat.min_eq_left (by omega)] at h1
                simpa using h1.symm
              have hc₂_eq : c₂.1 = a :: c₂.1.drop 1 := by
                have h' := List.take_append_drop 1 c₂.1
                rw [htake1] at h'
                simpa using h'.symm
              have h' : a :: u = (a :: c₂.1.drop 1).take (i₂.1 + 1) := by
                conv_rhs => arg 2; rw [← hc₂_eq]
                exact h
              rw [List.take_succ_cons] at h'
              exact ⟨htake1, (List.cons.inj h').2⟩
          have hstep_iff : flowerStep Cfin a (Sum.inl ()) r₀ ↔ c₂.1.take 1 = [a] := by
            simp [flowerStep, r₀, i₀]
          have hnb_iff : noBaseVal Cfin r₀ (Sum.inr ⟨c₂, i₂⟩) u =
              if u = (c₂.1.drop 1).take i₂.1 then 1 else 0 := by
            dsimp only [noBaseVal, r₀, i₀]
            split_ifs with h1 h2 h2
            · rfl
            · exact absurd (by simpa using h1.2.2) h2
            · exact absurd ⟨rfl, Nat.zero_le _, by simpa using h2⟩ h1
            · rfl
          rw [hnb_iff]
          by_cases hc : c₂.1.take 1 = [a] ∧ u = (c₂.1.drop 1).take i₂.1
          · rw [ite_eq_left (hstep_iff.mpr hc.1), one_mul, ite_eq_left hc.2, ite_eq_left (hcond_iff.mp hc)]
          · rw [ite_eq_right (mt hcond_iff.mpr hc)]
            by_cases ht1 : c₂.1.take 1 = [a]
            · have hnu : u ≠ (c₂.1.drop 1).take i₂.1 := fun hu => hc ⟨ht1, hu⟩
              rw [ite_eq_left (hstep_iff.mpr ht1), one_mul, ite_eq_right hnu]
            · rw [ite_eq_right (mt hstep_iff.mp ht1), zero_mul]
      -- Second sum: `S₂ = ∑ r, step(r) * baseVisitVal C r q u`
      let stepWord : FlowerState Cfin → List A
        | Sum.inl () => [a]
        | Sum.inr ⟨c, _⟩ => c.1
      have h_of_term : ∀ r : FlowerState Cfin,
          flowerStep Cfin a (Sum.inl ()) r →
          ∀ m ∈ WordMonoid C, u = stateSuff r ++ m ++ statePref q →
          stepWord r ∈ C ∧ a :: u = stepWord r ++ m ++ statePref q := by
        intro r hstep m hm hu
        cases r with
        | inl v' =>
          cases v'
          refine ⟨(hCfin [a]).mp hstep, ?_⟩
          simp only [stateSuff, List.nil_append] at hu
          simp [stepWord, hu]
        | inr s =>
          rcases s with ⟨c, i⟩
          rcases hstep with ⟨hi0, htake1⟩
          refine ⟨(hCfin c.1).mp c.2, ?_⟩
          have hc_eq : c.1 = a :: c.1.drop 1 := by
            have h := List.take_append_drop 1 c.1
            rw [htake1] at h
            simpa using h.symm
          have hsuff : stateSuff (Sum.inr ⟨c, i⟩) = c.1.drop 1 := by
            simp [stateSuff, hi0]
          rw [hsuff] at hu
          simp only [stepWord]
          rw [hc_eq]
          simp [hu]
      have hS2 : (∑ r : FlowerState Cfin,
          (if flowerStep Cfin a (Sum.inl ()) r then 1 else 0) * baseVisitVal C r q u) =
          if ∃ c ∈ C, ∃ m ∈ WordMonoid C, a :: u = c ++ m ++ statePref q then 1 else 0 := by
        by_cases hex : ∃ c ∈ C, ∃ m ∈ WordMonoid C, a :: u = c ++ m ++ statePref q
        · rw [ite_eq_left hex]
          rcases hex with ⟨c, hcC, m, hm, h_eq⟩
          have hc_ne : c ≠ [] := hC.ne_nil hcC
          have hc_fin : c ∈ Cfin := (hCfin c).mpr hcC
          have hc_pos : 0 < c.length := List.length_pos_iff.mpr hc_ne
          have htake1 : c.take 1 = [a] := by
            have h1 := congrArg (List.take 1) h_eq
            have hpre1 : (c ++ m ++ statePref q).take 1 = c.take 1 := by
              rw [List.append_assoc, List.take_append_of_le_length hc_pos]
            rw [hpre1] at h1
            simpa using h1.symm
          let r₀ : FlowerState Cfin :=
            if h1 : c.length = 1 then Sum.inl ()
            else Sum.inr ⟨⟨c, hc_fin⟩, ⟨0, show 0 < (⟨c, hc_fin⟩ : Cfin).1.length - 1 by
              change 0 < c.length - 1; omega⟩⟩
          have hr₀_step : flowerStep Cfin a (Sum.inl ()) r₀ := by
            by_cases h1 : c.length = 1
            · simp only [r₀, dite_eq_left h1, flowerStep]
              have hc_eq_a : c = [a] := by
                have := List.take_of_length_le (by omega : c.length ≤ 1)
                rw [← this, htake1]
              rw [← hc_eq_a]
              exact hc_fin
            · simp [r₀, dite_eq_right h1, flowerStep, htake1]
          have hr₀_bv : baseVisitVal C r₀ q u = 1 := by
            dsimp only [baseVisitVal]
            rw [ite_eq_left]
            refine ⟨m, hm, ?_⟩
            by_cases h1 : c.length = 1
            · simp only [r₀, dite_eq_left h1, stateSuff, List.nil_append]
              have hc_eq_a : c = [a] := by
                have := List.take_of_length_le (by omega : c.length ≤ 1)
                rw [← this, htake1]
              rw [hc_eq_a] at h_eq
              simpa using h_eq
            · simp only [r₀, dite_eq_right h1, stateSuff, Nat.zero_add]
              have hc_eq : c = a :: c.drop 1 := by
                have h := List.take_append_drop 1 c
                rw [htake1] at h
                simpa using h.symm
              rw [hc_eq] at h_eq
              simpa using h_eq
          have hsum_single : (∑ r : FlowerState Cfin,
              (if flowerStep Cfin a (Sum.inl ()) r then 1 else 0) * baseVisitVal C r q u) =
              (if flowerStep Cfin a (Sum.inl ()) r₀ then 1 else 0) * baseVisitVal C r₀ q u := by
            refine Finset.sum_eq_single r₀ (fun r _ hr => ?_)
              (fun h => absurd (Finset.mem_univ _) h)
            by_cases hterm : flowerStep Cfin a (Sum.inl ()) r ∧ baseVisitVal C r q u ≠ 0
            · exfalso
              rcases hterm with ⟨hstep, hbv⟩
              dsimp only [baseVisitVal] at hbv
              have hex_r : ∃ m' ∈ WordMonoid C, u = stateSuff r ++ m' ++ statePref q := by
                by_contra hno
                rw [ite_eq_right hno] at hbv
                exact hbv rfl
              rcases hex_r with ⟨m', hm', hu'⟩
              obtain ⟨hr_C, ha_eq⟩ := h_of_term r hstep m' hm' hu'
              have hcm : stepWord r ++ m' = c ++ m := by
                have heq' : (stepWord r ++ m') ++ statePref q = (c ++ m) ++ statePref q := by
                  rw [← ha_eq, h_eq]
                exact List.append_cancel_right heq'
              rcases hm' with ⟨ws', hws', rfl⟩
              rcases hm with ⟨ws, hws, rfl⟩
              have hflat : (stepWord r :: ws').flatten = (c :: ws).flatten := by
                simpa [List.flatten_cons] using hcm
              have hws_eq := hC.unique
                (fun z hz => by
                  rcases List.mem_cons.mp hz with rfl | hz
                  · exact hr_C
                  · exact hws' z hz)
                (fun z hz => by
                  rcases List.mem_cons.mp hz with rfl | hz
                  · exact hcC
                  · exact hws z hz)
                hflat
              have hword_eq : stepWord r = c := (List.cons.inj hws_eq).1
              apply hr
              cases r with
              | inl v' =>
                cases v'
                have hc1 : c.length = 1 := by
                  rw [← hword_eq]
                  rfl
                simp [r₀, dite_eq_left hc1]
              | inr s =>
                rcases s with ⟨c', i'⟩
                have hlen_eq : c'.1.length = c.length := congrArg List.length hword_eq
                have hc_gt1 : c.length ≠ 1 := by
                  have hlt := i'.isLt
                  omega
                have hi0 : i'.1 = 0 := hstep.1
                simp only [r₀, dite_eq_right hc_gt1]
                have hc'_sub : c' = ⟨c, hc_fin⟩ := Subtype.ext hword_eq
                subst hc'_sub
                have hi'_eq : i' = ⟨0, show 0 < (⟨c, hc_fin⟩ : Cfin).1.length - 1 by
                  change 0 < c.length - 1; omega⟩ := Fin.ext hi0
                rw [hi'_eq]
            · rw [not_and_or] at hterm
              rcases hterm with h1 | h2
              · rw [ite_eq_right h1, zero_mul]
              · rw [not_not.mp h2, mul_zero]
          rw [hsum_single, ite_eq_left hr₀_step, one_mul, hr₀_bv]
        · rw [ite_eq_right hex]
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hstep : flowerStep Cfin a (Sum.inl ()) r
          · have hbv0 : baseVisitVal C r q u = 0 := by
              dsimp only [baseVisitVal]
              rw [ite_eq_right]
              rintro ⟨m, hm, hu⟩
              obtain ⟨hr_C, ha_eq⟩ := h_of_term r hstep m hm hu
              exact hex ⟨stepWord r, hr_C, m, hm, ha_eq⟩
            rw [hbv0, mul_zero]
          · rw [ite_eq_right hstep, zero_mul]
      rw [hS1, hS2]
      rw [hnb_rhs, zero_add]
      dsimp only [baseVisitVal]
      by_cases hpre : a :: u = statePref q
      · rw [ite_eq_left hpre]
        have hno : ¬ ∃ c ∈ C, ∃ m ∈ WordMonoid C, a :: u = c ++ m ++ statePref q := by
          rintro ⟨c, hcC, m, _, hm⟩
          rw [hpre] at hm
          have hlen := congrArg List.length hm
          simp only [List.length_append] at hlen
          have hne := hC.ne_nil hcC
          have hcpos : 0 < c.length := List.length_pos_iff.mpr hne
          omega
        rw [ite_eq_right hno, add_zero]
        rw [ite_eq_left ⟨[], nil_mem_wordMonoid C, by simp [stateSuff, hpre]⟩]
      · rw [ite_eq_right hpre, zero_add]
        have heq_iff : (∃ c ∈ C, ∃ m ∈ WordMonoid C, a :: u = c ++ m ++ statePref q) ↔
            ∃ m ∈ WordMonoid C, a :: u = stateSuff (Sum.inl () : FlowerState Cfin) ++ m ++ statePref q := by
          simp only [stateSuff, List.nil_append]
          constructor
          · rintro ⟨c, hcC, m, hm, hm_eq⟩
            exact ⟨c ++ m, append_mem_wordMonoid (mem_wordMonoid_of_mem hcC) hm,
              by simpa [List.append_assoc] using hm_eq⟩
          · rintro ⟨m, hm, hm_eq⟩
            rcases hm with ⟨ws, hws, rfl⟩
            cases ws with
            | nil =>
              simp only [List.flatten_nil, List.nil_append] at hm_eq
              exact absurd hm_eq hpre
            | cons c cs =>
              refine ⟨c, hws c (by simp), cs.flatten,
                ⟨cs, fun z hz => hws z (by simp [hz]), rfl⟩, ?_⟩
              simpa [List.flatten_cons, List.append_assoc] using hm_eq
        by_cases h1 : ∃ c ∈ C, ∃ m ∈ WordMonoid C, a :: u = c ++ m ++ statePref q
        · rw [ite_eq_left h1, ite_eq_left (heq_iff.mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (mt heq_iff.mpr h1)]

private lemma flowerMat_eq_expected {A : Type*} [DecidableEq A] {C : Set (List A)}
    (hC : IsCode C) (hCfin : C.Finite) (w : List A)
    (p q : FlowerState hCfin.toFinset) :
    flowerMat hCfin.toFinset w p q = expectedVal C hCfin.toFinset p q w :=
  flowerMat_eq_expected_aux hC hCfin.toFinset (fun _ => hCfin.mem_toFinset) w p q

end ClosedForm

section MainTheorems

theorem flowerMat_base_base {A : Type*} [DecidableEq A] {C : Set (List A)}
    (hC : IsCode C) (hCfin : C.Finite) (w : List A) :
    flowerMat hCfin.toFinset w (Sum.inl ()) (Sum.inl ()) =
      by classical exact if w ∈ WordMonoid C then 1 else 0 := by
  classical
  rw [flowerMat_eq_expected hC hCfin w (Sum.inl ()) (Sum.inl ())]
  simp [expectedVal, noBaseVal, baseVisitVal, stateSuff, statePref]

theorem flowerMat_le_one {A : Type*} [DecidableEq A] {C : Set (List A)}
    (hC : IsCode C) (hCfin : C.Finite) (w : List A)
    (p q : FlowerState hCfin.toFinset) :
    flowerMat hCfin.toFinset w p q ≤ 1 := by
  classical
  rw [flowerMat_eq_expected hC hCfin w p q]
  simp only [expectedVal]
  by_cases hnb : noBaseVal hCfin.toFinset p q w = 0
  · rw [hnb, zero_add]
    dsimp only [baseVisitVal]
    split_ifs <;> omega
  · have hbv : baseVisitVal C p q w = 0 := by
      dsimp only [baseVisitVal]
      rw [ite_eq_right]
      rintro ⟨m, _, hm⟩
      cases p with
      | inl _ =>
        simp [noBaseVal] at hnb
      | inr p' =>
        rcases p' with ⟨c₁, i₁⟩
        cases q with
        | inl _ =>
          simp [noBaseVal] at hnb
        | inr q' =>
          rcases q' with ⟨c₂, i₂⟩
          dsimp only [noBaseVal] at hnb
          split_ifs at hnb with hcond
          · rcases hcond with ⟨hc, hle, htake⟩
            have hlen_w : w.length ≤ i₂.1 - i₁.1 := by
              rw [htake]
              exact List.length_take_le _ _
            have hlen_m : (stateSuff (Sum.inr ⟨c₁, i₁⟩)).length ≤ w.length := by
              rw [hm]
              simp only [List.length_append]
              omega
            have hsuff_len := stateSuff_inr_length c₁ i₁
            have hi2_lt : i₂.1 < c₁.1.length - 1 := by
              rw [hc]
              exact i₂.isLt
            omega
          · exact hnb rfl
    rw [hbv, add_zero]
    cases p <;> cases q <;> dsimp only [noBaseVal]
    all_goals try exact Nat.zero_le 1
    split_ifs <;> omega

theorem flowerMat_series_decomp {A : Type*} [DecidableEq A] {C : Set (List A)}
    (hC : IsCode C) (hCfin : C.Finite)
    (p q : FlowerState hCfin.toFinset) :
    ∃ T : FPS A ℚ, T.IsPoly ∧
      ∀ w : List A, (flowerMat hCfin.toFinset w p q : ℚ) =
        (T + FPS.single (stateSuff p) 1 * FPS.char (WordMonoid C) * FPS.single (statePref q) 1).coeff w := by
  classical
  let T : FPS A ℚ := ⟨fun w => (noBaseVal hCfin.toFinset p q w : ℚ)⟩
  refine ⟨T, ?_, fun w => ?_⟩
  · cases p with
    | inl _ =>
      have hT0 : T = 0 := by
        ext w
        simp [T, noBaseVal]
      rw [hT0]
      exact FPS.isPoly_zero
    | inr p' =>
      rcases p' with ⟨c₁, i₁⟩
      cases q with
      | inl _ =>
        have hT0 : T = 0 := by
          ext w
          simp [T, noBaseVal]
        rw [hT0]
        exact FPS.isPoly_zero
      | inr q' =>
        rcases q' with ⟨c₂, i₂⟩
        refine Set.Finite.subset (Set.finite_singleton ((c₁.1.drop (i₁.1 + 1)).take (i₂.1 - i₁.1))) ?_
        intro w hw
        simp only [mem_wsSupport, T, noBaseVal] at hw
        split_ifs at hw with hcond
        · exact Set.mem_singleton_iff.mpr hcond.2.2
        · exact absurd rfl hw
  · rw [flowerMat_eq_expected hC hCfin w p q]
    simp only [expectedVal, Nat.cast_add, add_coeff]
    congr 1
    rw [FPS.single_one_mul_mul_single_one_coeff]
    have hcond_iff :
        (stateSuff p <+: w ∧ statePref q <:+ w.drop (stateSuff p).length ∧
          (w.drop (stateSuff p).length).take
            (w.length - (stateSuff p).length - (statePref q).length) ∈ WordMonoid C) ↔
        (∃ m ∈ WordMonoid C, w = stateSuff p ++ m ++ statePref q) := by
      constructor
      · rintro ⟨⟨s, hs⟩, ⟨m, hm⟩, hmem⟩
        have hs_eq : w.drop (stateSuff p).length = s := by
          rw [← hs, List.drop_left]
        rw [hs_eq] at hm hmem
        have hm_eq : s.take (w.length - (stateSuff p).length - (statePref q).length) = m := by
          have hlen : w.length - (stateSuff p).length - (statePref q).length = m.length := by
            have := congrArg List.length hs
            have := congrArg List.length hm
            simp only [List.length_append] at *
            omega
          rw [hlen, ← hm, List.take_left]
        rw [hm_eq] at hmem
        refine ⟨m, hmem, ?_⟩
        rw [← hs, ← hm, List.append_assoc]
      · rintro ⟨m, hm, hw_eq⟩
        have hpre : stateSuff p <+: w := ⟨m ++ statePref q, by simpa [List.append_assoc] using hw_eq.symm⟩
        have hdrop : w.drop (stateSuff p).length = m ++ statePref q := by
          rw [hw_eq, List.append_assoc, List.drop_left]
        have hsuf : statePref q <:+ w.drop (stateSuff p).length := by
          rw [hdrop]
          exact List.suffix_append m (statePref q)
        have hlen : w.length - (stateSuff p).length - (statePref q).length = m.length := by
          have := congrArg List.length hw_eq
          simp only [List.length_append] at this
          omega
        refine ⟨hpre, hsuf, ?_⟩
        rw [hdrop, hlen, List.take_left]
        exact hm
    dsimp only [baseVisitVal]
    by_cases hpre : stateSuff p <+: w ∧ statePref q <:+ w.drop (stateSuff p).length
    · rw [ite_eq_left hpre]
      by_cases hmem : (w.drop (stateSuff p).length).take
          (w.length - (stateSuff p).length - (statePref q).length) ∈ WordMonoid C
      · rw [FPS.char_coeff_mem hmem, ite_eq_left (hcond_iff.mp ⟨hpre.1, hpre.2, hmem⟩)]
        simp
      · rw [FPS.char_coeff_not_mem hmem, ite_eq_right]
        · simp
        · intro hex
          exact hmem (hcond_iff.mpr hex).2.2
    · rw [ite_eq_right hpre, ite_eq_right]
      · simp
      · intro hex
        have h := hcond_iff.mpr hex
        exact hpre ⟨h.1, h.2.1⟩

end MainTheorems

end ReutenauerFactorization
