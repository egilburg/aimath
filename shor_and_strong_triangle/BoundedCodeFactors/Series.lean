module

public import BinaryNonfreeFactorization.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Noncommutative Formal Power Series and Rational Series

This module sets up the foundational noncommutative formal power series machinery for
`BoundedCodeFactors` (*Bounded nondense factorizations of maximal codes*, r2):
- Contiguous factors (`IsFactor`), nondense / thin languages (`IsThin`), and maximal
  uniquely decipherable codes (`IsMaximalCode`).
- Noncommutative formal series `WordSeries A R := List A → R`, algebraic operations
  (`wsZero`, `wsOne`, `wsAdd`, `wsNeg`, `wsSub`, `wsChar`, `wsAlpha`, `wsMul`),
  their semiring/ring identities, and support bounds (`wsSupport`).
- Formal Kleene star `wsStar F` for series with `F [] = 0`, inverse identities
  `(1 - F) * wsStar F = 1` and `wsStar F * (1 - F) = 1`, and the characteristic series
  identity `wsStar (wsChar C) = wsChar (WordMonoid C)` for any code `C`.
- Coefficient boundedness (`IsBoundedInt`, `IsBoundedComplex`).
- Integral rational series (`IsRationalSeries`) via finite linear representations
  `λ ⬝ᵥ (M_w *ᵥ γ)` over `ℤ`, with closure under `1`, regular characteristic series,
  addition, negation, subtraction, Cauchy product, and `wsStar`.
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open BinaryNonfreeFactorization
open Computability

section Languages

variable {A : Type*}

/-- `IsFactor v w` means `v` is a contiguous factor of `w`: `∃ p s, p ++ v ++ s = w`. -/
def IsFactor (v w : List A) : Prop :=
  ∃ p s : List A, p ++ v ++ s = w

theorem isFactor_iff_isInfix (v w : List A) : IsFactor v w ↔ v <:+: w :=
  Iff.rfl

theorem isFactor_refl (w : List A) : IsFactor w w :=
  ⟨[], [], by simp⟩

theorem IsFactor.trans {u v w : List A} (h₁ : IsFactor u v) (h₂ : IsFactor v w) :
    IsFactor u w :=
  List.IsInfix.trans h₁ h₂

theorem isFactor_of_prefix {v w : List A} (h : v <+: w) : IsFactor v w := by
  rcases h with ⟨s, hs⟩
  exact ⟨[], s, by simpa using hs⟩

theorem isFactor_of_suffix {v w : List A} (h : v <:+ w) : IsFactor v w := by
  rcases h with ⟨p, hp⟩
  exact ⟨p, [], by simpa using hp⟩

theorem isFactor_append_left (v w : List A) : IsFactor v (v ++ w) :=
  ⟨[], w, rfl⟩

theorem isFactor_append_right (u v : List A) : IsFactor v (u ++ v) :=
  ⟨u, [], by simp⟩

theorem isFactor_append_split {v u₁ u₂ : List A} (h : IsFactor v (u₁ ++ u₂)) :
    IsFactor v u₁ ∨ IsFactor v u₂ ∨
      ∃ v₁ v₂, v₁ ≠ [] ∧ v₂ ≠ [] ∧ v = v₁ ++ v₂ ∧ v₁ <:+ u₁ ∧ v₂ <+: u₂ := by
  rcases h with ⟨p, s, hps⟩
  by_cases hpv : p.length + v.length ≤ u₁.length
  · left
    refine ⟨p, u₁.drop (p.length + v.length), ?_⟩
    have htake : (p ++ v ++ s).take (p.length + v.length) = (u₁ ++ u₂).take (p.length + v.length) :=
      congrArg (List.take (p.length + v.length)) hps
    have hlhs : (p ++ v ++ s).take (p.length + v.length) = p ++ v := by
      rw [List.append_assoc]
      have : (p ++ (v ++ s)).take (p ++ v).length = p ++ v := by
        rw [← List.append_assoc]
        exact List.take_left
      simpa [List.length_append] using this
    have hrhs : (u₁ ++ u₂).take (p.length + v.length) = u₁.take (p.length + v.length) :=
      List.take_append_of_le_length hpv
    rw [hlhs, hrhs] at htake
    rw [htake, List.take_append_drop]
  · by_cases hup : u₁.length ≤ p.length
    · right; left
      refine ⟨p.drop u₁.length, s, ?_⟩
      have hdrop : (p ++ v ++ s).drop u₁.length = (u₁ ++ u₂).drop u₁.length :=
        congrArg (List.drop u₁.length) hps
      have hlhs : (p ++ v ++ s).drop u₁.length = p.drop u₁.length ++ v ++ s := by
        rw [List.append_assoc, List.drop_append_of_le_length hup, List.append_assoc]
      have hrhs : (u₁ ++ u₂).drop u₁.length = u₂ := by
        simp
      rw [hlhs, hrhs] at hdrop
      exact hdrop
    · right; right
      have hp_lt : p.length < u₁.length := Nat.lt_of_not_ge hup
      have hpv_gt : u₁.length < p.length + v.length := Nat.lt_of_not_ge hpv
      set r := u₁.length - p.length
      have hr_pos : 0 < r := by omega
      have hr_lt : r < v.length := by omega
      refine ⟨v.take r, v.drop r, ?_, ?_, (List.take_append_drop r v).symm, ?_, ?_⟩
      · intro hnil
        have hlen := congrArg List.length hnil
        simp only [List.length_take, List.length_nil] at hlen
        omega
      · intro hnil
        have hlen := congrArg List.length hnil
        simp only [List.length_drop, List.length_nil] at hlen
        omega
      · have heq : (p ++ v.take r) ++ (v.drop r ++ s) = u₁ ++ u₂ := by
          rw [List.append_assoc p (v.take r) (v.drop r ++ s),
            ← List.append_assoc (v.take r) (v.drop r) s, List.take_append_drop,
            ← List.append_assoc p v s]
          exact hps
        have hlen : (p ++ v.take r).length = u₁.length := by
          simp only [List.length_append, List.length_take]
          omega
        exact ⟨p, (List.append_inj heq hlen).1⟩
      · have heq : (p ++ v.take r) ++ (v.drop r ++ s) = u₁ ++ u₂ := by
          rw [List.append_assoc p (v.take r) (v.drop r ++ s),
            ← List.append_assoc (v.take r) (v.drop r) s, List.take_append_drop,
            ← List.append_assoc p v s]
          exact hps
        have hlen : (p ++ v.take r).length = u₁.length := by
          simp only [List.length_append, List.length_take]
          omega
        exact ⟨s, (List.append_inj heq hlen).2⟩

/-- A language `L ⊆ A*` is nondense, or thin, if some nonempty word `v` is absent as a
contiguous factor of every word in `L`. -/
def IsThin (L : Set (List A)) : Prop :=
  ∃ v : List A, v ≠ [] ∧ ∀ w ∈ L, ¬ IsFactor v w

theorem isThin_mono {L₁ L₂ : Set (List A)} (hsub : L₁ ⊆ L₂) (hL₂ : IsThin L₂) :
    IsThin L₁ := by
  rcases hL₂ with ⟨v, hv, h⟩
  exact ⟨v, hv, fun w hw => h w (hsub hw)⟩

theorem isThin_empty [Nonempty A] : IsThin (∅ : Set (List A)) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨[a], by simp, fun _ hw => False.elim hw⟩

theorem isThin_union {L₁ L₂ : Set (List A)} (h₁ : IsThin L₁) (h₂ : IsThin L₂) :
    IsThin (L₁ ∪ L₂) := by
  rcases h₁ with ⟨v₁, hv₁, h₁⟩
  rcases h₂ with ⟨v₂, hv₂, h₂⟩
  refine ⟨v₁ ++ v₂, by simp [hv₁], fun w hw hfac => ?_⟩
  rcases hw with hw | hw
  · exact h₁ w hw ((isFactor_append_left v₁ v₂).trans hfac)
  · exact h₂ w hw ((isFactor_append_right v₁ v₂).trans hfac)

/-- The concatenation of two thin languages omits the concatenation of their omitted words. -/
theorem isThin_langMul {L₁ L₂ : Set (List A)} (h₁ : IsThin L₁) (h₂ : IsThin L₂) :
    IsThin (langMul L₁ L₂) := by
  rcases h₁ with ⟨v₁, hv₁, h₁⟩
  rcases h₂ with ⟨v₂, hv₂, h₂⟩
  refine ⟨v₁ ++ v₂, by simp [hv₁], ?_⟩
  rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩ hfac
  rcases isFactor_append_split hfac with hL | hR | ⟨x₁, x₂, _, _, hsplit, hx₁, hx₂⟩
  · exact h₁ u₁ hu₁ ((isFactor_append_left v₁ v₂).trans hL)
  · exact h₂ u₂ hu₂ ((isFactor_append_right v₁ v₂).trans hR)
  · rcases List.append_eq_append_iff.mp hsplit with ⟨c, hc1, _⟩ | ⟨c, _, hc2⟩
    · have hv₁_fac : IsFactor v₁ u₁ :=
        (isFactor_of_prefix ⟨c, hc1.symm⟩).trans (isFactor_of_suffix hx₁)
      exact h₁ u₁ hu₁ hv₁_fac
    · have hv₂_fac : IsFactor v₂ u₂ :=
        (isFactor_of_suffix ⟨c, hc2.symm⟩).trans (isFactor_of_prefix hx₂)
      exact h₂ u₂ hu₂ hv₂_fac

/-- A code `C ⊆ A⁺` is maximal if no strictly larger code over `A` contains it. -/
def IsMaximalCode (C : Set (List A)) : Prop :=
  IsCode C ∧ ∀ C' : Set (List A), IsCode C' → C ⊆ C' → C' = C

theorem IsMaximalCode.isCode {C : Set (List A)} (hC : IsMaximalCode C) : IsCode C :=
  hC.1

theorem IsMaximalCode.insert_not_isCode {C : Set (List A)} (hC : IsMaximalCode C)
    {z : List A} (hz : z ∉ C) : ¬ IsCode (insert z C) := by
  intro hcode
  have hsub : C ⊆ insert z C := Set.subset_insert z C
  have heq : insert z C = C := hC.2 (insert z C) hcode hsub
  exact hz (heq ▸ Set.mem_insert z C)

end Languages

section WordSeries

variable {A : Type*} {R : Type*}

/-- Noncommutative formal power series over alphabet `A` with coefficients in `R`. -/
abbrev WordSeries (A : Type*) (R : Type*) : Type _ :=
  List A → R

/-- Zero series `0`. -/
def wsZero [Zero R] : WordSeries A R := fun _ => 0

/-- Identity series `1` (coefficient `1` at `[]`, `0` elsewhere). -/
def wsOne [Zero R] [One R] : WordSeries A R := fun w => if w = [] then 1 else 0

/-- Pointwise sum `F + G`. -/
def wsAdd [Add R] (F G : WordSeries A R) : WordSeries A R := fun w => F w + G w

/-- Pointwise negation `-F`. -/
def wsNeg [Neg R] (F : WordSeries A R) : WordSeries A R := fun w => -F w

/-- Pointwise difference `F - G`. -/
def wsSub [Sub R] (F G : WordSeries A R) : WordSeries A R := fun w => F w - G w

/-- Characteristic series of a language `L ⊆ A*`. -/
noncomputable def wsChar [Zero R] [One R] (L : Set (List A)) : WordSeries A R :=
  by classical exact fun w => if w ∈ L then 1 else 0

/-- Alphabet sum `A = ∑_{a ∈ A} a` (characteristic series of length-`1` words). -/
def wsAlpha [Zero R] [One R] (A : Type*) : WordSeries A R :=
  fun w => if w.length = 1 then 1 else 0

/-- Cauchy product `(F * G)[w] = ∑_{i = 0}^{|w|} F[w[:i]] * G[w[i:]]`. -/
def wsMul [AddCommMonoid R] [Mul R] (F G : WordSeries A R) : WordSeries A R :=
  fun w => ∑ i : Fin (w.length + 1), F (w.take i) * G (w.drop i)

/-- Support of a formal series `F`. -/
def wsSupport [Zero R] (F : WordSeries A R) : Set (List A) :=
  {w | F w ≠ 0}

@[simp]
theorem wsZero_apply [Zero R] (w : List A) : (wsZero : WordSeries A R) w = 0 := rfl

@[simp]
theorem wsOne_nil [Zero R] [One R] : (wsOne : WordSeries A R) [] = 1 := rfl

@[simp]
theorem wsOne_cons [Zero R] [One R] (a : A) (w : List A) :
    (wsOne : WordSeries A R) (a :: w) = 0 := rfl

theorem wsOne_apply [Zero R] [One R] (w : List A) :
    (wsOne : WordSeries A R) w = if w = [] then 1 else 0 := rfl

@[simp]
theorem wsAdd_apply [Add R] (F G : WordSeries A R) (w : List A) :
    wsAdd F G w = F w + G w := rfl

@[simp]
theorem wsNeg_apply [Neg R] (F : WordSeries A R) (w : List A) :
    wsNeg F w = -F w := rfl

@[simp]
theorem wsSub_apply [Sub R] (F G : WordSeries A R) (w : List A) :
    wsSub F G w = F w - G w := rfl

theorem wsChar_apply [Zero R] [One R] (L : Set (List A)) (w : List A) :
    (wsChar L : WordSeries A R) w = by classical exact if w ∈ L then 1 else 0 := rfl

@[simp]
theorem wsChar_mem [Zero R] [One R] {L : Set (List A)} {w : List A} (hw : w ∈ L) :
    (wsChar L : WordSeries A R) w = 1 := by
  classical
  simp [wsChar, hw]

@[simp]
theorem wsChar_not_mem [Zero R] [One R] {L : Set (List A)} {w : List A} (hw : w ∉ L) :
    (wsChar L : WordSeries A R) w = 0 := by
  classical
  simp [wsChar, hw]

@[simp]
theorem wsAlpha_apply [Zero R] [One R] (w : List A) :
    (wsAlpha A : WordSeries A R) w = if w.length = 1 then 1 else 0 := rfl

theorem wsMul_apply [AddCommMonoid R] [Mul R] (F G : WordSeries A R) (w : List A) :
    wsMul F G w = ∑ i : Fin (w.length + 1), F (w.take i) * G (w.drop i) := rfl

@[simp]
theorem wsMul_nil [NonUnitalNonAssocSemiring R] (F G : WordSeries A R) :
    wsMul F G [] = F [] * G [] := by
  simp [wsMul]

@[simp]
theorem mem_wsSupport [Zero R] {F : WordSeries A R} {w : List A} :
    w ∈ wsSupport F ↔ F w ≠ 0 := Iff.rfl

theorem wsSupport_wsChar [Zero R] [One R] [NeZero (1 : R)] (L : Set (List A)) :
    wsSupport (wsChar L : WordSeries A R) = L := by
  ext w
  by_cases hw : w ∈ L <;> simp [hw]

theorem wsSupport_wsAdd_subset [AddZeroClass R] (F G : WordSeries A R) :
    wsSupport (wsAdd F G) ⊆ wsSupport F ∪ wsSupport G := by
  intro w hw
  by_contra h
  simp only [Set.mem_union, mem_wsSupport, not_or, not_not] at h
  exact hw (by simp [h.1, h.2])

theorem wsSupport_wsNeg [AddGroup R] (F : WordSeries A R) :
    wsSupport (wsNeg F) = wsSupport F := by
  ext w
  simp [wsSupport]

theorem wsSupport_wsSub_subset [AddGroup R] (F G : WordSeries A R) :
    wsSupport (wsSub F G) ⊆ wsSupport F ∪ wsSupport G := by
  intro w hw
  by_contra h
  simp only [Set.mem_union, mem_wsSupport, not_or, not_not] at h
  exact hw (by simp [h.1, h.2])

theorem wsSupport_wsMul_subset [NonUnitalSemiring R] (F G : WordSeries A R) :
    wsSupport (wsMul F G) ⊆ langMul (wsSupport F) (wsSupport G) := by
  intro w hw
  rw [mem_wsSupport, wsMul_apply] at hw
  have hex : ∃ i : Fin (w.length + 1), F (w.take i) * G (w.drop i) ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (Finset.sum_eq_zero (fun i _ => h i))
  rcases hex with ⟨i, hi⟩
  have hF : F (w.take i) ≠ 0 := fun h0 => hi (by simp [h0])
  have hG : G (w.drop i) ≠ 0 := fun h0 => hi (by simp [h0])
  exact ⟨w.take i, hF, w.drop i, hG, List.take_append_drop i w⟩

theorem wsAdd_assoc [AddSemigroup R] (F G H : WordSeries A R) :
    wsAdd (wsAdd F G) H = wsAdd F (wsAdd G H) := by
  funext w; exact add_assoc _ _ _

theorem wsAdd_comm [AddCommMagma R] (F G : WordSeries A R) :
    wsAdd F G = wsAdd G F := by
  funext w; exact add_comm _ _

theorem wsAdd_zero [AddZeroClass R] (F : WordSeries A R) : wsAdd F wsZero = F := by
  funext w; simp

theorem zero_wsAdd [AddZeroClass R] (F : WordSeries A R) : wsAdd wsZero F = F := by
  funext w; simp

theorem wsSub_eq_wsAdd_wsNeg [SubNegMonoid R] (F G : WordSeries A R) :
    wsSub F G = wsAdd F (wsNeg G) := by
  funext w; exact sub_eq_add_neg _ _

theorem wsMul_zero [NonUnitalNonAssocSemiring R] (F : WordSeries A R) :
    wsMul F wsZero = wsZero := by
  funext w; simp [wsMul]

theorem zero_wsMul [NonUnitalNonAssocSemiring R] (F : WordSeries A R) :
    wsMul wsZero F = wsZero := by
  funext w; simp [wsMul]

theorem wsMul_one [Semiring R] (F : WordSeries A R) :
    wsMul F wsOne = F := by
  funext w
  rw [wsMul_apply]
  have hsum : (∑ i : Fin (w.length + 1), F (w.take i) * wsOne (w.drop i)) =
      F (w.take (Fin.last w.length)) * wsOne (w.drop (Fin.last w.length)) := by
    refine Finset.sum_eq_single (Fin.last w.length) (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
    have hdrop : w.drop i ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_drop, List.length_nil] at hlen
      apply hi
      ext
      simp only [Fin.val_last]
      omega
    simp [wsOne_apply, hdrop]
  rw [hsum]
  simp [wsOne_apply]

theorem one_wsMul [Semiring R] (F : WordSeries A R) :
    wsMul wsOne F = F := by
  funext w
  rw [wsMul_apply]
  have hsum : (∑ i : Fin (w.length + 1), wsOne (w.take i) * F (w.drop i)) =
      wsOne (w.take 0) * F (w.drop 0) := by
    refine Finset.sum_eq_single 0 (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
    have htake : w.take i ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [List.length_take, List.length_nil] at hlen
      apply hi
      ext
      simp only [Fin.val_zero]
      omega
    simp [wsOne_apply, htake]
  rw [hsum]
  simp [wsOne_apply]

theorem wsMul_add [NonUnitalNonAssocSemiring R] (F G H : WordSeries A R) :
    wsMul F (wsAdd G H) = wsAdd (wsMul F G) (wsMul F H) := by
  funext w
  simp [wsMul, mul_add, Finset.sum_add_distrib]

theorem add_wsMul [NonUnitalNonAssocSemiring R] (F G H : WordSeries A R) :
    wsMul (wsAdd F G) H = wsAdd (wsMul F H) (wsMul G H) := by
  funext w
  simp [wsMul, add_mul, Finset.sum_add_distrib]

theorem wsMul_neg [NonUnitalNonAssocRing R] (F G : WordSeries A R) :
    wsMul F (wsNeg G) = wsNeg (wsMul F G) := by
  funext w
  simp [wsMul, Finset.sum_neg_distrib]

theorem neg_wsMul [NonUnitalNonAssocRing R] (F G : WordSeries A R) :
    wsMul (wsNeg F) G = wsNeg (wsMul F G) := by
  funext w
  simp [wsMul, Finset.sum_neg_distrib]

theorem wsMul_sub [NonUnitalNonAssocRing R] (F G H : WordSeries A R) :
    wsMul F (wsSub G H) = wsSub (wsMul F G) (wsMul F H) := by
  simp [wsSub_eq_wsAdd_wsNeg, wsMul_add, wsMul_neg]

theorem sub_wsMul [NonUnitalNonAssocRing R] (F G H : WordSeries A R) :
    wsMul (wsSub F G) H = wsSub (wsMul F H) (wsMul G H) := by
  simp [wsSub_eq_wsAdd_wsNeg, add_wsMul, neg_wsMul]

/-- Alternative index-pair form for `wsMul`: sum over `{(u, v) | u ++ v = w}` indexed by
length pairs `(j, k)` with `j + k = w.length`, useful for associativity. -/
theorem wsMul_eq_sum_antidiagonal [AddCommMonoid R] [Mul R]
    (F G : WordSeries A R) (w : List A) :
    wsMul F G w =
      ∑ jk ∈ Finset.antidiagonal w.length, F (w.take jk.1) * G (w.drop jk.1) := by
  rw [wsMul_apply, Fin.sum_univ_eq_sum_range (fun i => F (w.take i) * G (w.drop i))]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j _ => F (w.take j) * G (w.drop j))]

theorem wsMul_assoc [NonUnitalSemiring R] (F G H : WordSeries A R) :
    wsMul (wsMul F G) H = wsMul F (wsMul G H) := by
  funext w
  simp only [wsMul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have hlhs : (∑ k : Fin (w.length + 1), ∑ i : Fin ((w.take k).length + 1),
      F ((w.take k).take i) * (G ((w.take k).drop i) * H (w.drop k))) =
      ∑ p ∈ (Finset.range (w.length + 1)).sigma (fun k => Finset.range (k + 1)),
        F (w.take p.2) * G ((w.take p.1).drop p.2) * H (w.drop p.1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ∑ i : Fin ((w.take k).length + 1),
      F ((w.take k).take i) * (G ((w.take k).drop i) * H (w.drop k)))]
    have hstep : ∀ k ∈ Finset.range (w.length + 1),
        (∑ i : Fin ((w.take k).length + 1),
          F ((w.take k).take i) * (G ((w.take k).drop i) * H (w.drop k))) =
        ∑ i ∈ Finset.range (k + 1),
          F (w.take i) * G ((w.take k).drop i) * H (w.drop k) := by
      intro k hk
      have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hlen : (w.take k).length = k := List.length_take_of_le hk_le
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        F ((w.take k).take i) * (G ((w.take k).drop i) * H (w.drop k))), hlen]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [List.take_take, Nat.min_eq_left hi_le, mul_assoc]
    rw [Finset.sum_congr rfl hstep, Finset.sum_sigma']
  have hrhs : (∑ i : Fin (w.length + 1), ∑ j : Fin ((w.drop i).length + 1),
      F (w.take i) * (G ((w.drop i).take j) * H ((w.drop i).drop j))) =
      ∑ p ∈ (Finset.range (w.length + 1)).sigma (fun i => Finset.range (w.length - i + 1)),
        F (w.take p.1) * G ((w.take (p.1 + p.2)).drop p.1) * H (w.drop (p.1 + p.2)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin ((w.drop i).length + 1),
      F (w.take i) * (G ((w.drop i).take j) * H ((w.drop i).drop j)))]
    have hstep : ∀ i ∈ Finset.range (w.length + 1),
        (∑ j : Fin ((w.drop i).length + 1),
          F (w.take i) * (G ((w.drop i).take j) * H ((w.drop i).drop j))) =
        ∑ j ∈ Finset.range (w.length - i + 1),
          F (w.take i) * G ((w.take (i + j)).drop i) * H (w.drop (i + j)) := by
      intro i hi
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        F (w.take i) * (G ((w.drop i).take j) * H ((w.drop i).drop j))), List.length_drop]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_assoc, List.drop_drop, List.take_drop]
    rw [Finset.sum_congr rfl hstep, Finset.sum_sigma']
  rw [hlhs, hrhs]
  refine Finset.sum_bij
    (fun p hp => ⟨p.2, p.1 - p.2⟩)
    (fun p hp => by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega)
    (fun p₁ hp₁ p₂ hp₂ h => by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      rcases h with ⟨rfl, h2⟩
      simp only at hp₁ hp₂ h2 ⊢
      congr 1
      omega)
    (fun q hq => by
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]
        omega
      · ext <;> simp)
    (fun p hp => by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hle : p.2 ≤ p.1 := Nat.lt_succ_iff.mp hp.2
      rw [Nat.add_sub_cancel' hle])

/-- Left shift by the alphabet sum `A`: `(A * F)[w] = F[w.tail]` for `w ≠ []`, `0` at `[]`. -/
theorem wsAlpha_wsMul_apply [Semiring R] (F : WordSeries A R) (w : List A) :
    wsMul (wsAlpha A) F w = if w = [] then 0 else F w.tail := by
  cases w with
  | nil =>
    simp [wsMul_nil]
  | cons a u =>
    rw [wsMul_apply]
    have hsum : (∑ i : Fin ((a :: u).length + 1), wsAlpha A ((a :: u).take i) * F ((a :: u).drop i)) =
        wsAlpha A ((a :: u).take 1) * F ((a :: u).drop 1) := by
      refine Finset.sum_eq_single (⟨1, by simp⟩ : Fin ((a :: u).length + 1)) (fun i _ hi => ?_)
        (fun h => absurd (Finset.mem_univ _) h)
      have hlen : ((a :: u).take i).length ≠ 1 := by
        rw [List.length_take]
        intro h1
        apply hi
        ext
        simp only [List.length_cons] at h1 ⊢
        omega
      have h0 : (wsAlpha A : WordSeries A R) ((a :: u).take i) = 0 := by
        rw [wsAlpha_apply]
        exact ite_eq_right hlen
      rw [h0, zero_mul]
    rw [hsum]
    simp [wsAlpha_apply]

/-- Right shift by the alphabet sum `A`: `(F * A)[w] = F[w.dropLast]` for `w ≠ []`, `0` at `[]`. -/
theorem wsMul_wsAlpha_apply [Semiring R] (F : WordSeries A R) (w : List A) :
    wsMul F (wsAlpha A) w = if w = [] then 0 else F w.dropLast := by
  cases w with
  | nil =>
    simp [wsMul_nil]
  | cons a u =>
    rw [wsMul_apply]
    let idx : Fin ((a :: u).length + 1) := ⟨u.length, by simp⟩
    have hsum : (∑ i : Fin ((a :: u).length + 1), F ((a :: u).take i) * wsAlpha A ((a :: u).drop i)) =
        F ((a :: u).take idx) * wsAlpha A ((a :: u).drop idx) := by
      refine Finset.sum_eq_single idx (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
      have hlen : ((a :: u).drop i).length ≠ 1 := by
        rw [List.length_drop]
        intro h1
        apply hi
        ext
        simp only [List.length_cons, idx] at h1 ⊢
        omega
      have h0 : (wsAlpha A : WordSeries A R) ((a :: u).drop i) = 0 := by
        rw [wsAlpha_apply]
        exact ite_eq_right hlen
      rw [h0, mul_zero]
    rw [hsum]
    have hdrop_len : ((a :: u).drop idx).length = 1 := by
      simp [idx]
    have htake : (a :: u).take idx = (a :: u).dropLast := by
      simp [idx, List.dropLast_eq_take]
    simp [wsAlpha_apply, hdrop_len, htake]

/-- Formal Kleene star `F* = ∑_{k ≥ 0} F^k` for any series `F` with `F [] = 0`.
Defined by strong recursion on `w.length`:
`wsStar F [] = 1` and for `w ≠ []`,
`wsStar F w = ∑ i : Fin w.length, F (w.take (i + 1)) * wsStar F (w.drop (i + 1))`. -/
def wsStar [Semiring R] (F : WordSeries A R) : WordSeries A R
  | [] => 1
  | a :: u =>
    ∑ i : Fin (u.length + 1),
      F ((a :: u).take (i.val + 1)) * wsStar F ((a :: u).drop (i.val + 1))
termination_by w => w.length
decreasing_by
  simp only [List.length_cons, List.length_drop]
  omega

@[simp]
theorem wsStar_nil [Semiring R] (F : WordSeries A R) : wsStar F [] = 1 := by
  simp [wsStar]

theorem wsStar_cons [Semiring R] (F : WordSeries A R) (a : A) (u : List A) :
    wsStar F (a :: u) =
      ∑ i : Fin (u.length + 1),
        F ((a :: u).take (i.val + 1)) * wsStar F ((a :: u).drop (i.val + 1)) := by
  rw [wsStar]

theorem wsStar_eq_wsOne_add_wsMul [Semiring R] {F : WordSeries A R} (hF0 : F [] = 0) :
    wsStar F = wsAdd wsOne (wsMul F (wsStar F)) := by
  funext w
  cases w with
  | nil =>
    simp [wsStar_nil, wsAdd_apply, wsOne_nil, wsMul_nil, hF0]
  | cons a u =>
    rw [wsStar_cons, wsAdd_apply, wsOne_cons, zero_add, wsMul_apply,
      Fin.sum_univ_eq_sum_range (fun i => F ((a :: u).take i) * wsStar F ((a :: u).drop i)),
      List.length_cons, Finset.sum_range_succ', List.take_zero, hF0, zero_mul,
      add_zero, Fin.sum_univ_eq_sum_range (fun i => F ((a :: u).take (i + 1)) * wsStar F ((a :: u).drop (i + 1)))]

theorem wsOne_sub_wsMul_wsStar [Ring R] {F : WordSeries A R} (hF0 : F [] = 0) :
    wsMul (wsSub wsOne F) (wsStar F) = wsOne := by
  rw [sub_wsMul, one_wsMul]
  funext w
  have h := congrFun (wsStar_eq_wsOne_add_wsMul hF0) w
  simp only [wsSub_apply, wsAdd_apply] at h ⊢
  rw [h, add_sub_cancel_right]

theorem wsStar_wsMul_wsOne_sub [Ring R] {F : WordSeries A R} (hF0 : F [] = 0) :
    wsMul (wsStar F) (wsSub wsOne F) = wsOne := by
  have hcomm : ∀ w : List A, wsMul (wsStar F) F w = wsMul F (wsStar F) w := by
    intro w
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      subst hn
      cases w with
      | nil =>
        simp [wsMul_nil, hF0]
      | cons a u =>
        have hlhs : wsMul (wsStar F) F (a :: u) =
            wsMul (wsAdd wsOne (wsMul F (wsStar F))) F (a :: u) := by
          rw [wsMul_apply, wsMul_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i.val = (a :: u).length
          · have hdrop : (a :: u).drop i = [] := by
              rw [hi, List.drop_length]
            simp [hdrop, hF0]
          · have hlt : ((a :: u).take i).length < (a :: u).length := by
              rw [List.length_take]
              omega
            have h1 := congrFun (wsStar_eq_wsOne_add_wsMul hF0) ((a :: u).take i)
            simp only [wsAdd_apply] at h1 ⊢
            rw [h1]
        have hrhs : wsMul F (wsStar F) (a :: u) =
            wsMul F (wsAdd wsOne (wsMul (wsStar F) F)) (a :: u) := by
          rw [wsMul_apply, wsMul_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i.val = 0
          · have htake : (a :: u).take i = [] := by
              rw [hi, List.take_zero]
            simp [htake, hF0]
          · have hlt : ((a :: u).drop i).length < (a :: u).length := by
              rw [List.length_drop]
              omega
            have h1 := congrFun (wsStar_eq_wsOne_add_wsMul hF0) ((a :: u).drop i)
            simp only [wsAdd_apply] at h1 ⊢
            rw [h1, ih ((a :: u).drop i).length hlt ((a :: u).drop i) rfl]
        rw [hlhs, hrhs, add_wsMul, wsMul_add, one_wsMul, wsMul_one, wsAdd_apply, wsAdd_apply,
          congrFun (wsMul_assoc F (wsStar F) F) (a :: u)]
  rw [wsMul_sub, wsMul_one]
  funext w
  have h1 := congrFun (wsStar_eq_wsOne_add_wsMul hF0) w
  simp only [wsSub_apply, wsAdd_apply] at h1 ⊢
  rw [hcomm w, h1, add_sub_cancel_right]

/-- Uniqueness of left/right inverse for series with `F [] = 0`:
if `(1 - F) * G = 1`, then `G = wsStar F`. -/
theorem eq_wsStar_of_wsOne_sub_wsMul [Ring R] {F G : WordSeries A R} (hF0 : F [] = 0)
    (hG : wsMul (wsSub wsOne F) G = wsOne) : G = wsStar F := by
  calc
    G = wsMul wsOne G := (one_wsMul G).symm
    _ = wsMul (wsMul (wsStar F) (wsSub wsOne F)) G := by rw [wsStar_wsMul_wsOne_sub hF0]
    _ = wsMul (wsStar F) (wsMul (wsSub wsOne F) G) := wsMul_assoc _ _ _
    _ = wsMul (wsStar F) wsOne := by rw [hG]
    _ = wsStar F := wsMul_one _

/-- Uniqueness of right inverse: if `G * (1 - F) = 1`, then `G = wsStar F`. -/
theorem eq_wsStar_of_wsMul_wsOne_sub [Ring R] {F G : WordSeries A R} (hF0 : F [] = 0)
    (hG : wsMul G (wsSub wsOne F) = wsOne) : G = wsStar F := by
  calc
    G = wsMul G wsOne := (wsMul_one G).symm
    _ = wsMul G (wsMul (wsSub wsOne F) (wsStar F)) := by rw [wsOne_sub_wsMul_wsStar hF0]
    _ = wsMul (wsMul G (wsSub wsOne F)) (wsStar F) := (wsMul_assoc _ _ _).symm
    _ = wsMul wsOne (wsStar F) := by rw [hG]
    _ = wsStar F := one_wsMul _

theorem wsSupport_wsStar_subset [Semiring R] {F : WordSeries A R} (hF0 : F [] = 0) :
    wsSupport (wsStar F) ⊆ WordMonoid (wsSupport F) := by
  let _ := hF0
  intro w hw
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    cases w with
    | nil =>
      exact nil_mem_wordMonoid _
    | cons a u =>
      rw [mem_wsSupport, wsStar_cons] at hw
      have hex : ∃ i : Fin (u.length + 1),
          F ((a :: u).take (i.val + 1)) * wsStar F ((a :: u).drop (i.val + 1)) ≠ 0 := by
        by_contra h
        push Not at h
        exact hw (Finset.sum_eq_zero (fun i _ => h i))
      rcases hex with ⟨i, hi⟩
      have hF : (a :: u).take (i.val + 1) ∈ wsSupport F := by
        intro h0
        rw [h0, zero_mul] at hi
        exact hi rfl
      have hS : (a :: u).drop (i.val + 1) ∈ wsSupport (wsStar F) := by
        intro h0
        rw [h0, mul_zero] at hi
        exact hi rfl
      have hlt : ((a :: u).drop (i.val + 1)).length < (a :: u).length := by
        simp only [List.length_drop, List.length_cons]
        omega
      have hdrop_mem : (a :: u).drop (i.val + 1) ∈ WordMonoid (wsSupport F) :=
        ih _ hlt hS rfl
      rw [← List.take_append_drop (i.val + 1) (a :: u)]
      exact append_mem_wordMonoid (mem_wordMonoid_of_mem hF) hdrop_mem

/-- For any uniquely decipherable code `C`, the Kleene star of its characteristic series
equals the characteristic series of `WordMonoid C`. -/
theorem wsStar_wsChar_of_isCode [Semiring R] {C : Set (List A)} (hC : IsCode C) :
    wsStar (wsChar C : WordSeries A R) = wsChar (WordMonoid C) := by
  classical
  funext w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    cases w with
    | nil =>
      simp [wsStar_nil, nil_mem_wordMonoid]
    | cons a u =>
      rw [wsStar_cons]
      have hsub : ∀ i : Fin (u.length + 1),
          wsStar (wsChar C : WordSeries A R) ((a :: u).drop (i.val + 1)) =
            (wsChar (WordMonoid C) : WordSeries A R) ((a :: u).drop (i.val + 1)) := by
        intro i
        have hlt : ((a :: u).drop (i.val + 1)).length < (a :: u).length := by
          simp only [List.length_drop, List.length_cons]
          omega
        exact ih _ hlt _ rfl
      simp_rw [hsub]
      by_cases hw : a :: u ∈ WordMonoid C
      · rw [wsChar_mem hw]
        rcases hw with ⟨ws, hws, hflat⟩
        cases ws with
        | nil => simp at hflat
        | cons c cs =>
          have hcC : c ∈ C := hws c (by simp)
          have hcsM : cs.flatten ∈ WordMonoid C :=
            ⟨cs, fun x hx => hws x (by simp [hx]), rfl⟩
          have hc_ne : c ≠ [] := hC.ne_nil hcC
          have hc_app : c ++ cs.flatten = a :: u := by simpa using hflat
          have hc_len_pos : 0 < c.length := List.length_pos_iff.mpr hc_ne
          have hc_len_le : c.length ≤ u.length + 1 := by
            have := congrArg List.length hc_app
            simp only [List.length_append, List.length_cons] at this
            omega
          let k : Fin (u.length + 1) := ⟨c.length - 1, by omega⟩
          have hk_val : k.val + 1 = c.length := by
            simp only [k]
            omega
          have hk_take : (a :: u).take (k.val + 1) = c := by
            rw [hk_val, ← hc_app, List.take_left]
          have hk_drop : (a :: u).drop (k.val + 1) = cs.flatten := by
            rw [hk_val, ← hc_app, List.drop_left]
          have hsum : (∑ i : Fin (u.length + 1),
              (wsChar C : WordSeries A R) ((a :: u).take (i.val + 1)) *
                (wsChar (WordMonoid C) : WordSeries A R) ((a :: u).drop (i.val + 1))) =
              (wsChar C : WordSeries A R) ((a :: u).take (k.val + 1)) *
                (wsChar (WordMonoid C) : WordSeries A R) ((a :: u).drop (k.val + 1)) := by
            refine Finset.sum_eq_single k (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
            by_cases hi1 : (a :: u).take (i.val + 1) ∈ C
            · by_cases hi2 : (a :: u).drop (i.val + 1) ∈ WordMonoid C
              · exfalso
                rcases hi2 with ⟨ws', hws', hflat'⟩
                have huniq := hC.unique (ws₁ := (a :: u).take (i.val + 1) :: ws') (ws₂ := c :: cs)
                  (fun z hz => by
                    rcases List.mem_cons.mp hz with rfl | hz
                    · exact hi1
                    · exact hws' z hz)
                  (fun z hz => hws z hz)
                  (by
                    simp only [List.flatten_cons]
                    rw [hflat', List.take_append_drop, hc_app])
                have hhead : (a :: u).take (i.val + 1) = c := (List.cons.inj huniq).1
                have hlen := congrArg List.length hhead
                rw [List.length_take_of_le (by simp; omega)] at hlen
                apply hi
                ext
                omega
              · rw [wsChar_not_mem hi2, mul_zero]
            · rw [wsChar_not_mem hi1, zero_mul]
          rw [hsum, hk_take, hk_drop, wsChar_mem hcC, wsChar_mem hcsM, mul_one]
      · rw [wsChar_not_mem hw]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi1 : (a :: u).take (i.val + 1) ∈ C
        · have hi2 : (a :: u).drop (i.val + 1) ∉ WordMonoid C := by
            intro hmem
            apply hw
            rw [← List.take_append_drop (i.val + 1) (a :: u)]
            exact append_mem_wordMonoid (mem_wordMonoid_of_mem hi1) hmem
          rw [wsChar_not_mem hi2, mul_zero]
        · rw [wsChar_not_mem hi1, zero_mul]

/-- For any uniquely decipherable code `C`, `(1 - C) * C* = 1` and `C* * (1 - C) = 1`. -/
theorem wsOne_sub_wsChar_wsMul_wordMonoid [Ring R] {C : Set (List A)} (hC : IsCode C) :
    wsMul (wsSub wsOne (wsChar C)) (wsChar (WordMonoid C) : WordSeries A R) = wsOne := by
  have hnil : (wsChar C : WordSeries A R) [] = 0 :=
    wsChar_not_mem (fun h => hC.ne_nil h rfl)
  rw [← wsStar_wsChar_of_isCode hC]
  exact wsOne_sub_wsMul_wsStar hnil

theorem wsChar_wordMonoid_wsMul_wsOne_sub [Ring R] {C : Set (List A)} (hC : IsCode C) :
    wsMul (wsChar (WordMonoid C) : WordSeries A R) (wsSub wsOne (wsChar C)) = wsOne := by
  have hnil : (wsChar C : WordSeries A R) [] = 0 :=
    wsChar_not_mem (fun h => hC.ne_nil h rfl)
  rw [← wsStar_wsChar_of_isCode hC]
  exact wsStar_wsMul_wsOne_sub hnil

/-- If `C` is a code, `wsMul (wsChar Y) (wsChar C)` counts the number of `(Y, C)`-cuts
`w = u ++ c` with `u ∈ Y` and `c ∈ C`. -/
theorem wsMul_wsChar_apply_eq_card [Semiring R]
    (L₁ L₂ : Set (List A)) (w : List A) :
    wsMul (wsChar L₁ : WordSeries A R) (wsChar L₂) w =
      by classical exact (((Finset.univ : Finset (Fin (w.length + 1))).filter
        (fun i : Fin (w.length + 1) => w.take i ∈ L₁ ∧ w.drop i ∈ L₂)).card : R) := by
  classical
  rw [wsMul_apply, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : w.take i ∈ L₁ <;> by_cases h2 : w.drop i ∈ L₂ <;> simp [h1, h2]

end WordSeries

section Boundedness

variable {A : Type*}

/-- Uniform coefficient bound for an integer formal series: `‖F‖_∞ ≤ B`. -/
def IsBoundedInt (F : WordSeries A ℤ) : Prop :=
  ∃ B : ℕ, ∀ w : List A, (F w).natAbs ≤ B

/-- Uniform coefficient bound for a complex formal series: `‖F‖_∞ ≤ B`. -/
def IsBoundedComplex (F : WordSeries A ℂ) : Prop :=
  ∃ B : ℝ, ∀ w : List A, ‖F w‖ ≤ B

/-- Coercion of an integer formal series to a complex formal series. -/
def wsIntToComplex (F : WordSeries A ℤ) : WordSeries A ℂ :=
  fun w => (F w : ℂ)

theorem isBoundedComplex_of_isBoundedInt {F : WordSeries A ℤ} (hF : IsBoundedInt F) :
    IsBoundedComplex (wsIntToComplex F) := by
  rcases hF with ⟨B, hB⟩
  refine ⟨B, fun w => ?_⟩
  have hnat : ((F w).natAbs : ℝ) ≤ B := by exact_mod_cast hB w
  have hnorm : ‖((F w : ℤ) : ℂ)‖ = ((F w).natAbs : ℝ) := by
    change ‖(((F w : ℤ) : ℝ) : ℂ)‖ = ((F w).natAbs : ℝ)
    rw [Complex.norm_real, Real.norm_eq_abs]
    have habs : |(F w : ℝ)| = ((|(F w)| : ℤ) : ℝ) := by push_cast; rfl
    rw [habs]
    exact_mod_cast (Int.natAbs_eq (F w) |>.elim
      (fun h => by rw [h]; simp)
      (fun h => by rw [h]; simp [abs_neg]))
  simpa [wsIntToComplex, hnorm] using hnat

theorem isBoundedInt_wsZero : IsBoundedInt (wsZero : WordSeries A ℤ) :=
  ⟨0, fun _ => by simp⟩

theorem isBoundedInt_wsOne : IsBoundedInt (wsOne : WordSeries A ℤ) :=
  ⟨1, fun w => by by_cases hw : w = [] <;> simp [wsOne, hw]⟩

theorem isBoundedInt_wsChar (L : Set (List A)) : IsBoundedInt (wsChar L : WordSeries A ℤ) :=
  ⟨1, fun w => by classical by_cases hw : w ∈ L <;> simp [wsChar, hw]⟩

theorem isBoundedInt_add {F G : WordSeries A ℤ} (hF : IsBoundedInt F) (hG : IsBoundedInt G) :
    IsBoundedInt (wsAdd F G) := by
  rcases hF with ⟨B₁, hB₁⟩
  rcases hG with ⟨B₂, hB₂⟩
  exact ⟨B₁ + B₂, fun w => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hB₁ w) (hB₂ w))⟩

theorem isBoundedInt_neg {F : WordSeries A ℤ} (hF : IsBoundedInt F) :
    IsBoundedInt (wsNeg F) := by
  rcases hF with ⟨B, hB⟩
  exact ⟨B, fun w => by simpa using hB w⟩

theorem isBoundedInt_sub {F G : WordSeries A ℤ} (hF : IsBoundedInt F) (hG : IsBoundedInt G) :
    IsBoundedInt (wsSub F G) := by
  rw [wsSub_eq_wsAdd_wsNeg]
  exact isBoundedInt_add hF (isBoundedInt_neg hG)

end Boundedness

section RationalSeries

open Matrix

variable {A : Type*}

/-- Product of step matrices along a word `w` in a finite linear representation. -/
def evalMatrices {n : ℕ} (step : A → Matrix (Fin n) (Fin n) ℤ) :
    List A → Matrix (Fin n) (Fin n) ℤ
  | [] => 1
  | a :: w => step a * evalMatrices step w

@[simp]
theorem evalMatrices_nil {n : ℕ} (step : A → Matrix (Fin n) (Fin n) ℤ) :
    evalMatrices step [] = 1 := rfl

@[simp]
theorem evalMatrices_cons {n : ℕ} (step : A → Matrix (Fin n) (Fin n) ℤ) (a : A) (w : List A) :
    evalMatrices step (a :: w) = step a * evalMatrices step w := rfl

theorem evalMatrices_append {n : ℕ} (step : A → Matrix (Fin n) (Fin n) ℤ) (u v : List A) :
    evalMatrices step (u ++ v) = evalMatrices step u * evalMatrices step v := by
  induction u with
  | nil => simp
  | cons a u ih => simp [ih, Matrix.mul_assoc]

/-- Linear representation evaluation `λ ⬝ᵥ (M_w *ᵥ γ)` on a word `w`. -/
def evalRep {n : ℕ} (init : Fin n → ℤ) (step : A → Matrix (Fin n) (Fin n) ℤ)
    (final : Fin n → ℤ) (w : List A) : ℤ :=
  init ⬝ᵥ (evalMatrices step w *ᵥ final)

/-- An integral series `F : WordSeries A ℤ` is rational (`ℤ`-rational) if it is realized by
a finite linear representation `F[w] = λ M_w γ` over `ℤ` (equivalently, a finite weighted
automaton over `ℤ`). -/
def IsRationalSeries (F : WordSeries A ℤ) : Prop :=
  ∃ (n : ℕ) (init : Fin n → ℤ) (step : A → Matrix (Fin n) (Fin n) ℤ) (final : Fin n → ℤ),
    ∀ w : List A, F w = evalRep init step final w

theorem isRationalSeries_wsZero : IsRationalSeries (wsZero : WordSeries A ℤ) :=
  ⟨0, Fin.elim0, fun _ => Matrix.of (fun i _ => Fin.elim0 i), Fin.elim0, fun w => by
    simp [evalRep, dotProduct]⟩

theorem isRationalSeries_wsOne : IsRationalSeries (wsOne : WordSeries A ℤ) :=
  ⟨1, fun _ => 1, fun _ => 0, fun _ => 1, fun w => by
    cases w <;> simp [evalRep, dotProduct, mulVec]⟩

theorem isRationalSeries_wsAlpha : IsRationalSeries (wsAlpha A : WordSeries A ℤ) := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of (fun i j => if i = 0 ∧ j = 1 then 1 else 0)
  refine ⟨2, ![1, 0], fun _ => M, ![0, 1], fun w => ?_⟩
  rcases w with _ | ⟨a, _ | ⟨b, u⟩⟩
  · simp [evalRep, dotProduct, mulVec, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  · simp [evalRep, M, dotProduct, mulVec, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ]
  · have hzero : evalMatrices (fun (_ : A) => M) (a :: b :: u) = 0 := by
      have hsq : M * M = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply]
      simp [evalMatrices, ← Matrix.mul_assoc, hsq]
    simp [evalRep, hzero]

/-- Characteristic series of any regular language is `ℤ`-rational, via the transition
matrices of a DFA recognizing `L`. -/
theorem isRationalSeries_wsChar_of_isRegular {L : Set (List A)} (hL : Language.IsRegular L) :
    IsRationalSeries (wsChar L : WordSeries A ℤ) := by
  classical
  rcases hL with ⟨σ, _, M, rfl⟩
  obtain ⟨e⟩ := Fintype.truncEquivFin σ
  let n := Fintype.card σ
  let init : Fin n → ℤ := fun i => if i = e M.start then 1 else 0
  let step : A → Matrix (Fin n) (Fin n) ℤ :=
    fun a => Matrix.of (fun i j => if e (M.step (e.symm i) a) = j then 1 else 0)
  let final : Fin n → ℤ := fun j => if e.symm j ∈ M.accept then 1 else 0
  have heval : ∀ (w : List A) (s : σ),
      (evalMatrices step w *ᵥ final) (e s) = if M.evalFrom s w ∈ M.accept then 1 else 0 := by
    intro w
    induction w with
    | nil =>
      intro s
      simp only [evalMatrices_nil, Matrix.one_mulVec, final, e.symm_apply_apply, DFA.evalFrom_nil]
      split_ifs with h <;> simp [h]
    | cons a u ih =>
      intro s
      rw [evalMatrices_cons, ← Matrix.mulVec_mulVec]
      change ∑ j : Fin n, step a (e s) j * (evalMatrices step u *ᵥ final) j =
        if M.evalFrom s (a :: u) ∈ M.accept then 1 else 0
      simp only [step, Matrix.of_apply, e.symm_apply_apply]
      have hsingle : (∑ j : Fin n,
          (if e (M.step s a) = j then (1 : ℤ) else 0) * (evalMatrices step u *ᵥ final) j) =
          (evalMatrices step u *ᵥ final) (e (M.step s a)) := by
        rw [Finset.sum_eq_single (e (M.step s a))]
        · simp
        · intro j _ hj
          simp [hj.symm]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hsingle, ih (M.step s a), DFA.evalFrom_cons]
  refine ⟨n, init, step, final, fun w => ?_⟩
  simp only [evalRep, dotProduct, init]
  have hsingle : (∑ i : Fin n, (if i = e M.start then (1 : ℤ) else 0) *
      (evalMatrices step w *ᵥ final) i) = (evalMatrices step w *ᵥ final) (e M.start) := by
    rw [Finset.sum_eq_single (e M.start)]
    · simp
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsingle, heval w M.start]
  by_cases hw : w ∈ (M.accepts : Set (List A))
  · rw [wsChar_mem hw]
    have hmem : M.evalFrom M.start w ∈ M.accept := by simpa [DFA.mem_accepts, DFA.eval] using hw
    simp [hmem]
  · rw [wsChar_not_mem hw]
    have hmem : M.evalFrom M.start w ∉ M.accept := by simpa [DFA.mem_accepts, DFA.eval] using hw
    simp [hmem]

theorem isRationalSeries_neg {F : WordSeries A ℤ} (hF : IsRationalSeries F) :
    IsRationalSeries (wsNeg F) := by
  rcases hF with ⟨n, init, step, final, hrep⟩
  refine ⟨n, -init, step, final, fun w => ?_⟩
  simp [evalRep, hrep w, dotProduct]

theorem isRationalSeries_add {F G : WordSeries A ℤ}
    (hF : IsRationalSeries F) (hG : IsRationalSeries G) :
    IsRationalSeries (wsAdd F G) := by
  rcases hF with ⟨n₁, lam₁, M₁, gam₁, hF⟩
  rcases hG with ⟨n₂, lam₂, M₂, gam₂, hG⟩
  let e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  let stepSum : A → Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℤ :=
    fun a => Matrix.fromBlocks (M₁ a) 0 0 (M₂ a)
  let initSum : Fin n₁ ⊕ Fin n₂ → ℤ := Sum.elim lam₁ lam₂
  let finalSum : Fin n₁ ⊕ Fin n₂ → ℤ := Sum.elim gam₁ gam₂
  let evalSum : List A → Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℤ :=
    List.foldr (fun a acc => stepSum a * acc) 1
  have heval_reindex : ∀ w : List A,
      evalMatrices (fun a => (stepSum a).reindex e e) w = (evalSum w).reindex e e := by
    intro w
    induction w with
    | nil =>
      simp [evalMatrices_nil, evalSum]
    | cons a u ih =>
      simp only [evalMatrices_cons, evalSum, List.foldr_cons] at ih ⊢
      rw [ih, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply]
      exact Matrix.submatrix_mul_equiv (stepSum a) (List.foldr (fun a acc => stepSum a * acc) 1 u)
        e.symm e.symm e.symm
  have heval_blocks : ∀ w : List A,
      evalSum w = Matrix.fromBlocks (evalMatrices M₁ w) 0 0 (evalMatrices M₂ w) := by
    intro w
    induction w with
    | nil =>
      simp [evalSum, evalMatrices_nil, Matrix.fromBlocks_one]
    | cons a u ih =>
      simp only [evalSum, List.foldr_cons] at ih ⊢
      rw [ih]
      simp [stepSum, Matrix.fromBlocks_multiply, evalMatrices_cons]
  refine ⟨n₁ + n₂, initSum ∘ e.symm, fun a => (stepSum a).reindex e e, finalSum ∘ e.symm, fun w => ?_⟩
  rw [wsAdd_apply, hF w, hG w]
  simp only [evalRep, heval_reindex w, heval_blocks w]
  have hmulVec : ((Matrix.fromBlocks (evalMatrices M₁ w) 0 0 (evalMatrices M₂ w)).reindex e e *ᵥ
      (finalSum ∘ e.symm)) =
      (Sum.elim (evalMatrices M₁ w *ᵥ gam₁) (evalMatrices M₂ w *ᵥ gam₂)) ∘ e.symm := by
    ext k
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [← e.sum_comp]
    cases e.symm k <;> simp [finalSum, Fintype.sum_sum_type, Matrix.mulVec, dotProduct]
  rw [hmulVec]
  simp only [dotProduct]
  rw [← e.sum_comp]
  simp [initSum, Fintype.sum_sum_type]

theorem isRationalSeries_sub {F G : WordSeries A ℤ}
    (hF : IsRationalSeries F) (hG : IsRationalSeries G) :
    IsRationalSeries (wsSub F G) := by
  rw [wsSub_eq_wsAdd_wsNeg]
  exact isRationalSeries_add hF (isRationalSeries_neg hG)

/-- Closure of `IsRationalSeries` under Cauchy product, via block upper-triangular matrices. -/
theorem isRationalSeries_wsMul {F G : WordSeries A ℤ}
    (hF : IsRationalSeries F) (hG : IsRationalSeries G) :
    IsRationalSeries (wsMul F G) := by
  rcases hF with ⟨n₁, lam₁, M₁, gam₁, hF⟩
  rcases hG with ⟨n₂, lam₂, M₂, gam₂, hG⟩
  simp only [evalRep] at hF hG
  let e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  let stepSum : A → Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℤ :=
    fun a => Matrix.fromBlocks (M₁ a) (Matrix.of fun i j => (M₁ a *ᵥ gam₁) i * lam₂ j) 0 (M₂ a)
  let initSum : Fin n₁ ⊕ Fin n₂ → ℤ := Sum.elim lam₁ ((lam₁ ⬝ᵥ gam₁) • lam₂)
  let finalSum : Fin n₁ ⊕ Fin n₂ → ℤ := Sum.elim 0 gam₂
  let evalSum : List A → Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℤ :=
    List.foldr (fun a acc => stepSum a * acc) 1
  let ur : List A → Fin n₁ → ℤ := fun w j =>
    ∑ i : Fin w.length, (evalMatrices M₁ (w.take (i.val + 1)) *ᵥ gam₁) j * G (w.drop (i.val + 1))
  have heval_reindex : ∀ w : List A,
      evalMatrices (fun a => (stepSum a).reindex e e) w = (evalSum w).reindex e e := by
    intro w
    induction w with
    | nil =>
      simp [evalMatrices_nil, evalSum]
    | cons a u ih =>
      simp only [evalMatrices_cons, evalSum, List.foldr_cons] at ih ⊢
      rw [ih, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply]
      exact Matrix.submatrix_mul_equiv (stepSum a) (List.foldr (fun a acc => stepSum a * acc) 1 u)
        e.symm e.symm e.symm
  have heval_vec : ∀ w : List A,
      evalSum w *ᵥ finalSum = Sum.elim (ur w) (evalMatrices M₂ w *ᵥ gam₂) := by
    intro w
    induction w with
    | nil =>
      ext k
      cases k <;> simp [evalSum, finalSum, ur]
    | cons a u ih =>
      have hstep : evalSum (a :: u) *ᵥ finalSum =
          stepSum a *ᵥ Sum.elim (ur u) (evalMatrices M₂ u *ᵥ gam₂) := by
        change (stepSum a * evalSum u) *ᵥ finalSum = _
        rw [← Matrix.mulVec_mulVec, ih]
      rw [hstep]
      ext k
      cases k with
      | inr k =>
        have hlhs : (stepSum a *ᵥ Sum.elim (ur u) (evalMatrices M₂ u *ᵥ gam₂)) (Sum.inr k) =
            (M₂ a *ᵥ (evalMatrices M₂ u *ᵥ gam₂)) k := by
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stepSum]
        rw [hlhs, Sum.elim_inr, evalMatrices_cons, ← Matrix.mulVec_mulVec]
      | inl j =>
        have hlhs : (stepSum a *ᵥ Sum.elim (ur u) (evalMatrices M₂ u *ᵥ gam₂)) (Sum.inl j) =
            (∑ i : Fin n₁, M₁ a j i * ur u i) +
              ∑ k : Fin n₂, (M₁ a *ᵥ gam₁) j * lam₂ k * (evalMatrices M₂ u *ᵥ gam₂) k := by
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stepSum, mul_assoc]
        rw [hlhs, Sum.elim_inl]
        have h1 : (∑ i : Fin n₁, M₁ a j i * ur u i) =
            ∑ idx : Fin u.length,
              (evalMatrices M₁ ((a :: u).take (idx.val + 2)) *ᵥ gam₁) j *
                G ((a :: u).drop (idx.val + 2)) := by
          simp only [ur, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ => ?_
          have hmul : (∑ i : Fin n₁,
              M₁ a j i * ((evalMatrices M₁ (u.take (idx.val + 1)) *ᵥ gam₁) i *
                G (u.drop (idx.val + 1)))) =
              (∑ i : Fin n₁, M₁ a j i * (evalMatrices M₁ (u.take (idx.val + 1)) *ᵥ gam₁) i) *
                G (u.drop (idx.val + 1)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          rw [hmul]
          have hmv : (∑ i : Fin n₁,
              M₁ a j i * (evalMatrices M₁ (u.take (idx.val + 1)) *ᵥ gam₁) i) =
              (evalMatrices M₁ ((a :: u).take (idx.val + 2)) *ᵥ gam₁) j := by
            change (M₁ a *ᵥ (evalMatrices M₁ (u.take (idx.val + 1)) *ᵥ gam₁)) j = _
            rw [Matrix.mulVec_mulVec, ← evalMatrices_cons]
            rfl
          rw [hmv]
          rfl
        have h2 : (∑ k : Fin n₂,
              (M₁ a *ᵥ gam₁) j * lam₂ k * (evalMatrices M₂ u *ᵥ gam₂) k) =
            (evalMatrices M₁ ((a :: u).take 1) *ᵥ gam₁) j * G ((a :: u).drop 1) := by
          have hmul : (∑ k : Fin n₂,
              (M₁ a *ᵥ gam₁) j * lam₂ k * (evalMatrices M₂ u *ᵥ gam₂) k) =
              (M₁ a *ᵥ gam₁) j * (lam₂ ⬝ᵥ (evalMatrices M₂ u *ᵥ gam₂)) := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
          rw [hmul, ← hG u]
          simp [evalMatrices_cons, evalMatrices_nil]
        rw [h1, h2]
        symm
        dsimp only [ur]
        rw [List.length_cons, Fin.sum_univ_eq_sum_range (fun k =>
          (evalMatrices M₁ ((a :: u).take (k + 1)) *ᵥ gam₁) j * G ((a :: u).drop (k + 1))),
          Finset.sum_range_succ',
          Fin.sum_univ_eq_sum_range (fun k =>
            (evalMatrices M₁ ((a :: u).take (k + 2)) *ᵥ gam₁) j * G ((a :: u).drop (k + 2)))]
  refine ⟨n₁ + n₂, initSum ∘ e.symm, fun a => (stepSum a).reindex e e, finalSum ∘ e.symm,
    fun w => ?_⟩
  simp only [evalRep, heval_reindex w]
  have hmulVec : (evalSum w).reindex e e *ᵥ (finalSum ∘ e.symm) =
      (evalSum w *ᵥ finalSum) ∘ e.symm := by
    ext k
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [← e.sum_comp]
    simp
  rw [hmulVec]
  have hdot : (initSum ∘ e.symm) ⬝ᵥ ((evalSum w *ᵥ finalSum) ∘ e.symm) =
      initSum ⬝ᵥ (evalSum w *ᵥ finalSum) := by
    simp only [dotProduct]
    rw [← e.sum_comp]
    simp
  rw [hdot, heval_vec w]
  have hsplit : initSum ⬝ᵥ Sum.elim (ur w) (evalMatrices M₂ w *ᵥ gam₂) =
      (∑ j : Fin n₁, lam₁ j * ur w j) +
        ∑ k : Fin n₂, ((lam₁ ⬝ᵥ gam₁) • lam₂) k * (evalMatrices M₂ w *ᵥ gam₂) k := by
    simp [dotProduct, Fintype.sum_sum_type, initSum]
  rw [hsplit]
  have hhead : (∑ j : Fin n₁, lam₁ j * ur w j) =
      ∑ i : Fin w.length, F (w.take (i.val + 1)) * G (w.drop (i.val + 1)) := by
    simp only [ur, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : (∑ j : Fin n₁,
        lam₁ j * ((evalMatrices M₁ (w.take (i.val + 1)) *ᵥ gam₁) j * G (w.drop (i.val + 1)))) =
        (lam₁ ⬝ᵥ (evalMatrices M₁ (w.take (i.val + 1)) *ᵥ gam₁)) * G (w.drop (i.val + 1)) := by
      rw [dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hmul, ← hF (w.take (i.val + 1))]
  have htail : (∑ k : Fin n₂, ((lam₁ ⬝ᵥ gam₁) • lam₂) k * (evalMatrices M₂ w *ᵥ gam₂) k) =
      F (w.take 0) * G (w.drop 0) := by
    have hmul : (∑ k : Fin n₂, ((lam₁ ⬝ᵥ gam₁) • lam₂) k * (evalMatrices M₂ w *ᵥ gam₂) k) =
        (lam₁ ⬝ᵥ gam₁) * (lam₂ ⬝ᵥ (evalMatrices M₂ w *ᵥ gam₂)) := by
      trans (lam₁ ⬝ᵥ gam₁) * ∑ k : Fin n₂, lam₂ k * (evalMatrices M₂ w *ᵥ gam₂) k
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [mul_assoc]
      · rfl
    rw [hmul, ← hG w]
    have hFnil : lam₁ ⬝ᵥ gam₁ = F [] := by
      simpa [evalMatrices_nil] using (hF []).symm
    rw [hFnil]
    simp
  rw [hhead, htail, wsMul_apply]
  symm
  rw [Fin.sum_univ_eq_sum_range (fun k => F (w.take k) * G (w.drop k)),
    Finset.sum_range_succ',
    Fin.sum_univ_eq_sum_range (fun k => F (w.take (k + 1)) * G (w.drop (k + 1)))]

/-- Closure of `IsRationalSeries` under `wsStar` when `F [] = 0`. -/
theorem isRationalSeries_wsStar {F : WordSeries A ℤ}
    (hF : IsRationalSeries F) (hF0 : F [] = 0) :
    IsRationalSeries (wsStar F) := by
  let _ := hF0
  rcases hF with ⟨n, lam, M, gam, hF⟩
  simp only [evalRep] at hF
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let stepSum : A → Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℤ := fun a =>
    Matrix.fromBlocks (M a) (Matrix.of fun i _ => (M a *ᵥ gam) i)
      (Matrix.of fun _ j => (lam ᵥ* M a) j) (Matrix.of fun _ _ => lam ⬝ᵥ (M a *ᵥ gam))
  let initSum : Fin n ⊕ Fin 1 → ℤ := Sum.elim 0 (fun _ => 1)
  let finalSum : Fin n ⊕ Fin 1 → ℤ := Sum.elim 0 (fun _ => 1)
  let evalSum : List A → Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℤ :=
    List.foldr (fun a acc => stepSum a * acc) 1
  let ur : List A → Fin n → ℤ := fun w j =>
    ∑ i : Fin w.length, (evalMatrices M (w.take (i.val + 1)) *ᵥ gam) j * wsStar F (w.drop (i.val + 1))
  have heval_reindex : ∀ w : List A,
      evalMatrices (fun a => (stepSum a).reindex e e) w = (evalSum w).reindex e e := by
    intro w
    induction w with
    | nil =>
      simp [evalMatrices_nil, evalSum]
    | cons a u ih =>
      simp only [evalMatrices_cons, evalSum, List.foldr_cons] at ih ⊢
      rw [ih, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply]
      exact Matrix.submatrix_mul_equiv (stepSum a) (List.foldr (fun a acc => stepSum a * acc) 1 u)
        e.symm e.symm e.symm
  have heval_vec : ∀ w : List A,
      evalSum w *ᵥ finalSum = Sum.elim (ur w) (fun _ => wsStar F w) := by
    intro w
    induction w with
    | nil =>
      ext k
      cases k <;> simp [evalSum, finalSum, ur]
    | cons a u ih =>
      have hstep : evalSum (a :: u) *ᵥ finalSum =
          stepSum a *ᵥ Sum.elim (ur u) (fun _ => wsStar F u) := by
        change (stepSum a * evalSum u) *ᵥ finalSum = _
        rw [← Matrix.mulVec_mulVec, ih]
      rw [hstep]
      ext k
      cases k with
      | inl j =>
        have hlhs : (stepSum a *ᵥ Sum.elim (ur u) (fun _ => wsStar F u)) (Sum.inl j) =
            (∑ i : Fin n, M a j i * ur u i) + (M a *ᵥ gam) j * wsStar F u := by
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stepSum]
        rw [hlhs, Sum.elim_inl]
        have h1 : (∑ i : Fin n, M a j i * ur u i) =
            ∑ idx : Fin u.length,
              (evalMatrices M ((a :: u).take (idx.val + 2)) *ᵥ gam) j *
                wsStar F ((a :: u).drop (idx.val + 2)) := by
          simp only [ur, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ => ?_
          have hmul : (∑ i : Fin n,
              M a j i * ((evalMatrices M (u.take (idx.val + 1)) *ᵥ gam) i *
                wsStar F (u.drop (idx.val + 1)))) =
              (∑ i : Fin n, M a j i * (evalMatrices M (u.take (idx.val + 1)) *ᵥ gam) i) *
                wsStar F (u.drop (idx.val + 1)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          rw [hmul]
          have hmv : (∑ i : Fin n,
              M a j i * (evalMatrices M (u.take (idx.val + 1)) *ᵥ gam) i) =
              (evalMatrices M ((a :: u).take (idx.val + 2)) *ᵥ gam) j := by
            change (M a *ᵥ (evalMatrices M (u.take (idx.val + 1)) *ᵥ gam)) j = _
            rw [Matrix.mulVec_mulVec, ← evalMatrices_cons]
            rfl
          rw [hmv]
          rfl
        have h2 : (M a *ᵥ gam) j * wsStar F u =
            (evalMatrices M ((a :: u).take 1) *ᵥ gam) j * wsStar F ((a :: u).drop 1) := by
          simp [evalMatrices_cons, evalMatrices_nil]
        rw [h1, h2]
        symm
        dsimp only [ur]
        rw [List.length_cons, Fin.sum_univ_eq_sum_range (fun k =>
          (evalMatrices M ((a :: u).take (k + 1)) *ᵥ gam) j * wsStar F ((a :: u).drop (k + 1))),
          Finset.sum_range_succ',
          Fin.sum_univ_eq_sum_range (fun k =>
            (evalMatrices M ((a :: u).take (k + 2)) *ᵥ gam) j * wsStar F ((a :: u).drop (k + 2)))]
      | inr z =>
        have hlhs : (stepSum a *ᵥ Sum.elim (ur u) (fun _ => wsStar F u)) (Sum.inr 0) =
            (∑ i : Fin n, (lam ᵥ* M a) i * ur u i) + (lam ⬝ᵥ (M a *ᵥ gam)) * wsStar F u := by
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stepSum]
        have huniq : (stepSum a *ᵥ Sum.elim (ur u) (fun _ => wsStar F u)) (Sum.inr z) =
            (stepSum a *ᵥ Sum.elim (ur u) (fun _ => wsStar F u)) (Sum.inr 0) := by
          congr 1
          exact congrArg Sum.inr (Subsingleton.elim z 0)
        rw [huniq, hlhs, Sum.elim_inr]
        have h1 : (∑ i : Fin n, (lam ᵥ* M a) i * ur u i) =
            ∑ idx : Fin u.length,
              F ((a :: u).take (idx.val + 2)) * wsStar F ((a :: u).drop (idx.val + 2)) := by
          simp only [ur, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ => ?_
          have hmul : (∑ i : Fin n,
              (lam ᵥ* M a) i * ((evalMatrices M (u.take (idx.val + 1)) *ᵥ gam) i *
                wsStar F (u.drop (idx.val + 1)))) =
              (∑ i : Fin n, (lam ᵥ* M a) i *
                (evalMatrices M (u.take (idx.val + 1)) *ᵥ gam) i) *
                wsStar F (u.drop (idx.val + 1)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          rw [hmul]
          have hvm : (∑ i : Fin n,
              (lam ᵥ* M a) i * (evalMatrices M (u.take (idx.val + 1)) *ᵥ gam) i) =
              F ((a :: u).take (idx.val + 2)) := by
            let v : Fin n → ℤ := evalMatrices M (u.take (idx.val + 1)) *ᵥ gam
            have hswap : (∑ i : Fin n, (lam ᵥ* M a) i * v i) = lam ⬝ᵥ (M a *ᵥ v) := by
              simp only [Matrix.vecMul, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              ring
            change (∑ i : Fin n, (lam ᵥ* M a) i * v i) = _
            rw [hswap]
            change lam ⬝ᵥ (M a *ᵥ (evalMatrices M (u.take (idx.val + 1)) *ᵥ gam)) = _
            rw [Matrix.mulVec_mulVec, ← evalMatrices_cons]
            exact (hF ((a :: u).take (idx.val + 2))).symm
          rw [hvm]
          rfl
        have h2 : (lam ⬝ᵥ (M a *ᵥ gam)) * wsStar F u =
            F ((a :: u).take 1) * wsStar F ((a :: u).drop 1) := by
          have hFa : lam ⬝ᵥ (M a *ᵥ gam) = F [a] := by
            simpa [evalMatrices_cons, evalMatrices_nil] using (hF [a]).symm
          rw [hFa]
          rfl
        rw [h1, h2, wsStar_cons]
        symm
        rw [Fin.sum_univ_eq_sum_range (fun k =>
          F ((a :: u).take (k + 1)) * wsStar F ((a :: u).drop (k + 1))),
          Finset.sum_range_succ',
          Fin.sum_univ_eq_sum_range (fun k =>
            F ((a :: u).take (k + 2)) * wsStar F ((a :: u).drop (k + 2)))]
  refine ⟨n + 1, initSum ∘ e.symm, fun a => (stepSum a).reindex e e, finalSum ∘ e.symm,
    fun w => ?_⟩
  simp only [evalRep, heval_reindex w]
  have hmulVec : (evalSum w).reindex e e *ᵥ (finalSum ∘ e.symm) =
      (evalSum w *ᵥ finalSum) ∘ e.symm := by
    ext k
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    rw [← e.sum_comp]
    simp
  rw [hmulVec]
  have hdot : (initSum ∘ e.symm) ⬝ᵥ ((evalSum w *ᵥ finalSum) ∘ e.symm) =
      initSum ⬝ᵥ (evalSum w *ᵥ finalSum) := by
    simp only [dotProduct]
    rw [← e.sum_comp]
    simp
  rw [hdot, heval_vec w]
  simp [dotProduct, Fintype.sum_sum_type, initSum]

end RationalSeries

end BoundedCodeFactors
