import BoundedCodeFactors.WeightedMass
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Factor Completeness, Discounted Mass, and Lemma 3

Formalizes maximal-code factor completeness (`IsMaximalCode.factor_complete`), discounted mass
`wordMassR` / `langMassR`, and Lemma 3 (`hasFiniteMass_of_isThin`,
`isThin_of_isRegular_hasFiniteMass`). Isolated from `WeightedMass.lean` so counterexample modules
do not depend on DFA regularity or Lemma 3.
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open BoundedCodeFactors.WordBasis
open Computability
open scoped ENNReal

section DiscountedMass

variable {A : Type*} [Fintype A] [Nonempty A]

/-- A language has finite uniform mass if `μ(L) < ∞`. -/
def HasFiniteMass (L : Set (List A)) : Prop :=
  langMass L < ⊤

/-- Weighted `r`-mass `μ_r(w) = r^{|w|} * μ(w)` used in the `r ↑ 1` argument. -/
noncomputable def wordMassR (r : ℝ≥0∞) (w : List A) : ℝ≥0∞ :=
  r ^ w.length * wordMass w

/-- Weighted `r`-mass of a language `L`: `μ_r(L) = ∑_{w ∈ L} r^{|w|} |A|^{-|w|}`. -/
noncomputable def langMassR (r : ℝ≥0∞) (L : Set (List A)) : ℝ≥0∞ :=
  by classical exact ∑' w : List A, if w ∈ L then wordMassR r w else 0

end DiscountedMass

section FactorCompleteness

variable {A : Type*}

/-- Every maximal code over a finite nonempty alphabet is factor complete:
every word `u` is a contiguous factor of some word in `C*`. -/
theorem IsMaximalCode.factor_complete [Fintype A] [Nonempty A]
    {C : Set (List A)} (hC : IsMaximalCode C) (u : List A) :
    ∃ w ∈ WordMonoid C, IsFactor u w := by
  by_contra hmiss
  push Not at hmiss
  by_cases hcard : 1 < Fintype.card A
  · obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b, hba⟩ := Fintype.exists_ne_of_one_lt_card hcard a
    let z : List A := List.replicate (u.length + 1) b ++ [a] ++ u ++ [a]
    have hz_ne : z ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp [z] at this
    have hz_len : z.length = 2 * u.length + 3 := by
      simp [z, List.length_append, List.length_replicate]; omega
    have hz_factor_u : IsFactor u z := by
      refine ⟨List.replicate (u.length + 1) b ++ [a], [a], ?_⟩
      simp [z, List.append_assoc]
    have hz_not_mem_M : z ∉ WordMonoid C := fun hzM => hmiss z hzM hz_factor_u
    have hz_not_C : z ∉ C := fun hzC => hz_not_mem_M (mem_wordMonoid_of_mem hzC)
    have hno_z_factor : ∀ w ∈ WordMonoid C, ¬ IsFactor z w :=
      fun w hw hzw => hmiss w hw (hz_factor_u.trans hzw)
    have hz_get_b : ∀ i : ℕ, i < u.length + 1 → z[i]? = some b := by
      intro i hi
      have hz_split : z = List.replicate (u.length + 1) b ++ ([a] ++ u ++ [a]) := by
        simp [z, List.append_assoc]
      rw [hz_split, List.getElem?_append_left (by simp [hi]), List.getElem?_replicate, if_pos hi]
    have hz_get_mid : z[u.length + 1]? = some a := by
      have hz_split : z = List.replicate (u.length + 1) b ++ ([a] ++ u ++ [a]) := by
        simp [z, List.append_assoc]
      rw [hz_split, List.getElem?_append_right (by simp)]
      simp
    have hz_get_last : z[z.length - 1]? = some a := by
      have hz_last : z = (List.replicate (u.length + 1) b ++ [a] ++ u) ++ [a] := rfl
      have hlen_pre : (List.replicate (u.length + 1) b ++ [a] ++ u).length = z.length - 1 := by
        simp [z, List.length_append, List.length_replicate]
      conv_lhs => rw [hz_last]
      rw [List.getElem?_append_right (by rw [hlen_pre]), hlen_pre, Nat.sub_self]
      rfl
    have hz_overlap : ∀ x y : List A, x ++ z = z ++ y → x.length < z.length → x = [] ∧ y = [] := by
      intro x y hxy hxlt
      by_cases hx0 : x.length = 0
      · have hxnil : x = [] := List.eq_nil_of_length_eq_zero hx0
        subst hxnil
        simp only [List.nil_append] at hxy
        exact ⟨rfl, by simpa using hxy.symm⟩
      · exfalso
        by_cases hx_le : x.length ≤ u.length
        · have h1 : (x ++ z)[u.length + 1]? = some b := by
            rw [List.getElem?_append_right (by omega)]
            exact hz_get_b (u.length + 1 - x.length) (by omega)
          have h2 : (z ++ y)[u.length + 1]? = some a := by
            rw [List.getElem?_append_left (by omega)]
            exact hz_get_mid
          have heq_elem := congrArg (fun l : List A => l[u.length + 1]?) hxy
          rw [h1, h2] at heq_elem
          exact hba (Option.some.inj heq_elem)
        · by_cases hxeq : x.length = u.length + 1
          · have h1 : (x ++ z)[x.length]? = some b := by
              rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
              exact hz_get_b 0 (by omega)
            have h2 : (z ++ y)[x.length]? = some a := by
              rw [List.getElem?_append_left (by omega), hxeq]
              exact hz_get_mid
            have heq_elem := congrArg (fun l : List A => l[x.length]?) hxy
            rw [h1, h2] at heq_elem
            exact hba (Option.some.inj heq_elem)
          · have h1 : (x ++ z)[z.length - 1]? = some b := by
              rw [List.getElem?_append_right (by omega)]
              exact hz_get_b (z.length - 1 - x.length) (by omega)
            have h2 : (z ++ y)[z.length - 1]? = some a := by
              rw [List.getElem?_append_left (by omega)]
              exact hz_get_last
            have heq_elem := congrArg (fun l : List A => l[z.length - 1]?) hxy
            rw [h1, h2] at heq_elem
            exact hba (Option.some.inj heq_elem)
    have hcode_ins : IsCode (insert z C) := by
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases Set.mem_insert_iff.mp hx with rfl | hxC
        · exact hz_ne
        · exact hC.isCode.ne_nil hxC
      · intro ws₁ ws₂ h₁ h₂ hflat
        have hmain : ∀ ws₁ ws₂ : List (List A),
            (∀ x ∈ ws₁, x ∈ insert z C) → (∀ x ∈ ws₂, x ∈ insert z C) →
            ws₁.flatten = ws₂.flatten → ws₁ = ws₂ := by
          intro ws₁
          induction hn : ws₁.length using Nat.strong_induction_on generalizing ws₁ with
          | _ n ih =>
            subst hn
            intro ws₂ h₁ h₂ hflat
            by_cases hz₁ : z ∈ ws₁
            · have hsplit₁ : ∃ p₁ s₁ : List (List A),
                  ws₁ = p₁ ++ z :: s₁ ∧ (∀ x ∈ p₁, x ∈ C) := by
                clear ih h₂ hflat
                induction ws₁ with
                | nil => simp at hz₁
                | cons x xs ihx =>
                  by_cases hxz : x = z
                  · subst hxz
                    exact ⟨[], xs, rfl, by simp⟩
                  · have hxC : x ∈ C := (Set.mem_insert_iff.mp (h₁ x (by simp))).resolve_left hxz
                    have hxs : z ∈ xs := (List.mem_cons.mp hz₁).resolve_left (Ne.symm hxz)
                    obtain ⟨p, s, rfl, hpC⟩ := ihx (fun y hy => h₁ y (by simp [hy])) hxs
                    exact ⟨x :: p, s, rfl, fun y hy => by
                      rcases List.mem_cons.mp hy with rfl | hy
                      · exact hxC
                      · exact hpC y hy⟩
              rcases hsplit₁ with ⟨p₁, s₁, rfl, hp₁C⟩
              have hz₂ : z ∈ ws₂ := by
                by_contra hz₂
                have hws₂C : ∀ x ∈ ws₂, x ∈ C := fun x hx =>
                  (Set.mem_insert_iff.mp (h₂ x hx)).resolve_left (fun hxz => hz₂ (hxz ▸ hx))
                have hmem₂ : ws₂.flatten ∈ WordMonoid C := ⟨ws₂, hws₂C, rfl⟩
                have hfac : IsFactor z ws₂.flatten := by
                  rw [← hflat]
                  simp only [List.flatten_append, List.flatten_cons]
                  exact ⟨p₁.flatten, s₁.flatten, by simp [List.append_assoc]⟩
                exact hno_z_factor ws₂.flatten hmem₂ hfac
              have hsplit₂ : ∃ p₂ s₂ : List (List A),
                  ws₂ = p₂ ++ z :: s₂ ∧ (∀ x ∈ p₂, x ∈ C) := by
                clear ih h₁ hflat hz₁
                induction ws₂ with
                | nil => simp at hz₂
                | cons x xs ihx =>
                  by_cases hxz : x = z
                  · subst hxz
                    exact ⟨[], xs, rfl, by simp⟩
                  · have hxC : x ∈ C := (Set.mem_insert_iff.mp (h₂ x (by simp))).resolve_left hxz
                    have hxs : z ∈ xs := (List.mem_cons.mp hz₂).resolve_left (Ne.symm hxz)
                    obtain ⟨p, s, rfl, hpC⟩ := ihx (fun y hy => h₂ y (by simp [hy])) hxs
                    exact ⟨x :: p, s, rfl, fun y hy => by
                      rcases List.mem_cons.mp hy with rfl | hy
                      · exact hxC
                      · exact hpC y hy⟩
              rcases hsplit₂ with ⟨p₂, s₂, rfl, hp₂C⟩
              have hflat' : p₁.flatten ++ z ++ s₁.flatten = p₂.flatten ++ z ++ s₂.flatten := by
                simpa [List.flatten_append, List.flatten_cons, List.append_assoc] using hflat
              have hp_eq : p₁.flatten = p₂.flatten := by
                have hwlog : ∀ p₁ s₁ p₂ s₂ : List (List A),
                    (∀ x ∈ p₁, x ∈ C) → (∀ x ∈ p₂, x ∈ C) →
                    p₁.flatten ++ z ++ s₁.flatten = p₂.flatten ++ z ++ s₂.flatten →
                    p₁.flatten.length ≤ p₂.flatten.length →
                    p₁.flatten = p₂.flatten := by
                  intro p₁ s₁ p₂ s₂ _ hp₂C hflat' hle
                  obtain ⟨d, hd⟩ : ∃ d, p₂.flatten = p₁.flatten ++ d := by
                    refine ⟨p₂.flatten.drop p₁.flatten.length, ?_⟩
                    have htake := congrArg (List.take p₁.flatten.length) hflat'
                    have hl : (p₁.flatten ++ z ++ s₁.flatten).take p₁.flatten.length = p₁.flatten := by
                      rw [List.append_assoc]
                      exact List.take_left
                    have hr : (p₂.flatten ++ z ++ s₂.flatten).take p₁.flatten.length =
                        p₂.flatten.take p₁.flatten.length := by
                      rw [List.append_assoc, List.take_append_of_le_length hle]
                    rw [hl, hr] at htake
                    calc
                      p₂.flatten = p₂.flatten.take p₁.flatten.length ++ p₂.flatten.drop p₁.flatten.length :=
                        (List.take_append_drop _ _).symm
                      _ = p₁.flatten ++ p₂.flatten.drop p₁.flatten.length := by rw [← htake]
                  have hcancel : z ++ s₁.flatten = d ++ (z ++ s₂.flatten) := by
                    have htmp : p₁.flatten ++ (z ++ s₁.flatten) = p₁.flatten ++ (d ++ (z ++ s₂.flatten)) := by
                      simpa [hd, List.append_assoc] using hflat'
                    exact List.append_cancel_left htmp
                  have hd_lt : d.length < z.length := by
                    by_contra hge
                    push Not at hge
                    have hzd : z <+: d := by
                      have htake := congrArg (List.take z.length) hcancel
                      have hl : (z ++ s₁.flatten).take z.length = z := List.take_left
                      have hr : (d ++ (z ++ s₂.flatten)).take z.length = d.take z.length :=
                        List.take_append_of_le_length hge
                      rw [hl, hr] at htake
                      refine ⟨d.drop z.length, ?_⟩
                      calc
                        z ++ d.drop z.length = d.take z.length ++ d.drop z.length := by rw [← htake]
                        _ = d := List.take_append_drop _ _
                    have hfac : IsFactor z p₂.flatten :=
                      (isFactor_of_prefix hzd).trans (isFactor_of_suffix ⟨p₁.flatten, hd.symm⟩)
                    exact hno_z_factor p₂.flatten ⟨p₂, hp₂C, rfl⟩ hfac
                  have htake : (z ++ s₁.flatten).take (d.length + z.length) =
                      (d ++ z ++ s₂.flatten).take (d.length + z.length) :=
                    congrArg (List.take (d.length + z.length)) (by simpa [List.append_assoc] using hcancel)
                  have hr : (d ++ z ++ s₂.flatten).take (d.length + z.length) = d ++ z := by
                    have hlen : (d ++ z).length = d.length + z.length := List.length_append
                    rw [← hlen, List.take_left]
                  have hl : (z ++ s₁.flatten).take (d.length + z.length) = z ++ s₁.flatten.take d.length := by
                    rw [List.take_append]
                    simp
                  have hd_nil : d = [] := by
                    have hdz : d ++ z = z ++ s₁.flatten.take d.length := by
                      rw [← hr, ← hl, htake]
                    exact (hz_overlap d (s₁.flatten.take d.length) hdz hd_lt).1
                  subst hd_nil
                  simp at hd
                  exact hd.symm
                rcases le_total p₁.flatten.length p₂.flatten.length with hle | hle
                · exact hwlog p₁ s₁ p₂ s₂ hp₁C hp₂C hflat' hle
                · exact (hwlog p₂ s₂ p₁ s₁ hp₂C hp₁C hflat'.symm hle).symm
              have hs_eq_flat : s₁.flatten = s₂.flatten := by
                have htmp : (p₁.flatten ++ z) ++ s₁.flatten = (p₁.flatten ++ z) ++ s₂.flatten := by
                  simpa [hp_eq] using hflat'
                exact List.append_cancel_left htmp
              have hp_list_eq : p₁ = p₂ := hC.isCode.unique hp₁C hp₂C hp_eq
              have hs_list_eq : s₁ = s₂ := by
                apply ih s₁.length (by simp; omega) s₁ rfl s₂
                · intro x hx
                  exact h₁ x (by simp [hx])
                · intro x hx
                  exact h₂ x (by simp [hx])
                · exact hs_eq_flat
              rw [hp_list_eq, hs_list_eq]
            · have hz₂ : z ∉ ws₂ := by
                intro hz₂
                have hws₁C : ∀ x ∈ ws₁, x ∈ C := fun x hx =>
                  (Set.mem_insert_iff.mp (h₁ x hx)).resolve_left (fun hxz => hz₁ (hxz ▸ hx))
                have hmem₁ : ws₁.flatten ∈ WordMonoid C := ⟨ws₁, hws₁C, rfl⟩
                have hfac : IsFactor z ws₁.flatten := by
                  rw [hflat]
                  rcases List.append_of_mem hz₂ with ⟨p₂, s₂, rfl⟩
                  simp only [List.flatten_append, List.flatten_cons]
                  exact ⟨p₂.flatten, s₂.flatten, by simp [List.append_assoc]⟩
                exact hno_z_factor ws₁.flatten hmem₁ hfac
              exact hC.isCode.unique
                (fun x hx => (Set.mem_insert_iff.mp (h₁ x hx)).resolve_left (fun hxz => hz₁ (hxz ▸ hx)))
                (fun x hx => (Set.mem_insert_iff.mp (h₂ x hx)).resolve_left (fun hxz => hz₂ (hxz ▸ hx)))
                hflat
        exact hmain ws₁ ws₂ h₁ h₂ hflat
    exact hC.insert_not_isCode hz_not_C hcode_ins
  · have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (not_lt.mp hcard)
    have hC_ne : C.Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      obtain ⟨a⟩ := ‹Nonempty A›
      have hcode_a : IsCode ({[a]} : Set (List A)) := isCode_singleton (by simp)
      have heq := hC.2 {[a]} hcode_a (by simp [h_empty])
      have hmem : [a] ∈ C := heq ▸ Set.mem_singleton [a]
      rw [h_empty] at hmem
      exact hmem
    rcases hC_ne with ⟨c, hc⟩
    have hc_ne : c ≠ [] := hC.isCode.ne_nil hc
    let w := wordPower c (u.length + 1)
    have hpow_mem : w ∈ WordMonoid C :=
      (isWordSubmonoid_wordMonoid C).wordPower_mem (mem_wordMonoid_of_mem hc) (u.length + 1)
    have hlen_le : u.length ≤ w.length := by
      simp only [w, length_wordPower]
      have hc_pos : 0 < c.length := List.length_pos_iff.mpr hc_ne
      calc
        u.length ≤ u.length + 1 := Nat.le_succ _
        _ = (u.length + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (u.length + 1) * c.length := Nat.mul_le_mul_left _ hc_pos
    have hpref : u = w.take u.length := by
      apply List.ext_getElem
      · simp [hlen_le]
      · intro i hi1 hi2
        exact Subsingleton.elim _ _
    have hfac : IsFactor u w := by
      refine ⟨[], w.drop u.length, ?_⟩
      simp only [List.nil_append]
      calc
        u ++ w.drop u.length = w.take u.length ++ w.drop u.length := by rw [← hpref]
        _ = w := List.take_append_drop u.length w
    exact hmiss w hpow_mem hfac

end FactorCompleteness

section Lemma3

variable {A : Type*}

/-- Suffix language `Suff L := {v | ∃ u, u ++ v ∈ L}`. -/
def Suff (L : Set (List A)) : Set (List A) :=
  {v | ∃ u : List A, u ++ v ∈ L}

@[simp]
theorem mem_suff {L : Set (List A)} {v : List A} :
    v ∈ Suff L ↔ ∃ u : List A, u ++ v ∈ L := Iff.rfl

theorem subset_suff {L : Set (List A)} : L ⊆ Suff L :=
  fun w hw => ⟨[], by simpa using hw⟩

theorem isThin_suff_of_isThin {L : Set (List A)} (hL : IsThin L) :
    IsThin (Suff L) := by
  rcases hL with ⟨v, hv, h⟩
  refine ⟨v, hv, fun w hw hfac => ?_⟩
  rcases hw with ⟨u, huw⟩
  exact h (u ++ w) huw (hfac.trans (isFactor_append_right u w))

theorem isRegular_suff_of_isRegular {L : Set (List A)} (hL : Language.IsRegular L) :
    Language.IsRegular (Suff L) := by
  classical
  rcases hL with ⟨σ, hfin, M, rfl⟩
  let N : NFA A σ :=
    { step := fun s a => {M.step s a}
      start := {s | ∃ u : List A, M.eval u = s}
      accept := M.accept }
  refine ⟨Set σ, inferInstance, N.toDFA, ?_⟩
  rw [NFA.toDFA_correct]
  have heval : ∀ (w : List A) (S : Set σ),
      N.evalFrom S w = {M.evalFrom s w | s ∈ S} := by
    intro w
    induction w with
    | nil =>
      intro S
      ext t
      simp [NFA.evalFrom_nil]
    | cons a w ih =>
      intro S
      rw [NFA.evalFrom_cons, ih]
      have hstep : N.stepSet S a = {M.step s a | s ∈ S} := by
        ext t
        simp only [NFA.mem_stepSet, N, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩
        · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩
      rw [hstep]
      ext t
      simp only [Set.mem_ofPred_eq, DFA.evalFrom_cons]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, rfl⟩
      · rintro ⟨s, hs, rfl⟩; exact ⟨M.step s a, ⟨s, hs, rfl⟩, rfl⟩
  ext v
  change (v ∈ N.accepts) ↔ (∃ u : List A, u ++ v ∈ (M.accepts : Set (List A)))
  rw [NFA.mem_accepts]
  change (∃ t ∈ N.accept, t ∈ N.evalFrom N.start v) ↔ _
  rw [heval v N.start]
  constructor
  · rintro ⟨t, htacc, s, ⟨u, rfl⟩, rfl⟩
    refine ⟨u, ?_⟩
    change M.eval (u ++ v) ∈ M.accept
    rw [DFA.eval, DFA.evalFrom_of_append]
    exact htacc
  · rintro ⟨u, huv⟩
    change M.eval (u ++ v) ∈ M.accept at huv
    rw [DFA.eval, DFA.evalFrom_of_append] at huv
    exact ⟨M.evalFrom (M.eval u) v, huv, M.eval u, ⟨u, rfl⟩, rfl⟩

/-- **Lemma 3 (Part 1)**: Every nondense (thin) language over a finite nonempty alphabet has
finite uniform Bernoulli mass (`μ(L) < ∞`). -/
theorem hasFiniteMass_of_isThin [Fintype A] [Nonempty A]
    {L : Set (List A)} (hL : IsThin L) :
    HasFiniteMass L := by
  classical
  rcases hL with ⟨v, hv, hno⟩
  set ℓ : ℕ := v.length
  have hℓ : 0 < ℓ := List.length_pos_iff.mpr hv
  let s_nat : ℕ := Fintype.card A
  have hs_nat_pos : 0 < s_nat := Fintype.card_pos (α := A)
  let s : ℝ≥0∞ := (s_nat : ℝ≥0∞)
  have hs_pos : (0 : ℝ≥0∞) < s := Nat.cast_pos.mpr hs_nat_pos
  have hs_ne_top : s ≠ ⊤ := ENNReal.natCast_ne_top _
  let Block := {b : List A // b.length = ℓ}
  let Rem (rem : ℕ) := {r : List A // r.length = rem}
  let hfin_len : ∀ k : ℕ, Fintype {w : List A // w.length = k} := fun k =>
    Fintype.ofEquiv (Fin k → A)
      { toFun := fun f => ⟨List.ofFn f, List.length_ofFn⟩
        invFun := fun w i => w.1[i.1]'(by rw [w.2]; exact i.2)
        left_inv := fun f => by ext i; simp
        right_inv := fun ⟨w, hw⟩ => by ext1; subst hw; simp }
  have hcard_len : ∀ k : ℕ, @Fintype.card {w : List A // w.length = k} (hfin_len k) = s_nat ^ k := by
    intro k
    let _ : Fintype {w : List A // w.length = k} := hfin_len k
    let e : {w : List A // w.length = k} ≃ (Fin k → A) :=
      { toFun := fun w i => w.1[i.1]'(by rw [w.2]; exact i.2)
        invFun := fun f => ⟨List.ofFn f, List.length_ofFn⟩
        left_inv := fun ⟨w, hw⟩ => by ext1; subst hw; simp
        right_inv := fun f => by ext i; simp }
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  let _ : Fintype Block := hfin_len ℓ
  have hblock_mass : ∀ q rem m : ℕ, m = q * ℓ + rem →
      langMassLen L m ≤ (1 - wordMass v) ^ q := by
    intro q rem m hm
    let _ : Fintype {w : List A // w.length = m} := hfin_len m
    let _ : Fintype (Rem rem) := hfin_len rem
    let toFun : {w : List A // w.length = m} → (Fin q → Block) × Rem rem :=
      fun w =>
        (fun i => ⟨(w.1.drop (i.1 * ℓ)).take ℓ, by
          rw [List.length_take, List.length_drop, w.2, hm]
          have hi : i.1 + 1 ≤ q := i.2
          have hmul : (i.1 + 1) * ℓ ≤ q * ℓ := Nat.mul_le_mul_right ℓ hi
          have h1 : i.1 * ℓ + ℓ ≤ q * ℓ := by linarith
          omega⟩,
         ⟨w.1.drop (q * ℓ), by rw [List.length_drop, w.2, hm]; omega⟩)
    let invFun : (Fin q → Block) × Rem rem → {w : List A // w.length = m} :=
      fun p => ⟨(List.ofFn (fun i : Fin q => (p.1 i).1)).flatten ++ p.2.1, by
        rw [List.length_append, p.2.2]
        have hflat : ∀ (k : ℕ) (f : Fin k → Block),
            (List.ofFn (fun i : Fin k => (f i).1)).flatten.length = k * ℓ := by
          intro k
          induction k with
          | zero => intro f; simp
          | succ k ih =>
            intro f
            rw [List.ofFn_succ, List.flatten_cons, List.length_append, (f 0).2,
              ih (fun i => f i.succ), Nat.succ_mul]
            omega
        rw [hflat q p.1, hm]⟩
    have hleft : ∀ w : {w : List A // w.length = m}, invFun (toFun w) = w := by
      intro ⟨w, hw⟩
      ext1
      dsimp [invFun, toFun]
      have hpart : ∀ k : ℕ, k ≤ q →
          (List.ofFn (fun i : Fin k => (w.drop (i.1 * ℓ)).take ℓ)).flatten ++ w.drop (k * ℓ) = w := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ihk =>
          have hk' : k ≤ q := Nat.le_of_succ_le hk
          rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton,
            List.append_assoc]
          have htd : (w.drop (k * ℓ)).take ℓ ++ w.drop ((k + 1) * ℓ) = w.drop (k * ℓ) := by
            have hadd : (k + 1) * ℓ = k * ℓ + ℓ := by ring
            rw [hadd, ← List.drop_drop, List.take_append_drop]
          change (List.ofFn fun i : Fin k => List.take ℓ (List.drop (i.1 * ℓ) w)).flatten ++
            (List.take ℓ (List.drop (k * ℓ) w) ++ List.drop ((k + 1) * ℓ) w) = w
          rw [htd]
          exact ihk hk'
      exact hpart q (le_refl q)
    have hinj : Function.Injective toFun := fun w₁ w₂ h => by
      have h1 := congrArg invFun h
      rwa [hleft w₁, hleft w₂] at h1
    have hno_v : ∀ w : {w : List A // w.length = m}, w.1 ∈ L →
        ∀ i : Fin q, ((toFun w).1 i).1 ≠ v := by
      intro w hwL i hveq
      apply hno w.1 hwL
      refine ⟨w.1.take (i.1 * ℓ), w.1.drop (i.1 * ℓ + ℓ), ?_⟩
      have hsplit1 : w.1.take (i.1 * ℓ) ++ (w.1.drop (i.1 * ℓ)).take ℓ ++ w.1.drop (i.1 * ℓ + ℓ) = w.1 := by
        rw [List.append_assoc, ← List.drop_drop (i := ℓ) (j := i.1 * ℓ),
          List.take_append_drop, List.take_append_drop]
      have htake_eq : (w.1.drop (i.1 * ℓ)).take ℓ = v := hveq
      rwa [htake_eq] at hsplit1
    let GoodBlock := {b : Block // b.1 ≠ v}
    let toGood : {w : {w : List A // w.length = m} // w.1 ∈ L} → (Fin q → GoodBlock) × Rem rem :=
      fun w =>
        (fun i => ⟨(toFun w.1).1 i, hno_v w.1 w.2 i⟩, (toFun w.1).2)
    have hinj_good : Function.Injective toGood := by
      intro w₁ w₂ h
      have h1 : (fun i => (toFun w₁.1).1 i) = (fun i => (toFun w₂.1).1 i) := by
        funext i
        exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) i)
      have h2 : (toFun w₁.1).2 = (toFun w₂.1).2 := by
        change (toGood w₁).2 = (toGood w₂).2
        rw [h]
      exact Subtype.ext (hinj (Prod.ext h1 h2))
    let S_L : Finset {w : List A // w.length = m} := Finset.univ.filter (fun w => w.1 ∈ L)
    have hmass_sum : langMassLen L m = (S_L.card : ℝ≥0∞) * s⁻¹ ^ m := by
      rw [langMassLen, tsum_fintype, ← Finset.sum_filter]
      have hconst : ∀ w ∈ S_L, wordMass w.1 = s⁻¹ ^ m := by
        intro w _
        simp [wordMass, s, s_nat, w.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : S_L.card ≤ (s_nat ^ ℓ - 1) ^ q * s_nat ^ rem := by
      have heq_sub : S_L.card = Fintype.card {w : {w : List A // w.length = m} // w.1 ∈ L} := by
        rw [← Fintype.card_coe S_L]
        refine Fintype.card_congr
          { toFun := fun w => ⟨w.1, (Finset.mem_filter.mp w.2).2⟩
            invFun := fun w => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq_sub]
      have hle_good := Fintype.card_le_of_injective toGood hinj_good
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hcard_len rem] at hle_good
      have hcard_good : Fintype.card GoodBlock = s_nat ^ ℓ - 1 := by
        let vBlock : Block := ⟨v, rfl⟩
        have hsplit := Fintype.card_subtype_compl (fun b : Block => b = vBlock)
        have h1 : Fintype.card {b : Block // ¬ b = vBlock} = Fintype.card GoodBlock := by
          refine Fintype.card_congr
            { toFun := fun b => ⟨b.1, fun h => b.2 (Subtype.ext h)⟩
              invFun := fun b => ⟨b.1, fun h => b.2 (congrArg Subtype.val h)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have h2 : Fintype.card {b : Block // b = vBlock} = 1 := Fintype.card_unique
        rw [h1, h2, hcard_len ℓ] at hsplit
        exact hsplit
      rwa [hcard_good] at hle_good
    have hcard_enn : (S_L.card : ℝ≥0∞) ≤ (((s_nat ^ ℓ - 1 : ℕ) : ℝ≥0∞) ^ q) * (s ^ rem) := by
      have h1 : (S_L.card : ℝ≥0∞) ≤ (((s_nat ^ ℓ - 1) ^ q * s_nat ^ rem : ℕ) : ℝ≥0∞) := by
        exact_mod_cast hcard_le
      simpa [Nat.cast_mul, Nat.cast_pow, s] using h1
    have hs_pow_pos : 0 < s_nat ^ ℓ := Nat.pow_pos hs_nat_pos
    have hsub_cast : ((s_nat ^ ℓ - 1 : ℕ) : ℝ≥0∞) = s ^ ℓ - 1 := by
      have hle1 : (1 : ℕ) ≤ s_nat ^ ℓ := hs_pow_pos
      have hsub_nat : ((s_nat ^ ℓ - 1 : ℕ) : ℝ≥0∞) + 1 = (s_nat ^ ℓ : ℝ≥0∞) := by
        exact_mod_cast Nat.sub_add_cancel hle1
      have h1_ne_top : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
      calc
        ((s_nat ^ ℓ - 1 : ℕ) : ℝ≥0∞) = ((s_nat ^ ℓ - 1 : ℕ) : ℝ≥0∞) + 1 - 1 :=
          (ENNReal.add_sub_cancel_right h1_ne_top).symm
        _ = (s_nat ^ ℓ : ℝ≥0∞) - 1 := by rw [hsub_nat]
        _ = s ^ ℓ - 1 := by simp [s]
    have hpow_ne0 : s ^ ℓ ≠ 0 := pow_ne_zero ℓ hs_pos.ne'
    have hpow_ne_top : s ^ ℓ ≠ ⊤ := ENNReal.pow_ne_top hs_ne_top
    have hrem_ne0 : s ^ rem ≠ 0 := pow_ne_zero rem hs_pos.ne'
    have hrem_ne_top : s ^ rem ≠ ⊤ := ENNReal.pow_ne_top hs_ne_top
    have hgood_eq : (s ^ ℓ - 1) * (s⁻¹ ^ ℓ) = 1 - wordMass v := by
      have h1 : (s ^ ℓ - 1) * (s ^ ℓ)⁻¹ = 1 - (s ^ ℓ)⁻¹ := by
        rw [ENNReal.sub_mul (fun _ _ => ENNReal.inv_ne_top.mpr hpow_ne0),
          ENNReal.mul_inv_cancel hpow_ne0 hpow_ne_top, one_mul]
      simpa [wordMass, s, s_nat, ℓ, ENNReal.inv_pow] using h1
    rw [hmass_sum]
    calc
      (S_L.card : ℝ≥0∞) * s⁻¹ ^ m
          ≤ (((s_nat ^ ℓ - 1 : ℕ) : ℝ≥0∞) ^ q * s ^ rem) * s⁻¹ ^ m :=
        mul_le_mul_of_nonneg_right hcard_enn (by simp)
      _ = ((s ^ ℓ - 1) ^ q * s ^ rem) * ((s⁻¹ ^ ℓ) ^ q * s⁻¹ ^ rem) := by
        rw [hsub_cast, hm, pow_add, pow_mul']
      _ = ((s ^ ℓ - 1) * s⁻¹ ^ ℓ) ^ q * (s ^ rem * s⁻¹ ^ rem) := by
        rw [mul_pow]
        ring
      _ = (1 - wordMass v) ^ q * 1 := by
        rw [hgood_eq, ← ENNReal.inv_pow, ENNReal.mul_inv_cancel hrem_ne0 hrem_ne_top]
      _ = (1 - wordMass v) ^ q := mul_one _
  rw [HasFiniteMass, langMass_eq_tsum_len]
  let e : (ℕ × Fin ℓ) ≃ ℕ :=
    { toFun := fun p => p.1 * ℓ + p.2.1
      invFun := fun m => (m / ℓ, ⟨m % ℓ, Nat.mod_lt m hℓ⟩)
      left_inv := fun ⟨q, r⟩ => by
        ext
        · dsimp
          rw [mul_comm q ℓ, Nat.mul_add_div hℓ, Nat.div_eq_of_lt r.2, add_zero]
        · dsimp
          rw [mul_comm q ℓ, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      right_inv := fun m => by
        dsimp
        rw [mul_comm (m / ℓ) ℓ, Nat.div_add_mod] }
  rw [← e.tsum_eq (fun m => langMassLen L m), ENNReal.tsum_prod']
  have hle_sum : (∑' q : ℕ, ∑' r : Fin ℓ, langMassLen L (e (q, r))) ≤
      ∑' q : ℕ, (ℓ : ℝ≥0∞) * (1 - wordMass v) ^ q := by
    refine ENNReal.tsum_le_tsum fun q => ?_
    rw [tsum_fintype]
    calc
      ∑ r : Fin ℓ, langMassLen L (q * ℓ + r.1)
          ≤ ∑ _r : Fin ℓ, (1 - wordMass v) ^ q :=
        Finset.sum_le_sum fun r _ => hblock_mass q r.1 (q * ℓ + r.1) rfl
      _ = (ℓ : ℝ≥0∞) * (1 - wordMass v) ^ q := by simp
  refine lt_of_le_of_lt hle_sum ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  apply ENNReal.mul_lt_top (ENNReal.natCast_lt_top ℓ)
  rw [ENNReal.inv_lt_top, tsub_pos_iff_lt]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (wordMass_pos v).ne'

/-- **Lemma 3 (Part 2)**: A regular language of finite uniform Bernoulli mass is nondense (thin). -/
theorem isThin_of_isRegular_hasFiniteMass [Fintype A] [Nonempty A]
    {L : Set (List A)} (hreg : Language.IsRegular L) (hmass : HasFiniteMass L) :
    IsThin L := by
  classical
  by_contra hnot_thin
  rcases hreg with ⟨σ, hfin, M, rfl⟩
  have hbound_path : ∀ s t : σ, (∃ w : List A, M.evalFrom s w = t) →
      ∃ w : List A, w.length ≤ Fintype.card σ ∧ M.evalFrom s w = t := by
    intro s t ⟨w, hw⟩
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      subst hn
      by_cases hle : w.length ≤ Fintype.card σ
      · exact ⟨w, hle, hw⟩
      · have hgt : Fintype.card σ < w.length + 1 := by omega
        let f : Fin (w.length + 1) → σ := fun i => M.evalFrom s (w.take i.1)
        have hnot_inj : ¬ Function.Injective f := by
          intro hinj
          have hcard := Fintype.card_le_of_injective f hinj
          rw [Fintype.card_fin] at hcard
          omega
        obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hnot_inj
        wlog hlt : i < j generalizing i j
        · exact this j i hij.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
        let w' : List A := w.take i.1 ++ w.drop j.1
        have hw'_len : w'.length < w.length := by
          simp only [w', List.length_append, List.length_take, List.length_drop]
          have hi_lt : i.1 < j.1 := hlt
          have hj_le : j.1 ≤ w.length := by omega
          omega
        have hw'_eval : M.evalFrom s w' = t := by
          have hj_take : M.evalFrom s (w.take j.1) = M.evalFrom s (w.take i.1) := hij.symm
          have hsplit : w.take j.1 ++ w.drop j.1 = w := List.take_append_drop j.1 w
          calc
            M.evalFrom s w' = M.evalFrom (M.evalFrom s (w.take i.1)) (w.drop j.1) :=
              DFA.evalFrom_of_append M s (w.take i.1) (w.drop j.1)
            _ = M.evalFrom (M.evalFrom s (w.take j.1)) (w.drop j.1) := by rw [hj_take]
            _ = M.evalFrom s (w.take j.1 ++ w.drop j.1) :=
              (DFA.evalFrom_of_append M s (w.take j.1) (w.drop j.1)).symm
            _ = M.evalFrom s w := by rw [hsplit]
            _ = t := hw
        exact ih w'.length hw'_len w' hw'_eval rfl
  let K : ℕ := Fintype.card σ
  let Reach (s : σ) : Prop := ∃ u : List A, M.eval u = s
  let CoReach (s : σ) : Prop := ∃ v : List A, M.evalFrom s v ∈ M.accept
  have hpre : ∀ s : σ, Reach s → ∃ p : List A, p.length ≤ K ∧ M.eval p = s := by
    intro s ⟨u, hu⟩
    exact hbound_path M.start s ⟨u, hu⟩
  have hpost : ∀ s : σ, CoReach s → ∃ q : List A, q.length ≤ K ∧ M.evalFrom s q ∈ M.accept := by
    intro s ⟨v, hv⟩
    obtain ⟨q, hq_len, hq_eq⟩ := hbound_path s (M.evalFrom s v) ⟨v, rfl⟩
    exact ⟨q, hq_len, hq_eq ▸ hv⟩
  let pre : σ → List A := fun s => if h : Reach s then Classical.choose (hpre s h) else []
  let post : σ → List A := fun s => if h : CoReach s then Classical.choose (hpost s h) else []
  have hpre_spec : ∀ s : σ, Reach s → (pre s).length ≤ K ∧ M.eval (pre s) = s := by
    intro s h
    simpa [pre, h] using Classical.choose_spec (hpre s h)
  have hpost_spec : ∀ s : σ, CoReach s → (post s).length ≤ K ∧ M.evalFrom s (post s) ∈ M.accept := by
    intro s h
    simpa [post, h] using Classical.choose_spec (hpost s h)
  have hwrap : ∀ w : List A, w ≠ [] → ∃ s : σ,
      (pre s ++ w ++ post (M.evalFrom s w)) ∈ (M.accepts : Set (List A)) ∧
        (pre s).length ≤ K ∧ (post (M.evalFrom s w)).length ≤ K := by
    intro w hw_ne
    have hex : ∃ z ∈ (M.accepts : Set (List A)), IsFactor w z := by
      by_contra hno
      push Not at hno
      exact hnot_thin ⟨w, hw_ne, hno⟩
    rcases hex with ⟨z, hz, p, q, rfl⟩
    have hz_acc : M.eval (p ++ w ++ q) ∈ M.accept := hz
    let s := M.eval p
    have hs_reach : Reach s := ⟨p, rfl⟩
    have hsw_coreach : CoReach (M.evalFrom s w) := by
      refine ⟨q, ?_⟩
      simpa [s, DFA.eval, DFA.evalFrom_of_append, List.append_assoc] using hz_acc
    refine ⟨s, ?_, (hpre_spec s hs_reach).1, (hpost_spec _ hsw_coreach).1⟩
    change M.eval (pre s ++ w ++ post (M.evalFrom s w)) ∈ M.accept
    rw [DFA.eval, List.append_assoc, DFA.evalFrom_of_append]
    change M.evalFrom (M.eval (pre s)) (w ++ post (M.evalFrom s w)) ∈ M.accept
    rw [(hpre_spec s hs_reach).2, DFA.evalFrom_of_append]
    exact (hpost_spec _ hsw_coreach).2
  let s_nat : ℕ := Fintype.card A
  have hs_nat_pos : 0 < s_nat := Fintype.card_pos (α := A)
  let s : ℝ≥0∞ := (s_nat : ℝ≥0∞)
  have hs_pos : (0 : ℝ≥0∞) < s := Nat.cast_pos.mpr hs_nat_pos
  have hs_ne_top : s ≠ ⊤ := ENNReal.natCast_ne_top _
  let hfin_len : ∀ k : ℕ, Fintype {w : List A // w.length = k} := fun k =>
    Fintype.ofEquiv (Fin k → A)
      { toFun := fun f => ⟨List.ofFn f, List.length_ofFn⟩
        invFun := fun w i => w.1[i.1]'(by rw [w.2]; exact i.2)
        left_inv := fun f => by ext i; simp
        right_inv := fun ⟨w, hw⟩ => by ext1; subst hw; simp }
  have hcard_len : ∀ k : ℕ, @Fintype.card {w : List A // w.length = k} (hfin_len k) = s_nat ^ k := by
    intro k
    let _ : Fintype {w : List A // w.length = k} := hfin_len k
    let e : {w : List A // w.length = k} ≃ (Fin k → A) :=
      { toFun := fun w i => w.1[i.1]'(by rw [w.2]; exact i.2)
        invFun := fun f => ⟨List.ofFn f, List.length_ofFn⟩
        left_inv := fun ⟨w, hw⟩ => by ext1; subst hw; simp
        right_inv := fun f => by ext i; simp }
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have hinterval_lb : ∀ m : ℕ, 0 < m →
      s⁻¹ ^ (2 * K) ≤ (K : ℝ≥0∞) *
        ∑ j ∈ Finset.Icc m (m + 2 * K), langMassLen (M.accepts : Set (List A)) j := by
    intro m hm_pos
    let _ : Fintype {w : List A // w.length = m} := hfin_len m
    let _ : ∀ j : Finset.Icc m (m + 2 * K), Fintype {z : List A // z.length = j.1} :=
      fun j => hfin_len j.1
    let SubT := Σ j : Finset.Icc m (m + 2 * K), {z : {z : List A // z.length = j.1} // z.1 ∈ M.accepts}
    let _ : Fintype SubT := inferInstance
    let sw : {w : List A // w.length = m} → σ := fun w =>
      Classical.choose (hwrap w.1 (List.ne_nil_of_length_pos (by omega : 0 < w.1.length)))
    let zw : {w : List A // w.length = m} → List A := fun w =>
      pre (sw w) ++ w.1 ++ post (M.evalFrom (sw w) w.1)
    have hzw_spec : ∀ w : {w : List A // w.length = m},
        zw w ∈ (M.accepts : Set (List A)) ∧
          (pre (sw w)).length ≤ K ∧ (post (M.evalFrom (sw w) w.1)).length ≤ K := fun w =>
      Classical.choose_spec (hwrap w.1 (List.ne_nil_of_length_pos (by omega : 0 < w.1.length)))
    have hzw_len : ∀ w : {w : List A // w.length = m},
        m ≤ (zw w).length ∧ (zw w).length ≤ m + 2 * K := by
      intro w
      have h1 := (hzw_spec w).2.1
      have h2 := (hzw_spec w).2.2
      have hlen : (zw w).length = (pre (sw w)).length + m + (post (M.evalFrom (sw w) w.1)).length := by
        simp [zw, List.length_append, w.2]
        omega
      omega
    let φ : {w : List A // w.length = m} → σ × SubT := fun w =>
      (sw w, ⟨⟨(zw w).length, Finset.mem_Icc.mpr (hzw_len w)⟩, ⟨⟨zw w, rfl⟩, (hzw_spec w).1⟩⟩)
    have hφ_inj : Function.Injective φ := by
      intro w₁ w₂ heq
      have hs_eq : sw w₁ = sw w₂ := congrArg Prod.fst heq
      have hz_eq : zw w₁ = zw w₂ := by
        have h2 := congrArg (fun p : σ × SubT => p.2.2.1.1) heq
        exact h2
      have hrec : ∀ w : {w : List A // w.length = m},
          ((zw w).drop (pre (sw w)).length).take m = w.1 := by
        intro w
        dsimp [zw]
        rw [List.append_assoc, List.drop_left' rfl, List.take_left' w.2]
      ext1
      calc
        w₁.1 = ((zw w₁).drop (pre (sw w₁)).length).take m := (hrec w₁).symm
        _ = ((zw w₂).drop (pre (sw w₂)).length).take m := by rw [hz_eq, hs_eq]
        _ = w₂.1 := hrec w₂
    let cardLen : ℕ → ℕ := fun j =>
      let _ : Fintype {z : List A // z.length = j} := hfin_len j
      (Finset.univ.filter (fun z : {z : List A // z.length = j} => z.1 ∈ M.accepts)).card
    have hcard_le : s_nat ^ m ≤ K * ∑ j ∈ Finset.Icc m (m + 2 * K), cardLen j := by
      have h1 := Fintype.card_le_of_injective φ hφ_inj
      rw [hcard_len m, Fintype.card_prod] at h1
      have hcard_subT : Fintype.card SubT = ∑ j ∈ Finset.Icc m (m + 2 * K), cardLen j := by
        rw [Fintype.card_sigma]
        have hcongr : ∀ j : Finset.Icc m (m + 2 * K),
            Fintype.card {z : {z : List A // z.length = j.1} // z.1 ∈ M.accepts} = cardLen j.1 := by
          intro j
          dsimp [cardLen]
          let _ : Fintype {z : List A // z.length = j.1} := hfin_len j.1
          rw [Fintype.card_subtype]
        simp_rw [hcongr]
        exact Finset.sum_coe_sort (Finset.Icc m (m + 2 * K)) cardLen
      rwa [hcard_subT] at h1
    have hcard_enn : (s ^ m : ℝ≥0∞) ≤ (K : ℝ≥0∞) *
        ∑ j ∈ Finset.Icc m (m + 2 * K), (cardLen j : ℝ≥0∞) := by
      have h1 : (s_nat ^ m : ℝ≥0∞) ≤ ((K * ∑ j ∈ Finset.Icc m (m + 2 * K), cardLen j : ℕ) : ℝ≥0∞) := by
        exact_mod_cast hcard_le
      simpa [s, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum] using h1
    have hmass_j : ∀ j ∈ Finset.Icc m (m + 2 * K),
        (cardLen j : ℝ≥0∞) * s⁻¹ ^ (m + 2 * K) ≤ langMassLen (M.accepts : Set (List A)) j := by
      intro j hj
      have hj_le : j ≤ m + 2 * K := (Finset.mem_Icc.mp hj).2
      let _ : Fintype {z : List A // z.length = j} := hfin_len j
      let S_j : Finset {z : List A // z.length = j} :=
        Finset.univ.filter (fun z => z.1 ∈ M.accepts)
      have hlen_eq : langMassLen (M.accepts : Set (List A)) j = (S_j.card : ℝ≥0∞) * s⁻¹ ^ j := by
        change (∑' z : {z : List A // z.length = j},
          if z.1 ∈ (M.accepts : Set (List A)) then wordMass z.1 else 0) = (S_j.card : ℝ≥0∞) * s⁻¹ ^ j
        rw [tsum_fintype, ← Finset.sum_filter]
        have hconst : ∀ z ∈ Finset.univ.filter
            (fun z : {z : List A // z.length = j} => z.1 ∈ (M.accepts : Set (List A))),
            wordMass z.1 = s⁻¹ ^ j := by
          intro z _
          simp [wordMass, s, s_nat, z.2]
        have hsub : Finset.univ.filter
            (fun z : {z : List A // z.length = j} => z.1 ∈ (M.accepts : Set (List A))) = S_j := rfl
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hsub, nsmul_eq_mul]
      rw [hlen_eq]
      change (S_j.card : ℝ≥0∞) * s⁻¹ ^ (m + 2 * K) ≤ (S_j.card : ℝ≥0∞) * s⁻¹ ^ j
      have hpow_le : s⁻¹ ^ (m + 2 * K) ≤ s⁻¹ ^ j := by
        have hinv_le : s⁻¹ ≤ 1 := by
          have hs1 : (1 : ℝ≥0∞) ≤ s := Nat.one_le_cast.mpr hs_nat_pos
          exact ENNReal.inv_le_one.mpr hs1
        exact pow_le_pow_of_le_one (by simp) hinv_le hj_le
      exact mul_le_mul_of_nonneg_left hpow_le (by simp)
    have hm_ne0 : s ^ m ≠ 0 := pow_ne_zero m hs_pos.ne'
    have hm_ne_top : s ^ m ≠ ⊤ := ENNReal.pow_ne_top hs_ne_top
    calc
      s⁻¹ ^ (2 * K) = (s ^ m * (s ^ m)⁻¹) * s⁻¹ ^ (2 * K) := by
        rw [ENNReal.mul_inv_cancel hm_ne0 hm_ne_top, one_mul]
      _ = s ^ m * (s⁻¹ ^ m * s⁻¹ ^ (2 * K)) := by
        rw [ENNReal.inv_pow, mul_assoc]
      _ = s ^ m * s⁻¹ ^ (m + 2 * K) := by
        rw [pow_add]
      _ ≤ ((K : ℝ≥0∞) * ∑ j ∈ Finset.Icc m (m + 2 * K), (cardLen j : ℝ≥0∞)) * s⁻¹ ^ (m + 2 * K) :=
        mul_le_mul_of_nonneg_right hcard_enn (by simp)
      _ = (K : ℝ≥0∞) * ∑ j ∈ Finset.Icc m (m + 2 * K), (cardLen j : ℝ≥0∞) * s⁻¹ ^ (m + 2 * K) := by
        rw [mul_assoc, Finset.sum_mul]
      _ ≤ (K : ℝ≥0∞) * ∑ j ∈ Finset.Icc m (m + 2 * K), langMassLen (M.accepts : Set (List A)) j := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum hmass_j) (by simp)
  let B : ℕ := 2 * K + 1
  have hB_pos : 0 < B := by omega
  have hblock_sum : ∀ n : ℕ,
      s⁻¹ ^ (2 * K) ≤ (K : ℝ≥0∞) *
        ∑ j ∈ Finset.range B, langMassLen (M.accepts : Set (List A)) (n * B + 1 + j) := by
    intro n
    have hlb := hinterval_lb (n * B + 1) (by omega)
    have hIcc : Finset.Icc (n * B + 1) (n * B + 1 + 2 * K) =
        Finset.image (fun j => n * B + 1 + j) (Finset.range B) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨j - (n * B + 1), by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)] at hlb
    exact hlb
  have hpartial_lb : ∀ N : ℕ,
      (N : ℝ≥0∞) * s⁻¹ ^ (2 * K) ≤ (K : ℝ≥0∞) *
        ∑ j ∈ Finset.range (N * B + 1), langMassLen (M.accepts : Set (List A)) j := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hsucc_mul : (N + 1) * B = N * B + B := Nat.succ_mul N B
      have hsplit : Finset.range ((N + 1) * B + 1) =
          Finset.range (N * B + 1) ∪ Finset.image (fun j => N * B + 1 + j) (Finset.range B) := by
        rw [hsucc_mul]
        ext j
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
        constructor
        · intro hj
          by_cases hjN : j < N * B + 1
          · left; exact hjN
          · right; exact ⟨j - (N * B + 1), by omega, by omega⟩
        · rintro (hj | ⟨k, hk, rfl⟩) <;> omega
      have hdisj : Disjoint (Finset.range (N * B + 1))
          (Finset.image (fun j => N * B + 1 + j) (Finset.range B)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_range] at hj1
        simp only [Finset.mem_image, Finset.mem_range] at hj2
        rcases hj2 with ⟨k, _, rfl⟩
        omega
      have hsum_split : (∑ j ∈ Finset.range ((N + 1) * B + 1), langMassLen (M.accepts : Set (List A)) j) =
          (∑ j ∈ Finset.range (N * B + 1), langMassLen (M.accepts : Set (List A)) j) +
            ∑ j ∈ Finset.range B, langMassLen (M.accepts : Set (List A)) (N * B + 1 + j) := by
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => by omega)]
      rw [Nat.cast_succ, add_mul, one_mul, hsum_split, mul_add]
      exact add_le_add ih (hblock_sum N)
  have hfin_mass : (K : ℝ≥0∞) * langMass (M.accepts : Set (List A)) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.natCast_lt_top K) hmass
  have hbound_all : ∀ N : ℕ,
      (N : ℝ≥0∞) * s⁻¹ ^ (2 * K) ≤ (K : ℝ≥0∞) * langMass (M.accepts : Set (List A)) := by
    intro N
    refine (hpartial_lb N).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by simp)
    rw [langMass_eq_tsum_len (M.accepts : Set (List A)), ENNReal.tsum_eq_iSup_nat]
    exact le_iSup (fun n => ∑ a ∈ Finset.range n, langMassLen (M.accepts : Set (List A)) a) (N * B + 1)
  have hc_pos : (0 : ℝ≥0∞) < s⁻¹ ^ (2 * K) :=
    ENNReal.pow_pos (ENNReal.inv_pos.mpr hs_ne_top) (2 * K)
  have hc_ne_top : s⁻¹ ^ (2 * K) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hs_pos.ne')
  have hdiv_ne_top : (((K : ℝ≥0∞) * langMass (M.accepts : Set (List A))) / (s⁻¹ ^ (2 * K))) ≠ ⊤ :=
    (ENNReal.div_lt_top hfin_mass.ne hc_pos.ne').ne
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hdiv_ne_top
  have hN_mul : (K : ℝ≥0∞) * langMass (M.accepts : Set (List A)) < (N : ℝ≥0∞) * s⁻¹ ^ (2 * K) :=
    (ENNReal.div_lt_iff (Or.inl hc_pos.ne') (Or.inl hc_ne_top)).mp hN
  exact not_lt_of_ge (hbound_all N) hN_mul

/-- Corollary of Lemma 3 and Kraft–McMillan: every regular code is thin. -/
theorem isThin_of_isCode_isRegular [Fintype A] [Nonempty A]
    {C : Set (List A)} (hC : IsCode C) (hreg : Language.IsRegular C) :
    IsThin C := by
  apply isThin_of_isRegular_hasFiniteMass hreg
  have hle : langMass C ≤ 1 := kraft_mcmillan hC
  exact lt_of_le_of_lt hle ENNReal.one_lt_top

/-- Corollary: for any regular code `C`, its suffix language `Suff C` is also thin and regular. -/
theorem isThin_suff_of_isCode_isRegular [Fintype A] [Nonempty A]
    {C : Set (List A)} (hC : IsCode C) (hreg : Language.IsRegular C) :
    IsThin (Suff C) ∧ Language.IsRegular (Suff C) :=
  ⟨isThin_suff_of_isThin (isThin_of_isCode_isRegular hC hreg), isRegular_suff_of_isRegular hreg⟩

end Lemma3

end BoundedCodeFactors
