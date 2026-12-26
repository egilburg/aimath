module

public import SyntacticGroupPreimageRanks.DecoderBasics
public import SyntacticGroupPreimageRanks.FreeGroupGraph
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace SyntacticGroupPreimageRanks

local instance : Fact (1 < 7) := ⟨by decide⟩

/-! ## Section 2: The five-word binary bifix counterexample -/

lemma fiveWordCode_card : fiveWordCode.card = 5 := by decide

lemma fiveWordCode_isBifix : IsBifixCode (fiveWordCode : Set (List (Fin 2))) := by
  have hp : IsPrefixCode (fiveWordCode : Set (List (Fin 2))) := by
    refine ⟨?_, ?_⟩
    · intro w hw; simp only [Finset.mem_coe] at hw
      fin_cases hw <;> simp
    · intro u hu v hv hpref
      simp only [Finset.mem_coe] at hu hv
      have h : ∀ u ∈ fiveWordCode, ∀ v ∈ fiveWordCode, u <+: v → u = v := by
        intro u hu v hv ⟨t, ht⟩
        fin_cases hu <;> fin_cases hv <;> simp_all
      exact h u hu v hv hpref
  have hs : IsSuffixCode (fiveWordCode : Set (List (Fin 2))) := by
    refine ⟨hp.1, ?_⟩
    have h : ∀ u ∈ fiveWordCode, ∀ v ∈ fiveWordCode, u <:+ v → u = v := by
      intro u hu v hv ⟨t, ht⟩
      have hrev : v.reverse = u.reverse ++ t.reverse := by
        rw [← ht, List.reverse_append]
      fin_cases hu <;> fin_cases hv <;> simp_all
    exact fun u hu v hv hsuf => h u hu v hv hsuf
  exact ⟨hp, hs⟩

lemma fiveWordStep_zero (q : ZMod 7) : fiveWordStep q 0 = some (q + 1) := rfl

lemma fiveWordDecoder_isTrimMinimal :
    IsTrimMinimalFor fiveWordDecoder (fiveWordCode : Set (List (Fin 2))) := by
  have hrep_a : ∀ (p : ZMod 7) (k : ℕ),
      evalWord fiveWordDecoder p (List.replicate k 0) = some (p + k) := by
    intro p k
    induction k generalizing p with
    | zero => simp [evalWord, evalOpt]
    | succ k ih =>
      rw [List.replicate_succ]
      change evalOpt fiveWordStep (some (p + 1)) (List.replicate k 0) = some (p + (k + 1 : ℕ))
      rw [show evalOpt fiveWordStep (some (p + 1)) (List.replicate k 0) =
        evalWord fiveWordDecoder (p + 1) (List.replicate k 0) from rfl, ih (p + 1)]
      congr 1; push_cast; ring
  have hacc : ∀ q : ZMod 7, ∃ u : List (Fin 2), evalWord fiveWordDecoder 0 u = some q := by
    intro q
    refine ⟨List.replicate q.val 0, ?_⟩
    simpa [ZMod.natCast_zmod_val] using hrep_a 0 q.val
  have hcoacc : ∀ q : ZMod 7, ∃ v : List (Fin 2), acceptsFrom fiveWordDecoder q v := by
    intro q
    refine ⟨List.replicate (7 - q.val) 0, 0, ?_, rfl⟩
    rw [hrep_a]
    congr 1
    have hq : q.val < 7 := ZMod.val_lt q
    rw [Nat.cast_sub hq.le, ZMod.natCast_zmod_val, ZMod.natCast_self]
    simp
  have hfirst_return : ∀ (w : List (Fin 2)), w ≠ [] →
      evalWord fiveWordDecoder 0 w = some 0 →
      (∀ u v, u ≠ [] → v ≠ [] → u ++ v = w → evalWord fiveWordDecoder 0 u ≠ some 0) →
      w ∈ fiveWordCode := by
    intro w hwne hret hfirst
    have hafter_b : ∀ (q : ZMod 7) (k : ℕ) (r : List (Fin 2)),
        4 ≤ q.val → q.val + k = 7 →
        evalWord fiveWordDecoder q r = some 0 →
        (∀ u v, u ≠ [] → v ≠ [] → u ++ v = r → evalWord fiveWordDecoder q u ≠ some 0) →
        r = List.replicate k 0 := by
      intro q k r
      induction r generalizing q k with
      | nil =>
        intro hq hsum hev _
        simp [evalWord, evalOpt] at hev
        subst hev; simp at hq
      | cons a as ih =>
        intro hq hsum hev hf
        fin_cases a
        · have hkpos : 1 ≤ k := by have := ZMod.val_lt q; omega
          have hq1 : (q + 1).val = if q.val = 6 then 0 else q.val + 1 := by
            fin_cases q <;> decide
          by_cases h6 : q.val = 6
          · have hk1 : k = 1 := by omega
            subst hk1
            have hnext : q + 1 = 0 := by fin_cases q <;> simp_all
            cases as with
            | nil => rfl
            | cons b bs =>
              have := hf [0] (b :: bs) (by simp) (by simp) rfl
              exact (this (by change some (q + 1) = some 0; rw [hnext])).elim
          · have hq1_val : (q + 1).val = q.val + 1 := by simp [hq1, h6]
            have hnext : evalWord fiveWordDecoder (q + 1) as = some 0 := hev
            have hf' : ∀ u v, u ≠ [] → v ≠ [] → u ++ v = as →
                evalWord fiveWordDecoder (q + 1) u ≠ some 0 := fun u v hu hv huv he =>
              hf (0 :: u) v (by simp) hv (by simp [huv]) he
            have := ih (q + 1) (k - 1) (by omega) (by omega) hnext hf'
            rw [this]
            change (0 : Fin 2) :: List.replicate (k - 1) 0 = List.replicate k 0
            rw [← List.replicate_succ, Nat.sub_add_cancel hkpos]
        · have hnone : fiveWordStep q 1 = none := by
            fin_cases q
            · exact absurd hq (by decide)
            · exact absurd hq (by decide)
            · exact absurd hq (by decide)
            · exact absurd hq (by decide)
            · decide
            · decide
            · decide
          change evalOpt fiveWordStep (fiveWordStep q 1) as = some 0 at hev
          rw [hnone, evalOpt_none] at hev
          exact nomatch hev
    have hfrom_3 : ∀ r : List (Fin 2), r ≠ [] →
        evalWord fiveWordDecoder 3 r = some 0 →
        (∀ u v, u ≠ [] → v ≠ [] → u ++ v = r → evalWord fiveWordDecoder 3 u ≠ some 0) →
        r = [1] ∨ r = [0, 0, 0, 0] := by
      intro r hr hev hf
      cases r with
      | nil => exact (hr rfl).elim
      | cons a as =>
        fin_cases a <;> dsimp only at hev hf ⊢
        · right
          have hnext : evalWord fiveWordDecoder 4 as = some 0 := hev
          have hf' : ∀ u v, u ≠ [] → v ≠ [] → u ++ v = as →
              evalWord fiveWordDecoder 4 u ≠ some 0 := fun u v hu hv huv he =>
            hf (0 :: u) v (by simp) hv (by simp [huv]) he
          rw [hafter_b 4 3 as (by decide) (by decide) hnext hf']; rfl
        · left
          have hs : fiveWordStep 3 1 = some 0 := by decide
          cases as with
          | nil => rfl
          | cons b bs =>
            exact (hf [1] (b :: bs) (by simp) (by simp) rfl (by
              change fiveWordStep 3 1 = some 0; exact hs)).elim
    have hfrom_2 : ∀ r : List (Fin 2), r ≠ [] →
        evalWord fiveWordDecoder 2 r = some 0 →
        (∀ u v, u ≠ [] → v ≠ [] → u ++ v = r → evalWord fiveWordDecoder 2 u ≠ some 0) →
        r = [1, 0, 0] ∨ r = [0, 1] ∨ r = [0, 0, 0, 0, 0] := by
      intro r hr hev hf
      cases r with
      | nil => exact (hr rfl).elim
      | cons a as =>
        fin_cases a <;> dsimp only at hev hf ⊢
        · have hnext : evalWord fiveWordDecoder 3 as = some 0 := hev
          have has_ne : as ≠ [] := fun hn => by
            subst hn; change some (3 : ZMod 7) = some 0 at hnext; exact absurd hnext (by decide)
          have hf' : ∀ u v, u ≠ [] → v ≠ [] → u ++ v = as →
              evalWord fiveWordDecoder 3 u ≠ some 0 := fun u v hu hv huv he =>
            hf (0 :: u) v (by simp) hv (by simp [huv]) he
          rcases hfrom_3 as has_ne hnext hf' with h | h
          · right; left; rw [h]; rfl
          · right; right; rw [h]; rfl
        · left
          have hs : fiveWordStep 2 1 = some 5 := by decide
          change evalOpt fiveWordStep (fiveWordStep 2 1) as = some 0 at hev
          rw [hs] at hev
          have hf' : ∀ u v, u ≠ [] → v ≠ [] → u ++ v = as →
              evalWord fiveWordDecoder 5 u ≠ some 0 := fun u v hu hv huv he =>
            hf (1 :: u) v (by simp) hv (by simp [huv]) (by
              change evalOpt fiveWordStep (fiveWordStep 2 1) u = some 0; rw [hs]; exact he)
          rw [hafter_b 5 2 as (by decide) (by decide) hev hf']; rfl
    have hfrom_1 : ∀ r : List (Fin 2), r ≠ [] →
        evalWord fiveWordDecoder 1 r = some 0 →
        (∀ u v, u ≠ [] → v ≠ [] → u ++ v = r → evalWord fiveWordDecoder 1 u ≠ some 0) →
        r = [1, 0] ∨ r = [0, 1, 0, 0] ∨ r = [0, 0, 1] ∨ r = [0, 0, 0, 0, 0, 0] := by
      intro r hr hev hf
      cases r with
      | nil => exact (hr rfl).elim
      | cons a as =>
        fin_cases a <;> dsimp only at hev hf ⊢
        · have hnext : evalWord fiveWordDecoder 2 as = some 0 := hev
          have has_ne : as ≠ [] := fun hn => by
            subst hn; change some (2 : ZMod 7) = some 0 at hnext; exact absurd hnext (by decide)
          have hf' : ∀ u v, u ≠ [] → v ≠ [] → u ++ v = as →
              evalWord fiveWordDecoder 2 u ≠ some 0 := fun u v hu hv huv he =>
            hf (0 :: u) v (by simp) hv (by simp [huv]) he
          rcases hfrom_2 as has_ne hnext hf' with h | h | h
          · right; left; rw [h]; rfl
          · right; right; left; rw [h]; rfl
          · right; right; right; rw [h]; rfl
        · left
          have hs : fiveWordStep 1 1 = some 6 := by decide
          change evalOpt fiveWordStep (fiveWordStep 1 1) as = some 0 at hev
          rw [hs] at hev
          have hf' : ∀ u v, u ≠ [] → v ≠ [] → u ++ v = as →
              evalWord fiveWordDecoder 6 u ≠ some 0 := fun u v hu hv huv he =>
            hf (1 :: u) v (by simp) hv (by simp [huv]) (by
              change evalOpt fiveWordStep (fiveWordStep 1 1) u = some 0; rw [hs]; exact he)
          rw [hafter_b 6 1 as (by decide) (by decide) hev hf']; rfl
    cases w with
    | nil => exact (hwne rfl).elim
    | cons a as =>
      fin_cases a <;> dsimp only at hret hfirst ⊢
      · have hnext : evalWord fiveWordDecoder 1 as = some 0 := hret
        have hf' : ∀ u v, u ≠ [] → v ≠ [] → u ++ v = as →
            evalWord fiveWordDecoder 1 u ≠ some 0 := fun u v hu hv huv he =>
          hfirst (0 :: u) v (by simp) hv (by simp [huv]) he
        have has_ne : as ≠ [] := fun hnil => by
          subst hnil; simp [evalWord, evalOpt] at hnext
        rcases hfrom_1 as has_ne hnext hf' with h | h | h | h <;> (rw [h]; decide)
      · have hs : fiveWordStep 0 1 = some 4 := by decide
        have hnext : evalWord fiveWordDecoder 4 as = some 0 := by
          change evalOpt fiveWordStep (fiveWordStep 0 1) as = some 0 at hret
          rwa [hs] at hret
        have hf' : ∀ u v, u ≠ [] → v ≠ [] → u ++ v = as →
            evalWord fiveWordDecoder 4 u ≠ some 0 := fun u v hu hv huv he =>
          hfirst (1 :: u) v (by simp) hv (by simp [huv]) (by
            change evalOpt fiveWordStep (fiveWordStep 0 1) u = some 0; rw [hs]; exact he)
        have := hafter_b 4 3 as (by decide) (by decide) hnext hf'
        rw [this]; decide
  have hcode_ret : ∀ x ∈ fiveWordCode, evalWord fiveWordDecoder 0 x = some 0 := by
    intro x hx; fin_cases hx <;> decide
  have hrec : ∀ w : List (Fin 2),
      acceptsFrom fiveWordDecoder 0 w ↔ w ∈ starSet (fiveWordCode : Set (List (Fin 2))) := by
    intro w
    constructor
    · rintro ⟨qf, hqf, haccf⟩
      change qf = 0 at haccf; subst haccf
      induction hn : w.length using Nat.strongRecOn generalizing w with
      | _ n ih =>
        by_cases hw : w = []
        · subst hw; exact nil_mem_starSet _
        · -- Find shortest nonempty prefix returning to 0
          have hex : ∃ k : ℕ, 0 < k ∧ k ≤ w.length ∧
              evalWord fiveWordDecoder 0 (w.take k) = some 0 :=
            ⟨w.length, List.length_pos_of_ne_nil hw, le_rfl, by simpa using hqf⟩
          let k := Nat.find hex
          have hk := Nat.find_spec hex
          have hkmin : ∀ j < k, ¬ (0 < j ∧ j ≤ w.length ∧
              evalWord fiveWordDecoder 0 (w.take j) = some 0) :=
            fun j hj => Nat.find_min hex hj
          have hp_mem : w.take k ∈ fiveWordCode := by
            refine hfirst_return (w.take k) ?_ hk.2.2 ?_
            · intro hnil
              have hkl := congrArg List.length hnil
              rw [List.length_take, Nat.min_eq_left hk.2.1] at hkl
              have hkpos : 0 < k := hk.1
              simp only [List.length_nil] at hkl; omega
            · intro u v hu hv huv hev
              have hlen : u.length < k := by
                have := congrArg List.length huv
                rw [List.length_append, List.length_take, Nat.min_eq_left hk.2.1] at this
                have hvpos : 0 < v.length := List.length_pos_of_ne_nil hv
                omega
              have htake : w.take u.length = u := by
                have h1 : (w.take k).take u.length = u := by
                  rw [← huv, List.take_left]
                rwa [List.take_take, Nat.min_eq_left hlen.le] at h1
              exact hkmin u.length hlen ⟨List.length_pos_of_ne_nil hu, by omega, htake.symm ▸ hev⟩
          have hdrop_ret : evalWord fiveWordDecoder 0 (w.drop k) = some 0 := by
            rw [← List.take_append_drop k w, evalWord_append, hk.2.2, Option.bind_some] at hqf
            exact hqf
          have hdrop_star : w.drop k ∈ starSet (fiveWordCode : Set (List (Fin 2))) :=
            ih (w.drop k).length (by rw [List.length_drop]; omega) (w.drop k) hdrop_ret rfl
          rw [← List.take_append_drop k w]
          exact append_mem_starSet (mem_starSet_of_mem hp_mem) hdrop_star
    · rintro ⟨l, hl, rfl⟩
      refine ⟨0, ?_, rfl⟩
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [List.flatten_cons, evalWord_append, hcode_ret x (hl x (List.mem_cons_self ..)),
          Option.bind_some]
        exact ih (fun u hu => hl u (List.mem_cons_of_mem x hu))
  have hmin : ∀ p q : ZMod 7,
      (∀ v : List (Fin 2), acceptsFrom fiveWordDecoder p v ↔ acceptsFrom fiveWordDecoder q v) →
      p = q := by
    intro p q h
    have hv := h (List.replicate (7 - p.val) 0)
    have hp : acceptsFrom fiveWordDecoder p (List.replicate (7 - p.val) 0) :=
      ⟨0, by
        rw [hrep_a]; congr 1
        have hp' : p.val < 7 := ZMod.val_lt p
        rw [Nat.cast_sub hp'.le, ZMod.natCast_zmod_val, ZMod.natCast_self]; simp, rfl⟩
    obtain ⟨qf, hqf, haccf⟩ := hv.mp hp
    change qf = 0 at haccf; subst haccf
    rw [hrep_a] at hqf
    have heq : q + ((7 - p.val : ℕ) : ZMod 7) = 0 := Option.some.inj hqf
    have hp' : p.val < 7 := ZMod.val_lt p
    rw [Nat.cast_sub hp'.le, ZMod.natCast_zmod_val, ZMod.natCast_self] at heq
    have := congrArg (· + p) heq
    simpa [add_assoc] using this.symm
  exact ⟨hacc, hcoacc, hrec, hmin⟩

lemma fiveWord_e_eq :
    ∀ q : ZMod 7, syntaxMorph fiveWordDecoder fwZ q =
      match q.val with
      | 0 => some 0
      | 1 => some 1
      | 2 => some 2
      | _ => none := by
  intro q; fin_cases q <;> decide

lemma fiveWord_u_act :
    ∀ q : ZMod 7, syntaxMorph fiveWordDecoder fwU q =
      match q.val with
      | 0 => some 0
      | 1 => some 2
      | 2 => some 1
      | 3 => some 3
      | _ => none := by
  intro q; fin_cases q <;> decide

lemma fiveWord_v_act :
    ∀ q : ZMod 7, syntaxMorph fiveWordDecoder fwV q =
      match q.val with
      | 6 => some 6
      | 0 => some 1
      | 1 => some 0
      | 2 => some 2
      | _ => none := by
  intro q; fin_cases q <;> decide

lemma fiveWord_t_act :
    ∀ q : ZMod 7, syntaxMorph fiveWordDecoder fwT q = some q := by
  intro q; fin_cases q <;> decide

lemma fiveWord_isIdempotent :
    IsIdempotent fiveWordDecoder (syntaxMorph fiveWordDecoder fwZ) := by
  refine ⟨⟨fwZ, rfl⟩, ?_⟩
  funext q
  simp only [pMul, fiveWord_e_eq]
  fin_cases q <;> decide

lemma fiveWord_pIm :
    pIm (syntaxMorph fiveWordDecoder fwZ) = fiveWordImage := by
  ext q
  simp only [pIm, fiveWord_e_eq, fiveWordImage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp⟩
    fin_cases p <;> simp at hp
    · exact Or.inl (Option.some.inj hp).symm
    · exact Or.inr (Or.inl (Option.some.inj hp).symm)
    · exact Or.inr (Or.inr (Option.some.inj hp).symm)
    · exact nomatch hp
    · exact nomatch hp
    · exact nomatch hp
    · exact nomatch hp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩

lemma fiveWord_pIm_ncard : fiveWordImage.ncard = 3 := by
  have : fiveWordImage = ({0, 1, 2} : Finset (ZMod 7)) := by
    ext q; simp [fiveWordImage]
  rw [this, Set.ncard_coe_finset]
  decide

lemma fiveWord_maxSubgroup_eq_univ :
    maxSubgroupPermSet fiveWordDecoder (syntaxMorph fiveWordDecoder fwZ) = Set.univ := by
  have he := fiveWord_isIdempotent
  have hI := fiveWord_pIm
  have hfin : (pIm (syntaxMorph fiveWordDecoder fwZ)).Finite := by
    rw [hI]; exact Set.toFinite _
  obtain ⟨h1H, hlaws⟩ := maxSubgroupPermSet_group_laws he
  let H : Subgroup (Equiv.Perm (pIm (syntaxMorph fiveWordDecoder fwZ))) :=
    { carrier := maxSubgroupPermSet fiveWordDecoder (syntaxMorph fiveWordDecoder fwZ)
      one_mem' := h1H
      mul_mem' := fun ha hb => (hlaws _ _ ha hb).1
      inv_mem' := fun ha => (hlaws _ _ ha h1H).2 }
  have hmem_of_word : ∀ (w : List (Fin 2)) (σ : Equiv.Perm (pIm (syntaxMorph fiveWordDecoder fwZ))),
      (∀ q : pIm (syntaxMorph fiveWordDecoder fwZ), syntaxMorph fiveWordDecoder w q.1 = some (σ q).1) →
      σ ∈ H := fun w σ hact => by
    obtain ⟨hh, _⟩ := perm_word_mem_preimageSubgroup' he hfin (Set.mem_univ 1) (Set.mem_univ σ) hact
    exact ⟨pMul (pMul (syntaxMorph fiveWordDecoder fwZ) (syntaxMorph fiveWordDecoder w))
        (syntaxMorph fiveWordDecoder fwZ), hh, fun q => by
      simp [pMul, (pIm_eq_fix he.2 q.1).mpr q.2, hact q, (pIm_eq_fix he.2 (σ q).1).mpr (σ q).2]⟩
  -- Define `q0, q1, q2 : pIm e` and the two adjacent transpositions `τ01` (from `fwV`) and `τ12` (from `fwU`).
  let q0 : pIm (syntaxMorph fiveWordDecoder fwZ) := ⟨0, hI.symm ▸ Or.inl rfl⟩
  let q1 : pIm (syntaxMorph fiveWordDecoder fwZ) := ⟨1, hI.symm ▸ Or.inr (Or.inl rfl)⟩
  let q2 : pIm (syntaxMorph fiveWordDecoder fwZ) := ⟨2, hI.symm ▸ Or.inr (Or.inr rfl)⟩
  let τ01 : Equiv.Perm (pIm (syntaxMorph fiveWordDecoder fwZ)) := Equiv.swap q0 q1
  let τ12 : Equiv.Perm (pIm (syntaxMorph fiveWordDecoder fwZ)) := Equiv.swap q1 q2
  have hq01 : q0 ≠ q1 := fun h => by
    have := congrArg (fun x : pIm _ => x.1.val) h
    simp [q0, q1, ZMod.val_zero, ZMod.val_one] at this
  have hq02 : q0 ≠ q2 := fun h => by
    have := congrArg (fun x : pIm _ => x.1.val) h
    simp [q0, q2, ZMod.val_zero, show (2 : ZMod 7).val = 2 by decide] at this
  have hq12 : q1 ≠ q2 := fun h => by
    have := congrArg (fun x : pIm _ => x.1.val) h
    simp [q1, q2, ZMod.val_one, show (2 : ZMod 7).val = 2 by decide] at this
  have hτ01 : τ01 ∈ H := hmem_of_word fwV τ01 fun ⟨q, hq⟩ => by
    rw [hI] at hq
    rcases hq with rfl | rfl | rfl
    · change syntaxMorph fiveWordDecoder fwV 0 = some ((Equiv.swap q0 q1 q0).1)
      rw [Equiv.swap_apply_left, fiveWord_v_act]; rfl
    · change syntaxMorph fiveWordDecoder fwV 1 = some ((Equiv.swap q0 q1 q1).1)
      rw [Equiv.swap_apply_right, fiveWord_v_act]; rfl
    · have h20 : (⟨2, hI.symm ▸ Or.inr (Or.inr rfl)⟩ : pIm _) ≠ q0 := hq02.symm
      have h21 : (⟨2, hI.symm ▸ Or.inr (Or.inr rfl)⟩ : pIm _) ≠ q1 := hq12.symm
      change syntaxMorph fiveWordDecoder fwV 2 = some ((Equiv.swap q0 q1 q2).1)
      rw [Equiv.swap_apply_of_ne_of_ne hq02.symm hq12.symm, fiveWord_v_act]; rfl
  have hτ12 : τ12 ∈ H := hmem_of_word fwU τ12 fun ⟨q, hq⟩ => by
    rw [hI] at hq
    rcases hq with rfl | rfl | rfl
    · change syntaxMorph fiveWordDecoder fwU 0 = some ((Equiv.swap q1 q2 q0).1)
      rw [Equiv.swap_apply_of_ne_of_ne hq01 hq02, fiveWord_u_act]; rfl
    · change syntaxMorph fiveWordDecoder fwU 1 = some ((Equiv.swap q1 q2 q1).1)
      rw [Equiv.swap_apply_left, fiveWord_u_act]; rfl
    · change syntaxMorph fiveWordDecoder fwU 2 = some ((Equiv.swap q1 q2 q2).1)
      rw [Equiv.swap_apply_right, fiveWord_u_act]; rfl
  -- Every permutation of `{0, 1, 2}` is generated by `τ01` and `τ12`!
  have htop : H = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    have hcases : ∀ x : pIm (syntaxMorph fiveWordDecoder fwZ), x = q0 ∨ x = q1 ∨ x = q2 := by
      rintro ⟨x, hx⟩
      have hx' : x ∈ fiveWordImage := hI ▸ hx
      rcases hx' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hswap02 : Equiv.swap q0 q2 = τ01 * τ12 * τ01 := by
      ext x; rcases hcases x with rfl | rfl | rfl <;>
        simp [τ01, τ12, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hq01, hq02, hq12, hq01.symm, hq02.symm, hq12.symm]
    have h012 : ∀ a b : pIm (syntaxMorph fiveWordDecoder fwZ), a ≠ b →
        Equiv.swap a b ∈ H := by
      intro a b hab
      rcases hcases a with rfl | rfl | rfl <;> rcases hcases b with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact hτ01
      · rw [hswap02]; exact H.mul_mem (H.mul_mem hτ01 hτ12) hτ01
      · rw [Equiv.swap_comm]; exact hτ01
      · exact (hab rfl).elim
      · exact hτ12
      · rw [Equiv.swap_comm, hswap02]; exact H.mul_mem (H.mul_mem hτ01 hτ12) hτ01
      · rw [Equiv.swap_comm]; exact hτ12
      · exact (hab rfl).elim
    -- Enumerate all 6 elements of `S_3` via `(σ q0, σ q1, σ q2)`
    rcases hcases (σ q0) with h0 | h0 | h0 <;>
      rcases hcases (σ q1) with h1 | h1 | h1 <;>
      rcases hcases (σ q2) with h2 | h2 | h2
    all_goals first
      | exact absurd (σ.injective (h0.trans h1.symm)) hq01
      | exact absurd (σ.injective (h0.trans h2.symm)) hq02
      | exact absurd (σ.injective (h1.trans h2.symm)) hq12
      | (have heq : σ = 1 := by
           ext x; rcases hcases x with rfl | rfl | rfl <;> simp [h0, h1, h2]
         rw [heq]; exact H.one_mem)
      | (have heq : σ = Equiv.swap q1 q2 := by
           ext x; rcases hcases x with rfl | rfl | rfl <;>
             simp [h0, h1, h2, Equiv.swap_apply_of_ne_of_ne, hq01, hq02]
         rw [heq]; exact h012 q1 q2 hq12)
      | (have heq : σ = Equiv.swap q0 q1 := by
           ext x; rcases hcases x with rfl | rfl | rfl <;>
             simp [h0, h1, h2, Equiv.swap_apply_of_ne_of_ne, hq02.symm, hq12.symm]
         rw [heq]; exact h012 q0 q1 hq01)
      | (have heq : σ = Equiv.swap q0 q2 := by
           ext x; rcases hcases x with rfl | rfl | rfl <;>
             simp [h0, h1, h2, Equiv.swap_apply_of_ne_of_ne, hq12, hq01.symm]
         rw [heq]; exact h012 q0 q2 hq02)
      | (have heq : σ = Equiv.swap q0 q1 * Equiv.swap q1 q2 := by
           ext x; rcases hcases x with rfl | rfl | rfl <;>
             simp [h0, h1, h2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hq01, hq02, hq02.symm, hq12.symm]
         rw [heq]; exact H.mul_mem (h012 q0 q1 hq01) (h012 q1 q2 hq12))
      | (have heq : σ = Equiv.swap q1 q2 * Equiv.swap q0 q1 := by
           ext x; rcases hcases x with rfl | rfl | rfl <;>
             simp [h0, h1, h2, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hq01, hq02, hq02.symm, hq12.symm]
         rw [heq]; exact H.mul_mem (h012 q1 q2 hq12) (h012 q0 q1 hq01))
  exact Set.eq_univ_of_forall fun σ => by
    have : σ ∈ H := htop ▸ Subgroup.mem_top σ
    exact this

lemma fiveWordGraph_isStronglyConnected : IsStronglyConnected fiveWordGraph := by
  intro u v
  have hstep_a : ∀ (j : ZMod 7) (k : ℕ),
      ∃ w : List (DirEdge (ZMod 7 ⊕ Fin 2)),
        IsDirWalk fiveWordGraph j w (j + k) := by
    intro j k
    induction k generalizing j with
    | zero => exact ⟨[], by simp [IsDirWalk, IsWalk]⟩
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih (j + 1)
      have hdst : j + 1 + (k : ZMod 7) = j + ((k + 1 : ℕ) : ZMod 7) := by push_cast; ring
      refine ⟨(Sum.inl j, true) :: w, ⟨⟨rfl, by simpa [dirDst, fiveWordGraph, hdst] using hw.1⟩,
        fun d hd => ?_⟩⟩
      rcases List.mem_cons.mp hd with rfl | hmem
      · rfl
      · exact hw.2 d hmem
  obtain ⟨w, hw⟩ := hstep_a u (v - u).val
  exact ⟨w, by simpa [ZMod.natCast_zmod_val] using hw⟩

lemma fiveWordGraph_isFolded : IsFolded fiveWordGraph := by
  constructor
  · rintro (j₁ | i₁) (j₂ | i₂) hs hl
    · exact congrArg Sum.inl hs
    · cases hl
    · cases hl
    · fin_cases i₁ <;> fin_cases i₂ <;> simp [fiveWordGraph] at hs ⊢
  · rintro (j₁ | i₁) (j₂ | i₂) hd hl
    · change j₁ + 1 = j₂ + 1 at hd
      exact congrArg Sum.inl (add_right_cancel hd)
    · cases hl
    · cases hl
    · fin_cases i₁ <;> fin_cases i₂ <;> simp [fiveWordGraph] at hd ⊢
      all_goals exact absurd hd (by decide)

/-- Spanning tree of `fiveWordGraph`: the first six `a`-edges (`j.val < 6`). -/
def fiveWordTree : Set (ZMod 7 ⊕ Fin 2) :=
  {e | match e with | Sum.inl j => j.val < 6 | Sum.inr _ => False}

/-- Path from `0` to `j` in `fiveWordTree`. -/
def fiveWordTreePath (j : ZMod 7) : List (DirEdge (ZMod 7 ⊕ Fin 2)) :=
  (List.range j.val).map fun k => (Sum.inl (k : ZMod 7), true)

lemma fiveWordTreePath_walk (j : ZMod 7) :
    IsWalk fiveWordGraph 0 (fiveWordTreePath j) j ∧
    InSubgraph fiveWordTree (fiveWordTreePath j) := by
  have hgen : ∀ k : ℕ, k < 7 →
      IsWalk fiveWordGraph 0 ((List.range k).map fun i => (Sum.inl (i : ZMod 7), true)) (k : ZMod 7) ∧
      InSubgraph fiveWordTree ((List.range k).map fun i => (Sum.inl (i : ZMod 7), true)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, fun _ h => by simp at h⟩
    | succ k ih =>
      intro hk
      obtain ⟨hw, hs⟩ := ih (by omega)
      have hstep : ((List.range (k + 1)).map fun i => ((Sum.inl (i : ZMod 7), true) : DirEdge (ZMod 7 ⊕ Fin 2))) =
          ((List.range k).map fun i => ((Sum.inl (i : ZMod 7), true) : DirEdge (ZMod 7 ⊕ Fin 2))) ++
            [(Sum.inl (k : ZMod 7), true)] := by
        simp [List.range_succ]
      rw [hstep]
      have h1 : IsWalk fiveWordGraph (k : ZMod 7) [(Sum.inl (k : ZMod 7), true)] ((k + 1 : ℕ) : ZMod 7) := by
        simp [IsWalk, dirSrc, dirDst, fiveWordGraph, Nat.cast_add]
      refine ⟨isWalk_append _ hw h1, inSubgraph_append hs ?_⟩
      intro d hd
      simp at hd; subst hd
      change (k : ZMod 7).val < 6
      rw [ZMod.val_natCast_of_lt (by omega)]; omega
  have := hgen j.val (ZMod.val_lt j)
  simpa [fiveWordTreePath, ZMod.natCast_zmod_val] using this

lemma fiveWordTree_isForest : IsForest fiveWordGraph fiveWordTree := by
  classical
  -- Every vertex `j : ZMod 7` has `val j ∈ {0..6}`; every tree edge `Sum.inl k` increases `val` by 1.
  -- So in a nonempty reduced walk in `fiveWordTree`, the `val` strictly increases (if forward)
  -- or strictly decreases (if backward), hence cannot return to its starting vertex!
  intro u w hw hsub hr
  by_contra hne
  have hmono_fwd : ∀ {x y : ZMod 7} (d : DirEdge (ZMod 7 ⊕ Fin 2)) (ds : List (DirEdge (ZMod 7 ⊕ Fin 2))),
      IsWalk fiveWordGraph x (d :: ds) y →
      InSubgraph fiveWordTree (d :: ds) →
      IsReducedWalk (d :: ds) →
      d.2 = true →
      x.val < y.val := by
    intro x y d ds
    induction ds generalizing x d with
    | nil =>
      intro hw' hsub' _ hdt
      have hdT := hsub' d (List.mem_cons_self ..)
      cases hde : d.1 with
      | inr _ => simp [hde, fiveWordTree] at hdT
      | inl k =>
        simp [hde, fiveWordTree] at hdT
        have hx : x = k := by simpa [dirSrc, hdt, hde, fiveWordGraph] using hw'.1.symm
        have hy : y = k + 1 := by simpa [dirDst, hdt, hde, fiveWordGraph] using hw'.2.symm
        rw [hx, hy, ZMod.val_add, ZMod.val_one]
        have : k.val + 1 < 7 := by omega
        omega
    | cons d' ds' ih =>
      intro hw' hsub' hr' hdt
      have hdT := hsub' d (List.mem_cons_self ..)
      have hd'T := hsub' d' (List.mem_cons_of_mem d (List.mem_cons_self ..))
      cases hde : d.1 with
      | inr _ => simp [hde, fiveWordTree] at hdT
      | inl k =>
        simp [hde, fiveWordTree] at hdT
        have hx : x = k := by simpa [dirSrc, hdt, hde, fiveWordGraph] using hw'.1.symm
        have hmid : dirDst fiveWordGraph d = k + 1 := by simp [dirDst, hdt, hde, fiveWordGraph]
        cases hde' : d'.1 with
        | inr _ => simp [hde', fiveWordTree] at hd'T
        | inl k' =>
          simp [hde', fiveWordTree] at hd'T
          cases hdt' : d'.2
          · have hsrc' : k' + 1 = k + 1 := by
              have := hw'.2.1; rw [hmid] at this
              simpa [dirSrc, hdt', hde', fiveWordGraph] using this
            have hk_eq : k' = k := add_right_cancel hsrc'
            exact (hr'.1 (Prod.ext (by dsimp [dirInv]; rw [hde', hde, hk_eq]) (by simp [dirInv, hdt', hdt]))).elim
          · have hlt1 : x.val < (k + 1).val := by
              rw [hx, ZMod.val_add, ZMod.val_one]; omega
            have hlt2 : (k + 1).val < y.val :=
              ih d' (hmid ▸ hw'.2) (fun t ht => hsub' t (List.mem_cons_of_mem d ht)) hr'.2 hdt'
            omega
  have hmono_bwd : ∀ {x y : ZMod 7} (d : DirEdge (ZMod 7 ⊕ Fin 2)) (ds : List (DirEdge (ZMod 7 ⊕ Fin 2))),
      IsWalk fiveWordGraph x (d :: ds) y →
      InSubgraph fiveWordTree (d :: ds) →
      IsReducedWalk (d :: ds) →
      d.2 = false →
      y.val < x.val := by
    intro x y d ds
    induction ds generalizing x d with
    | nil =>
      intro hw' hsub' _ hdt
      have hdT := hsub' d (List.mem_cons_self ..)
      cases hde : d.1 with
      | inr _ => simp [hde, fiveWordTree] at hdT
      | inl k =>
        simp [hde, fiveWordTree] at hdT
        have hx : x = k + 1 := by simpa [dirSrc, hdt, hde, fiveWordGraph] using hw'.1.symm
        have hy : y = k := by simpa [dirDst, hdt, hde, fiveWordGraph] using hw'.2.symm
        rw [hx, hy, ZMod.val_add, ZMod.val_one]; omega
    | cons d' ds' ih =>
      intro hw' hsub' hr' hdt
      have hdT := hsub' d (List.mem_cons_self ..)
      have hd'T := hsub' d' (List.mem_cons_of_mem d (List.mem_cons_self ..))
      cases hde : d.1 with
      | inr _ => simp [hde, fiveWordTree] at hdT
      | inl k =>
        simp [hde, fiveWordTree] at hdT
        have hx : x = k + 1 := by simpa [dirSrc, hdt, hde, fiveWordGraph] using hw'.1.symm
        have hmid : dirDst fiveWordGraph d = k := by simp [dirDst, hdt, hde, fiveWordGraph]
        cases hde' : d'.1 with
        | inr _ => simp [hde', fiveWordTree] at hd'T
        | inl k' =>
          simp [hde', fiveWordTree] at hd'T
          cases hdt' : d'.2
          · have hlt1 : k.val < x.val := by
              rw [hx, ZMod.val_add, ZMod.val_one]; omega
            have hlt2 : y.val < k.val :=
              ih d' (hmid ▸ hw'.2) (fun t ht => hsub' t (List.mem_cons_of_mem d ht)) hr'.2 hdt'
            omega
          · have hsrc' : k' = k := by
              have := hw'.2.1; rw [hmid] at this
              simpa [dirSrc, hdt', hde', fiveWordGraph] using this
            exact (hr'.1 (Prod.ext (by dsimp [dirInv]; rw [hde', hde, hsrc']) (by simp [dirInv, hdt', hdt]))).elim
  cases w with
  | nil => exact hne rfl
  | cons d ds =>
    cases hdt : d.2
    · exact Nat.lt_irrefl u.val (hmono_bwd d ds hw hsub hr hdt)
    · exact Nat.lt_irrefl u.val (hmono_fwd d ds hw hsub hr hdt)

/-- The three non-tree edges of `fiveWordGraph`: `inl 6`, `inr 0`, `inr 1`. -/
def fiveWordNonTreeEquiv : Fin 3 ≃ {e : ZMod 7 ⊕ Fin 2 // e ∉ fiveWordTree} where
  toFun
    | ⟨0, _⟩ => ⟨Sum.inl 6, by simp [fiveWordTree]; decide⟩
    | ⟨1, _⟩ => ⟨Sum.inr 0, by simp [fiveWordTree]⟩
    | ⟨2, _⟩ => ⟨Sum.inr 1, by simp [fiveWordTree]⟩
  invFun e :=
    match e.1 with
    | Sum.inl _ => 0
    | Sum.inr ⟨0, _⟩ => 1
    | Sum.inr ⟨1, _⟩ => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv := by
    rintro ⟨e, he⟩
    cases e with
    | inl j =>
      fin_cases j
      · exact absurd (by decide : (0 : ZMod 7).val < 6) he
      · exact absurd (by decide : (1 : ZMod 7).val < 6) he
      · exact absurd (by decide : (2 : ZMod 7).val < 6) he
      · exact absurd (by decide : (3 : ZMod 7).val < 6) he
      · exact absurd (by decide : (4 : ZMod 7).val < 6) he
      · exact absurd (by decide : (5 : ZMod 7).val < 6) he
      · rfl
    | inr i => fin_cases i <;> rfl

lemma walkLabel_fiveWordTreePath (j : ZMod 7) :
    walkLabel fiveWordGraph (fiveWordTreePath j) = FreeGroup.of (0 : Fin 2) ^ j.val := by
  have hgen : ∀ k : ℕ,
      walkLabel fiveWordGraph ((List.range k).map fun i => (Sum.inl (i : ZMod 7), true)) =
        FreeGroup.of (0 : Fin 2) ^ k := by
    intro k
    induction k with
    | zero => simp [walkLabel]
    | succ k ih =>
      have hstep : ((List.range (k + 1)).map fun i => ((Sum.inl (i : ZMod 7), true) : DirEdge (ZMod 7 ⊕ Fin 2))) =
          ((List.range k).map fun i => ((Sum.inl (i : ZMod 7), true) : DirEdge (ZMod 7 ⊕ Fin 2))) ++
            [(Sum.inl (k : ZMod 7), true)] := by
        simp [List.range_succ]
      rw [hstep, walkLabel_append, ih]
      simp [walkLabel, dirLabel, fiveWordGraph, pow_succ]
  exact hgen j.val

lemma fiveWord_dirLoop_eq_closure_tuv :
    dirLoopSubgroup fiveWordGraph =
      Subgroup.closure {wordToFree fwT, wordToFree fwU, wordToFree fwV} := by
  apply le_antisymm
  · refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨dw, hdw, rfl⟩
    -- Every directed walk in `fiveWordGraph` from `j` to `0` has label in `closure {t, u, v}`
    -- (for `j = 0`)! Prove by induction on `dw` tracking vertex `j` and first returns to `0`.
    have hsplit_ret : ∀ (l : List (DirEdge (ZMod 7 ⊕ Fin 2))) (j : ZMod 7),
        IsDirWalk fiveWordGraph j l 0 →
        (walkLabel fiveWordGraph (fiveWordTreePath j)) * walkLabel fiveWordGraph l ∈
          Subgroup.closure {wordToFree fwT, wordToFree fwU, wordToFree fwV} := by
      intro l
      induction l with
      | nil =>
        intro j hj
        rw [hj.1]
        simp [fiveWordTreePath, walkLabel]
      | cons d ds ih =>
        intro j hj
        have hdt : d.2 = true := hj.2 d (List.mem_cons_self ..)
        have hsrc : fiveWordGraph.src d.1 = j := by
          simpa [dirSrc, hdt] using hj.1.1
        have hrest : IsDirWalk fiveWordGraph (fiveWordGraph.dst d.1) ds 0 :=
          ⟨by simpa [dirDst, hdt] using hj.1.2,
           fun x hx => hj.2 x (List.mem_cons_of_mem d hx)⟩
        have hih := ih (fiveWordGraph.dst d.1) hrest
        have hstep_mem : walkLabel fiveWordGraph (fiveWordTreePath j) *
            dirLabel fiveWordGraph d *
            (walkLabel fiveWordGraph (fiveWordTreePath (fiveWordGraph.dst d.1)))⁻¹ ∈
            Subgroup.closure {wordToFree fwT, wordToFree fwU, wordToFree fwV} := by
          have ht_mem : FreeGroup.of (0 : Fin 2) ^ (7 : ℤ) ∈
              Subgroup.closure {wordToFree fwT, wordToFree fwU, wordToFree fwV} := by
            refine Subgroup.subset_closure (Or.inl ?_)
            simp only [fwT, wordToFree, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
              mul_one, show (7 : ℤ) = (7 : ℕ) by rfl, zpow_natCast]
            simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          have hu_mem : FreeGroup.of (1 : Fin 2) * FreeGroup.of (0 : Fin 2) ^ (3 : ℤ) ∈
              Subgroup.closure {wordToFree fwT, wordToFree fwU, wordToFree fwV} := by
            refine Subgroup.subset_closure (Or.inr (Or.inl ?_))
            simp only [fwU, wordToFree, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
              mul_one, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
            simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          have hv_mem : FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) *
              FreeGroup.of (0 : Fin 2) ^ (2 : ℤ) ∈
              Subgroup.closure {wordToFree fwT, wordToFree fwU, wordToFree fwV} := by
            refine Subgroup.subset_closure (Or.inr (Or.inr ?_))
            simp only [fwV, wordToFree, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
              mul_one, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, pow_two]
            change FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0 * FreeGroup.of 0) =
              FreeGroup.of 0 * (FreeGroup.of 1 * (FreeGroup.of 0 * FreeGroup.of 0))
            exact mul_assoc _ _ _
          cases hde : d.1 with
          | inl k =>
            rw [hde] at hsrc
            change k = j at hsrc; subst hsrc
            have hdl : dirLabel fiveWordGraph d = FreeGroup.of 0 := by
              simp [dirLabel, hdt, hde, fiveWordGraph]
            rw [hdl, walkLabel_fiveWordTreePath, walkLabel_fiveWordTreePath]
            have hstep_cancel : ∀ n : ℕ,
                FreeGroup.of (0 : Fin 2) ^ n * FreeGroup.of (0 : Fin 2) *
                (FreeGroup.of (0 : Fin 2) ^ (n + 1))⁻¹ = 1 := fun n => by
              rw [← pow_succ, mul_inv_cancel]
            change FreeGroup.of 0 ^ k.val * FreeGroup.of 0 *
              (FreeGroup.of 0 ^ (k + 1).val)⁻¹ ∈ _
            by_cases hk6 : k.val = 6
            · have hk1 : (k + 1).val = 0 := by
                rw [ZMod.val_add, hk6, show (1 : ZMod 7).val = 1 by decide]
              rw [hk6, hk1, pow_zero, inv_one, mul_one, ← pow_succ,
                show FreeGroup.of (0 : Fin 2) ^ 7 =
                  FreeGroup.of (0 : Fin 2) ^ (7 : ℤ) from (zpow_natCast _ 7).symm]
              exact ht_mem
            · have hklt : k.val + 1 < 7 := by have := ZMod.val_lt k; omega
              have hk1 : (k + 1).val = k.val + 1 := by
                rw [ZMod.val_add, show (1 : ZMod 7).val = 1 by decide, Nat.mod_eq_of_lt hklt]
              rw [hk1, hstep_cancel k.val]
              exact Subgroup.one_mem _
          | inr i =>
            fin_cases i
            · rw [hde] at hsrc; change (0 : ZMod 7) = j at hsrc; subst hsrc
              have hdl : dirLabel fiveWordGraph d = FreeGroup.of 1 := by
                simp [dirLabel, hdt, hde, fiveWordGraph]
              rw [hdl, walkLabel_fiveWordTreePath, walkLabel_fiveWordTreePath]
              change FreeGroup.of 0 ^ (0 : ZMod 7).val * FreeGroup.of 1 *
                (FreeGroup.of 0 ^ (4 : ZMod 7).val)⁻¹ ∈ _
              rw [show (4 : ZMod 7).val = 4 by decide, show (0 : ZMod 7).val = 0 by decide, pow_zero, one_mul,
                show FreeGroup.of (0 : Fin 2) ^ 4 = FreeGroup.of (0 : Fin 2) ^ (4 : ℤ) from (zpow_natCast _ 4).symm]
              have heq : FreeGroup.of (1 : Fin 2) * (FreeGroup.of (0 : Fin 2) ^ (4 : ℤ))⁻¹ =
                  (FreeGroup.of 1 * FreeGroup.of 0 ^ (3 : ℤ)) * (FreeGroup.of 0 ^ (7 : ℤ))⁻¹ := by
                group
              rw [heq]; exact Subgroup.mul_mem _ hu_mem (Subgroup.inv_mem _ ht_mem)
            · rw [hde] at hsrc; change (1 : ZMod 7) = j at hsrc; subst hsrc
              have hdl : dirLabel fiveWordGraph d = FreeGroup.of 1 := by
                simp [dirLabel, hdt, hde, fiveWordGraph]
              rw [hdl, walkLabel_fiveWordTreePath, walkLabel_fiveWordTreePath]
              change FreeGroup.of 0 ^ (1 : ZMod 7).val * FreeGroup.of 1 *
                (FreeGroup.of 0 ^ (5 : ZMod 7).val)⁻¹ ∈ _
              rw [show (5 : ZMod 7).val = 5 by decide, show (1 : ZMod 7).val = 1 by decide, pow_one,
                show FreeGroup.of (0 : Fin 2) ^ 5 = FreeGroup.of (0 : Fin 2) ^ (5 : ℤ) from (zpow_natCast _ 5).symm]
              have heq : FreeGroup.of (0 : Fin 2) * FreeGroup.of (1 : Fin 2) *
                  (FreeGroup.of (0 : Fin 2) ^ (5 : ℤ))⁻¹ =
                  (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 ^ (2 : ℤ)) *
                  (FreeGroup.of 0 ^ (7 : ℤ))⁻¹ := by
                group
              rw [heq]; exact Subgroup.mul_mem _ hv_mem (Subgroup.inv_mem _ ht_mem)
        have hmul := Subgroup.mul_mem _ hstep_mem hih
        convert hmul using 1
        simp [walkLabel, mul_assoc]
    have := hsplit_ret dw 0 hdw
    simpa [fiveWordTreePath, walkLabel] using this
  · refine (Subgroup.closure_le _).mpr ?_
    rintro x (rfl | rfl | rfl)
    · -- `t = a^7`
      refine Subgroup.subset_closure ⟨
        [(Sum.inl 0, true), (Sum.inl 1, true), (Sum.inl 2, true), (Sum.inl 3, true),
         (Sum.inl 4, true), (Sum.inl 5, true), (Sum.inl 6, true)],
        ⟨by simp [IsWalk, dirSrc, dirDst, fiveWordGraph]; decide, fun d hd => by simp at hd; rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl⟩,
        by simp [walkLabel, dirLabel, fiveWordGraph, fwT, wordToFree]⟩
    · -- `u = ba^3`
      refine Subgroup.subset_closure ⟨
        [(Sum.inr 0, true), (Sum.inl 4, true), (Sum.inl 5, true), (Sum.inl 6, true)],
        ⟨by simp [IsWalk, dirSrc, dirDst, fiveWordGraph]; decide, fun d hd => by simp at hd; rcases hd with rfl|rfl|rfl|rfl <;> rfl⟩,
        by simp [walkLabel, dirLabel, fiveWordGraph, fwU, wordToFree]⟩
    · -- `v = aba^2`
      refine Subgroup.subset_closure ⟨
        [(Sum.inl 0, true), (Sum.inr 1, true), (Sum.inl 5, true), (Sum.inl 6, true)],
        ⟨by simp [IsWalk, dirSrc, dirDst, fiveWordGraph]; decide, fun d hd => by simp at hd; rcases hd with rfl|rfl|rfl|rfl <;> rfl⟩,
        by simp [walkLabel, dirLabel, fiveWordGraph, fwV, wordToFree]⟩

lemma fiveWord_maxPreimage_eq_dirLoop :
    maxPreimageSubgroup fiveWordDecoder (syntaxMorph fiveWordDecoder fwZ) =
      dirLoopSubgroup fiveWordGraph := by
  have he := fiveWord_isIdempotent
  have hI := fiveWord_pIm
  have hfin : (pIm (syntaxMorph fiveWordDecoder fwZ)).Finite := by rw [hI]; exact Set.toFinite _
  have h1H : (1 : Equiv.Perm (pIm (syntaxMorph fiveWordDecoder fwZ))) ∈
      maxSubgroupPermSet fiveWordDecoder (syntaxMorph fiveWordDecoder fwZ) := by
    rw [fiveWord_maxSubgroup_eq_univ]; trivial
  apply le_antisymm
  · -- Any word `w` mapping `I` bijectively to `I` traces a directed loop at `0` in `fiveWordGraph`!
    -- Specifically, at each step from translate `I + j`, only `a` (always, going to `j+1`) and
    -- `b` (only for `j ∈ {0, 1}`, going to `4` and `5`) keep all three states defined!
    have hstep_trans : ∀ (j : ZMod 7) (a : Fin 2) (w : List (Fin 2)),
        (∀ i : ZMod 7, i = 0 ∨ i = 1 ∨ i = 2 →
          (evalWord fiveWordDecoder (j + i) (a :: w)).isSome = true) →
        ∃ (j' : ZMod 7) (e : ZMod 7 ⊕ Fin 2),
          fiveWordGraph.src e = j ∧ fiveWordGraph.dst e = j' ∧ fiveWordGraph.label e = a ∧
          ∀ i : ZMod 7, i = 0 ∨ i = 1 ∨ i = 2 →
            ∃ k : ZMod 7, (k = 0 ∨ k = 1 ∨ k = 2) ∧
              fiveWordStep (j + i) a = some (j' + k) := by
      intro j a w hall
      fin_cases a
      · refine ⟨j + 1, Sum.inl j, rfl, rfl, rfl, fun i hi => ⟨i, hi, by simp only [fiveWordStep, Option.some.injEq]; ring⟩⟩
      · have h0 := hall 0 (Or.inl rfl)
        have h1 := hall 1 (Or.inr (Or.inl rfl))
        have h2 := hall 2 (Or.inr (Or.inr rfl))
        fin_cases j
        · refine ⟨4, Sum.inr 0, rfl, rfl, rfl, fun i hi => ?_⟩
          rcases hi with rfl | rfl | rfl
          · exact ⟨0, Or.inl rfl, by decide⟩
          · exact ⟨2, Or.inr (Or.inr rfl), by decide⟩
          · exact ⟨1, Or.inr (Or.inl rfl), by decide⟩
        · refine ⟨5, Sum.inr 1, rfl, rfl, rfl, fun i hi => ?_⟩
          rcases hi with rfl | rfl | rfl
          · exact ⟨1, Or.inr (Or.inl rfl), by decide⟩
          · exact ⟨0, Or.inl rfl, by decide⟩
          · exact ⟨2, Or.inr (Or.inr rfl), by decide⟩
        · exfalso; change (evalOpt fiveWordStep (fiveWordStep (2 + 2) 1) w).isSome = true at h2
          rw [show fiveWordStep (2 + 2) 1 = none by decide, evalOpt_none] at h2; exact nomatch h2
        · exfalso; change (evalOpt fiveWordStep (fiveWordStep (3 + 1) 1) w).isSome = true at h1
          rw [show fiveWordStep (3 + 1) 1 = none by decide, evalOpt_none] at h1; exact nomatch h1
        · exfalso; change (evalOpt fiveWordStep (fiveWordStep (4 + 0) 1) w).isSome = true at h0
          rw [show fiveWordStep (4 + 0) 1 = none by decide, evalOpt_none] at h0; exact nomatch h0
        · exfalso; change (evalOpt fiveWordStep (fiveWordStep (5 + 0) 1) w).isSome = true at h0
          rw [show fiveWordStep (5 + 0) 1 = none by decide, evalOpt_none] at h0; exact nomatch h0
        · exfalso; change (evalOpt fiveWordStep (fiveWordStep (6 + 0) 1) w).isSome = true at h0
          rw [show fiveWordStep (6 + 0) 1 = none by decide, evalOpt_none] at h0; exact nomatch h0
    have htrace : ∀ (w : List (Fin 2)) (j : ZMod 7),
        (∀ i : ZMod 7, i = 0 ∨ i = 1 ∨ i = 2 →
          ∃ r ∈ fiveWordImage, evalWord fiveWordDecoder (j + i) w = some r) →
        ∃ dw : List (DirEdge (ZMod 7 ⊕ Fin 2)),
          IsDirWalk fiveWordGraph j dw 0 ∧ walkLabel fiveWordGraph dw = wordToFree w := by
      intro w
      induction w with
      | nil =>
        intro j hdef
        obtain ⟨r0, hr0, h0⟩ := hdef 0 (Or.inl rfl)
        obtain ⟨r1, hr1, h1⟩ := hdef 1 (Or.inr (Or.inl rfl))
        obtain ⟨r2, hr2, h2⟩ := hdef 2 (Or.inr (Or.inr rfl))
        simp [evalWord, evalOpt] at h0 h1 h2
        have hj0 : j = 0 := by
          subst h0 h1 h2
          fin_cases j
          · rfl
          · exfalso; rcases hr2 with h | h | h <;> exact absurd (congrArg (ZMod.val (n := 7)) h) (by decide)
          · exfalso; rcases hr1 with h | h | h <;> exact absurd (congrArg (ZMod.val (n := 7)) h) (by decide)
          · exfalso; rcases hr0 with h | h | h <;> exact absurd (congrArg (ZMod.val (n := 7)) h) (by decide)
          · exfalso; rcases hr0 with h | h | h <;> exact absurd (congrArg (ZMod.val (n := 7)) h) (by decide)
          · exfalso; rcases hr0 with h | h | h <;> exact absurd (congrArg (ZMod.val (n := 7)) h) (by decide)
          · exfalso; rcases hr0 with h | h | h <;> exact absurd (congrArg (ZMod.val (n := 7)) h) (by decide)
        exact ⟨[], ⟨hj0, fun _ h => by simp at h⟩, rfl⟩
      | cons a ws ih =>
        intro j hdef
        have hsome : ∀ i : ZMod 7, i = 0 ∨ i = 1 ∨ i = 2 →
            (evalWord fiveWordDecoder (j + i) (a :: ws)).isSome = true := fun i hi => by
          obtain ⟨r, _, hr⟩ := hdef i hi; simp [hr]
        obtain ⟨j', e, hsrc, hdst, hlbl, hnext⟩ := hstep_trans j a ws hsome
        have hdef' : ∀ k : ZMod 7, k = 0 ∨ k = 1 ∨ k = 2 →
            ∃ r ∈ fiveWordImage, evalWord fiveWordDecoder (j' + k) ws = some r := by
          intro k hk
          have : ∃ i : ZMod 7, (i = 0 ∨ i = 1 ∨ i = 2) ∧ fiveWordStep (j + i) a = some (j' + k) := by
            fin_cases a
            · refine ⟨k, hk, ?_⟩
              have hj' : j' = j + 1 := by
                cases e with
                | inl m =>
                  change m = j at hsrc; subst hsrc; exact hdst.symm
                | inr _ => cases hlbl
              rw [hj']; simp only [fiveWordStep, Option.some.injEq]; ring
            · cases e with
              | inl _ => cases hlbl
              | inr idx =>
                fin_cases idx
                · have hj : j = 0 := hsrc.symm
                  have hj' : j' = 4 := hdst.symm
                  subst hj hj'
                  rcases hk with rfl | rfl | rfl
                  · exact ⟨0, Or.inl rfl, by decide⟩
                  · exact ⟨2, Or.inr (Or.inr rfl), by decide⟩
                  · exact ⟨1, Or.inr (Or.inl rfl), by decide⟩
                · have hj : j = 1 := hsrc.symm
                  have hj' : j' = 5 := hdst.symm
                  subst hj hj'
                  rcases hk with rfl | rfl | rfl
                  · exact ⟨1, Or.inr (Or.inl rfl), by decide⟩
                  · exact ⟨0, Or.inl rfl, by decide⟩
                  · exact ⟨2, Or.inr (Or.inr rfl), by decide⟩
          obtain ⟨i, hi, hstep⟩ := this
          obtain ⟨r, hrI, hr⟩ := hdef i hi
          change evalOpt fiveWordStep (fiveWordStep (j + i) a) ws = some r at hr
          rw [hstep] at hr
          exact ⟨r, hrI, hr⟩
        obtain ⟨dw, hdw, hdwl⟩ := ih j' hdef'
        refine ⟨(e, true) :: dw, ⟨⟨by simp [dirSrc, hsrc], by simpa [dirDst, hdst] using hdw.1⟩,
          fun d hd => ?_⟩, ?_⟩
        · rcases List.mem_cons.mp hd with rfl | hmem
          · rfl
          · exact hdw.2 d hmem
        · change dirLabel fiveWordGraph (e, true) * walkLabel fiveWordGraph dw = wordToFree (a :: ws)
          rw [hdwl, wordToFree_cons]; simp [dirLabel, hlbl]
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨w, rfl, σ, _, _, hact⟩
    have hdef : ∀ i : ZMod 7, i = 0 ∨ i = 1 ∨ i = 2 →
        ∃ r ∈ fiveWordImage, evalWord fiveWordDecoder (0 + i) w = some r := by
      intro i hi
      have hmem : i ∈ pIm (syntaxMorph fiveWordDecoder fwZ) := hI.symm ▸ hi
      exact ⟨(σ ⟨i, hmem⟩).1, hI ▸ (σ ⟨i, hmem⟩).2, by rw [zero_add]; exact hact ⟨i, hmem⟩⟩
    obtain ⟨dw, hdw, hdwl⟩ := htrace w 0 hdef
    exact Subgroup.subset_closure ⟨dw, hdw, hdwl⟩
  · rw [fiveWord_dirLoop_eq_closure_tuv]
    refine (Subgroup.closure_le _).mpr ?_
    rintro x (rfl | rfl | rfl)
    · refine (perm_word_mem_preimageSubgroup' he hfin h1H (σ := 1) h1H ?_).2
      intro q; exact fiveWord_t_act q.1
    · let q0 : pIm (syntaxMorph fiveWordDecoder fwZ) := ⟨0, hI.symm ▸ Or.inl rfl⟩
      let q1 : pIm (syntaxMorph fiveWordDecoder fwZ) := ⟨1, hI.symm ▸ Or.inr (Or.inl rfl)⟩
      let q2 : pIm (syntaxMorph fiveWordDecoder fwZ) := ⟨2, hI.symm ▸ Or.inr (Or.inr rfl)⟩
      refine (perm_word_mem_preimageSubgroup' he hfin h1H (σ := Equiv.swap q1 q2)
        (by rw [fiveWord_maxSubgroup_eq_univ]; trivial) ?_).2
      rintro ⟨q, hq⟩; rw [hI] at hq
      rcases hq with rfl | rfl | rfl
      · have h01 : (⟨0, hI.symm ▸ Or.inl rfl⟩ : pIm _) ≠ q1 :=
          fun h => by have := congrArg (fun x : pIm _ => x.1.val) h; simp [q1, ZMod.val_zero, ZMod.val_one] at this
        have h02 : (⟨0, hI.symm ▸ Or.inl rfl⟩ : pIm _) ≠ q2 :=
          fun h => by have := congrArg (fun x : pIm _ => x.1.val) h; simp [q2, ZMod.val_zero, show (2 : ZMod 7).val = 2 by decide] at this
        rw [Equiv.swap_apply_of_ne_of_ne h01 h02, fiveWord_u_act]
        rfl
      · change syntaxMorph fiveWordDecoder fwU 1 = some ((Equiv.swap q1 q2 q1).1)
        rw [Equiv.swap_apply_left, fiveWord_u_act]; rfl
      · change syntaxMorph fiveWordDecoder fwU 2 = some ((Equiv.swap q1 q2 q2).1)
        rw [Equiv.swap_apply_right, fiveWord_u_act]; rfl
    · let q0 : pIm (syntaxMorph fiveWordDecoder fwZ) := ⟨0, hI.symm ▸ Or.inl rfl⟩
      let q1 : pIm (syntaxMorph fiveWordDecoder fwZ) := ⟨1, hI.symm ▸ Or.inr (Or.inl rfl)⟩
      let q2 : pIm (syntaxMorph fiveWordDecoder fwZ) := ⟨2, hI.symm ▸ Or.inr (Or.inr rfl)⟩
      refine (perm_word_mem_preimageSubgroup' he hfin h1H (σ := Equiv.swap q0 q1)
        (by rw [fiveWord_maxSubgroup_eq_univ]; trivial) ?_).2
      rintro ⟨q, hq⟩; rw [hI] at hq
      rcases hq with rfl | rfl | rfl
      · change syntaxMorph fiveWordDecoder fwV 0 = some ((Equiv.swap q0 q1 q0).1)
        rw [Equiv.swap_apply_left, fiveWord_v_act]; rfl
      · change syntaxMorph fiveWordDecoder fwV 1 = some ((Equiv.swap q0 q1 q1).1)
        rw [Equiv.swap_apply_right, fiveWord_v_act]; rfl
      · have h20 : (⟨2, hI.symm ▸ Or.inr (Or.inr rfl)⟩ : pIm _) ≠ q0 :=
          fun h => by have := congrArg (fun x : pIm _ => x.1.val) h; simp [q0, ZMod.val_zero, show (2 : ZMod 7).val = 2 by decide] at this
        have h21 : (⟨2, hI.symm ▸ Or.inr (Or.inr rfl)⟩ : pIm _) ≠ q1 :=
          fun h => by have := congrArg (fun x : pIm _ => x.1.val) h; simp [q1, ZMod.val_one, show (2 : ZMod 7).val = 2 by decide] at this
        rw [Equiv.swap_apply_of_ne_of_ne h20 h21, fiveWord_v_act]; rfl

/-- Complete proof of Section 2 (five-word binary bifix counterexample). -/
theorem five_word_counterexample :
    fiveWordCode.card = 5 ∧
    IsBifixCode (fiveWordCode : Set (List (Fin 2))) ∧
    IsTrimMinimalFor fiveWordDecoder (fiveWordCode : Set (List (Fin 2))) ∧
    IsIdempotent fiveWordDecoder (syntaxMorph fiveWordDecoder fwZ) ∧
    pIm (syntaxMorph fiveWordDecoder fwZ) = fiveWordImage ∧
    fiveWordImage.ncard = 3 ∧
    maxSubgroupPermSet fiveWordDecoder (syntaxMorph fiveWordDecoder fwZ) = Set.univ ∧
    IsStronglyConnected fiveWordGraph ∧
    IsFolded fiveWordGraph ∧
    maxPreimageSubgroup fiveWordDecoder (syntaxMorph fiveWordDecoder fwZ) =
      Subgroup.closure {wordToFree fwT, wordToFree fwU, wordToFree fwV} ∧
    maxPreimageSubgroup fiveWordDecoder (syntaxMorph fiveWordDecoder fwZ) =
      closedWalkSubgroup fiveWordGraph ∧
    HasFreeRank (maxPreimageSubgroup fiveWordDecoder (syntaxMorph fiveWordDecoder fwZ)) 3 ∧
    (∃ φ : FreeGroup (Fin 3) ≃*
        maxPreimageSubgroup fiveWordDecoder (syntaxMorph fiveWordDecoder fwZ),
      (φ (FreeGroup.of 0)).1 = FreeGroup.of 0 ^ (7 : ℤ) ∧
      (φ (FreeGroup.of 1)).1 = FreeGroup.of 1 * FreeGroup.of 0 ^ (-4 : ℤ) ∧
      (φ (FreeGroup.of 2)).1 = FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 ^ (-5 : ℤ)) ∧
    (∃ ψ : FreeGroup (Fin 3) ≃*
        maxPreimageSubgroup fiveWordDecoder (syntaxMorph fiveWordDecoder fwZ),
      (ψ (FreeGroup.of 0)).1 = wordToFree fwT ∧
      (ψ (FreeGroup.of 1)).1 = wordToFree fwU ∧
      (ψ (FreeGroup.of 2)).1 = wordToFree fwV) ∧
    fiveWordCode.card - 1 = 4 ∧
    (fiveWordCode.card - 1 : ℕ) < 3 * (3 - 1) := by
  have hcw : maxPreimageSubgroup fiveWordDecoder (syntaxMorph fiveWordDecoder fwZ) =
      closedWalkSubgroup fiveWordGraph := by
    rw [fiveWord_maxPreimage_eq_dirLoop,
      dirLoopSubgroup_eq_closedWalkSubgroup fiveWordGraph fiveWordGraph_isStronglyConnected]
  let eGraph : FreeGroup {e : ZMod 7 ⊕ Fin 2 // e ∉ fiveWordTree} ≃* closedWalkSubgroup fiveWordGraph :=
    closedWalkSubgroupEquivOfFolded fiveWordGraph fiveWordGraph_isFolded fiveWordTree_isForest
      fiveWordTreePath fiveWordTreePath_walk rfl
  let φ : FreeGroup (Fin 3) ≃*
      maxPreimageSubgroup fiveWordDecoder (syntaxMorph fiveWordDecoder fwZ) :=
    ((FreeGroup.freeGroupCongr fiveWordNonTreeEquiv).trans eGraph).trans
      (MulEquiv.subgroupCongr hcw.symm)
  have hφ0 : (φ (FreeGroup.of 0)).1 = FreeGroup.of 0 ^ (7 : ℤ) := by
    change walkLabel fiveWordGraph (fiveWordTreePath (6 : ZMod 7)) * FreeGroup.of 0 *
      (walkLabel fiveWordGraph (fiveWordTreePath ((6 : ZMod 7) + 1)))⁻¹ = FreeGroup.of 0 ^ (7 : ℤ)
    rw [walkLabel_fiveWordTreePath, walkLabel_fiveWordTreePath,
      show (6 : ZMod 7).val = 6 by decide, show ((6 : ZMod 7) + 1).val = 0 by decide,
      pow_zero, inv_one, mul_one, ← pow_succ, ← zpow_natCast]
    rfl
  have hφ1 : (φ (FreeGroup.of 1)).1 = FreeGroup.of 1 * FreeGroup.of 0 ^ (-4 : ℤ) := by
    change walkLabel fiveWordGraph (fiveWordTreePath (0 : ZMod 7)) * FreeGroup.of 1 *
      (walkLabel fiveWordGraph (fiveWordTreePath (4 : ZMod 7)))⁻¹ = FreeGroup.of 1 * FreeGroup.of 0 ^ (-4 : ℤ)
    rw [walkLabel_fiveWordTreePath, walkLabel_fiveWordTreePath,
      show (0 : ZMod 7).val = 0 by decide, show (4 : ZMod 7).val = 4 by decide,
      pow_zero, one_mul, show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast]
  have hφ2 : (φ (FreeGroup.of 2)).1 = FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 ^ (-5 : ℤ) := by
    change walkLabel fiveWordGraph (fiveWordTreePath (1 : ZMod 7)) * FreeGroup.of 1 *
      (walkLabel fiveWordGraph (fiveWordTreePath (5 : ZMod 7)))⁻¹ =
      FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 ^ (-5 : ℤ)
    rw [walkLabel_fiveWordTreePath, walkLabel_fiveWordTreePath,
      show (1 : ZMod 7).val = 1 by decide, show (5 : ZMod 7).val = 5 by decide,
      pow_one, show (-5 : ℤ) = -(5 : ℕ) by rfl, zpow_neg, zpow_natCast]
  -- Invertible basis change `α : FreeGroup (Fin 3) ≃* FreeGroup (Fin 3)` sending
  -- `0 ↦ 0`, `1 ↦ 1 * 0`, `2 ↦ 2 * 0` (inverse `0 ↦ 0`, `1 ↦ 1 * 0⁻¹`, `2 ↦ 2 * 0⁻¹`).
  let fwd : FreeGroup (Fin 3) →* FreeGroup (Fin 3) :=
    FreeGroup.lift fun i =>
      match i with
      | ⟨0, _⟩ => FreeGroup.of 0
      | ⟨1, _⟩ => FreeGroup.of 1 * FreeGroup.of 0
      | ⟨2, _⟩ => FreeGroup.of 2 * FreeGroup.of 0
  let bwd : FreeGroup (Fin 3) →* FreeGroup (Fin 3) :=
    FreeGroup.lift fun i =>
      match i with
      | ⟨0, _⟩ => FreeGroup.of 0
      | ⟨1, _⟩ => FreeGroup.of 1 * (FreeGroup.of 0)⁻¹
      | ⟨2, _⟩ => FreeGroup.of 2 * (FreeGroup.of 0)⁻¹
  let α : FreeGroup (Fin 3) ≃* FreeGroup (Fin 3) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun x =>
        show (bwd.comp fwd) x = (MonoidHom.id _) x from congrFun (congrArg DFunLike.coe
          (FreeGroup.ext_hom (f := bwd.comp fwd) (g := MonoidHom.id _) fun i => by
            fin_cases i <;> simp [fwd, bwd])) x
      right_inv := fun x =>
        show (fwd.comp bwd) x = (MonoidHom.id _) x from congrFun (congrArg DFunLike.coe
          (FreeGroup.ext_hom (f := fwd.comp bwd) (g := MonoidHom.id _) fun i => by
            fin_cases i <;> simp [fwd, bwd])) x
      map_mul' := fwd.map_mul }
  let ψ : FreeGroup (Fin 3) ≃*
      maxPreimageSubgroup fiveWordDecoder (syntaxMorph fiveWordDecoder fwZ) :=
    α.trans φ
  have hψ0 : (ψ (FreeGroup.of 0)).1 = wordToFree fwT := by
    simp only [ψ, α, fwd, MulEquiv.trans_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      FreeGroup.lift_apply_of, hφ0, fwT, wordToFree, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, show (7 : ℤ) = (7 : ℕ) by rfl, zpow_natCast]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hψ1 : (ψ (FreeGroup.of 1)).1 = wordToFree fwU := by
    simp only [ψ, α, fwd, MulEquiv.trans_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      FreeGroup.lift_apply_of, map_mul, Subgroup.coe_mul, hφ0, hφ1, fwU, wordToFree,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have : FreeGroup.of (1 : Fin 2) * FreeGroup.of 0 ^ (-4 : ℤ) * FreeGroup.of 0 ^ (7 : ℤ) =
        FreeGroup.of 1 * FreeGroup.of 0 ^ (3 : ℕ) := by
      rw [mul_assoc, ← zpow_add, show (-4 : ℤ) + 7 = (3 : ℕ) by rfl, zpow_natCast]
    rw [this]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hψ2 : (ψ (FreeGroup.of 2)).1 = wordToFree fwV := by
    simp only [ψ, α, fwd, MulEquiv.trans_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk,
      FreeGroup.lift_apply_of, map_mul, Subgroup.coe_mul, hφ0, hφ2, fwV, wordToFree,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have : FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * FreeGroup.of 0 ^ (-5 : ℤ) * FreeGroup.of 0 ^ (7 : ℤ) =
        FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 ^ (2 : ℕ) := by
      rw [mul_assoc (FreeGroup.of 0 * FreeGroup.of 1), ← zpow_add, show (-5 : ℤ) + 7 = (2 : ℕ) by rfl, zpow_natCast]
    rw [this]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  refine ⟨fiveWordCode_card, fiveWordCode_isBifix, fiveWordDecoder_isTrimMinimal,
    fiveWord_isIdempotent, fiveWord_pIm, fiveWord_pIm_ncard,
    fiveWord_maxSubgroup_eq_univ, fiveWordGraph_isStronglyConnected,
    fiveWordGraph_isFolded,
    fiveWord_maxPreimage_eq_dirLoop.trans fiveWord_dirLoop_eq_closure_tuv,
    hcw, ⟨φ.symm⟩, ⟨φ, hφ0, hφ1, hφ2⟩, ⟨ψ, hψ0, hψ1, hψ2⟩,
    by rw [fiveWordCode_card], by rw [fiveWordCode_card]; decide⟩

end SyntacticGroupPreimageRanks
