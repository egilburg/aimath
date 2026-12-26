module

public import Mathlib.Tactic
public import SharpCubicCodeCompletion.TransportOrder
public import SharpCubicCodeCompletion.RunsCutoff
public import ComplexityFMCInclusion.TM2Algorithms

/-!
# Decidability and Finite Witness Reconstruction for Cap-3 Completion (`thm:order`)

This module closes the second half of `thm:order` (`SharpCubicCodeCompletion`):
1. `isCodeBool` & `isCodeBool_iff`: computable Sardinas–Patterson `IsCode` checker over any
   alphabet `[DecidableEq A]`.
2. `kraftSumNat`, `isMaximalCap3Check`, and `isMaximalCap3Check_iff`: computable Kraft-sum
   and cap-3 maximal code completion verifier via `isMaximalCode_iff_kraftSum`.
3. `wordsOfLen`, `wordsOfLenLe`, `cap3WordsBounded`, `solveCap3Alpha`, and `solveCap3`:
   100% computable bounded-enumeration decision and witness-reconstruction procedures using
   the order bound `thm_order` (`n ≤ 2 * H`) and the run-length cutoff `prop_runs_card_bound`
   (`maxARun ≤ R`, `w.length ≤ 4 * R + 3`).
4. `solveCap3Alpha_sound`, `solveCap3Alpha_isSome_iff`, `thm_order_decidable_reconstruct_alpha`,
   `solveCap3_sound`, `solveCap3_isSome_iff`, `decidable_hasCapCompletion3`, and
   `thm_order_decidable_reconstruct`.
-/

set_option autoImplicit false

@[expose] public section

namespace SharpCubicCodeCompletion

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization
open ComplexityFMCInclusion

section ComputableSardinasPatterson

/-- All nonempty suffixes of `w`. -/
def nonemptySufList {A : Type*} : List A → List (List A)
  | [] => []
  | c :: cs => (c :: cs) :: nonemptySufList cs

private theorem mem_nonemptySufList {A : Type*} (w r : List A) :
    r ∈ nonemptySufList w ↔ r ≠ [] ∧ ∃ p : List A, p ++ r = w := by
  induction w with
  | nil =>
    simp only [nonemptySufList, List.not_mem_nil, false_iff, not_and]
    intro hne ⟨p, hp⟩
    exact hne (List.append_eq_nil_iff.mp hp).2
  | cons a w ih =>
    simp only [nonemptySufList, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨hne, p, hp⟩)
      · exact ⟨List.cons_ne_nil a w, [], rfl⟩
      · exact ⟨hne, a :: p, by simp [hp]⟩
    · rintro ⟨hne, p, hp⟩
      cases p with
      | nil => left; simpa using hp
      | cons c p' =>
        right
        simp only [List.cons_append, List.cons.injEq] at hp
        exact ⟨hne, p', hp.2⟩

private theorem mem_nonemptySufList_tail {A : Type*} (w r : List A) :
    r ∈ nonemptySufList w.tail ↔ r ≠ [] ∧ ∃ p : List A, p ≠ [] ∧ p ++ r = w := by
  cases w with
  | nil =>
    simp only [List.tail_nil, nonemptySufList, List.not_mem_nil, false_iff, not_and]
    intro hne ⟨p, _, hp⟩
    exact hne (List.append_eq_nil_iff.mp hp).2
  | cons a w =>
    simp only [List.tail_cons, mem_nonemptySufList]
    constructor
    · rintro ⟨hne, p, hp⟩
      exact ⟨hne, a :: p, List.cons_ne_nil a p, by simpa using hp⟩
    · rintro ⟨hne, p, hpne, hp⟩
      cases p with
      | nil => exact absurd rfl hpne
      | cons b p' =>
        simp only [List.cons_append, List.cons.injEq] at hp
        exact ⟨hne, p', hp.2⟩

/-- Deduplicated list of all nonempty proper suffixes of words in `L`. -/
def allProperSuffixesList {A : Type*} [DecidableEq A] (L : List (List A)) : List (List A) :=
  (L.flatMap (fun c => nonemptySufList c.tail)).dedup

private theorem nodup_allProperSuffixesList {A : Type*} [DecidableEq A] (L : List (List A)) :
    (allProperSuffixesList L).Nodup :=
  List.nodup_dedup _

private theorem mem_allProperSuffixesList {A : Type*} [DecidableEq A]
    (L : List (List A)) (r : List A) :
    r ∈ allProperSuffixesList L ↔ r ≠ [] ∧ ∃ c ∈ L, ∃ p : List A, p ≠ [] ∧ p ++ r = c := by
  simp only [allProperSuffixesList, List.mem_dedup, List.mem_flatMap, mem_nonemptySufList_tail]
  constructor
  · rintro ⟨c, hc, hne, p, hpne, hp⟩; exact ⟨hne, c, hc, p, hpne, hp⟩
  · rintro ⟨hne, c, hc, p, hpne, hp⟩; exact ⟨c, hc, hne, p, hpne, hp⟩

/-- Initial Sardinas–Patterson residual list `R₀`. -/
def spInitList {A : Type*} [DecidableEq A] (L S : List (List A)) : List (List A) :=
  S.filter (fun r => L.any (fun c1 => L.any (fun c2 => c1 ++ r == c2)))

/-- One Sardinas–Patterson closure step on `R ⊆ S`. -/
def spStepList {A : Type*} [DecidableEq A] (L S R : List (List A)) : List (List A) :=
  S.filter (fun r =>
    decide (r ∈ R) || R.any (fun r0 => L.any (fun c => (r0 ++ r == c) || (c ++ r == r0))))

/-- Computable Sardinas–Patterson `IsCode` checker over `[DecidableEq A]`. -/
def isCodeBool {A : Type*} [DecidableEq A] (L : List (List A)) : Bool :=
  if [] ∈ L then false
  else
    let S := allProperSuffixesList L
    let R0 := spInitList L S
    let Rfin := (spStepList L S)^[S.length] R0
    !(Rfin.any (fun r => decide (r ∈ L)))

theorem isCodeBool_iff {A : Type*} [DecidableEq A] (L : List (List A)) :
    isCodeBool L = true ↔ IsCode ({w : List A | w ∈ L} : Set (List A)) := by
  classical
  let C : Set (List A) := {w | w ∈ L}
  let S : List (List A) := allProperSuffixesList L
  let R0 : List (List A) := spInitList L S
  let m : ℕ := S.length
  let Rfin : List (List A) := (spStepList L S)^[m] R0
  have hS_mem : ∀ r, r ∈ S ↔ r ≠ [] ∧ ∃ c ∈ L, ∃ p : List A, p ≠ [] ∧ p ++ r = c :=
    mem_allProperSuffixesList L
  have hS_sub_R : ∀ k, (spStepList L S)^[k] R0 ⊆ S := by
    intro k
    cases k with
    | zero => exact fun r hr => (List.mem_filter.mp hr).1
    | succ k =>
      rw [Function.iterate_succ_apply']
      intro r hr
      exact (List.mem_filter.mp hr).1
  have hR_mono : ∀ k r, r ∈ (spStepList L S)^[k] R0 → r ∈ (spStepList L S)^[k + 1] R0 := by
    intro k r hr
    rw [Function.iterate_succ_apply']
    have hrS : r ∈ S := hS_sub_R k hr
    dsimp [spStepList]
    rw [List.mem_filter]
    exact ⟨hrS, by simp [hr]⟩
  have hR_mono_le : ∀ j k, j ≤ k → ∀ r,
      r ∈ (spStepList L S)^[j] R0 → r ∈ (spStepList L S)^[k] R0 := by
    intro j k hjk r hr
    induction hjk with
    | refl => exact hr
    | step _ ih => exact hR_mono _ r ih
  change (if [] ∈ L then false else !(Rfin.any (fun r => decide (r ∈ L)))) = true ↔ IsCode C
  constructor
  · intro hsp
    have hnil : [] ∉ L := by
      intro h0
      rw [ite_eq_left h0] at hsp
      cases hsp
    have hno_L : ∀ r ∈ Rfin, r ∉ L := by
      simp only [hnil, ↓reduceIte, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hsp
      exact hsp
    have hfixed : spStepList L S Rfin ⊆ Rfin := by
      by_contra hnot
      have hex : ∃ r, r ∈ spStepList L S Rfin ∧ r ∉ Rfin := by
        by_contra hno
        apply hnot
        intro r hr
        by_contra hr'
        exact hno ⟨r, hr, hr'⟩
      have hstrict : ∀ j ≤ m, ((spStepList L S)^[j] R0).toFinset ⊂
          ((spStepList L S)^[j + 1] R0).toFinset := by
        intro j hj
        have hsub : ((spStepList L S)^[j] R0).toFinset ⊆ ((spStepList L S)^[j + 1] R0).toFinset := by
          intro x hx; rw [List.mem_toFinset] at hx ⊢; exact hR_mono j x hx
        rw [Finset.ssubset_iff_of_subset hsub]
        by_contra heq_step
        push Not at heq_step
        have hstep_sub : spStepList L S ((spStepList L S)^[j] R0) ⊆ (spStepList L S)^[j] R0 := by
          intro x hx
          have : x ∈ ((spStepList L S)^[j + 1] R0).toFinset := by
            rw [List.mem_toFinset, Function.iterate_succ_apply']; exact hx
          exact List.mem_toFinset.mp (heq_step x this)
        have hstab : ∀ d, (spStepList L S)^[j + d] R0 ⊆ (spStepList L S)^[j] R0 := by
          intro d
          induction d with
          | zero => exact List.Subset.refl _
          | succ d ihd =>
            rw [← Nat.add_assoc, Function.iterate_succ_apply']
            intro x hx
            dsimp [spStepList] at hx
            rw [List.mem_filter] at hx
            have hx' : x ∈ spStepList L S ((spStepList L S)^[j] R0) := by
              dsimp [spStepList]; rw [List.mem_filter]
              refine ⟨hx.1, ?_⟩
              simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hx ⊢
              rcases hx.2 with h1 | ⟨r0, hr0, c, hc, h2⟩
              · left; exact ihd h1
              · right; exact ⟨r0, ihd hr0, c, hc, h2⟩
            exact hstep_sub hx'
        have hm_sub : Rfin ⊆ (spStepList L S)^[j] R0 := by
          dsimp [Rfin]
          have : m = j + (m - j) := by omega
          rw [this]; exact hstab (m - j)
        have hfin_eq : spStepList L S Rfin ⊆ Rfin := by
          intro x hx
          dsimp [spStepList] at hx
          rw [List.mem_filter] at hx
          have hx' : x ∈ spStepList L S ((spStepList L S)^[j] R0) := by
            dsimp [spStepList]; rw [List.mem_filter]
            refine ⟨hx.1, ?_⟩
            simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hx ⊢
            rcases hx.2 with h1 | ⟨r0, hr0, c, hc, h2⟩
            · left; exact hm_sub h1
            · right; exact ⟨r0, hm_sub hr0, c, hc, h2⟩
          exact hR_mono_le j m hj x (hstep_sub hx')
        rcases hex with ⟨r, hr1, hr2⟩
        exact hr2 (hfin_eq hr1)
      have hcard_lb : ∀ j ≤ m + 1, j ≤ ((spStepList L S)^[j] R0).toFinset.card := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          have hlt := Finset.card_lt_card (hstrict j (by omega))
          have := ih (by omega)
          omega
      have hm1 := hcard_lb (m + 1) (le_refl _)
      have hsubS : ((spStepList L S)^[m + 1] R0).toFinset ⊆ S.toFinset := by
        intro x hx; rw [List.mem_toFinset] at hx ⊢; exact hS_sub_R (m + 1) hx
      have hleS := Finset.card_le_card hsubS
      have hS_card : S.toFinset.card ≤ m := List.toFinset_card_le S
      omega
    refine ⟨fun x hx => fun h0 => hnil (h0 ▸ hx), ?_⟩
    by_contra hbad
    push Not at hbad
    let P : ℕ → Prop := fun n => ∃ xs ys : List (List A),
      xs.length + ys.length = n ∧ (∀ x ∈ xs, x ∈ L) ∧ (∀ y ∈ ys, y ∈ L) ∧
        xs.flatten = ys.flatten ∧ xs ≠ ys
    have hP : ∃ n, P n := by
      rcases hbad with ⟨xs, ys, h1, h2, hflat, hne⟩
      exact ⟨xs.length + ys.length, xs, ys, rfl, h1, h2, hflat, hne⟩
    let nmin := Nat.find hP
    obtain ⟨xs, ys, hlen, hxs, hys, hflat, hne⟩ := Nat.find_spec hP
    have hmin : ∀ xs' ys' : List (List A),
        (∀ x ∈ xs', x ∈ L) → (∀ y ∈ ys', y ∈ L) →
        xs'.flatten = ys'.flatten → xs' ≠ ys' → nmin ≤ xs'.length + ys'.length :=
      fun xs' ys' h1 h2 hf hn => Nat.find_min' hP ⟨xs', ys', rfl, h1, h2, hf, hn⟩
    have hres_contra : ∀ (k : ℕ) (xs' ys' : List (List A)) (r : List A),
        xs'.length + ys'.length = k →
        (∀ x ∈ xs', x ∈ L) → (∀ y ∈ ys', y ∈ L) →
        r ∈ Rfin → xs'.flatten = r ++ ys'.flatten → False := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro xs' ys' r hk hxs' hys' hr hflat'
        have hr_ne : r ≠ [] := ((hS_mem r).mp (hS_sub_R m hr)).1
        cases xs' with
        | nil =>
          simp only [List.flatten_nil] at hflat'
          have : r = [] := (List.append_eq_nil_iff.mp hflat'.symm).1
          exact hr_ne this
        | cons c xs'' =>
          simp only [List.flatten_cons] at hflat'
          have hcL : c ∈ L := hxs' c (by simp)
          have hxs'' : ∀ x ∈ xs'', x ∈ L := fun x hx => hxs' x (by simp [hx])
          rcases lt_trichotomy c.length r.length with hlt | heq | hgt
          · rcases List.append_eq_append_iff.mp hflat' with ⟨t, ht1, ht2⟩ | ⟨t, ht1, ht2⟩
            · have ht_ne : t ≠ [] := by
                intro h0; subst h0; have := congrArg List.length ht1; simp at this; omega
              have hrS : r ∈ S := hS_sub_R m hr
              obtain ⟨_, w, hwL, p, hpne, hpw⟩ := (hS_mem r).mp hrS
              have htS : t ∈ S := (hS_mem t).mpr ⟨ht_ne, w, hwL, p ++ c, by simp [hpne], by
                rw [List.append_assoc, ← ht1, hpw]⟩
              have htR : t ∈ Rfin := by
                apply hfixed
                dsimp [spStepList]
                rw [List.mem_filter]
                refine ⟨htS, ?_⟩
                simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
                right
                exact ⟨r, hr, c, hcL, Or.inr ht1.symm⟩
              simp only [List.length_cons] at hk
              exact ih (xs''.length + ys'.length) (by omega) xs'' ys' t rfl hxs'' hys' htR ht2
            · have hclen := congrArg List.length ht1; simp at hclen; omega
          · have hcr : c = r := by
              have htake := congrArg (List.take c.length) hflat'
              simpa [heq] using htake
            exact hno_L r hr (hcr ▸ hcL)
          · rcases List.append_eq_append_iff.mp hflat' with ⟨t, ht1, ht2⟩ | ⟨t, ht1, ht2⟩
            · have hclen := congrArg List.length ht1; simp at hclen; omega
            · have ht_ne : t ≠ [] := by
                intro h0; subst h0; have := congrArg List.length ht1; simp at this; omega
              have htS : t ∈ S := (hS_mem t).mpr ⟨ht_ne, c, hcL, r, hr_ne, ht1.symm⟩
              have htR : t ∈ Rfin := by
                apply hfixed
                dsimp [spStepList]
                rw [List.mem_filter]
                refine ⟨htS, ?_⟩
                simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
                right
                exact ⟨r, hr, c, hcL, Or.inl ht1.symm⟩
              simp only [List.length_cons] at hk
              exact ih (ys'.length + xs''.length) (by omega) ys' xs'' t rfl hys' hxs'' htR ht2
    cases xs with
    | nil =>
      cases ys with
      | nil => exact hne rfl
      | cons y ys' =>
        simp only [List.flatten_nil, List.flatten_cons] at hflat
        have hy0 : y = [] := (List.append_eq_nil_iff.mp hflat.symm).1
        exact hnil (hy0 ▸ hys y (by simp))
    | cons x xs' =>
      cases ys with
      | nil =>
        simp only [List.flatten_cons, List.flatten_nil] at hflat
        have hx0 : x = [] := (List.append_eq_nil_iff.mp hflat).1
        exact hnil (hx0 ▸ hxs x (by simp))
      | cons y ys' =>
        by_cases hxy : x = y
        · subst hxy
          simp only [List.flatten_cons] at hflat
          have htail := List.append_cancel_left hflat
          have hne' : xs' ≠ ys' := fun h => hne (congrArg (List.cons x) h)
          have hle := hmin xs' ys' (fun z hz => hxs z (by simp [hz]))
            (fun z hz => hys z (by simp [hz])) htail hne'
          simp only [List.length_cons] at hlen; omega
        · simp only [List.flatten_cons] at hflat
          have hxL : x ∈ L := hxs x (by simp)
          have hyL : y ∈ L := hys y (by simp)
          have hx_ne : x ≠ [] := fun h0 => hnil (h0 ▸ hxL)
          have hy_ne : y ≠ [] := fun h0 => hnil (h0 ▸ hyL)
          have hxs' : ∀ z ∈ xs', z ∈ L := fun z hz => hxs z (by simp [hz])
          have hys' : ∀ z ∈ ys', z ∈ L := fun z hz => hys z (by simp [hz])
          rcases List.append_eq_append_iff.mp hflat with ⟨r, hr1, hr2⟩ | ⟨r, hr1, hr2⟩
          · have hr_ne : r ≠ [] := by
              intro h0; subst h0; exact hxy (by simpa using hr1.symm)
            have hrS : r ∈ S := (hS_mem r).mpr ⟨hr_ne, y, hyL, x, hx_ne, hr1.symm⟩
            have hrR0 : r ∈ R0 := by
              dsimp [R0, spInitList]; rw [List.mem_filter]
              refine ⟨hrS, ?_⟩
              simp only [List.any_eq_true, beq_iff_eq]
              exact ⟨x, hxL, y, hyL, hr1.symm⟩
            exact hres_contra (xs'.length + ys'.length) xs' ys' r rfl hxs' hys'
              (hR_mono_le 0 m (Nat.zero_le _) r hrR0) hr2
          · have hr_ne : r ≠ [] := by
              intro h0; subst h0; exact hxy (by simpa using hr1)
            have hrS : r ∈ S := (hS_mem r).mpr ⟨hr_ne, x, hxL, y, hy_ne, hr1.symm⟩
            have hrR0 : r ∈ R0 := by
              dsimp [R0, spInitList]; rw [List.mem_filter]
              refine ⟨hrS, ?_⟩
              simp only [List.any_eq_true, beq_iff_eq]
              exact ⟨y, hyL, x, hxL, hr1.symm⟩
            exact hres_contra (ys'.length + xs'.length) ys' xs' r rfl hys' hxs'
              (hR_mono_le 0 m (Nat.zero_le _) r hrR0) hr2
  · intro hcode
    have hnil : [] ∉ L := fun h0 => hcode.ne_nil h0 rfl
    simp only [hnil, ↓reduceIte, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
    have hinv : ∀ k r, r ∈ (spStepList L S)^[k] R0 →
        ∃ xs ys : List (List A),
          (∀ x ∈ xs, x ∈ L) ∧ (∀ y ∈ ys, y ∈ L) ∧
          xs ≠ [] ∧ ys ≠ [] ∧ xs.head? ≠ ys.head? ∧ xs.flatten ++ r = ys.flatten := by
      intro k
      induction k with
      | zero =>
        intro r hr
        dsimp [R0, spInitList] at hr
        rw [List.mem_filter] at hr
        have hr_ne : r ≠ [] := ((hS_mem r).mp hr.1).1
        simp only [List.any_eq_true, beq_iff_eq] at hr
        rcases hr.2 with ⟨c1, hc1, c2, hc2, h12⟩
        have hc_ne : c1 ≠ c2 := by
          intro h0; subst h0
          have := congrArg List.length h12
          simp only [List.length_append] at this
          have := List.length_pos_of_ne_nil hr_ne
          omega
        exact ⟨[c1], [c2], fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact hc1,
          fun z hz => by simp only [List.mem_singleton] at hz; subst hz; exact hc2,
          by simp, by simp, by simpa using hc_ne, by simpa using h12⟩
      | succ k ih =>
        intro r hr
        rw [Function.iterate_succ_apply'] at hr
        dsimp [spStepList] at hr
        rw [List.mem_filter] at hr
        simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
        rcases hr.2 with hr_old | ⟨r0, hr0, c, hc, hstep⟩
        · exact ih r hr_old
        · obtain ⟨xs, ys, hxs, hys, hxs_ne, hys_ne, hhd, hflat⟩ := ih r0 hr0
          rcases hstep with h1 | h2
          · refine ⟨ys, xs ++ [c], hys, fun z hz => ?_, hys_ne, by simp, ?_, ?_⟩
            · rcases List.mem_append.mp hz with hz | hz
              · exact hxs z hz
              · simp only [List.mem_singleton] at hz; exact hz ▸ hc
            · cases xs with
              | nil => exact absurd rfl hxs_ne
              | cons x xs' => simpa [Ne.symm] using Ne.symm hhd
            · rw [List.flatten_append, List.flatten_singleton, ← h1, ← List.append_assoc, hflat]
          · refine ⟨xs ++ [c], ys, fun z hz => ?_, hys, by simp, hys_ne, ?_, ?_⟩
            · rcases List.mem_append.mp hz with hz | hz
              · exact hxs z hz
              · simp only [List.mem_singleton] at hz; exact hz ▸ hc
            · cases xs with
              | nil => exact absurd rfl hxs_ne
              | cons x xs' => simpa using hhd
            · rw [List.flatten_append, List.flatten_singleton, List.append_assoc, h2, hflat]
    intro r hr hrL
    obtain ⟨xs, ys, hxs, hys, hxs_ne, _, hhd, hflat⟩ := hinv m r hr
    have hxs' : ∀ z ∈ xs ++ [r], z ∈ C := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hxs z hz
      · simp only [List.mem_singleton] at hz; exact hz ▸ hrL
    have heq_list := hcode.unique hxs' hys (by simpa [List.flatten_append] using hflat)
    have hhd_eq := congrArg List.head? heq_list
    cases xs with
    | nil => exact absurd rfl hxs_ne
    | cons x xs' => simp only [List.cons_append, List.head?_cons] at hhd_eq; exact hhd hhd_eq

end ComputableSardinasPatterson

section KraftAndMaximalCap3Check

/-- Scaled natural-number Kraft sum `∑_{w ∈ C} q^(L - |w|)`. -/
def kraftSumNat {A : Type*} (q L : ℕ) (C : List (List A)) : ℕ :=
  (C.map (fun w => q ^ (L - w.length))).sum

private lemma length_le_foldr_max {A : Type*} (C : List (List A)) :
    ∀ w ∈ C, w.length ≤ (C.map List.length).foldr max 0 := by
  induction C with
  | nil => intro w hw; simp at hw
  | cons x xs ih =>
    intro w hw
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hw with rfl | hw
    · exact le_max_left _ _
    · exact le_trans (ih w hw) (le_max_right _ _)

private lemma kraftSumNat_eq_sum_toFinset {A : Type*} [DecidableEq A]
    (q L : ℕ) {C : List (List A)} (hnd : C.Nodup) :
    kraftSumNat q L C = ∑ w ∈ C.toFinset, q ^ (L - w.length) := by
  dsimp [kraftSumNat]
  induction C with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hnd.1
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnot]
    rw [ih hnd.2]

/-- Computable verifier for `C` being a nodup finite maximal cap-3 code containing `D`. -/
def isMaximalCap3Check {A : Type*} [DecidableEq A] (q : ℕ) (a : A)
    (D C : List (List A)) : Bool :=
  decide C.Nodup &&
  D.all (fun w => decide (w ∈ C)) &&
  C.all (fun w => decide (nonACount a w ≤ 3)) &&
  isCodeBool C &&
  let L := (C.map List.length).foldr max 0
  decide (kraftSumNat q L C = q ^ L)

theorem isMaximalCap3Check_iff {A : Type*} [Fintype A] [DecidableEq A]
    (a : A) (D C : List (List A)) :
    isMaximalCap3Check (Fintype.card A) a D C = true ↔
      C.Nodup ∧ (∀ w ∈ D, w ∈ C) ∧ (∀ w ∈ C, nonACount a w ≤ 3) ∧
        IsMaximalCode ({w : List A | w ∈ C} : Set (List A)) := by
  have : Nonempty A := ⟨a⟩
  let L : ℕ := (C.map List.length).foldr max 0
  have hset : ({w : List A | w ∈ C} : Set (List A)) = (C.toFinset : Set (List A)) := by
    ext w; simp
  have hlen : ∀ w ∈ C.toFinset, w.length ≤ L := fun w hw =>
    length_le_foldr_max C w (List.mem_toFinset.mp hw)
  simp only [isMaximalCap3Check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    isCodeBool_iff]
  constructor
  · rintro ⟨⟨⟨⟨hnd, hD⟩, hcap⟩, hcode⟩, hkraft⟩
    rw [kraftSumNat_eq_sum_toFinset _ _ hnd] at hkraft
    rw [hset] at hcode ⊢
    exact ⟨hnd, hD, hcap, (isMaximalCode_iff_kraftSum C.toFinset L hlen).mpr ⟨hcode, hkraft⟩⟩
  · rintro ⟨hnd, hD, hcap, hmax⟩
    rw [hset] at hmax
    obtain ⟨hcode, hkraft⟩ := (isMaximalCode_iff_kraftSum C.toFinset L hlen).mp hmax
    rw [← kraftSumNat_eq_sum_toFinset _ _ hnd] at hkraft
    rw [hset]
    exact ⟨⟨⟨⟨hnd, hD⟩, hcap⟩, hcode⟩, hkraft⟩

end KraftAndMaximalCap3Check

section BoundedCap3Solver

/-- All words of exact length `k` over `alpha`. -/
def wordsOfLen {A : Type*} (alpha : List A) : ℕ → List (List A)
  | 0 => [[]]
  | k + 1 => (wordsOfLen alpha k).flatMap (fun w => alpha.map (fun c => c :: w))

/-- All words of length `≤ L` over `alpha`. -/
def wordsOfLenLe {A : Type*} (alpha : List A) : ℕ → List (List A)
  | 0 => [[]]
  | L + 1 => wordsOfLenLe alpha L ++ wordsOfLen alpha (L + 1)

private theorem mem_wordsOfLen {A : Type*} (alpha : List A) (k : ℕ) (w : List A) :
    w ∈ wordsOfLen alpha k ↔ w.length = k ∧ ∀ c ∈ w, c ∈ alpha := by
  induction k generalizing w with
  | zero =>
    simp only [wordsOfLen, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by simp at h⟩
    · rintro ⟨h, _⟩; exact h
  | succ k ih =>
    simp only [wordsOfLen, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨u, hu, c, hc, rfl⟩
      obtain ⟨hu_len, hu_mem⟩ := (ih u).mp hu
      refine ⟨by simp [hu_len], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact hu_mem x hx
    · rintro ⟨hlen, hmem⟩
      cases w with
      | nil => simp at hlen
      | cons c u =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        refine ⟨u, (ih u).mpr ⟨hlen, fun x hx => hmem x (by simp [hx])⟩,
          c, hmem c (by simp), rfl⟩

private theorem nodup_wordsOfLen {A : Type*} {alpha : List A} (hnd : alpha.Nodup) (k : ℕ) :
    (wordsOfLen alpha k).Nodup := by
  induction k with
  | zero => simp [wordsOfLen]
  | succ k ih =>
    simp only [wordsOfLen]
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => List.Nodup.map (fun c₁ c₂ h => (List.cons.inj h).1) hnd, ?_⟩
    exact ih.pairwise_of_forall_ne fun u₁ _ u₂ _ hne w hw₁ hw₂ => by
      rcases List.mem_map.mp hw₁ with ⟨c₁, _, rfl⟩
      rcases List.mem_map.mp hw₂ with ⟨c₂, _, heq⟩
      exact hne (List.cons.inj heq).2.symm

private theorem mem_wordsOfLenLe {A : Type*} (alpha : List A) (L : ℕ) (w : List A) :
    w ∈ wordsOfLenLe alpha L ↔ w.length ≤ L ∧ ∀ c ∈ w, c ∈ alpha := by
  induction L with
  | zero =>
    simp only [wordsOfLenLe, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => by simp at h⟩
    · rintro ⟨h, _⟩; exact h
  | succ L ih =>
    simp only [wordsOfLenLe, List.mem_append, ih, mem_wordsOfLen]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h2⟩
    · rintro ⟨hlen, hmem⟩
      rcases Nat.lt_or_eq_of_le hlen with hlt | heq
      · exact Or.inl ⟨by omega, hmem⟩
      · exact Or.inr ⟨heq, hmem⟩

private theorem nodup_wordsOfLenLe {A : Type*} {alpha : List A} (hnd : alpha.Nodup) (L : ℕ) :
    (wordsOfLenLe alpha L).Nodup := by
  induction L with
  | zero => simp [wordsOfLenLe]
  | succ L ih =>
    simp only [wordsOfLenLe]
    rw [List.nodup_append]
    refine ⟨ih, nodup_wordsOfLen hnd (L + 1), ?_⟩
    intro w₁ hw1 w₂ hw2 heq
    subst heq
    have h1 := ((mem_wordsOfLenLe alpha L w₁).mp hw1).1
    have h2 := ((mem_wordsOfLen alpha (L + 1) w₁).mp hw2).1
    omega

/-- Computable bounded candidate universe of nonempty cap-3 words of run length `≤ R`
    and word length `≤ 4 * R + 3` for `R = 2 * H + 2 * (2 * H)^2 + 8 * (2 * H) + 1`. -/
def cap3WordsBounded {A : Type*} [DecidableEq A] (alpha : List A) (a : A)
    (D : List (List A)) : List (List A) :=
  let H := finHeightBound a D
  let N := 2 * H
  let R := 2 * H + 2 * N ^ 2 + 8 * N + 1
  let L := 4 * R + 3
  (wordsOfLenLe alpha L).filter
    (fun w => decide (w ≠ [] ∧ nonACount a w ≤ 3 ∧ maxARun a w ≤ R))

private theorem nodup_cap3WordsBounded {A : Type*} [DecidableEq A] {alpha : List A}
    (hnd : alpha.Nodup) (a : A) (D : List (List A)) :
    (cap3WordsBounded alpha a D).Nodup :=
  (nodup_wordsOfLenLe hnd _).filter _

/-- Computable cap-3 code completion solver over an explicit alphabet enumeration `alpha`. -/
def solveCap3Alpha {A : Type*} [DecidableEq A] (alpha : List A) (a : A)
    (D : List (List A)) : Option (List (List A)) :=
  let U := cap3WordsBounded alpha a D
  U.sublists.find? (fun C => isMaximalCap3Check alpha.length a D C)

/-- Computable cap-3 code completion solver over `Fin A_size` with `a = 0`. -/
def solveCap3 (A_size : ℕ) (hA : 1 ≤ A_size) (D : List (List (Fin A_size))) :
    Option (List (List (Fin A_size))) :=
  solveCap3Alpha (List.finRange A_size) ⟨0, hA⟩ D

private theorem alpha_length_eq_card {A : Type*} [Fintype A] [DecidableEq A]
    {alpha : List A} (hmem : ∀ c : A, c ∈ alpha) (hnd : alpha.Nodup) :
    alpha.length = Fintype.card A := by
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  exact Finset.eq_univ_iff_forall.mpr (fun c => List.mem_toFinset.mpr (hmem c))

theorem solveCap3Alpha_sound {A : Type*} [Fintype A] [DecidableEq A]
    (alpha : List A) (hmem : ∀ c : A, c ∈ alpha) (hnd : alpha.Nodup)
    (a : A) (D C : List (List A))
    (hres : solveCap3Alpha alpha a D = some C) :
    C.Nodup ∧ IsMaximalCode ({w : List A | w ∈ C} : Set (List A)) ∧
      (∀ w ∈ D, w ∈ C) ∧ (∀ w ∈ C, nonACount a w ≤ 3) := by
  dsimp [solveCap3Alpha] at hres
  have hcheck : isMaximalCap3Check alpha.length a D C = true := List.find?_some hres
  rw [alpha_length_eq_card hmem hnd, isMaximalCap3Check_iff] at hcheck
  exact ⟨hcheck.1, hcheck.2.2.2, hcheck.2.1, hcheck.2.2.1⟩

theorem solveCap3Alpha_isSome_iff {A : Type*} [Fintype A] [DecidableEq A]
    (alpha : List A) (hmem : ∀ c : A, c ∈ alpha) (hnd : alpha.Nodup)
    (a : A) (D : List (List A)) :
    (solveCap3Alpha alpha a D).isSome = true ↔
      HasCapCompletion a 3 ({w : List A | w ∈ D} : Set (List A)) := by
  constructor
  · intro hsome
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨_, hmax, hDC, hcap⟩ := solveCap3Alpha_sound alpha hmem hnd a D C hC
    exact ⟨{w | w ∈ C}, List.finite_toSet C, hmax, hDC, hcap⟩
  · intro hex
    classical
    let X : Set (List A) := {w | w ∈ D}
    have hXfin : X.Finite := List.finite_toSet D
    obtain ⟨n, hn1, hn2H, hord⟩ := thm_order a hXfin hex
    obtain ⟨C₀, hC₀_max, hXC₀, hC₀_cap, _, hC₀_run, hC₀_len⟩ :=
      prop_runs_card_bound a hXfin hord
    let H := finHeightBound a D
    let N := 2 * H
    let R := 2 * H + 2 * N ^ 2 + 8 * N + 1
    let L := 4 * R + 3
    have hH_eq : heightBound a X = H := heightBound_eq_finHeightBound a D
    have hn_le_N : n ≤ N := by dsimp [N, H]; omega
    have hn2_le : n ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hn_le_N 2
    have hR_le : 2 * heightBound a X + 2 * n ^ 2 + 8 * n + 1 ≤ R := by
      dsimp [R]; rw [hH_eq]; omega
    have hL_le : 4 * (2 * heightBound a X + 2 * n ^ 2 + 8 * n + 1) + 3 ≤ L := by
      dsimp [L]; omega
    let U := cap3WordsBounded alpha a D
    let C := U.filter (fun w => decide (w ∈ C₀))
    have hC_sub : List.Sublist C U := List.filter_sublist
    have hC_mem : ∀ w, w ∈ C ↔ w ∈ C₀ := by
      intro w
      simp only [C, U, cap3WordsBounded, List.mem_filter, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro hwC₀
        refine ⟨⟨(mem_wordsOfLenLe alpha L w).mpr ⟨le_trans (hC₀_len w hwC₀) hL_le,
            fun c _ => hmem c⟩,
          hC₀_max.isCode.ne_nil hwC₀, hC₀_cap w hwC₀, le_trans (hC₀_run w hwC₀) hR_le⟩, hwC₀⟩
    have hC_set : ({w : List A | w ∈ C} : Set (List A)) = (C₀ : Set (List A)) := by
      ext w
      exact hC_mem w
    have hC_nodup : C.Nodup := (nodup_cap3WordsBounded hnd a D).filter _
    have hcheck : isMaximalCap3Check alpha.length a D C = true := by
      rw [alpha_length_eq_card hmem hnd, isMaximalCap3Check_iff]
      refine ⟨hC_nodup, fun w hw => (hC_mem w).mpr (hXC₀ w hw),
        fun w hw => hC₀_cap w ((hC_mem w).mp hw), ?_⟩
      rw [hC_set]
      exact hC₀_max
    have hmem_sub : C ∈ U.sublists := List.mem_sublists.mpr hC_sub
    dsimp [solveCap3Alpha]
    cases hfind : U.sublists.find? (fun C' => isMaximalCap3Check alpha.length a D C') with
    | some _ => rfl
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind C hmem_sub
      exact hnone hcheck

theorem thm_order_decidable_reconstruct_alpha {A : Type*} [Fintype A] [DecidableEq A]
    (alpha : List A) (hmem : ∀ c : A, c ∈ alpha) (hnd : alpha.Nodup)
    (a : A) (D : List (List A)) :
    ((solveCap3Alpha alpha a D).isSome = true ↔
      HasCapCompletion a 3 ({w : List A | w ∈ D} : Set (List A))) ∧
    (∀ C, solveCap3Alpha alpha a D = some C →
      C.Nodup ∧
      IsMaximalCode ({w : List A | w ∈ C} : Set (List A)) ∧
      (∀ w ∈ D, w ∈ C) ∧
      (∀ w ∈ C, nonACount a w ≤ 3)) :=
  ⟨solveCap3Alpha_isSome_iff alpha hmem hnd a D,
   fun C hC => solveCap3Alpha_sound alpha hmem hnd a D C hC⟩

theorem solveCap3_sound (A_size : ℕ) (hA : 1 ≤ A_size)
    (D C : List (List (Fin A_size)))
    (hres : solveCap3 A_size hA D = some C) :
    C.Nodup ∧ IsMaximalCode ({w : List (Fin A_size) | w ∈ C} : Set (List (Fin A_size))) ∧
      (∀ w ∈ D, w ∈ C) ∧ (∀ w ∈ C, nonACount (⟨0, hA⟩ : Fin A_size) w ≤ 3) :=
  solveCap3Alpha_sound (List.finRange A_size) List.mem_finRange (List.nodup_finRange A_size)
    ⟨0, hA⟩ D C hres

theorem solveCap3_isSome_iff (A_size : ℕ) (hA : 1 ≤ A_size)
    (D : List (List (Fin A_size))) :
    (solveCap3 A_size hA D).isSome = true ↔
      HasCapCompletion (⟨0, hA⟩ : Fin A_size) 3
        ({w : List (Fin A_size) | w ∈ D} : Set (List (Fin A_size))) :=
  solveCap3Alpha_isSome_iff (List.finRange A_size) List.mem_finRange (List.nodup_finRange A_size)
    ⟨0, hA⟩ D

/-- Computable `Decidable` instance for cap-3 finite maximal code completion over `Fin A_size`. -/
def decidable_hasCapCompletion3 (A_size : ℕ) (hA : 1 ≤ A_size)
    (D : List (List (Fin A_size))) :
    Decidable (HasCapCompletion (⟨0, hA⟩ : Fin A_size) 3
      ({w : List (Fin A_size) | w ∈ D} : Set (List (Fin A_size)))) :=
  decidable_of_iff _ (solveCap3_isSome_iff A_size hA D)

theorem thm_order_decidable_reconstruct (A_size : ℕ) (hA : 1 ≤ A_size)
    (D : List (List (Fin A_size))) :
    ((solveCap3 A_size hA D).isSome = true ↔
      HasCapCompletion (⟨0, hA⟩ : Fin A_size) 3
        ({w : List (Fin A_size) | w ∈ D} : Set (List (Fin A_size)))) ∧
    (∀ C, solveCap3 A_size hA D = some C →
      C.Nodup ∧
      IsMaximalCode ({w : List (Fin A_size) | w ∈ C} : Set (List (Fin A_size))) ∧
      (∀ w ∈ D, w ∈ C) ∧
      (∀ w ∈ C, nonACount (⟨0, hA⟩ : Fin A_size) w ≤ 3)) :=
  ⟨solveCap3_isSome_iff A_size hA D, fun C hC => solveCap3_sound A_size hA D C hC⟩

end BoundedCap3Solver

end SharpCubicCodeCompletion
