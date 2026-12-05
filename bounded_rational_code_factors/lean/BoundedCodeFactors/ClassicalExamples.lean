import BoundedCodeFactors.WeightedMass
import BoundedCodeFactors.RationalSeries
import Mathlib.Tactic.Linarith

/-!
# Classical Examples, Unary/Rational Remarks, and Unbounded Dense Factors

This module formalizes the classical examples and remarks from §1 and §7 of the combined report:
- **§1 (Unary maximal code):** Any maximal code over a subsingleton alphabet is a singleton
  `{a^m}` (`m > 0`), and admits the bounded thin rational factorization
  `{a^m} - 1 = (1 + a + ⋯ + a^{m-1})(a - 1) * 1`.
- **§7.1 (Prefix, suffix, and bifix codes):** Characteristic factorizations for thin maximal
  prefix and suffix codes via `properPrefixes K` and `properSuffixes K`, and the classical
  bifix tower identity `K - 1 = (A - 1)(T(A - 1) + e)` where `0 < e` is the degree and `T` is
  bounded and supported on `internalFactors K` (hence thin).
- **§7.2 (Unbounded dense context choice for `K = A³`):** Taking `S₃ = 1 + A + A⁵` gives
  `A³ - 1 = P₃ (A - 1) S₃` with `P₃ = (1 - (A² - A³))^*`, where `P₃` is `ℤ`-rational,
  `S₃` is bounded and thin, yet `P₃` is unbounded (both in `ℤ` and `ℂ`) and has dense support.
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open BoundedCodeFactors.WordBasis
open Computability

section UnaryRemark

theorem list_eq_replicate_of_subsingleton {A : Type*} (hsub : Subsingleton A)
    (a : A) (w : List A) : w = List.replicate w.length a := by
  refine List.eq_replicate_iff.mpr ⟨rfl, fun x _ => Subsingleton.elim x a⟩

private theorem flatten_replicate_replicate {A : Type*} (k m : ℕ) (a : A) :
    (List.replicate k (List.replicate m a)).flatten = List.replicate (k * m) a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, ← List.replicate_add, Nat.succ_mul, Nat.add_comm]

/-- Over a subsingleton alphabet, any maximal code is a singleton `{a^m}` with `0 < m`. -/
theorem unary_maximal_code_eq_singleton {A : Type*} [Fintype A] [Nonempty A]
    (hsub : Subsingleton A) {C : Set (List A)} (hC : IsMaximalCode C) :
    ∃ m : ℕ, 0 < m ∧ C = {List.replicate m (Classical.arbitrary A)} := by
  let a : A := Classical.arbitrary A
  have hne : C.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hcode : IsCode ({[a]} : Set (List A)) := isCode_singleton (by simp)
    have heq : ({[a]} : Set (List A)) = C := hC.2 {[a]} hcode (by simp [h])
    rw [h] at heq
    have : ([a] : List A) ∈ (∅ : Set (List A)) := heq ▸ Set.mem_singleton [a]
    exact this
  rcases hne with ⟨c, hc⟩
  have hc_ne : c ≠ [] := hC.isCode.ne_nil hc
  have hm : 0 < c.length := List.length_pos_iff.mpr hc_ne
  have hc_rep : c = List.replicate c.length a := list_eq_replicate_of_subsingleton hsub a c
  refine ⟨c.length, hm, ?_⟩
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hx
    have hx_ne : x ≠ [] := hC.isCode.ne_nil hx
    have hx_rep : x = List.replicate x.length a := list_eq_replicate_of_subsingleton hsub a x
    let ws₁ : List (List A) := List.replicate x.length c
    let ws₂ : List (List A) := List.replicate c.length x
    have hflat₁ : ws₁.flatten = List.replicate (x.length * c.length) a := by
      dsimp only [ws₁]
      conv_lhs => rw [hc_rep]
      rw [flatten_replicate_replicate]
    have hflat₂ : ws₂.flatten = List.replicate (c.length * x.length) a := by
      dsimp only [ws₂]
      conv_lhs => rw [hx_rep]
      rw [flatten_replicate_replicate]
    have hflat : ws₁.flatten = ws₂.flatten := by
      rw [hflat₁, hflat₂, Nat.mul_comm]
    have huniq : ws₁ = ws₂ := hC.isCode.unique
      (fun z hz => by
        simp only [ws₁, List.mem_replicate] at hz
        exact hz.2 ▸ hc)
      (fun z hz => by
        simp only [ws₂, List.mem_replicate] at hz
        exact hz.2 ▸ hx)
      hflat
    have hlen : x.length = c.length := by
      have := congrArg List.length huniq
      simpa [ws₁, ws₂] using this
    rw [hx_rep, hlen]
  · intro hx
    rw [hx, ← hc_rep]
    exact hc

/-- Cumulative power `wsAlphaLt A m = ∑_{k < m} (wsAlpha A)^k`. -/
private def wsAlphaLt (A : Type*) {R : Type*} [Semiring R] : ℕ → WordSeries A R
  | 0 => wsZero
  | m + 1 => wsAdd (wsAlphaLt A m) (wsPowAlpha A m)

private theorem wsPowAlpha_apply {A R : Type*} [Semiring R] (k : ℕ) (w : List A) :
    (wsPowAlpha A k : WordSeries A R) w = if w.length = k then 1 else 0 := by
  induction k generalizing w with
  | zero =>
    cases w <;> simp [wsPowAlpha, wsOne_apply]
  | succ k ih =>
    rw [wsPowAlpha, wsMul_wsAlpha_apply]
    cases w with
    | nil => simp
    | cons a u =>
      simp only [List.cons_ne_nil, ↓reduceIte, ih, List.length_dropLast, List.length_cons,
        Nat.add_sub_cancel, Nat.add_right_cancel_iff]

private theorem wsAlphaLt_apply {A R : Type*} [Semiring R] (m : ℕ) (w : List A) :
    (wsAlphaLt A m : WordSeries A R) w = if w.length < m then 1 else 0 := by
  induction m with
  | zero => simp [wsAlphaLt]
  | succ m ih =>
    rw [wsAlphaLt, wsAdd_apply, ih, wsPowAlpha_apply]
    by_cases hlt : w.length < m
    · have hne : w.length ≠ m := Nat.ne_of_lt hlt
      have hlt' : w.length < m + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hne, hlt']
    · by_cases heq : w.length = m
      · subst heq
        simp
      · have hnot : ¬ w.length < m + 1 := by omega
        simp [hlt, heq, hnot]

private theorem isRationalSeries_wsAlphaLt {A : Type*} (m : ℕ) :
    IsRationalSeries (wsAlphaLt A m : WordSeries A ℤ) := by
  induction m with
  | zero => exact isRationalSeries_wsZero
  | succ m ih => exact isRationalSeries_add ih (isRationalSeries_pow_wsAlpha m)

/-- For any `a : A` on a subsingleton alphabet and `m > 0`, `{a^m}` factors via
`P = 1 + a + ⋯ + a^{m-1}` and `Q = 1`, where `P` is `ℤ`-rational, bounded, and thin. -/
theorem unary_singleton_factorization {A : Type*} (hsub : Subsingleton A)
    (a : A) {m : ℕ} (hm : 0 < m) :
    let P : WordSeries A ℤ := fun w => if w.length < m then 1 else 0
    IsRationalSeries P ∧ IsBoundedInt P ∧ IsThin (wsSupport P) ∧
      wsSub (wsChar {List.replicate m a} : WordSeries A ℤ) wsOne =
        wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) wsOne := by
  let P : WordSeries A ℤ := fun w => if w.length < m then 1 else 0
  have hPeq : P = wsAlphaLt A m := by
    funext w
    exact (wsAlphaLt_apply m w).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change IsRationalSeries P
    rw [hPeq]
    exact isRationalSeries_wsAlphaLt m
  · refine ⟨1, fun w => ?_⟩
    dsimp only
    split_ifs <;> simp
  · refine ⟨List.replicate m a, ?_, fun w hw hfac => ?_⟩
    · intro hnil
      have := congrArg List.length hnil
      simp only [List.length_replicate, List.length_nil] at this
      omega
    · rcases hfac with ⟨p, s, rfl⟩
      simp only [mem_wsSupport] at hw
      have hwlen : (p ++ List.replicate m a ++ s).length < m := by
        by_contra hnot
        rw [if_neg hnot] at hw
        exact hw rfl
      simp only [List.length_append, List.length_replicate] at hwlen
      omega
  · change wsSub (wsChar {List.replicate m a} : WordSeries A ℤ) wsOne =
      wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) wsOne
    rw [wsMul_one]
    funext w
    rw [wsSub_apply, wsMul_sub, wsMul_one, wsSub_apply, wsMul_wsAlpha_apply]
    cases w with
    | nil =>
      have hne : ([] : List A) ≠ List.replicate m a := by
        intro h
        have := congrArg List.length h
        simp only [List.length_nil, List.length_replicate] at this
        omega
      rw [wsChar_not_mem (by simpa using hne), wsOne_nil]
      simp [P, hm]
    | cons b u =>
      have hmem : b :: u ∈ ({List.replicate m a} : Set (List A)) ↔ (b :: u).length = m := by
        simp only [Set.mem_singleton_iff]
        constructor
        · intro h
          rw [h, List.length_replicate]
        · intro hlen
          rw [list_eq_replicate_of_subsingleton hsub a (b :: u), hlen]
      simp only [List.cons_ne_nil, ↓reduceIte, wsOne_cons, sub_zero]
      by_cases hw : b :: u ∈ ({List.replicate m a} : Set (List A))
      · have hlen : u.length + 1 = m := by simpa using hmem.mp hw
        rw [wsChar_mem hw]
        dsimp only [P]
        simp only [List.length_dropLast, List.length_cons, Nat.add_sub_cancel]
        split_ifs <;> omega
      · have hne : u.length + 1 ≠ m := fun h => hw (hmem.mpr (by simpa using h))
        rw [wsChar_not_mem hw]
        dsimp only [P]
        simp only [List.length_dropLast, List.length_cons, Nat.add_sub_cancel]
        split_ifs <;> omega

end UnaryRemark

section PrefixSuffixBifix

def properPrefixes {A : Type*} (K : Set (List A)) : Set (List A) :=
  {r | ∃ s, s ≠ [] ∧ r ++ s ∈ K}

def properSuffixes {A : Type*} (K : Set (List A)) : Set (List A) :=
  {s | ∃ r, r ≠ [] ∧ r ++ s ∈ K}

def internalFactors {A : Type*} (K : Set (List A)) : Set (List A) :=
  {w | ∃ p q, p ≠ [] ∧ q ≠ [] ∧ p ++ w ++ q ∈ K}

private theorem nonempty_of_isMaximalCode {A : Type*} [Nonempty A]
    {K : Set (List A)} (hmax : IsMaximalCode K) : K.Nonempty := by
  let a : A := Classical.arbitrary A
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hcode : IsCode ({[a]} : Set (List A)) := isCode_singleton (by simp)
  have heq : ({[a]} : Set (List A)) = K := hmax.2 {[a]} hcode (by simp [h])
  rw [h] at heq
  have : ([a] : List A) ∈ (∅ : Set (List A)) := heq ▸ Set.mem_singleton [a]
  exact this

private theorem nil_mem_properPrefixes {A : Type*} [Nonempty A]
    {K : Set (List A)} (hK : IsCode K) (hmax : IsMaximalCode K) :
    [] ∈ properPrefixes K := by
  obtain ⟨c, hc⟩ := nonempty_of_isMaximalCode hmax
  exact ⟨c, hK.ne_nil hc, by simpa using hc⟩

private theorem nil_mem_properSuffixes {A : Type*} [Nonempty A]
    {K : Set (List A)} (hK : IsCode K) (hmax : IsMaximalCode K) :
    [] ∈ properSuffixes K := by
  obtain ⟨c, hc⟩ := nonempty_of_isMaximalCode hmax
  exact ⟨c, hK.ne_nil hc, by simpa using hc⟩

private theorem properPrefixes_disjoint {A : Type*} {K : Set (List A)}
    (hpref : IsPrefixCode K) : Disjoint (properPrefixes K) K := by
  rw [Set.disjoint_left]
  rintro r ⟨s, hs, hrs⟩ hrK
  have heq := hpref.2 r hrK (r ++ s) hrs ⟨s, rfl⟩
  have hlen := congrArg List.length heq
  simp only [List.length_append] at hlen
  have hnil : s = [] := List.length_eq_zero_iff.mp (by omega)
  exact hs hnil

private theorem properSuffixes_disjoint {A : Type*} {K : Set (List A)}
    (hsuf : IsSuffixCode K) : Disjoint (properSuffixes K) K := by
  rw [Set.disjoint_left]
  rintro s ⟨r, hr, hrs⟩ hsK
  have heq := hsuf.2 s hsK (r ++ s) hrs ⟨r, rfl⟩
  have hlen := congrArg List.length heq
  simp only [List.length_append] at hlen
  have hnil : r = [] := List.length_eq_zero_iff.mp (by omega)
  exact hr hnil

private theorem isThin_properPrefixes {A : Type*} {K : Set (List A)} (hthin : IsThin K) :
    IsThin (properPrefixes K) := by
  rcases hthin with ⟨v, hv, hno⟩
  refine ⟨v, hv, fun r ⟨s, _, hrs⟩ hfac => ?_⟩
  exact hno (r ++ s) hrs (hfac.trans (isFactor_append_left r s))

private theorem isThin_properSuffixes {A : Type*} {K : Set (List A)} (hthin : IsThin K) :
    IsThin (properSuffixes K) := by
  rcases hthin with ⟨v, hv, hno⟩
  refine ⟨v, hv, fun s ⟨r, _, hrs⟩ hfac => ?_⟩
  exact hno (r ++ s) hrs (hfac.trans (isFactor_append_right r s))

private theorem isThin_internalFactors {A : Type*} {K : Set (List A)} (hthin : IsThin K) :
    IsThin (internalFactors K) := by
  rcases hthin with ⟨v, hv, hno⟩
  refine ⟨v, hv, fun w ⟨p, q, _, _, hmem⟩ hfac => ?_⟩
  exact hno (p ++ w ++ q) hmem
    ((hfac.trans (isFactor_append_right p w)).trans (isFactor_append_left (p ++ w) q))

/-- Characteristic factorization of a thin maximal prefix code:
`K - 1 = R (A - 1) * 1` where `R = properPrefixes K` is thin. -/
theorem maximal_prefix_code_factorization {A : Type*} [Fintype A] [Nonempty A]
    {K : Set (List A)} (hpref : IsPrefixCode K) (hmax : IsMaximalCode K) (hthin : IsThin K) :
    wsSub (wsChar K : WordSeries A ℤ) wsOne =
      wsMul (wsMul (wsChar (properPrefixes K)) (wsSub (wsAlpha A) wsOne)) wsOne ∧
      IsThin (properPrefixes K) := by
  refine ⟨?_, isThin_properPrefixes hthin⟩
  rw [wsMul_one]
  have hnil_R : [] ∈ properPrefixes K := nil_mem_properPrefixes hpref.isCode hmax
  have hdisj := Set.disjoint_left.mp (properPrefixes_disjoint hpref)
  have hstep : ∀ (r : List A) (a : A),
      r ∈ properPrefixes K → r ++ [a] ∈ properPrefixes K ∪ K := by
    intro r a hr
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hnotR, hnotK⟩
    have hnew : IsPrefixCode (insert (r ++ [a]) K) := by
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · simp
        · exact hpref.1 x hx
      · intro x hx y hy hxy
        rcases Set.mem_insert_iff.mp hx with rfl | hx <;>
          rcases Set.mem_insert_iff.mp hy with rfl | hy
        · rfl
        · exfalso
          rcases hxy with ⟨t, ht⟩
          cases t with
          | nil =>
            rw [List.append_nil] at ht
            exact hnotK (ht ▸ hy)
          | cons b t' =>
            exact hnotR ⟨b :: t', by simp, ht ▸ hy⟩
        · exfalso
          rcases hxy with ⟨t, ht⟩
          have ht_ne : t ≠ [] := by
            intro htn
            subst htn
            rw [List.append_nil] at ht
            exact hnotK (ht ▸ hx)
          have hx_len : x.length ≤ r.length := by
            have hlen := congrArg List.length ht
            simp only [List.length_append, List.length_singleton] at hlen
            have ht_pos : 0 < t.length := List.length_pos_iff.mpr ht_ne
            omega
          have hx_pref_r : x <+: r := by
            have htake := congrArg (List.take x.length) ht
            rw [List.take_left, List.take_append_of_le_length hx_len] at htake
            refine ⟨r.drop x.length, ?_⟩
            conv_lhs => rw [htake]
            rw [List.length_take_of_le hx_len, List.take_append_drop]
          rcases hr with ⟨s, hs, hrs⟩
          rcases hx_pref_r with ⟨u, hu⟩
          have hx_pref_rs : x <+: r ++ s := ⟨u ++ s, by rw [← List.append_assoc, hu]⟩
          have heq := hpref.2 x hx (r ++ s) hrs hx_pref_rs
          have hlen := congrArg List.length heq
          simp only [List.length_append] at hlen
          have hs_pos : 0 < s.length := List.length_pos_iff.mpr hs
          omega
        · exact hpref.2 x hx y hy hxy
    exact hmax.insert_not_isCode hnotK hnew.isCode
  have hrev : ∀ (r : List A) (a : A),
      r ++ [a] ∈ properPrefixes K ∪ K → r ∈ properPrefixes K := by
    intro r a hmem
    rcases hmem with ⟨s, _, hrs⟩ | hmemK
    · exact ⟨[a] ++ s, by simp, by simpa [List.append_assoc] using hrs⟩
    · exact ⟨[a], by simp, hmemK⟩
  funext w
  rw [wsSub_apply, wsMul_sub, wsMul_one, wsSub_apply, wsMul_wsAlpha_apply]
  cases w with
  | nil =>
    have hKnil : ([] : List A) ∉ K := fun h => hpref.1 [] h rfl
    simp [wsChar_not_mem hKnil, wsChar_mem hnil_R]
  | cons b u =>
    have hw_ne : b :: u ≠ [] := List.cons_ne_nil b u
    let r := (b :: u).dropLast
    let a := (b :: u).getLast hw_ne
    have hdecomp : r ++ [a] = b :: u := List.dropLast_append_getLast hw_ne
    have hKnil : (b :: u) ∈ K ↔ r ++ [a] ∈ K := by rw [hdecomp]
    have hRnil : (b :: u) ∈ properPrefixes K ↔ r ++ [a] ∈ properPrefixes K := by rw [hdecomp]
    simp only [List.cons_ne_nil, ↓reduceIte, wsOne_cons, sub_zero]
    by_cases hr : r ∈ properPrefixes K
    · have hunion := hstep r a hr
      rcases hunion with hR | hK
      · have hnotK : r ++ [a] ∉ K := fun hk => hdisj hR hk
        rw [wsChar_not_mem (hKnil.not.mpr hnotK), wsChar_mem hr, wsChar_mem (hRnil.mpr hR), sub_self]
      · have hnotR : r ++ [a] ∉ properPrefixes K := fun hr' => hdisj hr' hK
        rw [wsChar_mem (hKnil.mpr hK), wsChar_mem hr, wsChar_not_mem (hRnil.not.mpr hnotR), sub_zero]
    · have hnotR : r ++ [a] ∉ properPrefixes K := fun hr' => hr (hrev r a (Or.inl hr'))
      have hnotK : r ++ [a] ∉ K := fun hk => hr (hrev r a (Or.inr hk))
      rw [wsChar_not_mem (hKnil.not.mpr hnotK), wsChar_not_mem hr, wsChar_not_mem (hRnil.not.mpr hnotR),
        sub_zero]

/-- Characteristic factorization of a thin maximal suffix code:
`K - 1 = 1 * (A - 1) S` where `S = properSuffixes K` is thin. -/
theorem maximal_suffix_code_factorization {A : Type*} [Fintype A] [Nonempty A]
    {K : Set (List A)} (hsuf : IsSuffixCode K) (hmax : IsMaximalCode K) (hthin : IsThin K) :
    wsSub (wsChar K : WordSeries A ℤ) wsOne =
      wsMul (wsMul wsOne (wsSub (wsAlpha A) wsOne)) (wsChar (properSuffixes K)) ∧
      IsThin (properSuffixes K) := by
  refine ⟨?_, isThin_properSuffixes hthin⟩
  rw [one_wsMul]
  have hnil_S : [] ∈ properSuffixes K := nil_mem_properSuffixes hsuf.isCode hmax
  have hdisj := Set.disjoint_left.mp (properSuffixes_disjoint hsuf)
  have hstep : ∀ (a : A) (s : List A),
      s ∈ properSuffixes K → a :: s ∈ properSuffixes K ∪ K := by
    intro a s hs
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hnotS, hnotK⟩
    have hnew : IsSuffixCode (insert (a :: s) K) := by
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · simp
        · exact hsuf.1 x hx
      · intro x hx y hy hxy
        rcases Set.mem_insert_iff.mp hx with rfl | hx <;>
          rcases Set.mem_insert_iff.mp hy with rfl | hy
        · rfl
        · exfalso
          rcases hxy with ⟨p, hp⟩
          cases p with
          | nil =>
            rw [List.nil_append] at hp
            exact hnotK (hp ▸ hy)
          | cons b p' =>
            exact hnotS ⟨b :: p', by simp, hp ▸ hy⟩
        · exfalso
          rcases hxy with ⟨p, hp⟩
          have hp_ne : p ≠ [] := by
            intro hpn
            subst hpn
            rw [List.nil_append] at hp
            exact hnotK (hp ▸ hx)
          have hx_suf_s : x <:+ s := by
            cases p with
            | nil => exact absurd rfl hp_ne
            | cons b p' =>
              simp only [List.cons_append, List.cons.injEq] at hp
              exact ⟨p', hp.2⟩
          rcases hs with ⟨r, hr, hrs⟩
          rcases hx_suf_s with ⟨u, hu⟩
          have hx_suf_rs : x <:+ r ++ s := ⟨r ++ u, by rw [List.append_assoc, hu]⟩
          have heq := hsuf.2 x hx (r ++ s) hrs hx_suf_rs
          have hlen := congrArg List.length heq
          have hlen_x : x.length ≤ s.length := by
            have := congrArg List.length hu
            simp only [List.length_append] at this
            omega
          simp only [List.length_append] at hlen
          have hr_pos : 0 < r.length := List.length_pos_iff.mpr hr
          omega
        · exact hsuf.2 x hx y hy hxy
    exact hmax.insert_not_isCode hnotK hnew.isCode
  have hrev : ∀ (a : A) (s : List A),
      a :: s ∈ properSuffixes K ∪ K → s ∈ properSuffixes K := by
    intro a s hmem
    rcases hmem with ⟨r, _, hrs⟩ | hmemK
    · exact ⟨r ++ [a], by simp, by simpa [List.append_assoc] using hrs⟩
    · exact ⟨[a], by simp, hmemK⟩
  funext w
  rw [wsSub_apply, sub_wsMul, one_wsMul, wsSub_apply, wsAlpha_wsMul_apply]
  cases w with
  | nil =>
    have hKnil : ([] : List A) ∉ K := fun h => hsuf.1 [] h rfl
    simp [wsChar_not_mem hKnil, wsChar_mem hnil_S]
  | cons a s =>
    simp only [List.cons_ne_nil, ↓reduceIte, wsOne_cons, sub_zero, List.tail_cons]
    by_cases hs : s ∈ properSuffixes K
    · have hunion := hstep a s hs
      rcases hunion with hS | hK
      · have hnotK : a :: s ∉ K := fun hk => hdisj hS hk
        rw [wsChar_not_mem hnotK, wsChar_mem hs, wsChar_mem hS, sub_self]
      · have hnotS : a :: s ∉ properSuffixes K := fun hs' => hdisj hs' hK
        rw [wsChar_mem hK, wsChar_mem hs, wsChar_not_mem hnotS, sub_zero]
    · have hnotS : a :: s ∉ properSuffixes K := fun hs' => hs (hrev a s (Or.inl hs'))
      have hnotK : a :: s ∉ K := fun hk => hs (hrev a s (Or.inr hk))
      rw [wsChar_not_mem hnotK, wsChar_not_mem hs, wsChar_not_mem hnotS, sub_zero]

private theorem wsChar_univ_wsMul_wsOne_sub_wsAlpha {A : Type*} :
    wsMul (wsChar (Set.univ : Set (List A)) : WordSeries A ℤ) (wsSub wsOne (wsAlpha A)) = wsOne := by
  rw [wsMul_sub, wsMul_one]
  funext w
  rw [wsSub_apply, wsMul_wsAlpha_apply]
  cases w <;> simp [wsChar_mem]

private theorem wsOne_sub_wsAlpha_wsMul_wsChar_univ {A : Type*} :
    wsMul (wsSub wsOne (wsAlpha A)) (wsChar (Set.univ : Set (List A)) : WordSeries A ℤ) = wsOne := by
  rw [sub_wsMul, one_wsMul]
  funext w
  rw [wsSub_apply, wsAlpha_wsMul_apply]
  cases w <;> simp [wsChar_mem]

private theorem card_filter_fin_eq_range (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun i : Fin (n + 1) => P i.val).card =
      ((Finset.range (n + 1)).filter P).card := by
  rw [Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun k => if P k then 1 else 0)]

/-- Classical bifix tower identity (§7.1): for a thin maximal bifix code `K`,
`K - 1 = (A - 1)(T(A - 1) + e)` where `0 < e` is the degree and `T` is bounded,
thin, and supported on `internalFactors K`. -/
theorem bifix_tower_identity {A : Type*} [Fintype A] [Nonempty A]
    {K : Set (List A)} (hpref : IsPrefixCode K) (hsuf : IsSuffixCode K)
    (hmax : IsMaximalCode K) (hthin : IsThin K) :
    ∃ (e : ℤ) (T : WordSeries A ℤ),
      0 < e ∧ IsBoundedInt T ∧ IsThin (wsSupport T) ∧
      wsSupport T ⊆ internalFactors K ∧
      wsSub (wsChar K : WordSeries A ℤ) wsOne =
        wsMul (wsSub (wsAlpha A) wsOne)
          (wsAdd (wsMul T (wsSub (wsAlpha A) wsOne)) (wsSmul e wsOne)) := by
  classical
  let R : Set (List A) := properPrefixes K
  let S : Set (List A) := properSuffixes K
  let U : WordSeries A ℤ := wsChar (Set.univ : Set (List A))
  have hR_fac : wsSub (wsChar K : WordSeries A ℤ) wsOne =
      wsMul (wsChar R) (wsSub (wsAlpha A) wsOne) := by
    have h := (maximal_prefix_code_factorization hpref hmax hthin).1
    rwa [wsMul_one] at h
  have hS_fac : wsSub (wsChar K : WordSeries A ℤ) wsOne =
      wsMul (wsSub (wsAlpha A) wsOne) (wsChar S) := by
    have h := (maximal_suffix_code_factorization hsuf hmax hthin).1
    rwa [one_wsMul] at h
  have hthin_orig : IsThin K := hthin
  have hSU_eq_UR : wsMul (wsChar S : WordSeries A ℤ) U = wsMul U (wsChar R) := by
    have h1 : wsMul (wsChar R : WordSeries A ℤ) (wsSub (wsAlpha A) wsOne) =
        wsMul (wsSub (wsAlpha A) wsOne) (wsChar S) :=
      hR_fac.symm.trans hS_fac
    have hneg_sub : wsSub (wsAlpha A : WordSeries A ℤ) wsOne = wsNeg (wsSub wsOne (wsAlpha A)) := by
      funext w
      simp [wsSub_apply, wsNeg_apply]
    have h2 : wsNeg (wsMul U (wsChar R)) = wsNeg (wsMul (wsChar S) U) := by
      calc
        wsNeg (wsMul U (wsChar R))
            = wsMul U (wsMul (wsChar R) (wsNeg wsOne)) := by simp [wsMul_neg, wsMul_one]
        _ = wsMul U (wsMul (wsChar R) (wsMul (wsSub (wsAlpha A) wsOne) U)) := by
          rw [hneg_sub, neg_wsMul, wsOne_sub_wsAlpha_wsMul_wsChar_univ]
        _ = wsMul U (wsMul (wsMul (wsChar R) (wsSub (wsAlpha A) wsOne)) U) := by
          rw [wsMul_assoc]
        _ = wsMul U (wsMul (wsMul (wsSub (wsAlpha A) wsOne) (wsChar S)) U) := by
          rw [h1]
        _ = wsMul (wsMul U (wsSub (wsAlpha A) wsOne)) (wsMul (wsChar S) U) := by
          simp only [wsMul_assoc]
        _ = wsMul (wsNeg wsOne) (wsMul (wsChar S) U) := by
          rw [hneg_sub, wsMul_neg, wsChar_univ_wsMul_wsOne_sub_wsAlpha]
        _ = wsNeg (wsMul (wsChar S) U) := by
          simp [neg_wsMul, one_wsMul]
    funext w
    have hw := congrFun h2 w
    simp only [wsNeg_apply, neg_inj] at hw
    exact hw.symm
  let delta : List A → ℤ := fun w => wsMul (wsChar S : WordSeries A ℤ) U w
  have hdelta_S : ∀ w : List A, delta w =
      (((Finset.range (w.length + 1)).filter fun k => w.take k ∈ S).card : ℤ) := by
    intro w
    dsimp only [delta, U]
    rw [wsMul_wsChar_apply_eq_card]
    simp only [Set.mem_univ, and_true]
    rw [card_filter_fin_eq_range w.length (fun k => w.take k ∈ S)]
  have hdelta_R : ∀ w : List A, delta w =
      (((Finset.range (w.length + 1)).filter fun k => w.drop k ∈ R).card : ℤ) := by
    intro w
    change wsMul (wsChar S : WordSeries A ℤ) U w = _
    rw [hSU_eq_UR]
    dsimp only [U]
    rw [wsMul_wsChar_apply_eq_card]
    simp only [Set.mem_univ, true_and]
    rw [card_filter_fin_eq_range w.length (fun k => w.drop k ∈ R)]
  have hdelta_mono_right : ∀ u v : List A, delta u ≤ delta (u ++ v) := by
    intro u v
    rw [hdelta_S u, hdelta_S (u ++ v)]
    norm_cast
    refine Finset.card_le_card fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_range, List.length_append] at hk ⊢
    refine ⟨by omega, ?_⟩
    rw [List.take_append_of_le_length (Nat.lt_succ_iff.mp hk.1)]
    exact hk.2
  have hdelta_mono_left : ∀ u v : List A, delta v ≤ delta (u ++ v) := by
    intro u v
    rw [hdelta_R v, hdelta_R (u ++ v)]
    norm_cast
    refine Finset.card_le_card_of_injOn (fun k => u.length + k) ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, List.length_append] at hk ⊢
      refine ⟨by omega, ?_⟩
      rw [List.drop_append]
      have hdrop_u : u.drop (u.length + k) = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [hdrop_u, List.nil_append, Nat.add_sub_cancel_left]
      exact hk.2
    · intro k₁ _ k₂ _ h
      dsimp only at h
      omega
  have hdelta_nil : delta [] = 1 := by
    rw [hdelta_S []]
    simp only [List.length_nil, zero_add]
    have hnilS : [] ∈ S := nil_mem_properSuffixes hsuf.isCode hmax
    have hfilt : (Finset.range 1).filter (fun k => ([] : List A).take k ∈ S) = {0} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro h; omega
      · rintro rfl; exact ⟨by omega, by simpa using hnilS⟩
    rw [hfilt]
    simp
  have hdelta_snoc : ∀ (w : List A) (a : A),
      delta (w ++ [a]) - delta w = (wsChar S : WordSeries A ℤ) (w ++ [a]) := by
    intro w a
    rw [hdelta_S (w ++ [a]), hdelta_S w]
    have htake_full : (w ++ [a]).take (w.length + 1) = w ++ [a] :=
      List.take_of_length_le (by simp)
    have hfilt : (Finset.range ((w ++ [a]).length + 1)).filter (fun k => (w ++ [a]).take k ∈ S) =
        (Finset.range (w.length + 1)).filter (fun k => w.take k ∈ S) ∪
          if w ++ [a] ∈ S then {w.length + 1} else ∅ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, List.length_append,
        List.length_singleton]
      by_cases hk_eq : k = w.length + 1
      · subst hk_eq
        by_cases hmem : w ++ [a] ∈ S
        · simp [hmem, htake_full]
        · simp [hmem, htake_full]
      · have hlt : k < w.length + 1 + 1 ↔ k < w.length + 1 := by omega
        by_cases hmem : w ++ [a] ∈ S
        · simp only [hlt, hmem, ↓reduceIte, Finset.mem_singleton, hk_eq, or_false, and_congr_right_iff]
          intro hk
          rw [List.take_append_of_le_length (Nat.lt_succ_iff.mp hk)]
        · simp only [hlt, hmem, ↓reduceIte, Finset.notMem_empty, or_false, and_congr_right_iff]
          intro hk
          rw [List.take_append_of_le_length (Nat.lt_succ_iff.mp hk)]
    rw [hfilt, Finset.card_union_of_disjoint]
    · by_cases hmem : w ++ [a] ∈ S
      · simp [hmem, wsChar_mem]
      · simp [hmem, wsChar_not_mem]
    · rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [Finset.mem_filter, Finset.mem_range] at hk₁
      split_ifs at hk₂ with hmem
      · simp only [Finset.mem_singleton] at hk₂
        omega
      · simp at hk₂
  rcases hthin with ⟨z, hz_ne, hz_om⟩
  have hR_om : ∀ w ∈ R, ¬ IsFactor z w := fun w ⟨s, _, hrs⟩ hfac =>
    hz_om (w ++ s) hrs (hfac.trans (isFactor_append_left w s))
  have hS_om : ∀ w ∈ S, ¬ IsFactor z w := fun w ⟨r, _, hrs⟩ hfac =>
    hz_om (r ++ w) hrs (hfac.trans (isFactor_append_right r w))
  have hdelta_left_z : ∀ u : List A, delta (u ++ z) = delta z := by
    intro u
    refine le_antisymm ?_ (hdelta_mono_left u z)
    rw [hdelta_R (u ++ z), hdelta_R z]
    norm_cast
    refine Finset.card_le_card_of_injOn (fun k => k - u.length) ?_ ?_
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, List.length_append] at hk ⊢
      have hk_ge : u.length ≤ k := by
        by_contra hlt
        have hdrop : (u ++ z).drop k = u.drop k ++ z := by
          rw [List.drop_append]
          have : k - u.length = 0 := by omega
          rw [this, List.drop_zero]
        exact hR_om ((u ++ z).drop k) hk.2 (hdrop ▸ isFactor_append_right (u.drop k) z)
      refine ⟨by omega, ?_⟩
      have hdrop : (u ++ z).drop k = z.drop (k - u.length) := by
        rw [List.drop_append, List.drop_eq_nil_iff.mpr hk_ge, List.nil_append]
      rw [← hdrop]
      exact hk.2
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      dsimp only at h
      have hk₁_ge : u.length ≤ k₁ := by
        by_contra hlt
        have hdrop : (u ++ z).drop k₁ = u.drop k₁ ++ z := by
          rw [List.drop_append]
          have : k₁ - u.length = 0 := by omega
          rw [this, List.drop_zero]
        exact hR_om _ hk₁.2 (hdrop ▸ isFactor_append_right _ z)
      have hk₂_ge : u.length ≤ k₂ := by
        by_contra hlt
        have hdrop : (u ++ z).drop k₂ = u.drop k₂ ++ z := by
          rw [List.drop_append]
          have : k₂ - u.length = 0 := by omega
          rw [this, List.drop_zero]
        exact hR_om _ hk₂.2 (hdrop ▸ isFactor_append_right _ z)
      omega
  have hdelta_z_mid : ∀ u v : List A, delta (u ++ z ++ v) = delta z := by
    intro u v
    rw [← hdelta_left_z u]
    refine le_antisymm ?_ (hdelta_mono_right (u ++ z) v)
    rw [hdelta_S (u ++ z ++ v), hdelta_S (u ++ z)]
    norm_cast
    refine Finset.card_le_card fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_range, List.length_append] at hk ⊢
    have hk_le : k ≤ (u ++ z).length := by
      by_contra hgt
      have hle : (u ++ z).length ≤ k := by omega
      have htake : (u ++ z ++ v).take k = (u ++ z) ++ v.take (k - (u ++ z).length) := by
        rw [List.take_append, List.take_of_length_le hle]
      have hfac : IsFactor z ((u ++ z ++ v).take k) := by
        rw [htake]
        exact (isFactor_append_right u z).trans (isFactor_append_left (u ++ z) _)
      exact hS_om _ hk.2 hfac
    have hk_le' : k ≤ u.length + z.length := by simpa using hk_le
    refine ⟨by omega, ?_⟩
    rw [← List.take_append_of_le_length hk_le]
    exact hk.2
  let e : ℤ := delta z
  let T : WordSeries A ℤ := fun w => e - delta w
  have he_pos : 0 < e := by
    have h1 : delta [] ≤ delta ([] ++ z) := hdelta_mono_right [] z
    rw [hdelta_nil, List.nil_append] at h1
    omega
  have hdelta_bounds : ∀ w : List A, 1 ≤ delta w ∧ delta w ≤ e := by
    intro w
    refine ⟨?_, ?_⟩
    · have h1 : delta [] ≤ delta ([] ++ w) := hdelta_mono_right [] w
      simpa [hdelta_nil] using h1
    · have h2 : delta w ≤ delta (w ++ z) := hdelta_mono_right w z
      have h3 : delta (w ++ z) = delta z := by
        simpa using hdelta_z_mid w []
      omega
  have hsupp_sub : wsSupport T ⊆ internalFactors K := by
    intro w hw
    by_contra hnot
    have hdelta_wz : delta (w ++ z) ≤ delta w := by
      rw [hdelta_S (w ++ z), hdelta_S w]
      norm_cast
      refine Finset.card_le_card fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_range, List.length_append] at hk ⊢
      have hk_le : k ≤ w.length := by
        by_contra hgt
        have hle : w.length ≤ k := by omega
        have htake : (w ++ z).take k = w ++ z.take (k - w.length) := by
          rw [List.take_append, List.take_of_length_le hle]
        have hz_ne' : z.take (k - w.length) ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp only [List.length_take, List.length_nil] at this
          have hz_pos : 0 < z.length := List.length_pos_iff.mpr hz_ne
          omega
        rcases htake ▸ hk.2 with ⟨p, hp, hmemK⟩
        apply hnot
        exact ⟨p, z.take (k - w.length), hp, hz_ne', by simpa [List.append_assoc] using hmemK⟩
      refine ⟨by omega, ?_⟩
      rw [← List.take_append_of_le_length hk_le]
      exact hk.2
    have hdw_eq : delta w = e := by
      have h1 : delta w ≤ delta (w ++ z) := hdelta_mono_right w z
      have h2 : delta (w ++ z) = e := by simpa [e] using hdelta_z_mid w []
      omega
    apply hw
    simp [T, hdw_eq]
  refine ⟨e, T, he_pos, ?_, isThin_mono hsupp_sub (isThin_internalFactors hthin_orig), hsupp_sub, ?_⟩
  · refine ⟨e.natAbs, fun w => ?_⟩
    obtain ⟨h1, h2⟩ := hdelta_bounds w
    have hT0 : 0 ≤ T w := by dsimp [T]; omega
    have hTe : T w ≤ e := by dsimp [T]; omega
    omega
  · rw [hS_fac]
    congr 1
    funext w
    rw [wsAdd_apply, wsMul_sub, wsMul_one, wsSub_apply, wsMul_wsAlpha_apply, wsSmul_apply, smul_eq_mul]
    cases w with
    | nil =>
      have hnilS : [] ∈ S := nil_mem_properSuffixes hsuf.isCode hmax
      simp [T, hdelta_nil, wsChar_mem hnilS]
    | cons b u =>
      have hw_ne : b :: u ≠ [] := List.cons_ne_nil b u
      let r := (b :: u).dropLast
      let a := (b :: u).getLast hw_ne
      have hdecomp : r ++ [a] = b :: u := List.dropLast_append_getLast hw_ne
      simp only [List.cons_ne_nil, ↓reduceIte, wsOne_cons, mul_zero, add_zero]
      have hsnoc := hdelta_snoc r a
      rw [hdecomp] at hsnoc
      simp only [T, r] at hsnoc ⊢
      linarith

end PrefixSuffixBifix

section UnboundedA3

def A3Code (A : Type*) : Set (List A) :=
  {w | w.length = 3}

theorem A3Code_isCode {A : Type*} : IsCode (A3Code A) := by
  refine IsPrefixCode.isCode ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · intro hnil
    subst hnil
    simp [A3Code] at hx
  · rcases hxy with ⟨t, rfl⟩
    have hx3 : x.length = 3 := hx
    have hy3 : (x ++ t).length = 3 := hy
    have ht0 : t.length = 0 := by
      simp only [List.length_append] at hy3
      omega
    have ht : t = [] := List.length_eq_zero_iff.mp ht0
    simp [ht]

private theorem mem_wordMonoid_A3Code_of_mul_three {A : Type*} :
    ∀ (k : ℕ) (w : List A), w.length = 3 * k → w ∈ WordMonoid (A3Code A)
  | 0, w, hw => by
    have h0 : w = [] := List.length_eq_zero_iff.mp hw
    subst h0
    exact nil_mem_wordMonoid _
  | k + 1, w, hw => by
    have htake : w.take 3 ∈ A3Code A := by
      simp [A3Code, List.length_take]
      omega
    have hdrop_len : (w.drop 3).length = 3 * k := by
      simp only [List.length_drop]
      omega
    have hdrop := mem_wordMonoid_A3Code_of_mul_three k (w.drop 3) hdrop_len
    rw [← List.take_append_drop 3 w]
    exact append_mem_wordMonoid (mem_wordMonoid_of_mem htake) hdrop

theorem A3Code_isMaximalCode {A : Type*} : IsMaximalCode (A3Code A) := by
  refine ⟨A3Code_isCode, fun C' hC' hsub => ?_⟩
  ext z
  refine ⟨fun hzC' => ?_, fun hz => hsub hz⟩
  by_contra hzA3
  have hz_ne : z ≠ [] := hC'.ne_nil hzC'
  have hlen : (wordPower z 3).length = 3 * z.length := by
    rw [length_wordPower, Nat.mul_comm]
  obtain ⟨ws, hws, hflat⟩ := mem_wordMonoid_A3Code_of_mul_three z.length (wordPower z 3) hlen
  have huniq := hC'.unique (ws₁ := ws) (ws₂ := [z, z, z])
    (fun x hx => hsub (hws x hx))
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact hzC')
    (by
      rw [hflat]
      simp [wordPower])
  have hz_mem : z ∈ ws := by
    rw [huniq]
    simp
  exact hzA3 (hws z hz_mem)

theorem A3Code_isRegular {A : Type*} : Language.IsRegular (A3Code A) := by
  let M : DFA A (Fin 5) :=
    { step := fun s _ =>
        match s with
        | 0 => 1
        | 1 => 2
        | 2 => 3
        | 3 => 4
        | 4 => 4
      start := 0
      accept := {3} }
  have heval : ∀ (s : Fin 5) (w : List A),
      M.evalFrom s w = ⟨min (s.val + w.length) 4, by omega⟩ := by
    intro s w
    induction w generalizing s with
    | nil =>
      simp only [DFA.evalFrom_nil, List.length_nil, add_zero]
      fin_cases s <;> rfl
    | cons a w ih =>
      simp only [DFA.evalFrom_cons, List.length_cons]
      rw [ih]
      ext
      fin_cases s <;> simp [M] <;> omega
  refine ⟨Fin 5, inferInstance, M, ?_⟩
  ext w
  rw [DFA.mem_accepts, DFA.eval, heval]
  have hstart : M.start = 0 := rfl
  rw [hstart]
  change (⟨min (0 + w.length) 4, by omega⟩ : Fin 5) ∈ ({3} : Set (Fin 5)) ↔ w.length = 3
  simp only [Set.mem_singleton_iff, Fin.ext_iff, zero_add]
  omega

def S3 (A : Type*) : WordSeries A ℤ :=
  fun w => if w.length = 0 ∨ w.length = 1 ∨ w.length = 5 then 1 else 0

theorem S3_isBoundedInt {A : Type*} : IsBoundedInt (S3 A) :=
  ⟨1, fun w => by dsimp only [S3]; split_ifs <;> simp⟩

theorem S3_isThin {A : Type*} [Nonempty A] : IsThin (wsSupport (S3 A)) := by
  let a : A := Classical.arbitrary A
  refine ⟨List.replicate 6 a, by simp, fun w hw hfac => ?_⟩
  rcases hfac with ⟨p, s, rfl⟩
  rw [mem_wsSupport] at hw
  dsimp only [S3] at hw
  split_ifs at hw with hlen
  · simp only [List.length_append, List.length_replicate] at hlen
    omega
  · exact hw rfl

theorem S3_isRationalSeries {A : Type*} : IsRationalSeries (S3 A) := by
  have hS3 : S3 A = wsAdd (wsPowAlpha A 0) (wsAdd (wsPowAlpha A 1) (wsPowAlpha A 5)) := by
    funext w
    rw [wsAdd_apply, wsAdd_apply, wsPowAlpha_apply, wsPowAlpha_apply, wsPowAlpha_apply]
    dsimp only [S3]
    rcases hlen : w.length with _ | _ | _ | _ | _ | _ | n <;> simp
  rw [hS3]
  exact isRationalSeries_add (isRationalSeries_pow_wsAlpha 0)
    (isRationalSeries_add (isRationalSeries_pow_wsAlpha 1) (isRationalSeries_pow_wsAlpha 5))

def P3 (A : Type*) : WordSeries A ℤ :=
  wsStar (wsSub (wsPowAlpha A 2) (wsPowAlpha A 3))

theorem P3_isRationalSeries {A : Type*} : IsRationalSeries (P3 A) := by
  refine isRationalSeries_wsStar ?_ ?_
  · exact isRationalSeries_sub (isRationalSeries_pow_wsAlpha 2) (isRationalSeries_pow_wsAlpha 3)
  · simp [wsSub_apply, wsPowAlpha_apply]

private theorem wsMul_wsPowAlpha_left {A R : Type*} [Semiring R]
    (k : ℕ) (F : WordSeries A R) (w : List A) :
    wsMul (wsPowAlpha A k) F w = if k ≤ w.length then F (w.drop k) else 0 := by
  rw [wsMul_apply]
  by_cases hk : k ≤ w.length
  · rw [if_pos hk]
    let idx : Fin (w.length + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hsum : (∑ i : Fin (w.length + 1), (wsPowAlpha A k : WordSeries A R) (w.take i) * F (w.drop i)) =
        (wsPowAlpha A k : WordSeries A R) (w.take idx) * F (w.drop idx) := by
      refine Finset.sum_eq_single idx (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
      have hlen : (w.take i).length ≠ k := by
        rw [List.length_take]
        intro h1
        apply hi
        ext
        have : i.val ≤ w.length := Nat.lt_succ_iff.mp i.isLt
        dsimp [idx]
        omega
      rw [wsPowAlpha_apply, if_neg hlen, zero_mul]
    rw [hsum, wsPowAlpha_apply, if_pos (by simp [idx, hk]), one_mul]
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hlen : (w.take i).length ≠ k := by
      rw [List.length_take]
      have : i.val ≤ w.length := Nat.lt_succ_iff.mp i.isLt
      omega
    rw [wsPowAlpha_apply, if_neg hlen, zero_mul]

theorem A3_context_factorization {A : Type*} :
    wsSub (wsChar (A3Code A) : WordSeries A ℤ) wsOne =
      wsMul (wsMul (P3 A) (wsSub (wsAlpha A) wsOne)) (S3 A) := by
  let D : WordSeries A ℤ := wsSub wsOne (wsSub (wsPowAlpha A 2) (wsPowAlpha A 3))
  have hnil : (wsSub (wsPowAlpha A 2) (wsPowAlpha A 3) : WordSeries A ℤ) [] = 0 := by
    simp [wsSub_apply, wsPowAlpha_apply]
  have hPD : wsMul (P3 A) D = wsOne := wsStar_wsMul_wsOne_sub hnil
  have hA3_eq : (wsChar (A3Code A) : WordSeries A ℤ) = wsPowAlpha A 3 := by
    funext w
    rw [wsPowAlpha_apply]
    by_cases hw : w ∈ A3Code A
    · have hlen : w.length = 3 := hw
      rw [wsChar_mem hw, if_pos hlen]
    · have hlen : w.length ≠ 3 := hw
      rw [wsChar_not_mem hw, if_neg hlen]
  have hpoly : wsMul D (wsSub wsOne (wsChar (A3Code A))) =
      wsMul (wsSub wsOne (wsAlpha A)) (S3 A) := by
    rw [hA3_eq]
    have hα_eq : (wsAlpha A : WordSeries A ℤ) = wsPowAlpha A 1 := by
      funext w
      rw [wsAlpha_apply, wsPowAlpha_apply]
    funext w
    dsimp only [D]
    rw [sub_wsMul, one_wsMul, sub_wsMul, sub_wsMul,
      wsMul_sub, wsMul_sub, wsMul_one, wsMul_one, one_wsMul, hα_eq]
    simp only [wsSub_apply, wsMul_wsPowAlpha_left, wsPowAlpha_apply, S3, List.length_drop,
      wsOne_apply, ← List.length_eq_zero_iff]
    rcases hlen : w.length with _ | _ | _ | _ | _ | _ | _ | n <;> simp
  have hneg : wsSub wsOne (wsChar (A3Code A) : WordSeries A ℤ) =
      wsMul (wsMul (P3 A) (wsSub wsOne (wsAlpha A))) (S3 A) := by
    calc
      wsSub wsOne (wsChar (A3Code A) : WordSeries A ℤ)
          = wsMul wsOne (wsSub wsOne (wsChar (A3Code A))) := (one_wsMul _).symm
      _ = wsMul (wsMul (P3 A) D) (wsSub wsOne (wsChar (A3Code A))) := by rw [hPD]
      _ = wsMul (P3 A) (wsMul D (wsSub wsOne (wsChar (A3Code A)))) := wsMul_assoc _ _ _
      _ = wsMul (P3 A) (wsMul (wsSub wsOne (wsAlpha A)) (S3 A)) := by rw [hpoly]
      _ = wsMul (wsMul (P3 A) (wsSub wsOne (wsAlpha A))) (S3 A) := (wsMul_assoc _ _ _).symm
  have hneg2 := congrArg wsNeg hneg
  have hsub_neg : ∀ F G : WordSeries A ℤ, wsNeg (wsSub F G) = wsSub G F := by
    intro F G; funext w; simp [wsNeg_apply, wsSub_apply]
  rw [hsub_neg, ← neg_wsMul, ← wsMul_neg, hsub_neg] at hneg2
  exact hneg2

def pSeq : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | n + 3 => pSeq (n + 1) - pSeq n

theorem P3_apply_eq_pSeq {A : Type*} (w : List A) :
    P3 A w = pSeq w.length := by
  let D : WordSeries A ℤ := wsSub wsOne (wsSub (wsPowAlpha A 2) (wsPowAlpha A 3))
  have hnil : (wsSub (wsPowAlpha A 2) (wsPowAlpha A 3) : WordSeries A ℤ) [] = 0 := by
    simp [wsSub_apply, wsPowAlpha_apply]
  have hDP : wsMul D (P3 A) = wsOne := wsOne_sub_wsMul_wsStar hnil
  have hrec : ∀ n : ℕ, ∀ u : List A, u.length = n → P3 A u = pSeq n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u hu
      have hpt := congrFun hDP u
      dsimp only [D] at hpt
      rw [sub_wsMul, one_wsMul, sub_wsMul] at hpt
      simp only [wsSub_apply, wsMul_wsPowAlpha_left] at hpt
      rcases n with _ | _ | _ | n
      · have hu0 : u = [] := List.length_eq_zero_iff.mp hu
        subst hu0
        simp [P3, pSeq]
      · have hu_ne : u ≠ [] := by intro h; subst h; simp at hu
        simp only [hu, not_le_of_gt (by decide : 1 < 2), not_le_of_gt (by decide : 1 < 3),
          ↓reduceIte, sub_self, sub_zero, wsOne_apply, hu_ne] at hpt
        rw [pSeq]
        exact hpt
      · have hlen0 : (u.drop 2).length = 0 := by simp [hu]
        have hdrop2 := ih 0 (by omega) (u.drop 2) hlen0
        have hu_ne : u ≠ [] := by intro h; subst h; simp at hu
        simp only [hu, le_refl, ↓reduceIte, not_le_of_gt (by decide : 2 < 3),
          sub_zero, wsOne_apply, hu_ne] at hpt
        rw [hdrop2] at hpt
        have hp2 : pSeq 2 = 1 := rfl
        have hp0 : pSeq 0 = 1 := rfl
        linarith
      · have hlen2 : (u.drop 2).length = n + 1 := by simp [hu]
        have hlen3 : (u.drop 3).length = n := by simp [hu]
        have hdrop2 := ih (n + 1) (by omega) (u.drop 2) hlen2
        have hdrop3 := ih n (by omega) (u.drop 3) hlen3
        have hu_ne : u ≠ [] := by intro h; subst h; simp at hu
        simp only [hu, Nat.le_add_left, ↓reduceIte, wsOne_apply, hu_ne] at hpt
        rw [hdrop2, hdrop3] at hpt
        rw [pSeq]
        linarith
  exact hrec w.length w rfl

private theorem pSeq_alternating_growth (k : ℕ) :
    1 ≤ pSeq (2 * k) ∧ pSeq (2 * k + 1) ≤ -(k : ℤ) ∧
      1 ≤ pSeq (2 * k + 2) ∧ pSeq (2 * k + 3) ≤ -((k : ℤ) + 1) := by
  induction k with
  | zero =>
    have h0 : pSeq 0 = 1 := rfl
    have h1 : pSeq 1 = 0 := rfl
    have h2 : pSeq 2 = 1 := rfl
    have h3 : pSeq 3 = pSeq 1 - pSeq 0 := rfl
    simp only [Nat.mul_zero, Nat.zero_add, Nat.cast_zero, neg_zero]
    omega
  | succ k ih =>
    rcases ih with ⟨_, hk1, hk2, hk3⟩
    have h4 : pSeq (2 * (k + 1) + 2) = pSeq (2 * k + 2) - pSeq (2 * k + 1) := rfl
    have h5 : pSeq (2 * (k + 1) + 3) = pSeq (2 * k + 3) - pSeq (2 * k + 2) := rfl
    have heq2 : 2 * (k + 1) = 2 * k + 2 := by omega
    have heq3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    refine ⟨heq2 ▸ hk2, ?_, ?_, ?_⟩
    · rw [heq3]
      push_cast
      omega
    · rw [h4]
      omega
    · rw [h5]
      push_cast
      omega

theorem P3_not_isBoundedInt {A : Type*} [Nonempty A] :
    ¬ IsBoundedInt (P3 A) := by
  rintro ⟨B, hB⟩
  let a : A := Classical.arbitrary A
  let w : List A := List.replicate (2 * B + 3) a
  have hw := hB w
  have hp : P3 A w = pSeq (2 * B + 3) := by
    rw [P3_apply_eq_pSeq, List.length_replicate]
  have hle : pSeq (2 * B + 3) ≤ -((B : ℤ) + 1) := (pSeq_alternating_growth B).2.2.2
  rw [hp] at hw
  omega

theorem P3_not_isBoundedComplex {A : Type*} [Nonempty A] :
    ¬ IsBoundedComplex (wsIntToComplex (P3 A)) := by
  rintro ⟨B, hB⟩
  apply P3_not_isBoundedInt (A := A)
  refine ⟨Nat.ceil B, fun w => ?_⟩
  have hw := hB w
  have hnorm : ‖wsIntToComplex (P3 A) w‖ = ((P3 A w).natAbs : ℝ) := by
    change ‖(((P3 A w : ℤ) : ℝ) : ℂ)‖ = ((P3 A w).natAbs : ℝ)
    rw [Complex.norm_real, Real.norm_eq_abs]
    have habs : |(P3 A w : ℝ)| = ((|(P3 A w)| : ℤ) : ℝ) := by push_cast; rfl
    rw [habs]
    exact_mod_cast (Int.natAbs_eq (P3 A w) |>.elim
      (fun h => by rw [h]; simp)
      (fun h => by rw [h]; simp [abs_neg]))
  rw [hnorm] at hw
  exact_mod_cast le_trans hw (Nat.le_ceil B)

theorem P3_not_isThin {A : Type*} [Nonempty A] :
    ¬ IsThin (wsSupport (P3 A)) := by
  rintro ⟨v, _, hno⟩
  let a : A := Classical.arbitrary A
  let w : List A := v ++ List.replicate (v.length + 3) a
  have hlen : w.length = 2 * v.length + 3 := by
    simp [w]
    omega
  have hp : P3 A w = pSeq (2 * v.length + 3) := by
    rw [P3_apply_eq_pSeq, hlen]
  have hle : pSeq (2 * v.length + 3) ≤ -((v.length : ℤ) + 1) :=
    (pSeq_alternating_growth v.length).2.2.2
  have hsupp : w ∈ wsSupport (P3 A) := by
    rw [mem_wsSupport, hp]
    omega
  exact hno w hsupp (isFactor_append_left v _)

end UnboundedA3

end BoundedCodeFactors
