import BoundedCodeFactors.WordMorphism
import BoundedCodeFactors.FourLetterDefs
import BoundedCodeFactors.ForcedBoundary

/-!
# The Binary Extension (§4 of the combined report)

This module encodes the four-letter counterexample `fourLetterCode` into a binary code
`binaryCode = hMap4 '' fourLetterCode` over `Bin = Bool` using the complete binary prefix code
`hDict4`:
- `.test false ↦ [false]` (`0`)
- `.test true  ↦ [true, false]` (`10`)
- `.sep        ↦ [true, true, false]` (`110`)
- `.tag        ↦ [true, true, true]` (`111`)

Main results:
- Structural properties: `hDict4_isPrefixCode`, `hMap4_injective`, `hMap4_split_after_false`,
  `exists_hMap4_eq_append_false`, `binaryCode_isCode`, `binaryCode_isThin`,
  `binaryCode_isMaximalCode`, `binaryCode_infinite`, `binaryCode_not_isRegular`, and the
  corresponding properties for `truncBinaryCode N` (including `truncBinaryCode_isRegular N`).
- Forced boundary alignment (§4.1): `MidSplit ([false] ++ hDict4 .sep) (hDict4 .sep) W`,
  `binary_left_test_cut_iff`, and `binary_right_test_cut_iff`.
- Additional cuts and slice bound (§4.2): `q₀`, `q₁`, `pBin`, repeat/change/interior-cut bounds,
  the binary slice identity, `theorem_1_binary_math`, `binary_no_rat_factors`, and
  `binary_truncation_tradeoff`.
-/

set_option autoImplicit false

namespace BoundedCodeFactors

open BoundedCodeFactors.WordBasis BoundedCodeFactors.WordMorphism Computability
open scoped ENNReal

section EncodingAndStructural

/-- Binary alphabet `Bin = Bool` (`false = 0`, `true = 1`). -/
abbrev Bin : Type := Bool

/-- Complete 4-word binary prefix code `h` from §4 (`0, 10, 110, 111`). -/
def hDict4 : A4 → List Bin
  | .test false => [false]
  | .test true  => [true, false]
  | .sep        => [true, true, false]
  | .tag        => [true, true, true]

/-- Monoid homomorphism extending `hDict4` to `List A4 → List Bin`. -/
def hMap4 : List A4 → List Bin :=
  extendHom hDict4

/-- Binary counterexample code `W = h(C₄)`. -/
def binaryCode : Set (List Bin) :=
  hMap4 '' fourLetterCode

/-- Truncated binary regular maximal code `W_N = h(C_{4,N})`. -/
def truncBinaryCode (N : ℕ) : Set (List Bin) :=
  hMap4 '' truncFourLetterCode N

@[simp]
theorem hMap4_nil : hMap4 [] = [] :=
  extendHom_nil hDict4

@[simp]
theorem hMap4_cons (a : A4) (u : List A4) : hMap4 (a :: u) = hDict4 a ++ hMap4 u :=
  extendHom_cons hDict4 a u

theorem hMap4_append (u v : List A4) : hMap4 (u ++ v) = hMap4 u ++ hMap4 v :=
  extendHom_append hDict4 u v

theorem hMap4_eq_flatten_map (u : List A4) : hMap4 u = (u.map hDict4).flatten := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [hMap4_cons, ih]

theorem hDict4_injective : Function.Injective hDict4 := by
  intro a b h
  cases a with
  | test x =>
    cases x <;> cases b with
    | test y => cases y <;> simp [hDict4] at h ⊢
    | sep => simp [hDict4] at h
    | tag => simp [hDict4] at h
  | sep =>
    cases b with
    | test y => cases y <;> simp [hDict4] at h
    | sep => rfl
    | tag => simp [hDict4] at h
  | tag =>
    cases b with
    | test y => cases y <;> simp [hDict4] at h
    | sep => simp [hDict4] at h
    | tag => rfl

theorem hDict4_ne_nil (a : A4) : hDict4 a ≠ [] := by
  cases a with
  | test b => cases b <;> simp [hDict4]
  | sep => simp [hDict4]
  | tag => simp [hDict4]

theorem hDict4_isPrefixCode : IsPrefixCode (Set.range hDict4) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact hDict4_ne_nil a
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ ⟨t, ht⟩
    have ha : a = b := by
      cases a with
      | test x =>
        cases x <;> cases b with
        | test y => cases y <;> simp [hDict4] at ht ⊢
        | sep => simp [hDict4] at ht
        | tag => simp [hDict4] at ht
      | sep =>
        cases b with
        | test y => cases y <;> simp [hDict4] at ht
        | sep => rfl
        | tag => simp [hDict4] at ht
      | tag =>
        cases b with
        | test y => cases y <;> simp [hDict4] at ht
        | sep => simp [hDict4] at ht
        | tag => rfl
    rw [ha]

theorem hMap4_injective : Function.Injective hMap4 := by
  intro u v huv
  have hcode : IsCode (Set.range hDict4) := hDict4_isPrefixCode.isCode
  have hu : ∀ x ∈ u.map hDict4, x ∈ Set.range hDict4 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  have hv : ∀ x ∈ v.map hDict4, x ∈ Set.range hDict4 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  have hflat : (u.map hDict4).flatten = (v.map hDict4).flatten := by
    simpa [hMap4_eq_flatten_map] using huv
  have hmap_eq : u.map hDict4 = v.map hDict4 := hcode.unique hu hv hflat
  exact List.map_injective_iff.mpr hDict4_injective hmap_eq

theorem hMap4_eq_hDict4_append :
    ∀ (u : List A4) (x : A4) (r : List Bin),
      hMap4 u = hDict4 x ++ r → ∃ u' : List A4, u = x :: u' ∧ hMap4 u' = r := by
  intro u x r h
  cases u with
  | nil =>
    simp only [hMap4_nil] at h
    exact absurd h.symm (List.append_ne_nil_of_left_ne_nil (hDict4_ne_nil x) _)
  | cons y u' =>
    rw [hMap4_cons] at h
    have hyx : hDict4 y = hDict4 x := by
      rcases List.append_eq_append_iff.mp h with ⟨c, hc1, _⟩ | ⟨c, hc1, _⟩
      · exact hDict4_isPrefixCode.2 (hDict4 y) ⟨y, rfl⟩ (hDict4 x) ⟨x, rfl⟩ ⟨c, hc1.symm⟩
      · exact (hDict4_isPrefixCode.2 (hDict4 x) ⟨x, rfl⟩ (hDict4 y) ⟨y, rfl⟩ ⟨c, hc1.symm⟩).symm
    have hyx_eq : y = x := hDict4_injective hyx
    subst hyx_eq
    exact ⟨u', rfl, List.append_cancel_left h⟩

theorem hMap4_append_prefix_eq :
    ∀ (u₁ m_src : List A4) (r : List Bin),
      hMap4 m_src = hMap4 u₁ ++ r → ∃ u₃ : List A4, m_src = u₁ ++ u₃ ∧ hMap4 u₃ = r := by
  intro u₁
  induction u₁ with
  | nil =>
    intro m_src r h
    exact ⟨m_src, rfl, by simpa using h⟩
  | cons x u₁' ih =>
    intro m_src r h
    rw [hMap4_cons, List.append_assoc] at h
    obtain ⟨m', rfl, hm'⟩ := hMap4_eq_hDict4_append m_src x (hMap4 u₁' ++ r) h
    obtain ⟨u₃, rfl, hu₃⟩ := ih m' r hm'
    exact ⟨u₃, rfl, hu₃⟩

theorem hMap4_prefix_of_hMap4_prefix {u₁ u₂ : List A4}
    (h : hMap4 u₁ <+: hMap4 u₂) : u₁ <+: u₂ := by
  rcases h with ⟨r, hr⟩
  obtain ⟨u₃, hu, _⟩ := hMap4_append_prefix_eq u₁ u₂ r hr.symm
  exact ⟨u₃, hu.symm⟩

/-- Reset-bit splitting lemma: every occurrence of `false` (`0`) in `hMap4 u` terminates a
4-letter codeword. -/
theorem hMap4_split_after_false :
    ∀ (u : List A4) (p q : List Bin),
      hMap4 u = p ++ [false] ++ q →
      ∃ u₁ u₂ : List A4, u = u₁ ++ u₂ ∧ hMap4 u₁ = p ++ [false] ∧ hMap4 u₂ = q := by
  intro u
  induction u with
  | nil =>
    intro p q h
    simp [hMap4_nil] at h
  | cons x u' ih =>
    intro p q h
    rw [hMap4_cons] at h
    by_cases hle : (hDict4 x).length ≤ (p ++ [false]).length
    · have htake : hDict4 x = (p ++ [false]).take (hDict4 x).length := by
        have ht := congrArg (List.take (hDict4 x).length) h
        have hl : (hDict4 x ++ hMap4 u').take (hDict4 x).length = hDict4 x := List.take_left
        have hr : (p ++ [false] ++ q).take (hDict4 x).length =
            (p ++ [false]).take (hDict4 x).length :=
          List.take_append_of_le_length hle
        rw [hl, hr] at ht
        exact ht
      let p' := (p ++ [false]).drop (hDict4 x).length
      have hp_eq : p ++ [false] = hDict4 x ++ p' := by
        calc
          p ++ [false] = (p ++ [false]).take (hDict4 x).length ++
              (p ++ [false]).drop (hDict4 x).length := (List.take_append_drop _ _).symm
          _ = hDict4 x ++ p' := by rw [← htake]
      have hrem : hMap4 u' = p' ++ q := by
        have h1 : hDict4 x ++ hMap4 u' = hDict4 x ++ (p' ++ q) := by
          simpa [hp_eq, List.append_assoc] using h
        exact List.append_cancel_left h1
      by_cases hp'0 : p' = []
      · rw [hp'0, List.append_nil] at hp_eq
        rw [hp'0, List.nil_append] at hrem
        refine ⟨[x], u', rfl, ?_, hrem⟩
        simpa [hMap4_cons, hMap4_nil] using hp_eq.symm
      · have hlast : p'.getLast? = some false := by
          have hl1 : (p ++ [false]).getLast? = some false := by simp
          have hl2 : (hDict4 x ++ p').getLast? = p'.getLast? :=
            List.getLast?_append_of_ne_nil _ hp'0
          rw [← hp_eq, hl1] at hl2
          exact hl2.symm
        have hp'_split : p' = p'.dropLast ++ [false] := by
          have h1 := List.dropLast_append_getLast hp'0
          have h2 : p'.getLast hp'0 = false := by
            have := List.getLast?_eq_some_getLast hp'0
            rw [hlast] at this
            exact Option.some.inj this.symm
          rw [h2] at h1
          exact h1.symm
        have hrem' : hMap4 u' = p'.dropLast ++ [false] ++ q := by
          rw [hrem]
          conv_lhs => rw [hp'_split]
        obtain ⟨u₁', u₂, rfl, hu₁', hu₂⟩ := ih p'.dropLast q hrem'
        refine ⟨x :: u₁', u₂, rfl, ?_, hu₂⟩
        rw [hMap4_cons, hu₁', ← hp'_split, hp_eq]
    · exfalso
      have hlt : p.length < (hDict4 x).length - 1 := by
        simp only [List.length_append, List.length_singleton] at hle
        omega
      have hidx : (hDict4 x ++ hMap4 u')[p.length]? = (p ++ ([false] ++ q))[p.length]? := by
        simpa [List.append_assoc] using congrArg (fun l : List Bin => l[p.length]?) h
      have hl : (hDict4 x ++ hMap4 u')[p.length]? = (hDict4 x)[p.length]? :=
        List.getElem?_append_left (by omega)
      have hr : (p ++ ([false] ++ q))[p.length]? = some false := by
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
        rfl
      have htrue : ∀ (y : A4) (k : ℕ), k < (hDict4 y).length - 1 → (hDict4 y)[k]? = some true := by
        intro y k hk
        have hk2 : k < 2 := by
          cases y with
          | test b =>
            cases b
            · simp [hDict4] at hk
            · simp [hDict4] at hk; omega
          | sep => simp [hDict4] at hk; omega
          | tag => simp [hDict4] at hk; omega
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
          cases y with
          | test b => cases b <;> simp [hDict4] at hk ⊢
          | sep => simp [hDict4] at hk ⊢
          | tag => simp [hDict4] at hk ⊢
      rw [hl, hr, htrue x p.length hlt] at hidx
      cases hidx

private theorem hDict4_split_of_getLast_false (w : List Bin)
    (hw : w ≠ []) (hlast : w.getLast? = some false) :
    ∃ (x : A4) (r : List Bin),
      w = hDict4 x ++ r ∧ (r = [] ∨ r.getLast? = some false) ∧ r.length < w.length := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b0 bs0 =>
    cases b0
    · refine ⟨.test false, bs0, by simp [hDict4], ?_, by simp⟩
      cases bs0 with
      | nil => left; rfl
      | cons b1 bs1 => right; simpa using hlast
    · cases bs0 with
      | nil => simp at hlast
      | cons b1 bs1 =>
        cases b1
        · refine ⟨.test true, bs1, by simp [hDict4], ?_, by simp⟩
          cases bs1 with
          | nil => left; rfl
          | cons b2 bs2 => right; simpa using hlast
        · cases bs1 with
          | nil => simp at hlast
          | cons b2 bs2 =>
            cases b2
            · refine ⟨.sep, bs2, by simp [hDict4], ?_, by simp; omega⟩
              cases bs2 with
              | nil => left; rfl
              | cons b3 bs3 => right; simpa using hlast
            · refine ⟨.tag, bs2, by simp [hDict4], ?_, by simp; omega⟩
              cases bs2 with
              | nil => left; rfl
              | cons b3 bs3 => right; simpa using hlast

/-- Every binary word ending in `false` (`0`) lies in `Set.range hMap4`. -/
theorem exists_hMap4_eq_append_false :
    ∀ (v : List Bin), ∃ u : List A4, hMap4 u = v ++ [false] := by
  have haux : ∀ (n : ℕ) (v : List Bin), v.length ≤ n →
      ∃ u : List A4, hMap4 u = v ++ [false] := by
    intro n
    induction n with
    | zero =>
      intro v hv
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hv0
      exact ⟨[.test false], by simp [hMap4_cons, hDict4]⟩
    | succ n ih =>
      intro v hv
      let v' := v ++ [false]
      have hv'_ne : v' ≠ [] := by simp [v']
      have hv'_last : v'.getLast? = some false := by simp [v']
      obtain ⟨x, r, hxr, hr_case, hr_lt⟩ := hDict4_split_of_getLast_false v' hv'_ne hv'_last
      rcases hr_case with rfl | hr_last
      · exact ⟨[x], by simpa [hMap4_cons, v'] using hxr.symm⟩
      · have hr_ne : r ≠ [] := by
          intro hr0
          subst hr0
          simp at hr_last
        have hr_split : r = r.dropLast ++ [false] := by
          have h1 := List.dropLast_append_getLast hr_ne
          have h2 : r.getLast hr_ne = false := by
            have := List.getLast?_eq_some_getLast hr_ne
            rw [hr_last] at this
            exact Option.some.inj this.symm
          rw [h2] at h1
          exact h1.symm
        have hr_drop_len : r.dropLast.length ≤ n := by
          have hv'len : v'.length = v.length + 1 := by simp [v']
          have h1 : r.length ≤ v.length := by omega
          have h2 : r.dropLast.length = r.length - 1 := List.length_dropLast
          omega
        obtain ⟨u', hu'_eq⟩ := ih r.dropLast hr_drop_len
        refine ⟨x :: u', ?_⟩
        rw [hMap4_cons, hu'_eq, ← hr_split, ← hxr]
  intro v
  exact haux v.length v (le_refl _)

theorem hMap4_image_isCode {C : Set (List A4)} (hC : IsCode C) : IsCode (hMap4 '' C) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ hnil
    exact hC.ne_nil hx (hMap4_injective (hnil.trans hMap4_nil.symm))
  · intro ws₁ ws₂ h₁ h₂ hflat
    have hpull : ∀ ws : List (List Bin), (∀ c ∈ ws, c ∈ hMap4 '' C) →
        ∃ ws_s : List (List A4), (∀ z ∈ ws_s, z ∈ C) ∧ ws_s.map hMap4 = ws := by
      intro ws hws
      induction ws with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons c cs ih =>
        obtain ⟨z, hz, rfl⟩ := hws c (by simp)
        obtain ⟨zs, hzs, hmap⟩ := ih (fun d hd => hws d (by simp [hd]))
        exact ⟨z :: zs, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hz
          · exact hzs x hx, by simp [hmap]⟩
    obtain ⟨ws₁', hws₁', rfl⟩ := hpull ws₁ h₁
    obtain ⟨ws₂', hws₂', rfl⟩ := hpull ws₂ h₂
    have hmap_flat : ∀ l : List (List A4), (l.map hMap4).flatten = hMap4 l.flatten := by
      intro l
      induction l with
      | nil => simp
      | cons z zs ih => simp [hMap4_append, ih]
    rw [hmap_flat, hmap_flat] at hflat
    have hsrc := hC.unique hws₁' hws₂' (hMap4_injective hflat)
    rw [hsrc]

theorem binaryCode_isCode : IsCode binaryCode :=
  hMap4_image_isCode fourLetterCode_isCode

theorem truncBinaryCode_isCode (N : ℕ) : IsCode (truncBinaryCode N) :=
  hMap4_image_isCode (truncFourLetterCode_isCode N)

theorem hMap4_taggedSourceCode_no_omitted {I J : Set (List A4)}
    (hI : I ⊆ UnmarkedWords Bool) (hJ : J ⊆ UnmarkedWords Bool)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J) :
    ∀ w ∈ hMap4 '' taggedSourceCode I J,
      ¬ IsFactor ([false] ++ hDict4 .sep ++ hDict4 .sep) w := by
  rintro _ ⟨u, hu, rfl⟩ ⟨p, q, hpq⟩
  have heq : hMap4 u = p ++ [false] ++ (hDict4 .sep ++ hDict4 .sep ++ q) := by
    simpa [List.append_assoc] using hpq.symm
  obtain ⟨u₁, u₂, rfl, _, hu₂⟩ := hMap4_split_after_false u p _ heq
  obtain ⟨u₂', rfl, hu₂'⟩ := hMap4_eq_hDict4_append u₂ .sep _ hu₂
  obtain ⟨u₃, rfl, _⟩ := hMap4_eq_hDict4_append u₂' .sep _ hu₂'
  exact taggedSourceCode_no_aa hI hJ hI0 hJ0 (u₁ ++ [.sep, .sep] ++ u₃)
    (by simpa [List.append_assoc] using hu) ⟨u₁, u₃, by simp [List.append_assoc]⟩

theorem binaryCode_isThin : IsThin binaryCode :=
  ⟨[false] ++ hDict4 .sep ++ hDict4 .sep, by simp [hDict4],
    hMap4_taggedSourceCode_no_omitted (taggedI_subset_unmarked _ _)
      (taggedJ_subset_unmarked _ _) (Or.inl rfl) (Or.inl rfl)⟩

private def a4EquivBoolProd : A4 ≃ Bool × Bool where
  toFun
    | .test false => (false, false)
    | .test true  => (false, true)
    | .sep        => (true, false)
    | .tag        => (true, true)
  invFun
    | (false, false) => .test false
    | (false, true)  => .test true
    | (true, false)  => .sep
    | (true, true)   => .tag
  left_inv x := by
    cases x with
    | test b => cases b <;> rfl
    | sep => rfl
    | tag => rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> rfl

private noncomputable def μ4 : A4 → ℝ≥0∞ :=
  fun a => wordMass (hDict4 a)

private theorem isPosLetterDist_μ4 : IsPosLetterDist μ4 where
  pos a := wordMass_pos (hDict4 a)
  sum_eq_one := by
    rw [← a4EquivBoolProd.symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    have hm0 : μ4 (a4EquivBoolProd.symm (false, false)) = (2 : ℝ≥0∞)⁻¹ := by
      simp [μ4, a4EquivBoolProd, wordMass, hDict4]
    have hm1 : μ4 (a4EquivBoolProd.symm (false, true)) = (2 : ℝ≥0∞)⁻¹ ^ 2 := by
      simp [μ4, a4EquivBoolProd, wordMass, hDict4]
    have hm2 : μ4 (a4EquivBoolProd.symm (true, false)) = (2 : ℝ≥0∞)⁻¹ ^ 3 := by
      simp [μ4, a4EquivBoolProd, wordMass, hDict4]
    have hm3 : μ4 (a4EquivBoolProd.symm (true, true)) = (2 : ℝ≥0∞)⁻¹ ^ 3 := by
      simp [μ4, a4EquivBoolProd, wordMass, hDict4]
    rw [hm0, hm1, hm2, hm3]
    have h2 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    have h8 : (2 : ℝ≥0∞)⁻¹ ^ 3 + (2 : ℝ≥0∞)⁻¹ ^ 3 = (2 : ℝ≥0∞)⁻¹ ^ 2 := by
      calc (2 : ℝ≥0∞)⁻¹ ^ 3 + (2 : ℝ≥0∞)⁻¹ ^ 3
          = ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) * (2 : ℝ≥0∞)⁻¹ ^ 2 := by ring
        _ = (2 : ℝ≥0∞)⁻¹ ^ 2 := by rw [h2, one_mul]
    have h4 : (2 : ℝ≥0∞)⁻¹ ^ 2 + (2 : ℝ≥0∞)⁻¹ ^ 2 = (2 : ℝ≥0∞)⁻¹ := by
      calc (2 : ℝ≥0∞)⁻¹ ^ 2 + (2 : ℝ≥0∞)⁻¹ ^ 2
          = ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) * (2 : ℝ≥0∞)⁻¹ := by ring
        _ = (2 : ℝ≥0∞)⁻¹ := by rw [h2, one_mul]
    calc (2 : ℝ≥0∞)⁻¹ ^ 3 + (2 : ℝ≥0∞)⁻¹ ^ 3 + ((2 : ℝ≥0∞)⁻¹ ^ 2 + (2 : ℝ≥0∞)⁻¹)
        = (2 : ℝ≥0∞)⁻¹ ^ 2 + ((2 : ℝ≥0∞)⁻¹ ^ 2 + (2 : ℝ≥0∞)⁻¹) := by rw [h8]
      _ = ((2 : ℝ≥0∞)⁻¹ ^ 2 + (2 : ℝ≥0∞)⁻¹ ^ 2) + (2 : ℝ≥0∞)⁻¹ := by ring
      _ = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := by rw [h4]
      _ = (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := by ring
      _ = 1 := h2

theorem binaryCode_isMaximalCode : IsMaximalCode binaryCode := by
  have hmass : langMass binaryCode = 1 := by
    rw [binaryCode, show hMap4 '' fourLetterCode = List.flatMap hDict4 '' fourLetterCode from rfl,
      ← weightedLangMass_eq_langMass_image hDict4 hMap4_injective fourLetterCode]
    exact taggedCode_weightedLangMass_eq_one shortlexPosEncode_injOn isPosLetterDist_μ4
  exact isMaximalCode_of_isCode_langMass_eq_one binaryCode_isCode hmass

theorem truncBinaryCode_isMaximalCode (N : ℕ) : IsMaximalCode (truncBinaryCode N) := by
  have hmass : langMass (truncBinaryCode N) = 1 := by
    rw [truncBinaryCode,
      show hMap4 '' truncFourLetterCode N = List.flatMap hDict4 '' truncFourLetterCode N from rfl,
      ← weightedLangMass_eq_langMass_image hDict4 hMap4_injective (truncFourLetterCode N)]
    exact truncTaggedCode_weightedLangMass_eq_one shortlexPosEncode_injOn N isPosLetterDist_μ4
  exact isMaximalCode_of_isCode_langMass_eq_one (truncBinaryCode_isCode N) hmass

theorem binaryCode_infinite : binaryCode.Infinite :=
  fourLetterCode_infinite.image hMap4_injective.injOn

theorem binaryCode_not_isRegular : ¬ Language.IsRegular binaryCode := by
  intro hreg
  have hpre : Language.IsRegular (hMap4 ⁻¹' binaryCode) :=
    isRegular_preimage_hom hDict4 hreg
  have heq : hMap4 ⁻¹' binaryCode = fourLetterCode :=
    Set.preimage_image_eq fourLetterCode hMap4_injective
  rw [heq] at hpre
  exact fourLetterCode_not_isRegular hpre

theorem truncBinaryCode_isRegular (N : ℕ) : Language.IsRegular (truncBinaryCode N) := by
  rcases truncFourLetterCode_isRegular N with ⟨σ, hfin, M, hM⟩
  let stepD : (σ × Fin 3) → Bin → Option (σ × Fin 3) := fun ⟨s, k⟩ b =>
    match b with
    | false =>
      match k.1 with
      | 0 => some (M.step s (.test false), 0)
      | 1 => some (M.step s (.test true), 0)
      | 2 => some (M.step s .sep, 0)
      | _ => none
    | true =>
      if h : k.1 < 2 then some (s, ⟨k.1 + 1, by omega⟩)
      else some (M.step s .tag, 0)
  let D : DFA Bin (Option (σ × Fin 3)) :=
    { step := fun st b => st.bind (fun sk => stepD sk b)
      start := some (M.start, 0)
      accept := {some (s, 0) | s ∈ M.accept} }
  refine ⟨Option (σ × Fin 3), inferInstance, D, ?_⟩
  have htoken : ∀ (s : σ) (ch : A4),
      D.evalFrom (some (s, 0)) (hDict4 ch) = some (M.step s ch, 0) := by
    intro s ch
    cases ch with
    | test b => cases b <;> rfl
    | sep => rfl
    | tag => rfl
  have heval_hMap4 : ∀ (u : List A4) (s : σ),
      D.evalFrom (some (s, 0)) (hMap4 u) = some (M.evalFrom s u, 0) := by
    intro u
    induction u with
    | nil => intro s; rfl
    | cons ch u ih =>
      intro s
      rw [hMap4_cons, DFA.evalFrom_of_append, htoken, ih]
      rfl
  have hback : ∀ (w : List Bin) (s : σ) (k : Fin 3),
      D.evalFrom (some (s, k)) w ∈ D.accept →
        ∃ u : List A4, hMap4 u = List.replicate k.1 true ++ w ∧
          M.evalFrom s u ∈ M.accept := by
    intro w
    induction w with
    | nil =>
      intro s k h
      simp only [DFA.evalFrom_nil, D, Set.mem_ofPred_eq, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨s', hs', rfl, hk0⟩
      have hk : k.1 = 0 := by simpa using congrArg Fin.val hk0.symm
      exact ⟨[], by simp [hk], hs'⟩
    | cons b bs ih =>
      intro s k h
      simp only [DFA.evalFrom_cons] at h
      cases b with
      | false =>
        have hcase : ∃ ch : A4, stepD (s, k) false = some (M.step s ch, 0) ∧
            hDict4 ch = List.replicate k.1 true ++ [false] := by
          fin_cases k
          · exact ⟨.test false, rfl, rfl⟩
          · exact ⟨.test true, rfl, rfl⟩
          · exact ⟨.sep, rfl, rfl⟩
        rcases hcase with ⟨ch, hstep, hdict_ch⟩
        have hstep' : D.step (some (s, k)) false = some (M.step s ch, 0) := hstep
        rw [hstep'] at h
        obtain ⟨u, hu, hacc⟩ := ih (M.step s ch) 0 h
        refine ⟨ch :: u, ?_, ?_⟩
        · rw [hMap4_cons, hdict_ch]
          simp only [Fin.val_zero, List.replicate_zero, List.nil_append] at hu
          rw [hu, List.append_assoc]
          rfl
        · simpa [DFA.evalFrom_cons] using hacc
      | true =>
        by_cases hk : k.1 < 2
        · have hstep' : D.step (some (s, k)) true = some (s, ⟨k.1 + 1, by omega⟩) := by
            simp only [D, stepD, Option.bind_some, hk, ↓reduceDIte]
          rw [hstep'] at h
          obtain ⟨u, hu, hacc⟩ := ih s ⟨k.1 + 1, by omega⟩ h
          refine ⟨u, ?_, hacc⟩
          simpa [List.replicate_succ', List.append_assoc] using hu
        · have hk2 : k.1 = 2 := by omega
          have hstep' : D.step (some (s, k)) true = some (M.step s .tag, 0) := by
            simp only [D, stepD, Option.bind_some, hk, ↓reduceDIte]
          rw [hstep'] at h
          obtain ⟨u, hu, hacc⟩ := ih (M.step s .tag) 0 h
          refine ⟨.tag :: u, ?_, ?_⟩
          · rw [hMap4_cons]
            simp only [Fin.val_zero, List.replicate_zero, List.nil_append] at hu
            rw [hu, hk2]
            rfl
          · simpa [DFA.evalFrom_cons] using hacc
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  constructor
  · intro hw
    obtain ⟨u, hu, hacc⟩ := hback w M.start 0 hw
    refine ⟨u, ?_, hu⟩
    rw [← hM]
    exact hacc
  · rintro ⟨u, hu, rfl⟩
    rw [heval_hMap4 u M.start]
    refine ⟨M.evalFrom M.start u, ?_, rfl⟩
    rw [← hM] at hu
    exact hu

end EncodingAndStructural

section ForcedBoundaryAlignment

private theorem unmarked_append_sep_inj {u₁ v₁ u₂ v₂ : List A4}
    (hu₁ : u₁ ∈ UnmarkedWords Bool) (hu₂ : u₂ ∈ UnmarkedWords Bool)
    (heq : u₁ ++ [TaggedLetter.sep] ++ v₁ = u₂ ++ [TaggedLetter.sep] ++ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have hlen : u₁.length = u₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsep : TaggedLetter.sep ∈ u₂ := by
        have hidx : (u₁ ++ ([TaggedLetter.sep] ++ v₁))[u₁.length]? =
            (u₂ ++ ([TaggedLetter.sep] ++ v₂))[u₁.length]? := by
          simpa [List.append_assoc] using congrArg (fun l => l[u₁.length]?) heq
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_append_left hlt] at hidx
        change some TaggedLetter.sep = u₂[u₁.length]? at hidx
        exact List.mem_of_getElem? hidx.symm
      exact (mem_unmarkedWords_iff_sep_not_mem.mp hu₂) hsep
    · have hsep : TaggedLetter.sep ∈ u₁ := by
        have hidx : (u₁ ++ ([TaggedLetter.sep] ++ v₁))[u₂.length]? =
            (u₂ ++ ([TaggedLetter.sep] ++ v₂))[u₂.length]? := by
          simpa [List.append_assoc] using congrArg (fun l => l[u₂.length]?) heq
        rw [List.getElem?_append_left hgt, List.getElem?_append_right (le_refl _),
            Nat.sub_self] at hidx
        change u₁[u₂.length]? = some TaggedLetter.sep at hidx
        exact List.mem_of_getElem? hidx
      exact (mem_unmarkedWords_iff_sep_not_mem.mp hu₁) hsep
  have h1 := List.append_inj (by simpa [List.append_assoc] using heq) hlen
  exact ⟨h1.1, (List.cons.inj h1.2).2⟩

private theorem wordMonoid_split_at_sep_sep {C : Set (List A4)}
    (hno_aa : ∀ z ∈ C, ¬ IsFactor [TaggedLetter.sep, TaggedLetter.sep] z) :
    ∀ (ws : List (List A4)) (p q : List A4),
      (∀ z ∈ ws, z ∈ C) →
      ws.flatten = p ++ [TaggedLetter.sep, TaggedLetter.sep] ++ q →
      ∃ ws₁ ws₂ : List (List A4),
        ws = ws₁ ++ ws₂ ∧ ws₁.flatten = p ++ [TaggedLetter.sep] ∧ ws₂.flatten = [TaggedLetter.sep] ++ q := by
  intro ws
  induction ws with
  | nil =>
    intro p q _ h
    simp at h
  | cons z ws' ih =>
    intro p q hws hflat
    simp only [List.flatten_cons] at hflat
    by_cases hle : z.length ≤ p.length
    · have hp_eq : p = z ++ p.drop z.length := by
        have htake := congrArg (List.take z.length) hflat
        have hl : (z ++ ws'.flatten).take z.length = z := List.take_left
        have hr : (p ++ [TaggedLetter.sep, TaggedLetter.sep] ++ q).take z.length =
            p.take z.length := by
          rw [List.append_assoc, List.take_append_of_le_length hle]
        rw [hl, hr] at htake
        calc
          p = p.take z.length ++ p.drop z.length := (List.take_append_drop _ _).symm
          _ = z ++ p.drop z.length := by rw [← htake]
      have hrem : ws'.flatten = p.drop z.length ++ [TaggedLetter.sep, TaggedLetter.sep] ++ q := by
        have h1 : z ++ ws'.flatten =
            z ++ (p.drop z.length ++ [TaggedLetter.sep, TaggedLetter.sep] ++ q) := by
          conv_lhs => rw [hflat]
          conv_rhs => rw [← List.append_assoc, ← List.append_assoc, ← hp_eq]
        exact List.append_cancel_left h1
      obtain ⟨ws₁, ws₂, rfl, h1, h2⟩ :=
        ih (p.drop z.length) q (fun x hx => hws x (by simp [hx])) hrem
      refine ⟨z :: ws₁, ws₂, rfl, ?_, h2⟩
      simp only [List.flatten_cons, h1, ← List.append_assoc, ← hp_eq]
    · by_cases heq1 : z.length = p.length + 1
      · have hsplit : z = p ++ [TaggedLetter.sep] ∧ ws'.flatten = [TaggedLetter.sep] ++ q := by
          have hflat' : z ++ ws'.flatten =
              (p ++ [TaggedLetter.sep]) ++ ([TaggedLetter.sep] ++ q) := by
            simpa [List.append_assoc] using hflat
          have hlen : z.length = (p ++ [TaggedLetter.sep]).length := by simp [heq1]
          exact List.append_inj hflat' hlen
        exact ⟨[z], ws', rfl, by simp [hsplit.1], hsplit.2⟩
      · exfalso
        have hge2 : p.length + 2 ≤ z.length := by omega
        have hz_pref : p ++ [TaggedLetter.sep, TaggedLetter.sep] <+: z := by
          have htake := congrArg (List.take (p.length + 2)) hflat
          have hl : (z ++ ws'.flatten).take (p.length + 2) = z.take (p.length + 2) :=
            List.take_append_of_le_length hge2
          have hr : (p ++ [TaggedLetter.sep, TaggedLetter.sep] ++ q).take (p.length + 2) =
              p ++ [TaggedLetter.sep, TaggedLetter.sep] := by
            have hlen : (p ++ [TaggedLetter.sep, TaggedLetter.sep]).length = p.length + 2 := by simp
            rw [← hlen]
            exact List.take_left
          rw [hl, hr] at htake
          exact ⟨z.drop (p.length + 2), by rw [← htake, List.take_append_drop]⟩
        exact hno_aa z (hws z (by simp))
          ((isFactor_append_right p [TaggedLetter.sep, TaggedLetter.sep]).trans
            (isFactor_of_prefix hz_pref))

theorem hMap4_wordMonoid_subset {C : Set (List A4)} {u : List A4}
    (hu : u ∈ WordMonoid C) : hMap4 u ∈ WordMonoid (hMap4 '' C) := by
  rcases hu with ⟨ws, hws, rfl⟩
  refine ⟨ws.map hMap4, fun c hc => ?_, ?_⟩
  · rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩
    exact ⟨z, hws z hz, rfl⟩
  · induction ws with
    | nil => simp
    | cons z zs ih => simp [hMap4_append, ih (fun x hx => hws x (by simp [hx]))]

private theorem pull_wordMonoid_hMap4 {C : Set (List A4)} {w : List Bin}
    (hw : w ∈ WordMonoid (hMap4 '' C)) :
    ∃ ws_s : List (List A4), (∀ z ∈ ws_s, z ∈ C) ∧ hMap4 ws_s.flatten = w := by
  rcases hw with ⟨ws, hws, hflat⟩
  have hex_src : ∃ ws_s : List (List A4),
      (∀ z ∈ ws_s, z ∈ C) ∧ ws_s.map hMap4 = ws := by
    clear hflat
    induction ws with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons c cs ih =>
      obtain ⟨z, hz, rfl⟩ := hws c (by simp)
      obtain ⟨zs, hzs, hmap⟩ := ih (fun d hd => hws d (by simp [hd]))
      exact ⟨z :: zs, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hz
        · exact hzs x hx, by simp [hmap]⟩
  obtain ⟨ws_s, hws_s, rfl⟩ := hex_src
  have hmap_flat : ∀ l : List (List A4), (l.map hMap4).flatten = hMap4 l.flatten := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp [hMap4_append, ih]
  exact ⟨ws_s, hws_s, by rwa [← hmap_flat]⟩

theorem binary_midSplit {I J : Set (List A4)}
    (hI : I ⊆ UnmarkedWords Bool) (hJ : J ⊆ UnmarkedWords Bool)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J) :
    MidSplit ([false] ++ hDict4 .sep) (hDict4 .sep) (hMap4 '' taggedSourceCode I J) := by
  intro u v huv
  obtain ⟨ws_s, hws_s, hflat⟩ := pull_wordMonoid_hMap4 huv
  have hflat' : hMap4 ws_s.flatten = u ++ [false] ++ (hDict4 .sep ++ hDict4 .sep ++ v) := by
    simpa [List.append_assoc] using hflat
  obtain ⟨u₁, u₂, hu_eq, hu₁, hu₂⟩ := hMap4_split_after_false ws_s.flatten _ _ hflat'
  obtain ⟨u₂', hu₂'_eq, hu₂'⟩ := hMap4_eq_hDict4_append u₂ .sep _ hu₂
  obtain ⟨u₃, hu₃_eq, hu₃⟩ := hMap4_eq_hDict4_append u₂' .sep _ hu₂'
  have hws_flat : ws_s.flatten = u₁ ++ [TaggedLetter.sep, TaggedLetter.sep] ++ u₃ := by
    rw [hu_eq, hu₂'_eq, hu₃_eq]
    simp [List.append_assoc]
  obtain ⟨ws₁, ws₂, rfl, hws₁, hws₂⟩ := wordMonoid_split_at_sep_sep
    (taggedSourceCode_no_aa hI hJ hI0 hJ0) ws_s u₁ u₃ hws_s hws_flat
  constructor
  · have hm₁ : ws₁.flatten ∈ WordMonoid (taggedSourceCode I J) :=
      ⟨ws₁, fun z hz => hws_s z (by simp [hz]), rfl⟩
    have hm₁' := hMap4_wordMonoid_subset hm₁
    rwa [hws₁, hMap4_append, hu₁, show hMap4 [.sep] = hDict4 .sep from by simp [hMap4_cons],
      List.append_assoc] at hm₁'
  · have hm₂ : ws₂.flatten ∈ WordMonoid (taggedSourceCode I J) :=
      ⟨ws₂, fun z hz => hws_s z (by simp [hz]), rfl⟩
    have hm₂' := hMap4_wordMonoid_subset hm₂
    rwa [hws₂, hMap4_append, hu₃, show hMap4 [.sep] = hDict4 .sep from by simp [hMap4_cons]] at hm₂'

theorem hMap4_liftSigma_split_at (w : List Bool) (i : ℕ) (hi : i ≤ (hMap4 (liftSigma w)).length) :
    (∃ k : Fin (w.length + 1),
      (hMap4 (liftSigma w)).take i = hMap4 (liftSigma (w.take k)) ∧
      (hMap4 (liftSigma w)).drop i = hMap4 (liftSigma (w.drop k))) ∨
    (∃ k : Fin w.length, w[k] = true ∧
      (hMap4 (liftSigma w)).take i = hMap4 (liftSigma (w.take k)) ++ [true] ∧
      (hMap4 (liftSigma w)).drop i = hMap4 (liftSigma (false :: w.drop (k.val + 1)))) := by
  induction w generalizing i with
  | nil =>
    have hi0 : i = 0 := by simpa [liftSigma, hMap4_nil] using hi
    subst hi0
    left
    exact ⟨0, by simp, by simp⟩
  | cons b u ih =>
    have hstep : hMap4 (liftSigma (b :: u)) = hDict4 (.test b) ++ hMap4 (liftSigma u) := rfl
    cases b
    · simp only [hDict4, List.singleton_append] at hstep
      cases i with
      | zero =>
        left
        exact ⟨0, by simp, by simp⟩
      | succ i' =>
        have hi' : i' ≤ (hMap4 (liftSigma u)).length := by
          rw [hstep, List.length_cons] at hi
          omega
        rcases ih i' hi' with ⟨k, ht, hd⟩ | ⟨k, hk_true, ht, hd⟩
        · left
          refine ⟨k.succ, ?_, ?_⟩
          · rw [hstep, List.take_succ_cons, Fin.val_succ, List.take_succ_cons]
            change false :: (hMap4 (liftSigma u)).take i' = hMap4 (liftSigma (false :: u.take k))
            rw [ht]
            rfl
          · rw [hstep, List.drop_succ_cons, Fin.val_succ, List.drop_succ_cons, hd]
        · right
          refine ⟨k.succ, hk_true, ?_, ?_⟩
          · rw [hstep, List.take_succ_cons, Fin.val_succ, List.take_succ_cons]
            change false :: (hMap4 (liftSigma u)).take i' =
              hMap4 (liftSigma (false :: u.take k)) ++ [true]
            rw [ht]
            rfl
          · rw [hstep, List.drop_succ_cons, Fin.val_succ, List.drop_succ_cons, hd]
    · simp only [hDict4, List.cons_append, List.nil_append] at hstep
      cases i with
      | zero =>
        left
        exact ⟨0, by simp, by simp⟩
      | succ i' =>
        cases i' with
        | zero =>
          right
          refine ⟨0, rfl, ?_, ?_⟩
          · rw [hstep]
            simp
          · rw [hstep]
            simp [liftSigma, hMap4_cons, hDict4]
        | succ i'' =>
          have hi'' : i'' ≤ (hMap4 (liftSigma u)).length := by
            rw [hstep, List.length_cons, List.length_cons] at hi
            omega
          rcases ih i'' hi'' with ⟨k, ht, hd⟩ | ⟨k, hk_true, ht, hd⟩
          · left
            refine ⟨k.succ, ?_, ?_⟩
            · rw [hstep, List.take_succ_cons, List.take_succ_cons, Fin.val_succ, List.take_succ_cons]
              change true :: false :: (hMap4 (liftSigma u)).take i'' =
                hMap4 (liftSigma (true :: u.take k))
              rw [ht]
              rfl
            · rw [hstep, List.drop_succ_cons, List.drop_succ_cons, Fin.val_succ,
                List.drop_succ_cons, hd]
          · right
            refine ⟨k.succ, hk_true, ?_, ?_⟩
            · rw [hstep, List.take_succ_cons, List.take_succ_cons, Fin.val_succ, List.take_succ_cons]
              change true :: false :: (hMap4 (liftSigma u)).take i'' =
                hMap4 (liftSigma (true :: u.take k)) ++ [true]
              rw [ht]
              rfl
            · rw [hstep, List.drop_succ_cons, List.drop_succ_cons, Fin.val_succ,
                List.drop_succ_cons, hd]

theorem hMap4_liftSigma_split_inj_aligned (w : List Bool) {k₁ k₂ : Fin (w.length + 1)}
    (h : hMap4 (liftSigma (w.take k₁)) = hMap4 (liftSigma (w.take k₂))) : k₁ = k₂ := by
  have h1 : liftSigma (w.take k₁) = liftSigma (w.take k₂) := hMap4_injective h
  have h2 : w.take k₁ = w.take k₂ := liftSigma_injective h1
  have hlen := congrArg List.length h2
  rw [List.length_take_of_le (Nat.lt_succ_iff.mp k₁.2),
    List.length_take_of_le (Nat.lt_succ_iff.mp k₂.2)] at hlen
  exact Fin.ext hlen

theorem hMap4_liftSigma_split_inj_unaligned (w : List Bool) {k₁ k₂ : Fin w.length}
    (h : hMap4 (liftSigma (w.take k₁)) ++ [true] = hMap4 (liftSigma (w.take k₂)) ++ [true]) :
    k₁ = k₂ := by
  have h0 := List.append_cancel_right h
  have h1 : liftSigma (w.take k₁) = liftSigma (w.take k₂) := hMap4_injective h0
  have h2 : w.take k₁ = w.take k₂ := liftSigma_injective h1
  have hlen := congrArg List.length h2
  rw [List.length_take_of_le (le_of_lt k₁.2), List.length_take_of_le (le_of_lt k₂.2)] at hlen
  exact Fin.ext hlen

theorem hMap4_liftSigma_aligned_ne_unaligned (w : List Bool)
    (k₁ : Fin (w.length + 1)) (k₂ : Fin w.length) :
    hMap4 (liftSigma (w.take k₁)) ≠ hMap4 (liftSigma (w.take k₂)) ++ [true] := by
  intro heq
  have hlast1 : ∀ u : List Bool, (hMap4 (liftSigma u)).getLast? ≠ some true := by
    intro u
    induction u with
    | nil => simp [liftSigma]
    | cons b u ih =>
      rw [show hMap4 (liftSigma (b :: u)) = hDict4 (.test b) ++ hMap4 (liftSigma u) by rfl]
      by_cases hu : hMap4 (liftSigma u) = []
      · rw [hu, List.append_nil]
        cases b <;> simp [hDict4]
      · rw [List.getLast?_append_of_ne_nil _ hu]
        exact ih
  have hlast2 : (hMap4 (liftSigma (w.take k₂)) ++ [true]).getLast? = some true := by simp
  rw [← heq] at hlast2
  exact hlast1 (w.take k₁) hlast2

private theorem replicate_tag_append_eq {m₁ m₂ : ℕ} {r₁ r₂ : List A4}
    (hr₁ : r₁.head? ≠ some .tag) (hr₂ : r₂.head? ≠ some .tag)
    (heq : List.replicate m₁ .tag ++ r₁ = List.replicate m₂ .tag ++ r₂) :
    m₁ = m₂ ∧ r₁ = r₂ := by
  have hm : m₁ = m₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hidx := congrArg (fun l : List A4 => l[m₁]?) heq
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self] at hidx
      have hrhs : (List.replicate m₂ .tag ++ r₂)[m₁]? = some .tag := by
        rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate]
        simp [hlt]
      rw [hrhs] at hidx
      cases r₁ with
      | nil => simp at hidx
      | cons a r₁' =>
        simp only [List.getElem?_cons_zero] at hidx
        exact hr₁ (by simp [hidx])
    · have hidx := congrArg (fun l : List A4 => l[m₂]?) heq
      have hrhs : (List.replicate m₂ TaggedLetter.tag ++ r₂)[m₂]? = r₂[0]? := by
        rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
      have hlhs : (List.replicate m₁ TaggedLetter.tag ++ r₁)[m₂]? = some TaggedLetter.tag := by
        rw [List.getElem?_append_left (by simp [hgt]), List.getElem?_replicate]
        simp [hgt]
      rw [hlhs, hrhs] at hidx
      cases r₂ with
      | nil => simp at hidx
      | cons a r₂' =>
        simp only [List.getElem?_cons_zero] at hidx
        exact hr₂ (by simp [← hidx])
  subst hm
  exact ⟨rfl, List.append_cancel_left heq⟩

private theorem liftSigma_head_ne_tag {w : List Bool} (hw : w ≠ [])
    (suf : List A4) : (liftSigma w ++ suf).head? ≠ some .tag := by
  cases w with
  | nil => exact absurd rfl hw
  | cons x xs => simp [liftSigma]

private theorem liftSigma_reverse_head_ne_tag {w : List Bool} (hw : w ≠ [])
    (pre : List A4) : ((liftSigma w).reverse ++ pre).head? ≠ some .tag := by
  obtain ⟨u, x, rfl⟩ := List.eq_nil_or_concat w |>.resolve_left hw
  simp [liftSigma]

private theorem sep_not_mem_liftSigma_replicate_tag (v : List Bool) (m : ℕ) :
    liftSigma v ++ List.replicate m TaggedLetter.tag ∈ UnmarkedWords Bool := by
  refine unmarkedWords_append (liftSigma_mem_unmarkedWords v) ?_
  intro x hx
  rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
  rfl

private theorem sep_not_mem_replicate_tag_liftSigma (m : ℕ) (v : List Bool) :
    List.replicate m TaggedLetter.tag ++ liftSigma v ∈ UnmarkedWords Bool := by
  refine unmarkedWords_append ?_ (liftSigma_mem_unmarkedWords v)
  intro x hx
  rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
  rfl

private theorem head_ne_tag_of_mem_wordMonoid_tagged {I J : Set (List A4)}
    (hI_sub : I ⊆ taggedI isRedBool shortlexPosEncode)
    {u : List A4} (hu : u ∈ WordMonoid (taggedSourceCode I J)) :
    u.head? ≠ some .tag := by
  rcases hu with ⟨ws, hws, rfl⟩
  cases ws with
  | nil => simp
  | cons z zs =>
    rcases hws z (by simp) with ⟨i₀, hi₀, _, ⟨_, rfl, _, ⟨m₀, _, j₀, _, rfl⟩, rfl⟩, rfl⟩
    rcases hI_sub hi₀ with rfl | ⟨S', i', hS', hi', rfl⟩
    · simp
    · simp only [List.flatten_cons, List.append_assoc]
      exact liftSigma_head_ne_tag (hS'.2.1 i' hi') _

theorem binary_left_test_cut_iff
    {I J : Set (List A4)}
    (hI_sub : I ⊆ taggedI isRedBool shortlexPosEncode)
    (hJ_sub : J ⊆ taggedJ isRedBool shortlexPosEncode)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {s : List Bin} {u_Q : List A4}
    (hs : s = hMap4 ([TaggedLetter.sep] ++ u_Q ++ [TaggedLetter.sep]))
    (S : Finset (List Bool)) (_hS_ne : S.Nonempty)
    (hS_in_I : ∀ i ∈ S, liftSigma i ++ List.replicate (cliqueIndexPos shortlexPosEncode S) .tag ∈ I)
    (w : List Bool) :
    let x := hMap4 (liftSigma w ++ List.replicate (cliqueIndexPos shortlexPosEncode S) .tag)
    ∀ i : Fin x.length,
      (x.drop i ++ s ∈ WordMonoid (hMap4 '' taggedSourceCode I J)) ↔
      ((∃ k : Fin (w.length + 1),
          i.1 = (hMap4 (liftSigma (w.take k))).length ∧ w.drop k ∈ S) ∨
       (∃ k : Fin w.length, w[k] = true ∧
          i.1 = (hMap4 (liftSigma (w.take k)) ++ [true]).length ∧
          false :: w.drop (k.val + 1) ∈ S)) := by
  intro x i
  have hI : I ⊆ UnmarkedWords Bool := hI_sub.trans (taggedI_subset_unmarked _ _)
  have hJ : J ⊆ UnmarkedWords Bool := hJ_sub.trans (taggedJ_subset_unmarked _ _)
  let W := hMap4 '' taggedSourceCode I J
  let m := cliqueIndexPos shortlexPosEncode S
  have hx_split : x = hMap4 (liftSigma w) ++ hMap4 (List.replicate m .tag) := hMap4_append _ _
  have hrep_true : ∀ k : ℕ, hMap4 (List.replicate k TaggedLetter.tag) = List.replicate (3 * k) true := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, hMap4_cons, ih, hDict4]
      rw [show 3 * (k + 1) = 3 + 3 * k by omega, List.replicate_add]
      rfl
  constructor
  · intro hmem
    obtain ⟨ws_s, hws_s, hflat⟩ := pull_wordMonoid_hMap4 hmem
    have hws_mem : ws_s.flatten ∈ WordMonoid (taggedSourceCode I J) := ⟨ws_s, hws_s, rfl⟩
    have hi_lt_w : i.1 < (hMap4 (liftSigma w)).length := by
      by_contra hge
      have hle : (hMap4 (liftSigma w)).length ≤ i.1 := Nat.le_of_not_lt hge
      have hdx : x.drop i = List.replicate (3 * m - (i.1 - (hMap4 (liftSigma w)).length)) true := by
        rw [congrArg (List.drop i.1) hx_split, List.drop_append, List.drop_of_length_le hle,
          List.nil_append, hrep_true, List.drop_replicate]
      have hlen_x : x.length = (hMap4 (liftSigma w)).length + 3 * m := by
        rw [hx_split, List.length_append, hrep_true, List.length_replicate]
      have hr_pos : 1 ≤ 3 * m - (i.1 - (hMap4 (liftSigma w)).length) := by
        have := i.isLt
        omega
      let r := 3 * m - (i.1 - (hMap4 (liftSigma w)).length)
      have hstart : x.drop i ++ s =
          hDict4 .tag ++ (List.replicate (r - 1) true ++
            ([false] ++ hMap4 (u_Q ++ [.sep]))) := by
        have htrues : List.replicate r true ++ [true, true] =
            [true, true, true] ++ List.replicate (r - 1) true := by
          change List.replicate r true ++ List.replicate 2 true =
            List.replicate 3 true ++ List.replicate (r - 1) true
          rw [← List.replicate_add, ← List.replicate_add, show r + 2 = 3 + (r - 1) by omega]
        rw [hdx, hs, show [.sep] ++ u_Q ++ [.sep] = [.sep] ++ (u_Q ++ [.sep]) from by simp,
          hMap4_append,
          show hMap4 [.sep] = [true, true] ++ [false] from by simp [hMap4_cons, hDict4]]
        change List.replicate r true ++ (([true, true] ++ [false]) ++ hMap4 (u_Q ++ [.sep])) = _
        have hl : List.replicate r true ++ (([true, true] ++ [false]) ++ hMap4 (u_Q ++ [.sep])) =
            (List.replicate r true ++ [true, true]) ++ ([false] ++ hMap4 (u_Q ++ [.sep])) := by
          simp only [List.append_assoc]
        rw [hl, htrues]
        simp only [hDict4, List.append_assoc]
      rw [hstart] at hflat
      obtain ⟨u', hu', _⟩ := hMap4_eq_hDict4_append ws_s.flatten .tag _ hflat
      rw [hu'] at hws_mem
      exact head_ne_tag_of_mem_wordMonoid_tagged hI_sub hws_mem rfl
    have hdrop_split : x.drop i = (hMap4 (liftSigma w)).drop i ++ hMap4 (List.replicate m .tag) := by
      rw [congrArg (List.drop i.1) hx_split, List.drop_append_of_le_length hi_lt_w.le]
    have hdecode_v : ∀ (v : List Bool),
        x.drop i = hMap4 (liftSigma v ++ List.replicate m .tag) →
        liftSigma v ++ List.replicate m .tag ∈ I := by
      intro v hv
      have hfull : hMap4 ws_s.flatten =
          hMap4 ((liftSigma v ++ List.replicate m .tag) ++ [TaggedLetter.sep] ++
            (u_Q ++ [TaggedLetter.sep])) := by
        rw [hflat, hv, hs]
        simp only [hMap4_append, List.append_assoc]
      have hsrc : ws_s.flatten =
          (liftSigma v ++ List.replicate m .tag) ++ [TaggedLetter.sep] ++
            (u_Q ++ [TaggedLetter.sep]) := hMap4_injective hfull
      rw [hsrc] at hws_mem
      have hhas_sep : TaggedLetter.sep ∈ (liftSigma v ++ List.replicate m .tag) ++
          [TaggedLetter.sep] ++ (u_Q ++ [TaggedLetter.sep]) := by simp
      obtain ⟨⟨p, hpI, v', hpv⟩, _⟩ :=
        (mem_wordMonoid_taggedSourceCode_iff_has_sep hI hJ hI0 hJ0 hhas_sep).mp hws_mem
      have hunm : liftSigma v ++ List.replicate m .tag ∈ UnmarkedWords Bool :=
        sep_not_mem_liftSigma_replicate_tag v m
      obtain ⟨heq_p, _⟩ := unmarked_append_sep_inj hunm (hI hpI) hpv
      rwa [heq_p]
    have hmatch_S : ∀ (v : List Bool),
        liftSigma v ++ List.replicate m .tag ∈ I → v ∈ S := by
      intro v hvI
      rcases hI_sub hvI with hnil | ⟨S', i', hS', hi', heq_i⟩
      · have hlen := congrArg List.length hnil
        simp only [List.length_nil, List.length_append, List.length_replicate] at hlen
        have hmpos : 0 < m := cliqueIndexPos_pos shortlexPosEncode S
        omega
      · have hrev : List.replicate m .tag ++ (liftSigma v).reverse =
            List.replicate (cliqueIndexPos shortlexPosEncode S') .tag ++ (liftSigma i').reverse := by
          have := congrArg List.reverse heq_i
          simpa using this
        have hv_ne : v ≠ [] := by
          intro hv0
          subst hv0
          have hrev0 : List.replicate m (TaggedLetter.tag : A4) =
              List.replicate (cliqueIndexPos shortlexPosEncode S') (TaggedLetter.tag : A4) ++
                (liftSigma i').reverse := by
            simpa using hrev
          have hcontra := congrArg List.reverse hrev0
          simp only [List.reverse_replicate, List.reverse_append, List.reverse_reverse] at hcontra
          have hhead_i := congrArg List.head? hcontra
          have hi'_ne : i' ≠ [] := hS'.2.1 i' hi'
          have hhead_lift := liftSigma_head_ne_tag hi'_ne
            (List.replicate (cliqueIndexPos shortlexPosEncode S') .tag)
          have hhead_m : (List.replicate m (TaggedLetter.tag : A4)).head? =
              some (TaggedLetter.tag : A4) := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
              (cliqueIndexPos_pos shortlexPosEncode S).ne'
            change (List.replicate (cliqueIndexPos shortlexPosEncode S)
              (TaggedLetter.tag : A4)).head? = _
            rw [hk, List.replicate_succ]
            rfl
          rw [hhead_m] at hhead_i
          exact hhead_lift hhead_i.symm
        obtain ⟨hm_eq, hrev_eq⟩ := replicate_tag_append_eq
          (by simpa using liftSigma_reverse_head_ne_tag hv_ne [])
          (by simpa using liftSigma_reverse_head_ne_tag (hS'.2.1 i' hi') [])
          hrev
        have hS_eq : S = S' := cliqueIndexPos_injOn shortlexPosEncode_injOn S S'
          (fun u hu => by
            rcases hI_sub (hS_in_I u hu) with h0 | ⟨S0, u0, hS0, hu0, hu_eq⟩
            · have hlen := congrArg List.length h0
              simp only [List.length_nil, List.length_append, List.length_replicate] at hlen
              have hmpos := cliqueIndexPos_pos shortlexPosEncode S
              omega
            · have hlen : u ≠ [] := by
                intro hu_nil
                subst hu_nil
                have hrev0 : List.replicate m (TaggedLetter.tag : A4) =
                    List.replicate (cliqueIndexPos shortlexPosEncode S0) (TaggedLetter.tag : A4) ++
                      (liftSigma u0).reverse := by
                  simpa using congrArg List.reverse hu_eq
                have hcontra := congrArg List.reverse hrev0
                simp only [List.reverse_replicate, List.reverse_append, List.reverse_reverse] at hcontra
                have hhead_i := congrArg List.head? hcontra
                have hhead_m : (List.replicate m (TaggedLetter.tag : A4)).head? =
                    some (TaggedLetter.tag : A4) := by
                  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
                    (cliqueIndexPos_pos shortlexPosEncode S).ne'
                  change (List.replicate (cliqueIndexPos shortlexPosEncode S)
                    (TaggedLetter.tag : A4)).head? = _
                  rw [hk, List.replicate_succ]
                  rfl
                rw [hhead_m] at hhead_i
                exact liftSigma_head_ne_tag (hS0.2.1 u0 hu0) _ hhead_i.symm
              exact hlen)
          hS'.2.1 hm_eq
        have hv_eq : v = i' := liftSigma_injective (List.reverse_injective hrev_eq)
        rwa [hS_eq, hv_eq]
    rcases hMap4_liftSigma_split_at w i.1 hi_lt_w.le with ⟨k, htk, hdk⟩ | ⟨k, hk_true, htk, hdk⟩
    · left
      have hk_len : i.1 = (hMap4 (liftSigma (w.take k))).length := by
        rw [← htk, List.length_take_of_le hi_lt_w.le]
      have hv : x.drop i = hMap4 (liftSigma (w.drop k) ++ List.replicate m .tag) := by
        rw [hdrop_split, hdk, hMap4_append]
      exact ⟨k, hk_len, hmatch_S (w.drop k) (hdecode_v (w.drop k) hv)⟩
    · right
      have hk_len : i.1 = (hMap4 (liftSigma (w.take k)) ++ [true]).length := by
        rw [← htk, List.length_take_of_le hi_lt_w.le]
      have hv : x.drop i =
          hMap4 (liftSigma (false :: w.drop (k.val + 1)) ++ List.replicate m .tag) := by
        rw [hdrop_split, hdk, hMap4_append]
      exact ⟨k, hk_true, hk_len, hmatch_S _ (hdecode_v _ hv)⟩
  · have hleft_in : ∀ (v : List Bool), v ∈ S →
        hMap4 (liftSigma v ++ List.replicate m .tag) ++ s ∈ WordMonoid W := by
      intro v hv
      have h12 := taggedSourceCode_sandwiched_mem_wordMonoid hI0 hJ0
        (liftSigma v ++ List.replicate m .tag) (hS_in_I v hv) [] (nil_mem_wordMonoid _)
        [] hJ0 u_Q
      have hmem := hMap4_wordMonoid_subset h12
      rw [hs]
      simpa [hMap4_append, List.append_assoc] using hmem
    rintro (⟨k, hk_len, hk_S⟩ | ⟨k, hk_true, hk_len, hk_S⟩)
    · have htake_eq : hMap4 (liftSigma (w.take k)) ++ hMap4 (liftSigma (w.drop k)) =
          hMap4 (liftSigma w) := by
        rw [← hMap4_append, ← liftSigma_append, List.take_append_drop]
      have hdrop_x : x.drop i = hMap4 (liftSigma (w.drop k) ++ List.replicate m .tag) := by
        have hx_eq' : x = hMap4 (liftSigma (w.take k)) ++
            hMap4 (liftSigma (w.drop k) ++ List.replicate m .tag) := by
          rw [hx_split, ← htake_eq, hMap4_append, List.append_assoc]
        rw [hk_len, hx_eq', List.drop_left]
      rw [hdrop_x]
      exact hleft_in (w.drop k) hk_S
    · have hk_val : w.take (k.val + 1) = w.take k ++ [true] := by
        have hts := List.take_succ_eq_append_getElem k.2
        have hkw : w[k.val] = true := hk_true
        rw [hkw] at hts
        exact hts
      have hsplit : w = w.take k ++ [true] ++ w.drop (k.val + 1) := by
        rw [← hk_val, List.take_append_drop]
      have htake_eq : (hMap4 (liftSigma (w.take k)) ++ [true]) ++
          hMap4 (liftSigma (false :: w.drop (k.val + 1))) = hMap4 (liftSigma w) := by
        conv_rhs => rw [hsplit]
        simp only [liftSigma_append, hMap4_append, List.append_assoc]
        rfl
      have hdrop_x : x.drop i =
          hMap4 (liftSigma (false :: w.drop (k.val + 1)) ++ List.replicate m .tag) := by
        have hx_eq' : x = (hMap4 (liftSigma (w.take k)) ++ [true]) ++
            hMap4 (liftSigma (false :: w.drop (k.val + 1)) ++ List.replicate m .tag) := by
          rw [hx_split, ← htake_eq, hMap4_append, List.append_assoc]
        rw [hk_len, hx_eq', List.drop_left]
      rw [hdrop_x]
      exact hleft_in (false :: w.drop (k.val + 1)) hk_S

theorem binary_right_test_cut_iff
    {I J : Set (List A4)}
    (hI_sub : I ⊆ taggedI isRedBool shortlexPosEncode)
    (hJ_sub : J ⊆ taggedJ isRedBool shortlexPosEncode)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {t : List Bin} {u_P : List A4}
    (ht : t = hMap4 ([TaggedLetter.sep] ++ u_P ++ [TaggedLetter.sep]))
    (T : Finset (List Bool)) (_hT_ne : T.Nonempty)
    (hT_in_J : ∀ j ∈ T, List.replicate (cliqueIndexPos shortlexPosEncode T) .tag ++ liftSigma j ∈ J)
    (w : List Bool) :
    let y := hMap4 (List.replicate (cliqueIndexPos shortlexPosEncode T) .tag ++ liftSigma w)
    ∀ i : Fin y.length,
      (t ++ y.take (i.val + 1) ∈ WordMonoid (hMap4 '' taggedSourceCode I J)) ↔
      (∃ k : Fin (w.length + 1),
        y.take (i.val + 1) =
          hMap4 (List.replicate (cliqueIndexPos shortlexPosEncode T) .tag ++ liftSigma (w.take k)) ∧
        w.take k ∈ T) := by
  intro y i
  have hI : I ⊆ UnmarkedWords Bool := hI_sub.trans (taggedI_subset_unmarked _ _)
  have hJ : J ⊆ UnmarkedWords Bool := hJ_sub.trans (taggedJ_subset_unmarked _ _)
  let W := hMap4 '' taggedSourceCode I J
  let m := cliqueIndexPos shortlexPosEncode T
  have hy_split : y = hMap4 (List.replicate m .tag) ++ hMap4 (liftSigma w) := hMap4_append _ _
  have hrep_true : ∀ k : ℕ, hMap4 (List.replicate k TaggedLetter.tag) = List.replicate (3 * k) true := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, hMap4_cons, ih, hDict4]
      rw [show 3 * (k + 1) = 3 + 3 * k by omega, List.replicate_add]
      rfl
  constructor
  · intro hmem
    obtain ⟨ws_s, hws_s, hflat⟩ := pull_wordMonoid_hMap4 hmem
    have hws_mem : ws_s.flatten ∈ WordMonoid (taggedSourceCode I J) := ⟨ws_s, hws_s, rfl⟩
    rw [ht] at hflat
    obtain ⟨u₃, hu₃_eq, hu₃_map⟩ := hMap4_append_prefix_eq ([.sep] ++ u_P ++ [.sep]) ws_s.flatten _ hflat
    have hpull_tail : ∀ {q : List A4}, q ∈ UnmarkedWords Bool →
        ws_s.flatten = ([TaggedLetter.sep] ++ u_P) ++ [TaggedLetter.sep] ++ q → q ∈ J := by
      intro q hq hq_eq
      have hhas_sep : TaggedLetter.sep ∈ ws_s.flatten := by rw [hq_eq]; simp
      obtain ⟨_, ⟨w', q', hq'J, hwq'⟩⟩ :=
        (mem_wordMonoid_taggedSourceCode_iff_has_sep hI hJ hI0 hJ0 hhas_sep).mp hws_mem
      have hrev_eq : q.reverse ++ [TaggedLetter.sep] ++ (u_P.reverse ++ [TaggedLetter.sep]) =
          q'.reverse ++ [TaggedLetter.sep] ++ w'.reverse := by
        have := congrArg List.reverse (hq_eq.symm.trans hwq')
        simpa [List.append_assoc] using this
      have hrev_unm : ∀ {z : List A4}, z ∈ UnmarkedWords Bool → z.reverse ∈ UnmarkedWords Bool := by
        intro z hz c hc
        exact hz c (List.mem_reverse.mp hc)
      obtain ⟨hq_rev, _⟩ := unmarked_append_sep_inj (hrev_unm hq) (hrev_unm (hJ hq'J)) hrev_eq
      rw [List.reverse_injective hq_rev]
      exact hq'J
    by_cases hle : i.val + 1 ≤ (hMap4 (List.replicate m .tag)).length
    · exfalso
      have htake_rep : y.take (i.val + 1) = List.replicate (i.val + 1) true := by
        rw [congrArg (List.take (i.val + 1)) hy_split, List.take_append_of_le_length hle, hrep_true,
          List.take_replicate, Nat.min_eq_left (by simpa [hrep_true] using hle)]
      have hu₃_tags : ∀ c ∈ u₃, c = TaggedLetter.tag := by
        intro c hc
        have hno_f : false ∉ hMap4 u₃ := by
          rw [hu₃_map, htake_rep]
          intro hf
          rcases List.mem_replicate.mp hf with ⟨_, h⟩
          cases h
        obtain ⟨r₁, r₂, hr⟩ := List.append_of_mem hc
        rw [hr, hMap4_append, hMap4_cons] at hno_f
        cases c with
        | test b =>
          cases b
          · exact absurd (by simp [hDict4]) hno_f
          · exact absurd (by simp [hDict4]) hno_f
        | sep => exact absurd (by simp [hDict4]) hno_f
        | tag => rfl
      let k3 := u₃.length
      have hu₃_rep : u₃ = List.replicate k3 .tag :=
        List.eq_replicate_iff.mpr ⟨rfl, hu₃_tags⟩
      have hu₃_unm : u₃ ∈ UnmarkedWords Bool := by
        rw [hu₃_rep]
        intro c hc
        rcases List.mem_replicate.mp hc with ⟨_, rfl⟩
        rfl
      have hu₃_in_J : u₃ ∈ J :=
        hpull_tail hu₃_unm (by simpa [List.append_assoc] using hu₃_eq)
      rcases hJ_sub hu₃_in_J with hnil | ⟨T', j', hT', hj', hj_eq⟩
      · have hlen := congrArg List.length (hu₃_map.symm.trans (by rw [hnil, hMap4_nil]))
        rw [List.length_take_of_le i.2, List.length_nil] at hlen
        omega
      · rw [hu₃_rep] at hj_eq
        have hj'_ne : j' ≠ [] := hT'.2.1 j' hj'
        have hcontra := congrArg List.reverse hj_eq
        simp only [List.reverse_replicate, List.reverse_append] at hcontra
        have hhead := congrArg List.head? hcontra
        have hhead_rev : ((liftSigma j').reverse ++
            List.replicate (cliqueIndexPos shortlexPosEncode T') TaggedLetter.tag).head? ≠
            some TaggedLetter.tag :=
          liftSigma_reverse_head_ne_tag hj'_ne _
        have hne_k3 : k3 ≠ 0 := by
          intro hk0
          have hlen := congrArg List.length hu₃_map
          rw [hu₃_rep, hk0, List.replicate_zero, hMap4_nil, List.length_nil,
            List.length_take_of_le i.2] at hlen
          omega
        obtain ⟨k3', hk3'⟩ := Nat.exists_eq_succ_of_ne_zero hne_k3
        have hhead_k3 : (List.replicate k3 (TaggedLetter.tag : A4)).head? =
            some (TaggedLetter.tag : A4) := by
          rw [hk3', List.replicate_succ]
          rfl
        rw [hhead_k3] at hhead
        exact hhead_rev hhead.symm
    · have hgt : (hMap4 (List.replicate m .tag)).length < i.val + 1 := Nat.lt_of_not_le hle
      have htake_y : y.take (i.val + 1) =
          hMap4 (List.replicate m .tag) ++
            (hMap4 (liftSigma w)).take (i.val + 1 - (hMap4 (List.replicate m .tag)).length) := by
        rw [congrArg (List.take (i.val + 1)) hy_split, List.take_append,
          List.take_of_length_le hgt.le]
      let r := i.val + 1 - (hMap4 (List.replicate m .tag)).length
      have hr_le : r ≤ (hMap4 (liftSigma w)).length := by
        have hi_le : i.val + 1 ≤ y.length := i.2
        have hlen_y := congrArg List.length hy_split
        rw [List.length_append] at hlen_y
        omega
      rw [htake_y] at hu₃_map
      obtain ⟨u₃', rfl, hu₃'_map⟩ :=
        hMap4_append_prefix_eq (List.replicate m .tag) u₃ _ hu₃_map
      rcases hMap4_liftSigma_split_at w r hr_le with ⟨k, htk, _⟩ | ⟨k, _, htk, _⟩
      · have hu₃'_eq : u₃' = liftSigma (w.take k) := hMap4_injective (hu₃'_map.trans htk)
        subst hu₃'_eq
        have hu₃_unm : List.replicate m .tag ++ liftSigma (w.take k) ∈ UnmarkedWords Bool :=
          sep_not_mem_replicate_tag_liftSigma m (w.take k)
        have hu₃_in_J : List.replicate m .tag ++ liftSigma (w.take k) ∈ J :=
          hpull_tail hu₃_unm (by simpa [List.append_assoc] using hu₃_eq)
        rcases hJ_sub hu₃_in_J with hnil | ⟨T', j', hT', hj', heq_j⟩
        · have hlen := congrArg List.length hnil
          simp only [List.length_nil, List.length_append, List.length_replicate] at hlen
          have hmpos := cliqueIndexPos_pos shortlexPosEncode T
          omega
        · have hw_take_ne : w.take k ≠ [] := by
            intro h0
            have hlen := congrArg List.length hu₃'_map
            rw [h0, liftSigma_nil, hMap4_nil, List.length_nil,
              List.length_take_of_le hr_le] at hlen
            omega
          obtain ⟨hm_eq, hlift_eq⟩ := replicate_tag_append_eq
            (by simpa using liftSigma_head_ne_tag hw_take_ne [])
            (by simpa using liftSigma_head_ne_tag (hT'.2.1 j' hj') [])
            heq_j
          have hT_eq : T = T' := cliqueIndexPos_injOn shortlexPosEncode_injOn T T'
            (fun u hu => by
              rcases hJ_sub (hT_in_J u hu) with h0 | ⟨T0, u0, hT0, hu0, hu_eq⟩
              · have hlen := congrArg List.length h0
                simp only [List.length_nil, List.length_append, List.length_replicate] at hlen
                have hmpos := cliqueIndexPos_pos shortlexPosEncode T
                omega
              · intro hu_nil
                subst hu_nil
                have hcontra : List.replicate m TaggedLetter.tag =
                    List.replicate (cliqueIndexPos shortlexPosEncode T0) TaggedLetter.tag ++
                      liftSigma u0 := by
                  simpa using hu_eq
                have hrev0 := congrArg List.reverse hcontra
                simp only [List.reverse_replicate, List.reverse_append] at hrev0
                have hhead := congrArg List.head? hrev0
                have hhead_m : (List.replicate m (TaggedLetter.tag : A4)).head? =
                    some (TaggedLetter.tag : A4) := by
                  obtain ⟨k0, hk0⟩ := Nat.exists_eq_succ_of_ne_zero
                    (cliqueIndexPos_pos shortlexPosEncode T).ne'
                  change (List.replicate (cliqueIndexPos shortlexPosEncode T)
                    (TaggedLetter.tag : A4)).head? = _
                  rw [hk0, List.replicate_succ]
                  rfl
                rw [hhead_m] at hhead
                exact liftSigma_reverse_head_ne_tag (hT0.2.1 u0 hu0) _ hhead.symm)
            hT'.2.1 hm_eq
          have hj_eq : w.take k = j' := liftSigma_injective hlift_eq
          refine ⟨k, ?_, ?_⟩
          · rw [htake_y, htk, ← hMap4_append]
          · rwa [hT_eq, hj_eq]
      · exfalso
        rw [htk] at hu₃'_map
        obtain ⟨u₃'', _, hu₃''_map⟩ :=
          hMap4_append_prefix_eq (liftSigma (w.take k)) u₃' _ hu₃'_map
        cases u₃'' with
        | nil => simp at hu₃''_map
        | cons ch rem =>
          rw [hMap4_cons] at hu₃''_map
          cases ch with
          | test b => cases b <;> simp [hDict4] at hu₃''_map
          | sep => simp [hDict4] at hu₃''_map
          | tag => simp [hDict4] at hu₃''_map
  · rintro ⟨k, htake_y, hk_T⟩
    have hmem_src := taggedSourceCode_sandwiched_mem_wordMonoid hI0 hJ0 [] hI0 []
      (nil_mem_wordMonoid _) (List.replicate m .tag ++ liftSigma (w.take k))
      (hT_in_J (w.take k) hk_T) u_P
    have hmem_bin := hMap4_wordMonoid_subset hmem_src
    rw [ht, htake_y]
    simpa [m, hMap4_append, List.append_assoc] using hmem_bin

end ForcedBoundaryAlignment

section AdditionalCutsAndSlice

private noncomputable def q0 {W : Set (List Bin)} (F : BoundedThinComplexFactors Bin W)
    (u : List Bool) : ℂ :=
  F.Q (hMap4 (liftSigma u))

private noncomputable def q1 {W : Set (List Bin)} (F : BoundedThinComplexFactors Bin W)
    (u : List Bool) : ℂ :=
  F.Q (hMap4 (liftSigma u) ++ [true])

private noncomputable def pBin {W : Set (List Bin)} (F : BoundedThinComplexFactors Bin W)
    (v : List Bool) : ℂ :=
  F.P (hMap4 (liftSigma v))

private noncomputable def meanQ0 {W : Set (List Bin)} (F : BoundedThinComplexFactors Bin W)
    (k : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹ ^ k) * ∑ x : Fin k → Bool, ‖q0 F (List.ofFn x)‖

private noncomputable def meanQ1 {W : Set (List Bin)} (F : BoundedThinComplexFactors Bin W)
    (k : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹ ^ k) * ∑ x : Fin k → Bool, ‖q1 F (List.ofFn x)‖

private noncomputable def meanPBin {W : Set (List Bin)} (F : BoundedThinComplexFactors Bin W)
    (k : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹ ^ k) * ∑ y : Fin k → Bool, ‖pBin F (List.ofFn y)‖

private theorem meanQ0_nonneg {W : Set (List Bin)} (F : BoundedThinComplexFactors Bin W) (k : ℕ) :
    0 ≤ meanQ0 F k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

private theorem meanQ1_nonneg {W : Set (List Bin)} (F : BoundedThinComplexFactors Bin W) (k : ℕ) :
    0 ≤ meanQ1 F k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

private theorem meanPBin_nonneg {W : Set (List Bin)} (F : BoundedThinComplexFactors Bin W) (k : ℕ) :
    0 ≤ meanPBin F k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

private theorem meanQ0_zero {W : Set (List Bin)} (F : BoundedThinComplexFactors Bin W) :
    meanQ0 F 0 = ‖F.Q []‖ := by
  have h0 : ∀ x : Fin 0 → Bool, ‖q0 F (List.ofFn x)‖ = ‖F.Q []‖ := by
    intro x
    have hx : List.ofFn x = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [hx, q0, liftSigma_nil, hMap4_nil]
  simp only [meanQ0, pow_zero, one_mul]
  calc ∑ x : Fin 0 → Bool, ‖q0 F (List.ofFn x)‖
      = ∑ _x : Fin 0 → Bool, ‖F.Q []‖ := Finset.sum_congr rfl fun x _ => h0 x
    _ = ‖F.Q []‖ := by simp

private theorem meanPBin_zero {W : Set (List Bin)} (F : BoundedThinComplexFactors Bin W) :
    meanPBin F 0 = ‖F.P []‖ := by
  have h0 : ∀ y : Fin 0 → Bool, ‖pBin F (List.ofFn y)‖ = ‖F.P []‖ := by
    intro y
    have hy : List.ofFn y = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [hy, pBin, liftSigma_nil, hMap4_nil]
  simp only [meanPBin, pow_zero, one_mul]
  calc ∑ y : Fin 0 → Bool, ‖pBin F (List.ofFn y)‖
      = ∑ _y : Fin 0 → Bool, ‖F.P []‖ := Finset.sum_congr rfl fun y _ => h0 y
    _ = ‖F.P []‖ := by simp

private def splitFinFunCut {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (Fin n → Bool) ≃ (Fin k → Bool) × (Fin (n - k) → Bool) where
  toFun w := (fun i => w ⟨i.1, by omega⟩, fun j => w ⟨k + j.1, by omega⟩)
  invFun p t := if ht : t.1 < k then p.1 ⟨t.1, ht⟩ else p.2 ⟨t.1 - k, by omega⟩
  left_inv w := by
    ext t
    by_cases ht : t.1 < k
    · simp [ht]
    · simp [ht, show k + (t.1 - k) = t.1 by omega]
  right_inv p := by
    ext t
    · simp [t.isLt]
    · simp [show ¬ k + t.1 < k by omega]

private theorem ofFn_splitFinFunCut_take {n k : ℕ} (hk : k ≤ n)
    (x : Fin k → Bool) (y : Fin (n - k) → Bool) :
    (List.ofFn ((splitFinFunCut k hk).symm (x, y))).take k = List.ofFn x := by
  apply List.ext_getElem
  · simp [hk]
  · intro i hi1 hi2
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    have hik : i < k := by simpa using hi2
    simp [splitFinFunCut, hik]

private theorem ofFn_splitFinFunCut_drop {n k : ℕ} (hk : k ≤ n)
    (x : Fin k → Bool) (y : Fin (n - k) → Bool) :
    (List.ofFn ((splitFinFunCut k hk).symm (x, y))).drop k = List.ofFn y := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    simp [splitFinFunCut]

private def splitFinFunHead (r : ℕ) : (Fin (r + 1) → Bool) ≃ Bool × (Fin r → Bool) where
  toFun y := (y 0, fun j => y ⟨1 + j.1, by omega⟩)
  invFun p t := if ht : t.1 = 0 then p.1 else p.2 ⟨t.1 - 1, by omega⟩
  left_inv y := by
    ext t
    by_cases ht : t.1 = 0
    · simp only [ht, ↓reduceDIte]
      exact congrArg y (Fin.ext ht.symm)
    · simp [ht, show 1 + (t.1 - 1) = t.1 by omega]
  right_inv p := by
    ext t
    · simp
    · simp

private theorem ofFn_splitFinFunHead {r : ℕ} (b : Bool) (y : Fin r → Bool) :
    List.ofFn ((splitFinFunHead r).symm (b, y)) = b :: List.ofFn y := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.getElem_ofFn]
    cases i with
    | zero => simp [splitFinFunHead]
    | succ i' =>
      rw [List.getElem_cons_succ, List.getElem_ofFn]
      simp [splitFinFunHead]

private theorem sum_norm_cons_false_le (f : List Bool → ℝ) (hf : ∀ l, 0 ≤ f l) (m : ℕ) :
    ∑ r : Fin m → Bool, f (false :: List.ofFn r) ≤
    ∑ y : Fin (m + 1) → Bool, f (List.ofFn y) := by
  rw [← (splitFinFunHead m).symm.sum_comp, Fintype.sum_prod_type]
  have hpair : ∑ b : Bool, ∑ r : Fin m → Bool, f (List.ofFn ((splitFinFunHead m).symm (b, r))) =
      (∑ r : Fin m → Bool, f (List.ofFn ((splitFinFunHead m).symm (false, r)))) +
      (∑ r : Fin m → Bool, f (List.ofFn ((splitFinFunHead m).symm (true, r)))) := by
    simp [add_comm]
  rw [hpair]
  have h1 : ∑ r : Fin m → Bool, f (List.ofFn ((splitFinFunHead m).symm (false, r))) =
      ∑ r : Fin m → Bool, f (false :: List.ofFn r) :=
    Finset.sum_congr rfl fun r _ => by rw [ofFn_splitFinFunHead]
  have h2 : 0 ≤ ∑ r : Fin m → Bool, f (List.ofFn ((splitFinFunHead m).symm (true, r))) :=
    Finset.sum_nonneg fun r _ => hf _
  linarith

private def splitFinFunAt {n : ℕ} (k : Fin n) :
    (Fin n → Bool) ≃ (Fin k.1 → Bool) × Bool × (Fin (n - 1 - k.1) → Bool) where
  toFun w := (fun i => w ⟨i.1, by omega⟩, w k, fun j => w ⟨k.1 + 1 + j.1, by omega⟩)
  invFun p t :=
    if h1 : t.1 < k.1 then p.1 ⟨t.1, h1⟩
    else if h2 : t.1 = k.1 then p.2.1
    else p.2.2 ⟨t.1 - (k.1 + 1), by omega⟩
  left_inv w := by
    ext t
    dsimp
    by_cases h1 : t.1 < k.1
    · simp [h1]
    · by_cases h2 : t.1 = k.1
      · simp [h2]
        exact congrArg w (Fin.ext h2.symm)
      · simp [h1, h2, show k.1 + 1 + (t.1 - (k.1 + 1)) = t.1 by omega]
  right_inv p := by
    rcases p with ⟨x, b, r⟩
    ext t
    · simp [t.isLt]
    · simp
    · simp [show ¬ k.1 + 1 + t.1 < k.1 by omega, show k.1 + 1 + t.1 ≠ k.1 by omega]

private theorem ofFn_splitFinFunAt_take {n : ℕ} (k : Fin n)
    (x : Fin k.1 → Bool) (b : Bool) (r : Fin (n - 1 - k.1) → Bool) :
    (List.ofFn ((splitFinFunAt k).symm (x, b, r))).take k.1 = List.ofFn x := by
  apply List.ext_getElem
  · simp [Nat.le_of_lt k.isLt]
  · intro i hi1 hi2
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    have hik : i < k.1 := by simpa using hi2
    dsimp [splitFinFunAt]
    simp [hik]

private theorem ofFn_splitFinFunAt_drop {n : ℕ} (k : Fin n)
    (x : Fin k.1 → Bool) (b : Bool) (r : Fin (n - 1 - k.1) → Bool) :
    (List.ofFn ((splitFinFunAt k).symm (x, b, r))).drop (k.1 + 1) = List.ofFn r := by
  apply List.ext_getElem
  · have := k.isLt; simp; omega
  · intro i hi1 hi2
    rw [List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
    have h1 : ¬ k.1 + 1 + i < k.1 := by omega
    have h2 : k.1 + 1 + i ≠ k.1 := by omega
    dsimp [splitFinFunAt]
    simp [h1, h2]

private theorem left_aligned_clique_sum_le
    {I J : Set (List A4)}
    (hI_sub : I ⊆ taggedI isRedBool shortlexPosEncode)
    (hJ_sub : J ⊆ taggedJ isRedBool shortlexPosEncode)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {N : ℕ}
    (hI_cliques : ∀ S : Finset (List Bool), IsLeftTest isRedBool S →
      (∀ u ∈ S, u.length ≤ N + 1) →
      ∀ u ∈ S, liftSigma u ++ List.replicate (cliqueIndexPos shortlexPosEncode S) .tag ∈ I)
    (F : BoundedThinComplexFactors Bin (hMap4 '' taggedSourceCode I J))
    {s : List Bin} {u_Q : List A4}
    (hs : s = hMap4 ([TaggedLetter.sep] ++ u_Q ++ [TaggedLetter.sep]))
    (D_Q : ℝ) (hD_nonneg : 0 ≤ D_Q)
    (hcutQ : ∀ x : List Bin,
      ‖∑ i : Fin x.length,
        F.Q (x.take i) *
          (wsChar (WordMonoid (hMap4 '' taggedSourceCode I J)) : WordSeries Bin ℂ)
            (x.drop i ++ s)‖ ≤ D_Q)
    (w : Fin (N + 1) → Bool) (b : Bool) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = b ∧ w m.succ = b),
      ‖q0 F ((List.ofFn w).take (m.1 + 1))‖ ≤ 4 * D_Q := by
  let W := hMap4 '' taggedSourceCode I J
  let wL : List Bool := List.ofFn w
  let T_b : Finset (Fin N) :=
    Finset.univ.filter (fun m : Fin N => w m.castSucc = b ∧ w m.succ = b)
  have hwL_len : wL.length = N + 1 := List.length_ofFn
  have hwL_get : ∀ (idx : ℕ) (hidx : idx < N + 1),
      wL[idx]'(by rw [hwL_len]; exact hidx) = w ⟨idx, hidx⟩ :=
    fun idx hidx => List.getElem_ofFn (by rw [hwL_len]; exact hidx)
  apply sum_norm_le_four_mul_of_nonempty_subsum_le T_b (fun m => q0 F (wL.take (m.1 + 1)))
    D_Q hD_nonneg
  intro A hA hAne
  let S' : Finset (List Bool) := A.image (fun m : Fin N => wL.drop (m.1 + 1))
  have hS'_ne : S'.Nonempty := hAne.image _
  have hS'_nonempty_mem : ∀ u ∈ S', u ≠ [] := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨m, _, rfl⟩
    intro h0
    have hlen := congrArg List.length h0
    rw [List.length_drop, hwL_len, List.length_nil] at hlen
    have hm := m.isLt
    omega
  have hS'_len : ∀ u ∈ S', u.length ≤ N + 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨m, _, rfl⟩
    rw [List.length_drop, hwL_len]
    omega
  have hS'_clique : IsLeftTest isRedBool S' := by
    refine ⟨hS'_ne, hS'_nonempty_mem, ?_⟩
    intro u₁ hu₁ d hd_ne hd_eq
    rcases Finset.mem_image.mp hu₁ with ⟨m₁, hm₁, rfl⟩
    rcases Finset.mem_image.mp hd_eq with ⟨m₂, hm₂, hm₂_eq⟩
    have hm₁_b : w m₁.castSucc = b := (Finset.mem_filter.mp (hA hm₁)).2.1
    have hm₂_b : w m₂.succ = b := (Finset.mem_filter.mp (hA hm₂)).2.2
    have hlen_lt : (wL.drop (m₁.1 + 1)).length < (wL.drop (m₂.1 + 1)).length := by
      have := congrArg List.length hm₂_eq
      rw [List.length_append] at this
      have hpos : 0 < d.length := List.length_pos_iff.mpr hd_ne
      omega
    have hm_lt : m₂.1 < m₁.1 := by
      simp only [List.length_drop, hwL_len] at hlen_lt
      have hm₁l := m₁.isLt; have hm₂l := m₂.isLt
      omega
    have hd_head : d.head? = some b := by
      have hh := congrArg List.head? hm₂_eq.symm
      rw [List.head?_append_of_ne_nil _ hd_ne] at hh
      have hu₂_head : (wL.drop (m₂.1 + 1)).head? = some b := by
        have hlt : m₂.1 + 1 < wL.length := by rw [hwL_len]; omega
        rw [List.head?_drop, List.getElem?_eq_getElem hlt]
        have hget : wL[m₂.1 + 1]'hlt = b := by
          rw [hwL_get (m₂.1 + 1) (by omega)]
          exact hm₂_b
        simp [hget]
      exact hh.trans hu₂_head
    have hd_last : d.getLast? = some b := by
      have hsplit1 : wL.take (m₂.1 + 1) ++ d ++ wL.drop (m₁.1 + 1) =
          wL.take (m₁.1 + 1) ++ wL.drop (m₁.1 + 1) := by
        rw [List.append_assoc, ← hm₂_eq, List.take_append_drop, List.take_append_drop]
      have htake_eq : wL.take (m₂.1 + 1) ++ d = wL.take (m₁.1 + 1) :=
        List.append_cancel_right hsplit1
      have hl := congrArg List.getLast? htake_eq
      rw [List.getLast?_append_of_ne_nil _ hd_ne] at hl
      have hlast1 : (wL.take (m₁.1 + 1)).getLast? = some b := by
        have hlt : m₁.1 < wL.length := by rw [hwL_len]; omega
        rw [List.take_succ_eq_append_getElem hlt, List.getLast?_append_of_ne_nil _ (by simp)]
        have hget : wL[m₁.1]'hlt = b := by
          rw [hwL_get m₁.1 (by omega)]
          exact hm₁_b
        simp [hget]
      exact hl.trans hlast1
    rw [isRedBool, hd_head, hd_last]
    simp
  have hS'_in_I := hI_cliques S' hS'_clique hS'_len
  let mS := cliqueIndexPos shortlexPosEncode S'
  let x' : List Bin := hMap4 (liftSigma wL ++ List.replicate mS .tag)
  have hx'_split : x' = hMap4 (liftSigma wL) ++ hMap4 (List.replicate mS .tag) :=
    hMap4_append _ _
  let toCut : Fin N → Fin x'.length := fun m =>
    ⟨(hMap4 (liftSigma (wL.take (m.1 + 1)))).length, by
      have hp : hMap4 (liftSigma (wL.take (m.1 + 1))) <+: hMap4 (liftSigma wL) :=
        ⟨hMap4 (liftSigma (wL.drop (m.1 + 1))), by
          rw [← hMap4_append, ← liftSigma_append, List.take_append_drop]⟩
      have hlen_w := hp.length_le
      have hlen_x : x'.length = (hMap4 (liftSigma wL)).length +
          (hMap4 (List.replicate mS .tag)).length := by
        rw [hx'_split, List.length_append]
      have htag_pos : 0 < (hMap4 (List.replicate mS .tag)).length := by
        have hmpos : 0 < mS := cliqueIndexPos_pos shortlexPosEncode S'
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
        rw [hr, List.replicate_succ, hMap4_cons]
        simp [hDict4]
      omega⟩
  have htoCut_inj : Function.Injective toCut := by
    intro m₁ m₂ h
    have hlen := congrArg Fin.val h
    change (hMap4 (liftSigma (wL.take (m₁.1 + 1)))).length =
        (hMap4 (liftSigma (wL.take (m₂.1 + 1)))).length at hlen
    have htake1 : (hMap4 (liftSigma wL)).take (hMap4 (liftSigma (wL.take (m₁.1 + 1)))).length =
        hMap4 (liftSigma (wL.take (m₁.1 + 1))) := by
      have hsplit : hMap4 (liftSigma (wL.take (m₁.1 + 1))) ++
          hMap4 (liftSigma (wL.drop (m₁.1 + 1))) = hMap4 (liftSigma wL) := by
        rw [← hMap4_append, ← liftSigma_append, List.take_append_drop]
      rw [← hsplit]; exact List.take_left
    have htake2 : (hMap4 (liftSigma wL)).take (hMap4 (liftSigma (wL.take (m₂.1 + 1)))).length =
        hMap4 (liftSigma (wL.take (m₂.1 + 1))) := by
      have hsplit : hMap4 (liftSigma (wL.take (m₂.1 + 1))) ++
          hMap4 (liftSigma (wL.drop (m₂.1 + 1))) = hMap4 (liftSigma wL) := by
        rw [← hMap4_append, ← liftSigma_append, List.take_append_drop]
      rw [← hsplit]; exact List.take_left
    have heq_map : hMap4 (liftSigma (wL.take (m₁.1 + 1))) =
        hMap4 (liftSigma (wL.take (m₂.1 + 1))) := by
      rw [← htake1, hlen, htake2]
    have heq_w : wL.take (m₁.1 + 1) = wL.take (m₂.1 + 1) :=
      liftSigma_injective (hMap4_injective heq_map)
    have hlw := congrArg List.length heq_w
    simp only [List.length_take, hwL_len] at hlw
    have hm₁l := m₁.isLt; have hm₂l := m₂.isLt
    exact Fin.ext (by omega)
  let gQ : Fin x'.length → ℂ := fun i =>
    F.Q (x'.take i) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) (x'.drop i ++ s)
  have hsum_eq : ∑ m ∈ A, q0 F (wL.take (m.1 + 1)) = ∑ i : Fin x'.length, gQ i := by
    have hterm : ∀ m ∈ A, q0 F (wL.take (m.1 + 1)) = gQ (toCut m) := by
      intro m hm
      have htake_x : x'.take (toCut m) = hMap4 (liftSigma (wL.take (m.1 + 1))) := by
        have hsplit : hMap4 (liftSigma (wL.take (m.1 + 1))) ++
            (hMap4 (liftSigma (wL.drop (m.1 + 1))) ++ hMap4 (List.replicate mS .tag)) = x' := by
          rw [hx'_split, ← List.append_assoc, ← hMap4_append, ← liftSigma_append, List.take_append_drop]
        change x'.take (hMap4 (liftSigma (wL.take (m.1 + 1)))).length = _
        rw [← hsplit]; exact List.take_left
      have hmem_cut : x'.drop (toCut m) ++ s ∈ WordMonoid W := by
        rw [binary_left_test_cut_iff hI_sub hJ_sub hI0 hJ0 hs S' hS'_ne hS'_in_I wL (toCut m)]
        left
        refine ⟨⟨m.1 + 1, by rw [hwL_len]; omega⟩, rfl, Finset.mem_image_of_mem _ hm⟩
      dsimp [gQ]
      rw [htake_x, q0, wsChar_mem hmem_cut, mul_one]
    have hzero : ∀ i : Fin x'.length, i ∉ A.image toCut → gQ i = 0 := by
      intro i hi
      have hnot_mem : x'.drop i ++ s ∉ WordMonoid W := by
        intro hmem
        rw [binary_left_test_cut_iff hI_sub hJ_sub hI0 hJ0 hs S' hS'_ne hS'_in_I wL i] at hmem
        rcases hmem with ⟨k, hki, hk_S'⟩ | ⟨k, hk_true, _, hk_S'⟩
        · rcases Finset.mem_image.mp hk_S' with ⟨m, hmA, hm_eq⟩
          have hk_eq : k.1 = m.1 + 1 := by
            have hlen := congrArg List.length hm_eq
            simp only [List.length_drop] at hlen
            have hm_l := m.isLt
            have hk_le : k.1 ≤ wL.length := Nat.lt_succ_iff.mp k.isLt
            have hm1_le : m.1 + 1 ≤ wL.length := by rw [hwL_len]; omega
            omega
          apply hi
          refine Finset.mem_image.mpr ⟨m, hmA, Fin.ext ?_⟩
          simpa [toCut, hk_eq] using hki.symm
        · rcases Finset.mem_image.mp hk_S' with ⟨m, hmA, hm_eq⟩
          have hm_b : w m.succ = b := (Finset.mem_filter.mp (hA hmA)).2.2
          have hk_eq : k.1 = m.1 + 1 := by
            have hlen := congrArg List.length hm_eq
            simp only [List.length_cons, List.length_drop] at hlen
            have hm_l := m.isLt
            have hk_lt : k.1 < wL.length := k.isLt
            have hm1_le : m.1 + 1 ≤ wL.length := by rw [hwL_len]; omega
            omega
          have hb_false : b = false := by
            have hhead := congrArg List.head? hm_eq
            have hlt : m.1 + 1 < wL.length := by rw [hwL_len]; omega
            rw [List.head?_drop, List.getElem?_eq_getElem hlt] at hhead
            have hget : wL[m.1 + 1]'hlt = b := by
              rw [hwL_get (m.1 + 1) (by omega)]
              exact hm_b
            simp only [List.head?_cons, hget, Option.some.injEq] at hhead
            exact hhead
          have h1 : wL[k.1]'(k.isLt) = true := hk_true
          have hm1_lt : m.1 + 1 < N + 1 := by omega
          have h2 : wL[m.1 + 1]'(by rw [hwL_len]; exact hm1_lt) = false := by
            rw [hwL_get (m.1 + 1) hm1_lt]
            have hsucc : (⟨m.1 + 1, hm1_lt⟩ : Fin (N + 1)) = m.succ := rfl
            rw [hsucc, hm_b, hb_false]
          simp only [hk_eq] at h1
          rw [h1] at h2
          cases h2
      dsimp [gQ]
      rw [wsChar_not_mem hnot_mem, mul_zero]
    calc ∑ m ∈ A, q0 F (wL.take (m.1 + 1))
        = ∑ m ∈ A, gQ (toCut m) := Finset.sum_congr rfl hterm
      _ = ∑ i ∈ A.image toCut, gQ i :=
          (Finset.sum_image (fun x _ y _ => @htoCut_inj x y)).symm
      _ = ∑ i : Fin x'.length, gQ i :=
          Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i hi
  rw [hsum_eq]
  exact hcutQ x'

/-- Interior cut set `{false :: w.drop (k + 1) | k < w.length, w[k]! = true}` for a word `w`,
formalizing §4.2's suffix-incomparable left test set for `q₁`. -/
def interiorCutSet (w : List Bool) : Finset (List Bool) :=
  ((Finset.range w.length).filter (fun k => w[k]! = true)).image
    (fun k => false :: w.drop (k + 1))

theorem interiorCutSet_isLeftTest (w : List Bool)
    (hne : (interiorCutSet w).Nonempty) :
    IsLeftTest isRedBool (interiorCutSet w) := by
  refine ⟨hne, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
    simp
  · intro u₁ hu₁ d hd_ne hd_eq
    exfalso
    rcases Finset.mem_image.mp hu₁ with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hd_eq with ⟨k₂, hk₂, hk₂_eq⟩
    have hk₁_f := Finset.mem_filter.mp hk₁
    have hk₁_lt : k₁ < w.length := Finset.mem_range.mp hk₁_f.1
    have hk₁_true : w[k₁] = true := by
      have := hk₁_f.2
      rwa [getElem!_pos w k₁ hk₁_lt] at this
    have hk₂_lt : k₂ < w.length := Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1
    have hlen_lt : (false :: w.drop (k₁ + 1)).length < (false :: w.drop (k₂ + 1)).length := by
      have := congrArg List.length hk₂_eq
      rw [List.length_append] at this
      have hpos : 0 < d.length := List.length_pos_iff.mpr hd_ne
      omega
    have hk_lt : k₂ < k₁ := by
      simp only [List.length_cons, List.length_drop] at hlen_lt
      omega
    have hd_len : d.length = k₁ - k₂ := by
      have hlen := congrArg List.length hk₂_eq
      simp only [List.length_append, List.length_cons, List.length_drop] at hlen
      omega
    have hidx := congrArg (fun l : List Bool => l[d.length]?) hk₂_eq
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hidx
    have hidx_r : (false :: w.drop (k₂ + 1))[d.length]? = some true := by
      have hd_eq' : d.length = (d.length - 1) + 1 := by omega
      rw [hd_eq', List.getElem?_cons_succ, List.getElem?_drop,
        show k₂ + 1 + (d.length - 1) = k₁ by omega,
        List.getElem?_eq_getElem hk₁_lt, hk₁_true]
    rw [hidx_r] at hidx
    cases hidx

theorem interiorCutSet_no_aligned (w : List Bool) (k₀ : Fin (w.length + 1)) :
    w.drop k₀ ∉ interiorCutSet w := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨k, hk, hk_eq⟩
  have hk_f := Finset.mem_filter.mp hk
  have hk_lt : k < w.length := Finset.mem_range.mp hk_f.1
  have hk_true : w[k] = true := by
    have := hk_f.2
    rwa [getElem!_pos w k hk_lt] at this
  have hk_eq_k0 : k₀.1 = k := by
    have hlen := congrArg List.length hk_eq
    simp only [List.length_cons, List.length_drop] at hlen
    have hk0_le := Nat.lt_succ_iff.mp k₀.isLt
    omega
  have hhead := congrArg List.head? hk_eq
  rw [hk_eq_k0, List.head?_drop, List.getElem?_eq_getElem hk_lt, hk_true] at hhead
  cases hhead

private theorem left_unaligned_clique_sum_le
    {I J : Set (List A4)}
    (hI_sub : I ⊆ taggedI isRedBool shortlexPosEncode)
    (hJ_sub : J ⊆ taggedJ isRedBool shortlexPosEncode)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {N : ℕ}
    (hI_cliques : ∀ S : Finset (List Bool), IsLeftTest isRedBool S →
      (∀ u ∈ S, u.length ≤ N + 1) →
      ∀ u ∈ S, liftSigma u ++ List.replicate (cliqueIndexPos shortlexPosEncode S) .tag ∈ I)
    (F : BoundedThinComplexFactors Bin (hMap4 '' taggedSourceCode I J))
    {s : List Bin} {u_Q : List A4}
    (hs : s = hMap4 ([TaggedLetter.sep] ++ u_Q ++ [TaggedLetter.sep]))
    (D_Q : ℝ) (hD_nonneg : 0 ≤ D_Q)
    (hcutQ : ∀ x : List Bin,
      ‖∑ i : Fin x.length,
        F.Q (x.take i) *
          (wsChar (WordMonoid (hMap4 '' taggedSourceCode I J)) : WordSeries Bin ℂ)
            (x.drop i ++ s)‖ ≤ D_Q)
    (w : Fin (N + 1) → Bool) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => w k = true),
      ‖q1 F ((List.ofFn w).take k)‖ ≤ 4 * D_Q := by
  let W := hMap4 '' taggedSourceCode I J
  let wL : List Bool := List.ofFn w
  let T_un : Finset (Fin (N + 1)) :=
    Finset.univ.filter (fun k : Fin (N + 1) => w k = true)
  have hwL_len : wL.length = N + 1 := List.length_ofFn
  have hwL_get : ∀ (idx : ℕ) (hidx : idx < N + 1),
      wL[idx]'(by rw [hwL_len]; exact hidx) = w ⟨idx, hidx⟩ :=
    fun idx hidx => List.getElem_ofFn (by rw [hwL_len]; exact hidx)
  apply sum_norm_le_four_mul_of_nonempty_subsum_le T_un (fun k => q1 F (wL.take k)) D_Q hD_nonneg
  intro A hA hAne
  let S' : Finset (List Bool) := A.image (fun k : Fin (N + 1) => false :: wL.drop (k.1 + 1))
  have hS'_ne : S'.Nonempty := hAne.image _
  have hS'_sub : S' ⊆ interiorCutSet wL := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
    refine Finset.mem_image.mpr ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, rfl⟩
    · rw [hwL_len]; exact k.isLt
    · have hk_true : w k = true := (Finset.mem_filter.mp (hA hk)).2
      rw [getElem!_pos wL k.1 (by rw [hwL_len]; exact k.isLt), hwL_get k.1 k.isLt]
      exact hk_true
  have hS'_len : ∀ u ∈ S', u.length ≤ N + 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
    rw [List.length_cons, List.length_drop, hwL_len]
    omega
  have hS'_clique : IsLeftTest isRedBool S' := by
    rcases hS'_ne with ⟨u₀, hu₀⟩
    have hfull := interiorCutSet_isLeftTest wL ⟨u₀, hS'_sub hu₀⟩
    exact ⟨⟨u₀, hu₀⟩, fun i hi => hfull.2.1 i (hS'_sub hi),
      fun i hi v hv hvi => hfull.2.2 i (hS'_sub hi) v hv (hS'_sub hvi)⟩
  have hS'_in_I := hI_cliques S' hS'_clique hS'_len
  let mS := cliqueIndexPos shortlexPosEncode S'
  let x' : List Bin := hMap4 (liftSigma wL ++ List.replicate mS .tag)
  have hx'_split : x' = hMap4 (liftSigma wL) ++ hMap4 (List.replicate mS .tag) :=
    hMap4_append _ _
  let toCut : Fin (N + 1) → Fin x'.length := fun k =>
    ⟨(hMap4 (liftSigma (wL.take k)) ++ [true]).length, by
      have hp : hMap4 (liftSigma (wL.take k)) <+: hMap4 (liftSigma wL) :=
        ⟨hMap4 (liftSigma (wL.drop k)), by
          rw [← hMap4_append, ← liftSigma_append, List.take_append_drop]⟩
      have hlen_w := hp.length_le
      have hlen_x : x'.length = (hMap4 (liftSigma wL)).length +
          (hMap4 (List.replicate mS .tag)).length := by
        rw [hx'_split, List.length_append]
      have htag_pos : 1 < (hMap4 (List.replicate mS .tag)).length := by
        have hmpos : 0 < mS := cliqueIndexPos_pos shortlexPosEncode S'
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
        rw [hr, List.replicate_succ, hMap4_cons]
        simp [hDict4]
      have hlen_t : (hMap4 (liftSigma (wL.take k)) ++ [true]).length =
          (hMap4 (liftSigma (wL.take k))).length + 1 := by simp
      omega⟩
  have htoCut_inj : Function.Injective toCut := by
    intro k₁ k₂ h
    have hlen := congrArg Fin.val h
    change (hMap4 (liftSigma (wL.take k₁)) ++ [true]).length =
        (hMap4 (liftSigma (wL.take k₂)) ++ [true]).length at hlen
    have hlen' : (hMap4 (liftSigma (wL.take k₁))).length =
        (hMap4 (liftSigma (wL.take k₂))).length := by simpa using hlen
    have htake1 : (hMap4 (liftSigma wL)).take (hMap4 (liftSigma (wL.take k₁))).length =
        hMap4 (liftSigma (wL.take k₁)) := by
      have hsplit : hMap4 (liftSigma (wL.take k₁)) ++
          hMap4 (liftSigma (wL.drop k₁)) = hMap4 (liftSigma wL) := by
        rw [← hMap4_append, ← liftSigma_append, List.take_append_drop]
      rw [← hsplit]; exact List.take_left
    have htake2 : (hMap4 (liftSigma wL)).take (hMap4 (liftSigma (wL.take k₂))).length =
        hMap4 (liftSigma (wL.take k₂)) := by
      have hsplit : hMap4 (liftSigma (wL.take k₂)) ++
          hMap4 (liftSigma (wL.drop k₂)) = hMap4 (liftSigma wL) := by
        rw [← hMap4_append, ← liftSigma_append, List.take_append_drop]
      rw [← hsplit]; exact List.take_left
    have heq_map : hMap4 (liftSigma (wL.take k₁)) = hMap4 (liftSigma (wL.take k₂)) := by
      rw [← htake1, hlen', htake2]
    have heq_w : wL.take k₁ = wL.take k₂ := liftSigma_injective (hMap4_injective heq_map)
    have hlw := congrArg List.length heq_w
    simp only [List.length_take, hwL_len] at hlw
    have hk₁l := k₁.isLt; have hk₂l := k₂.isLt
    exact Fin.ext (by omega)
  let gQ : Fin x'.length → ℂ := fun i =>
    F.Q (x'.take i) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) (x'.drop i ++ s)
  have hsum_eq : ∑ k ∈ A, q1 F (wL.take k) = ∑ i : Fin x'.length, gQ i := by
    have hterm : ∀ k ∈ A, q1 F (wL.take k) = gQ (toCut k) := by
      intro k hk
      have hk_true : w k = true := (Finset.mem_filter.mp (hA hk)).2
      have hkwL : wL[k.1]'(by rw [hwL_len]; exact k.isLt) = true := by
        rw [hwL_get k.1 k.isLt]; exact hk_true
      have hk_val : wL.take (k.1 + 1) = wL.take k ++ [true] := by
        have hts := List.take_succ_eq_append_getElem (by rw [hwL_len]; exact k.isLt)
        rw [hkwL] at hts
        exact hts
      have hsplit_wL : wL = wL.take k ++ [true] ++ wL.drop (k.1 + 1) := by
        rw [← hk_val, List.take_append_drop]
      have htake_eq : (hMap4 (liftSigma (wL.take k)) ++ [true]) ++
          ([false] ++ hMap4 (liftSigma (wL.drop (k.1 + 1)))) = hMap4 (liftSigma wL) := by
        conv_rhs => rw [hsplit_wL]
        simp only [liftSigma_append, hMap4_append, List.append_assoc]
        rfl
      have htake_x : x'.take (toCut k) = hMap4 (liftSigma (wL.take k)) ++ [true] := by
        have hsplit : (hMap4 (liftSigma (wL.take k)) ++ [true]) ++
            (([false] ++ hMap4 (liftSigma (wL.drop (k.1 + 1)))) ++
              hMap4 (List.replicate mS .tag)) = x' := by
          rw [hx'_split, ← htake_eq]
          simp [List.append_assoc]
        change x'.take (hMap4 (liftSigma (wL.take k)) ++ [true]).length = _
        rw [← hsplit]; exact List.take_left
      have hmem_cut : x'.drop (toCut k) ++ s ∈ WordMonoid W := by
        rw [binary_left_test_cut_iff hI_sub hJ_sub hI0 hJ0 hs S' hS'_ne hS'_in_I wL (toCut k)]
        right
        exact ⟨⟨k.1, by rw [hwL_len]; exact k.isLt⟩, hkwL, rfl, Finset.mem_image_of_mem _ hk⟩
      dsimp [gQ]
      rw [htake_x, q1, wsChar_mem hmem_cut, mul_one]
    have hzero : ∀ i : Fin x'.length, i ∉ A.image toCut → gQ i = 0 := by
      intro i hi
      have hnot_mem : x'.drop i ++ s ∉ WordMonoid W := by
        intro hmem
        rw [binary_left_test_cut_iff hI_sub hJ_sub hI0 hJ0 hs S' hS'_ne hS'_in_I wL i] at hmem
        rcases hmem with ⟨k, _, hk_S'⟩ | ⟨k, _, hki, hk_S'⟩
        · exact interiorCutSet_no_aligned wL k (hS'_sub hk_S')
        · rcases Finset.mem_image.mp hk_S' with ⟨m, hmA, hm_eq⟩
          have hm_eq_k : k.1 = m.1 := by
            have hlen := congrArg List.length hm_eq
            simp only [List.length_cons, List.length_drop] at hlen
            have hk_lt : k.1 < wL.length := k.isLt
            have hm_l := m.isLt
            have hm1_le : m.1 + 1 ≤ wL.length := by rw [hwL_len]; omega
            omega
          apply hi
          refine Finset.mem_image.mpr ⟨m, hmA, Fin.ext ?_⟩
          simpa [toCut, hm_eq_k] using hki.symm
      dsimp [gQ]
      rw [wsChar_not_mem hnot_mem, mul_zero]
    calc ∑ k ∈ A, q1 F (wL.take k)
        = ∑ k ∈ A, gQ (toCut k) := Finset.sum_congr rfl hterm
      _ = ∑ i ∈ A.image toCut, gQ i :=
          (Finset.sum_image (fun x _ y _ => @htoCut_inj x y)).symm
      _ = ∑ i : Fin x'.length, gQ i :=
          Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i hi
  rw [hsum_eq]
  exact hcutQ x'

private theorem right_prefix_clique_sum_le
    {I J : Set (List A4)}
    (hI_sub : I ⊆ taggedI isRedBool shortlexPosEncode)
    (hJ_sub : J ⊆ taggedJ isRedBool shortlexPosEncode)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {N : ℕ}
    (hJ_cliques : ∀ T : Finset (List Bool), IsRightTest isRedBool T →
      (∀ u ∈ T, u.length ≤ N + 1) →
      ∀ u ∈ T, List.replicate (cliqueIndexPos shortlexPosEncode T) .tag ++ liftSigma u ∈ J)
    (F : BoundedThinComplexFactors Bin (hMap4 '' taggedSourceCode I J))
    {t : List Bin} {u_P : List A4}
    (ht : t = hMap4 ([TaggedLetter.sep] ++ u_P ++ [TaggedLetter.sep]))
    (D_P : ℝ) (hD_nonneg : 0 ≤ D_P)
    (hcutP : ∀ y : List Bin,
      ‖∑ i : Fin y.length,
        (wsChar (WordMonoid (hMap4 '' taggedSourceCode I J)) : WordSeries Bin ℂ)
          (t ++ y.take (i.val + 1)) * F.P (y.drop (i.val + 1))‖ ≤ D_P)
    (w : Fin (N + 1) → Bool) (a b : Bool) (hab : a ≠ b) :
    ∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = a ∧ w m.succ = b),
      ‖pBin F ((List.ofFn w).drop (m.1 + 1))‖ ≤ 4 * D_P := by
  let W := hMap4 '' taggedSourceCode I J
  let wL : List Bool := List.ofFn w
  let S_ab : Finset (Fin N) :=
    Finset.univ.filter (fun m : Fin N => w m.castSucc = a ∧ w m.succ = b)
  have hwL_len : wL.length = N + 1 := List.length_ofFn
  have hwL_get : ∀ (idx : ℕ) (hidx : idx < N + 1),
      wL[idx]'(by rw [hwL_len]; exact hidx) = w ⟨idx, hidx⟩ :=
    fun idx hidx => List.getElem_ofFn (by rw [hwL_len]; exact hidx)
  apply sum_norm_le_four_mul_of_nonempty_subsum_le S_ab (fun m => pBin F (wL.drop (m.1 + 1)))
    D_P hD_nonneg
  intro A hA hAne
  let T' : Finset (List Bool) := A.image (fun m : Fin N => wL.take (m.1 + 1))
  have hT'_ne : T'.Nonempty := hAne.image _
  have hT'_nonempty_mem : ∀ u ∈ T', u ≠ [] := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨m, _, rfl⟩
    intro h0
    have hlen := congrArg List.length h0
    rw [List.length_take, hwL_len, List.length_nil] at hlen
    have hm := m.isLt
    omega
  have hT'_len : ∀ u ∈ T', u.length ≤ N + 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨m, _, rfl⟩
    rw [List.length_take, hwL_len]
    omega
  have hT'_clique : IsRightTest isRedBool T' := by
    refine ⟨hT'_ne, hT'_nonempty_mem, ?_⟩
    intro u₁ hu₁ d hd_ne hd_eq
    rcases Finset.mem_image.mp hu₁ with ⟨m₁, hm₁, rfl⟩
    rcases Finset.mem_image.mp hd_eq with ⟨m₂, hm₂, hm₂_eq⟩
    have hm₁_b : w m₁.succ = b := (Finset.mem_filter.mp (hA hm₁)).2.2
    have hm₂_a : w m₂.castSucc = a := (Finset.mem_filter.mp (hA hm₂)).2.1
    have hm_lt : m₁.1 < m₂.1 := by
      have hlen := congrArg List.length hm₂_eq
      rw [List.length_append] at hlen
      simp only [List.length_take, hwL_len] at hlen
      have hpos : 0 < d.length := List.length_pos_iff.mpr hd_ne
      have hm₁l := m₁.isLt; have hm₂l := m₂.isLt
      omega
    have hd_head : d.head? = some b := by
      have hsplit1 : wL.take (m₁.1 + 1) ++ (d ++ wL.drop (m₂.1 + 1)) =
          wL.take (m₁.1 + 1) ++ wL.drop (m₁.1 + 1) := by
        rw [← List.append_assoc, ← hm₂_eq, List.take_append_drop, List.take_append_drop]
      have hdrop_eq : d ++ wL.drop (m₂.1 + 1) = wL.drop (m₁.1 + 1) :=
        List.append_cancel_left hsplit1
      have hh := congrArg List.head? hdrop_eq
      rw [List.head?_append_of_ne_nil _ hd_ne] at hh
      have h1_head : (wL.drop (m₁.1 + 1)).head? = some b := by
        have hlt : m₁.1 + 1 < wL.length := by rw [hwL_len]; omega
        rw [List.head?_drop, List.getElem?_eq_getElem hlt]
        have hget : wL[m₁.1 + 1]'hlt = b := by
          rw [hwL_get (m₁.1 + 1) (by omega)]; exact hm₁_b
        simp [hget]
      exact hh.trans h1_head
    have hd_last : d.getLast? = some a := by
      have hl := congrArg List.getLast? hm₂_eq.symm
      rw [List.getLast?_append_of_ne_nil _ hd_ne] at hl
      have h2_last : (wL.take (m₂.1 + 1)).getLast? = some a := by
        have hlt : m₂.1 < wL.length := by rw [hwL_len]; omega
        rw [List.take_succ_eq_append_getElem hlt, List.getLast?_append_of_ne_nil _ (by simp)]
        have hget : wL[m₂.1]'hlt = a := by
          rw [hwL_get m₂.1 (by omega)]; exact hm₂_a
        simp [hget]
      exact hl.trans h2_last
    rw [isRedBool, hd_head, hd_last]
    simp [hab.symm]
  have hT'_in_J := hJ_cliques T' hT'_clique hT'_len
  let mT := cliqueIndexPos shortlexPosEncode T'
  let y' : List Bin := hMap4 (List.replicate mT .tag ++ liftSigma wL)
  let toCut : Fin N → Fin y'.length := fun m =>
    ⟨(hMap4 (List.replicate mT .tag ++ liftSigma (wL.take (m.1 + 1)))).length - 1, by
      have hp : hMap4 (List.replicate mT .tag ++ liftSigma (wL.take (m.1 + 1))) <+: y' :=
        ⟨hMap4 (liftSigma (wL.drop (m.1 + 1))), by
          change _ = hMap4 (List.replicate mT .tag ++ liftSigma wL)
          rw [← hMap4_append]
          congr 1
          simp only [List.append_assoc, ← liftSigma_append, List.take_append_drop]⟩
      have hpos : 0 < (hMap4 (List.replicate mT .tag ++ liftSigma (wL.take (m.1 + 1)))).length := by
        have hmpos : 0 < mT := cliqueIndexPos_pos shortlexPosEncode T'
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
        rw [hMap4_append, hr, List.replicate_succ, hMap4_cons]
        simp [hDict4]
      have := hp.length_le
      omega⟩
  have hcut_succ : ∀ m : Fin N,
      (toCut m).1 + 1 = (hMap4 (List.replicate mT .tag ++ liftSigma (wL.take (m.1 + 1)))).length := by
    intro m
    have hpos : 0 < (hMap4 (List.replicate mT .tag ++ liftSigma (wL.take (m.1 + 1)))).length := by
      have hmpos : 0 < mT := cliqueIndexPos_pos shortlexPosEncode T'
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
      rw [hMap4_append, hr, List.replicate_succ, hMap4_cons]
      simp [hDict4]
    dsimp [toCut]
    omega
  have htoCut_inj : Function.Injective toCut := by
    intro m₁ m₂ h
    have hs1 := hcut_succ m₁
    have hs2 := hcut_succ m₂
    have heq_len : (hMap4 (List.replicate mT .tag ++ liftSigma (wL.take (m₁.1 + 1)))).length =
        (hMap4 (List.replicate mT .tag ++ liftSigma (wL.take (m₂.1 + 1)))).length := by
      rw [← hs1, ← hs2, congrArg Fin.val h]
    simp only [hMap4_append, List.length_append] at heq_len
    have hlen' : (hMap4 (liftSigma (wL.take (m₁.1 + 1)))).length =
        (hMap4 (liftSigma (wL.take (m₂.1 + 1)))).length := by omega
    have htake1 : (hMap4 (liftSigma wL)).take (hMap4 (liftSigma (wL.take (m₁.1 + 1)))).length =
        hMap4 (liftSigma (wL.take (m₁.1 + 1))) := by
      have hsplit : hMap4 (liftSigma (wL.take (m₁.1 + 1))) ++
          hMap4 (liftSigma (wL.drop (m₁.1 + 1))) = hMap4 (liftSigma wL) := by
        rw [← hMap4_append, ← liftSigma_append, List.take_append_drop]
      rw [← hsplit]; exact List.take_left
    have htake2 : (hMap4 (liftSigma wL)).take (hMap4 (liftSigma (wL.take (m₂.1 + 1)))).length =
        hMap4 (liftSigma (wL.take (m₂.1 + 1))) := by
      have hsplit : hMap4 (liftSigma (wL.take (m₂.1 + 1))) ++
          hMap4 (liftSigma (wL.drop (m₂.1 + 1))) = hMap4 (liftSigma wL) := by
        rw [← hMap4_append, ← liftSigma_append, List.take_append_drop]
      rw [← hsplit]; exact List.take_left
    have heq_map : hMap4 (liftSigma (wL.take (m₁.1 + 1))) =
        hMap4 (liftSigma (wL.take (m₂.1 + 1))) := by
      rw [← htake1, hlen', htake2]
    have heq_w : wL.take (m₁.1 + 1) = wL.take (m₂.1 + 1) :=
      liftSigma_injective (hMap4_injective heq_map)
    have hlw := congrArg List.length heq_w
    simp only [List.length_take, hwL_len] at hlw
    have hm₁l := m₁.isLt; have hm₂l := m₂.isLt
    exact Fin.ext (by omega)
  let gP : Fin y'.length → ℂ := fun i =>
    (wsChar (WordMonoid W) : WordSeries Bin ℂ) (t ++ y'.take (i.val + 1)) * F.P (y'.drop (i.val + 1))
  have hsum_eq : ∑ m ∈ A, pBin F (wL.drop (m.1 + 1)) = ∑ i : Fin y'.length, gP i := by
    have hterm : ∀ m ∈ A, pBin F (wL.drop (m.1 + 1)) = gP (toCut m) := by
      intro m hm
      have hsplit_y : hMap4 (List.replicate mT .tag ++ liftSigma (wL.take (m.1 + 1))) ++
          hMap4 (liftSigma (wL.drop (m.1 + 1))) = y' := by
        change _ = hMap4 (List.replicate mT .tag ++ liftSigma wL)
        rw [← hMap4_append]
        congr 1
        simp only [List.append_assoc, ← liftSigma_append, List.take_append_drop]
      have htake_y : y'.take ((toCut m).val + 1) =
          hMap4 (List.replicate mT .tag ++ liftSigma (wL.take (m.1 + 1))) := by
        rw [hcut_succ m, ← hsplit_y]
        exact List.take_left
      have hdrop_y : y'.drop ((toCut m).val + 1) = hMap4 (liftSigma (wL.drop (m.1 + 1))) := by
        rw [hcut_succ m, ← hsplit_y]
        exact List.drop_left
      have hmem_cut : t ++ y'.take ((toCut m).val + 1) ∈ WordMonoid W := by
        rw [binary_right_test_cut_iff hI_sub hJ_sub hI0 hJ0 ht T' hT'_ne hT'_in_J wL (toCut m)]
        refine ⟨⟨m.1 + 1, by rw [hwL_len]; omega⟩, htake_y, Finset.mem_image_of_mem _ hm⟩
      dsimp [gP]
      rw [hdrop_y, pBin, wsChar_mem hmem_cut, one_mul]
    have hzero : ∀ i : Fin y'.length, i ∉ A.image toCut → gP i = 0 := by
      intro i hi
      have hnot_mem : t ++ y'.take (i.val + 1) ∉ WordMonoid W := by
        intro hmem
        rw [binary_right_test_cut_iff hI_sub hJ_sub hI0 hJ0 ht T' hT'_ne hT'_in_J wL i] at hmem
        rcases hmem with ⟨k, htake_y, hk_T'⟩
        rcases Finset.mem_image.mp hk_T' with ⟨m, hmA, hm_eq⟩
        have hk_eq : k.1 = m.1 + 1 := by
          have hlen := congrArg List.length hm_eq
          simp only [List.length_take] at hlen
          have hk_le : k.1 ≤ wL.length := Nat.lt_succ_iff.mp k.isLt
          have hm_l := m.isLt
          have hm1_le : m.1 + 1 ≤ wL.length := by rw [hwL_len]; omega
          omega
        have htake_len : i.val + 1 =
            (hMap4 (List.replicate mT .tag ++ liftSigma (wL.take (m.1 + 1)))).length := by
          have hlen := congrArg List.length htake_y
          rw [List.length_take_of_le i.2, hk_eq] at hlen
          exact hlen
        apply hi
        refine Finset.mem_image.mpr ⟨m, hmA, Fin.ext ?_⟩
        have hs_m := hcut_succ m
        omega
      dsimp [gP]
      rw [wsChar_not_mem hnot_mem, zero_mul]
    calc ∑ m ∈ A, pBin F (wL.drop (m.1 + 1))
        = ∑ m ∈ A, gP (toCut m) := Finset.sum_congr rfl hterm
      _ = ∑ i ∈ A.image toCut, gP i :=
          (Finset.sum_image (fun x _ y _ => @htoCut_inj x y)).symm
      _ = ∑ i : Fin y'.length, gP i :=
          Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero i hi
  rw [hsum_eq]
  exact hcutP y'

private theorem left_test_sum_bound_gen
    {I J : Set (List A4)}
    (hI_sub : I ⊆ taggedI isRedBool shortlexPosEncode)
    (hJ_sub : J ⊆ taggedJ isRedBool shortlexPosEncode)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {N : ℕ}
    (hI_cliques : ∀ S : Finset (List Bool), IsLeftTest isRedBool S →
      (∀ u ∈ S, u.length ≤ N + 1) →
      ∀ u ∈ S, liftSigma u ++ List.replicate (cliqueIndexPos shortlexPosEncode S) .tag ∈ I)
    (F : BoundedThinComplexFactors Bin (hMap4 '' taggedSourceCode I J))
    {s : List Bin} {u_Q : List A4}
    (hs : s = hMap4 ([TaggedLetter.sep] ++ u_Q ++ [TaggedLetter.sep]))
    (D_Q : ℝ) (hD_nonneg : 0 ≤ D_Q)
    (hcutQ : ∀ x : List Bin,
      ‖∑ i : Fin x.length,
        F.Q (x.take i) *
          (wsChar (WordMonoid (hMap4 '' taggedSourceCode I J)) : WordSeries Bin ℂ)
            (x.drop i ++ s)‖ ≤ D_Q) :
    ∑ k ∈ Finset.range (N + 1), (meanQ0 F k + meanQ1 F k) ≤ ‖F.Q []‖ + 24 * D_Q := by
  have hsum_aligned : ∑ m : Fin N, meanQ0 F (m.1 + 1) ≤ 16 * D_Q := by
    have hw_bound : ∀ w : Fin (N + 1) → Bool,
        ∑ m : Fin N,
          (if w m.succ = w m.castSucc then
            ‖q0 F ((List.ofFn w).take (m.1 + 1))‖
          else 0) ≤ 8 * D_Q := by
      intro w
      have hff := left_aligned_clique_sum_le hI_sub hJ_sub hI0 hJ0 hI_cliques F hs D_Q hD_nonneg hcutQ w false
      have htt := left_aligned_clique_sum_le hI_sub hJ_sub hI0 hJ0 hI_cliques F hs D_Q hD_nonneg hcutQ w true
      have hsplit : (∑ m : Fin N, if w m.succ = w m.castSucc then
            ‖q0 F ((List.ofFn w).take (m.1 + 1))‖ else 0) =
          (∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = false ∧ w m.succ = false),
            ‖q0 F ((List.ofFn w).take (m.1 + 1))‖) +
          (∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = true ∧ w m.succ = true),
            ‖q0 F ((List.ofFn w).take (m.1 + 1))‖) := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        cases w m.castSucc <;> cases w m.succ <;> simp
      linarith
    have havg : ∑ w : Fin (N + 1) → Bool,
        ∑ m : Fin N,
          (if w m.succ = w m.castSucc then
            ‖q0 F ((List.ofFn w).take (m.1 + 1))‖
          else 0) ≤ ((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_Q) := by
      calc ∑ w : Fin (N + 1) → Bool, _
          ≤ ∑ _w : Fin (N + 1) → Bool, (8 * D_Q) := Finset.sum_le_sum fun w _ => hw_bound w
        _ = ((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_Q) := by simp
    have hswap :
        ∑ w : Fin (N + 1) → Bool,
          ∑ m : Fin N,
            (if w m.succ = w m.castSucc then
              ‖q0 F ((List.ofFn w).take (m.1 + 1))‖
            else 0) =
        ∑ m : Fin N, ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) *
          ∑ x : Fin (m.1 + 1) → Bool, ‖q0 F (List.ofFn x)‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      let e := splitFinFunAt m.succ
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      have hpt : ∀ x : Fin (m.1 + 1) → Bool, ∀ b : Bool,
          ∀ r : Fin (N + 1 - 1 - (m.1 + 1)) → Bool,
          (if (e.symm (x, b, r)) m.succ = (e.symm (x, b, r)) m.castSucc then
            ‖q0 F ((List.ofFn (e.symm (x, b, r))).take (m.1 + 1))‖ else 0) =
          (if b = x ⟨m.1, Nat.lt_succ_self m.1⟩ then ‖q0 F (List.ofFn x)‖ else 0) := by
        intro x b r
        have htake : (List.ofFn (e.symm (x, b, r))).take (m.1 + 1) = List.ofFn x := by
          simpa using ofFn_splitFinFunAt_take m.succ x b r
        have hcast : (e.symm (x, b, r)) m.castSucc = x ⟨m.1, Nat.lt_succ_self m.1⟩ := by
          have hlt : (m.castSucc : Fin (N + 1)).1 < m.succ.1 := Nat.lt_succ_self m.1
          change (if h1 : (m.castSucc : Fin (N + 1)).1 < m.succ.1 then
            x ⟨(m.castSucc : Fin (N + 1)).1, h1⟩ else _) = _
          rw [dif_pos hlt]
          rfl
        have hsucc : (e.symm (x, b, r)) m.succ = b := by
          simp [e, splitFinFunAt]
        rw [htake, hcast, hsucc]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      calc ∑ b : Bool, ∑ r : Fin (N + 1 - 1 - (m.1 + 1)) → Bool,
            (if (e.symm (x, b, r)) m.succ = (e.symm (x, b, r)) m.castSucc then
              ‖q0 F ((List.ofFn (e.symm (x, b, r))).take (m.1 + 1))‖ else 0)
          = ∑ b : Bool, ∑ _r : Fin (N + 1 - 1 - (m.1 + 1)) → Bool,
              (if b = x ⟨m.1, Nat.lt_succ_self m.1⟩ then ‖q0 F (List.ofFn x)‖ else 0) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => hpt x b r
        _ = ∑ b : Bool, ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) *
              (if b = x ⟨m.1, Nat.lt_succ_self m.1⟩ then ‖q0 F (List.ofFn x)‖ else 0) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              show N + 1 - 1 - (m.1 + 1) = N - 1 - m.1 by omega, nsmul_eq_mul]
        _ = ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) * ∑ b : Bool,
              (if b = x ⟨m.1, Nat.lt_succ_self m.1⟩ then ‖q0 F (List.ofFn x)‖ else 0) := by
            rw [← Finset.mul_sum]
        _ = ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) * ‖q0 F (List.ofFn x)‖ := by
            congr 1
            cases x ⟨m.1, Nat.lt_succ_self m.1⟩ <;> simp
    rw [hswap] at havg
    have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (N + 1))
    have hpow : ∀ m : Fin N,
        (2 : ℝ)⁻¹ ^ (N + 1) * ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (m.1 + 1)) := by
      intro m
      have hml := m.isLt
      push_cast
      rw [inv_pow, inv_pow]
      field_simp
      rw [← pow_succ, ← pow_add, show N - 1 - m.1 + 1 + (m.1 + 1) = N + 1 by omega]
    have hlhs :
        (2 : ℝ)⁻¹ ^ (N + 1) *
          ∑ m : Fin N, ((2 ^ (N - 1 - m.1) : ℕ) : ℝ) *
            ∑ x : Fin (m.1 + 1) → Bool, ‖q0 F (List.ofFn x)‖ =
        (2 : ℝ)⁻¹ * ∑ m : Fin N, meanQ0 F (m.1 + 1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, hpow m, mul_assoc]
      rfl
    have hrhs : (2 : ℝ)⁻¹ ^ (N + 1) * (((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_Q)) = 8 * D_Q := by
      push_cast
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hlhs, hrhs] at hmul
    linarith
  have hsum_unaligned : ∑ k ∈ Finset.range (N + 1), meanQ1 F k ≤ 8 * D_Q := by
    have hw_bound : ∀ w : Fin (N + 1) → Bool,
        ∑ k : Fin (N + 1),
          (if w k = true then ‖q1 F ((List.ofFn w).take k)‖ else 0) ≤ 4 * D_Q := by
      intro w
      have h := left_unaligned_clique_sum_le hI_sub hJ_sub hI0 hJ0 hI_cliques F hs D_Q hD_nonneg hcutQ w
      rwa [Finset.sum_filter] at h
    have havg : ∑ w : Fin (N + 1) → Bool,
        ∑ k : Fin (N + 1),
          (if w k = true then ‖q1 F ((List.ofFn w).take k)‖ else 0) ≤
        ((2 ^ (N + 1) : ℕ) : ℝ) * (4 * D_Q) := by
      calc ∑ w : Fin (N + 1) → Bool, _
          ≤ ∑ _w : Fin (N + 1) → Bool, (4 * D_Q) := Finset.sum_le_sum fun w _ => hw_bound w
        _ = ((2 ^ (N + 1) : ℕ) : ℝ) * (4 * D_Q) := by simp
    have hswap :
        ∑ w : Fin (N + 1) → Bool,
          ∑ k : Fin (N + 1),
            (if w k = true then ‖q1 F ((List.ofFn w).take k)‖ else 0) =
        ∑ k : Fin (N + 1), ((2 ^ (N - k.1) : ℕ) : ℝ) *
          ∑ x : Fin k.1 → Bool, ‖q1 F (List.ofFn x)‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      let e := splitFinFunAt k
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      have hpt : ∀ x : Fin k.1 → Bool, ∀ b : Bool, ∀ r : Fin (N + 1 - 1 - k.1) → Bool,
          (if (e.symm (x, b, r)) k = true then
            ‖q1 F ((List.ofFn (e.symm (x, b, r))).take k)‖ else 0) =
          (if b = true then ‖q1 F (List.ofFn x)‖ else 0) := by
        intro x b r
        have htake := ofFn_splitFinFunAt_take k x b r
        have hwk : (e.symm (x, b, r)) k = b := by simp [e, splitFinFunAt]
        rw [htake, hwk]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      calc ∑ b : Bool, ∑ r : Fin (N + 1 - 1 - k.1) → Bool,
            (if (e.symm (x, b, r)) k = true then
              ‖q1 F ((List.ofFn (e.symm (x, b, r))).take k)‖ else 0)
          = ∑ b : Bool, ∑ _r : Fin (N + 1 - 1 - k.1) → Bool,
              (if b = true then ‖q1 F (List.ofFn x)‖ else 0) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => hpt x b r
        _ = ∑ b : Bool, ((2 ^ (N - k.1) : ℕ) : ℝ) *
              (if b = true then ‖q1 F (List.ofFn x)‖ else 0) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              show N + 1 - 1 - k.1 = N - k.1 by omega, nsmul_eq_mul]
        _ = ((2 ^ (N - k.1) : ℕ) : ℝ) * ∑ b : Bool,
              (if b = true then ‖q1 F (List.ofFn x)‖ else 0) := by
            rw [← Finset.mul_sum]
        _ = ((2 ^ (N - k.1) : ℕ) : ℝ) * ‖q1 F (List.ofFn x)‖ := by simp
    rw [hswap] at havg
    have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (N + 1))
    have hpow : ∀ k : Fin (N + 1),
        (2 : ℝ)⁻¹ ^ (N + 1) * ((2 ^ (N - k.1) : ℕ) : ℝ) = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ k.1) := by
      intro k
      have hkl := k.isLt
      push_cast
      rw [inv_pow, inv_pow]
      field_simp
      rw [← pow_succ, ← pow_add, show N - k.1 + 1 + k.1 = N + 1 by omega]
    have hlhs :
        (2 : ℝ)⁻¹ ^ (N + 1) *
          ∑ k : Fin (N + 1), ((2 ^ (N - k.1) : ℕ) : ℝ) *
            ∑ x : Fin k.1 → Bool, ‖q1 F (List.ofFn x)‖ =
        (2 : ℝ)⁻¹ * ∑ k ∈ Finset.range (N + 1), meanQ1 F k := by
      rw [Finset.mul_sum, Finset.mul_sum,
        ← Fin.sum_univ_eq_sum_range (fun k => (2 : ℝ)⁻¹ * meanQ1 F k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, hpow k, mul_assoc]
      rfl
    have hrhs : (2 : ℝ)⁻¹ ^ (N + 1) * (((2 ^ (N + 1) : ℕ) : ℝ) * (4 * D_Q)) = 4 * D_Q := by
      push_cast
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hlhs, hrhs] at hmul
    linarith
  have hsum_q0 : ∑ k ∈ Finset.range (N + 1), meanQ0 F k ≤ ‖F.Q []‖ + 16 * D_Q := by
    rw [Finset.sum_range_succ', meanQ0_zero,
      ← Fin.sum_univ_eq_sum_range (fun m => meanQ0 F (m + 1))]
    linarith
  rw [Finset.sum_add_distrib]
  linarith

private theorem right_test_sum_bound_gen
    {I J : Set (List A4)}
    (hI_sub : I ⊆ taggedI isRedBool shortlexPosEncode)
    (hJ_sub : J ⊆ taggedJ isRedBool shortlexPosEncode)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    {N : ℕ}
    (hJ_cliques : ∀ T : Finset (List Bool), IsRightTest isRedBool T →
      (∀ u ∈ T, u.length ≤ N + 1) →
      ∀ u ∈ T, List.replicate (cliqueIndexPos shortlexPosEncode T) .tag ++ liftSigma u ∈ J)
    (F : BoundedThinComplexFactors Bin (hMap4 '' taggedSourceCode I J))
    {t : List Bin} {u_P : List A4}
    (ht : t = hMap4 ([TaggedLetter.sep] ++ u_P ++ [TaggedLetter.sep]))
    (D_P : ℝ) (hD_nonneg : 0 ≤ D_P)
    (hcutP : ∀ y : List Bin,
      ‖∑ i : Fin y.length,
        (wsChar (WordMonoid (hMap4 '' taggedSourceCode I J)) : WordSeries Bin ℂ)
          (t ++ y.take (i.val + 1)) * F.P (y.drop (i.val + 1))‖ ≤ D_P) :
    ∑ n ∈ Finset.range (N + 1), meanPBin F n ≤ ‖F.P []‖ + 16 * D_P := by
  have hsum_pos : ∑ m : Fin N, meanPBin F (N - m.1) ≤ 16 * D_P := by
    have hw_bound : ∀ w : Fin (N + 1) → Bool,
        ∑ m : Fin N,
          (if w m.succ ≠ w m.castSucc then
            ‖pBin F ((List.ofFn w).drop (m.1 + 1))‖
          else 0) ≤ 8 * D_P := by
      intro w
      have h01 := right_prefix_clique_sum_le hI_sub hJ_sub hI0 hJ0 hJ_cliques F ht D_P hD_nonneg hcutP
        w false true (by decide)
      have h10 := right_prefix_clique_sum_le hI_sub hJ_sub hI0 hJ0 hJ_cliques F ht D_P hD_nonneg hcutP
        w true false (by decide)
      have hsplit : (∑ m : Fin N, if w m.succ ≠ w m.castSucc then
            ‖pBin F ((List.ofFn w).drop (m.1 + 1))‖ else 0) =
          (∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = false ∧ w m.succ = true),
            ‖pBin F ((List.ofFn w).drop (m.1 + 1))‖) +
          (∑ m ∈ Finset.univ.filter (fun m : Fin N => w m.castSucc = true ∧ w m.succ = false),
            ‖pBin F ((List.ofFn w).drop (m.1 + 1))‖) := by
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        cases w m.castSucc <;> cases w m.succ <;> simp
      linarith
    have havg : ∑ w : Fin (N + 1) → Bool,
        ∑ m : Fin N,
          (if w m.succ ≠ w m.castSucc then
            ‖pBin F ((List.ofFn w).drop (m.1 + 1))‖
          else 0) ≤ ((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_P) := by
      calc ∑ w : Fin (N + 1) → Bool, _
          ≤ ∑ _w : Fin (N + 1) → Bool, (8 * D_P) := Finset.sum_le_sum fun w _ => hw_bound w
        _ = ((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_P) := by simp
    have hswap :
        ∑ w : Fin (N + 1) → Bool,
          ∑ m : Fin N,
            (if w m.succ ≠ w m.castSucc then
              ‖pBin F ((List.ofFn w).drop (m.1 + 1))‖
            else 0) =
        ∑ m : Fin N, ((2 ^ m.1 : ℕ) : ℝ) *
          ∑ y : Fin (N - m.1) → Bool, ‖pBin F (List.ofFn y)‖ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      let e := splitFinFunAt m.castSucc
      rw [← e.symm.sum_comp]
      simp_rw [Fintype.sum_prod_type]
      have hpt : ∀ x : Fin m.castSucc.1 → Bool, ∀ b : Bool,
          ∀ r : Fin (N + 1 - 1 - m.castSucc.1) → Bool,
          (if (e.symm (x, b, r)) m.succ ≠ (e.symm (x, b, r)) m.castSucc then
            ‖pBin F ((List.ofFn (e.symm (x, b, r))).drop (m.1 + 1))‖ else 0) =
          (if r ⟨0, by have := m.isLt; simp only [Fin.val_castSucc]; omega⟩ ≠ b then
            ‖pBin F (List.ofFn r)‖ else 0) := by
        intro x b r
        have hdrop : (List.ofFn (e.symm (x, b, r))).drop (m.1 + 1) = List.ofFn r := by
          simpa using ofFn_splitFinFunAt_drop m.castSucc x b r
        have hcast : (e.symm (x, b, r)) m.castSucc = b := by simp [e, splitFinFunAt]
        have hsucc : (e.symm (x, b, r)) m.succ =
            r ⟨0, by have := m.isLt; simp only [Fin.val_castSucc]; omega⟩ := by
          have h1 : ¬ m.1 + 1 < m.1 := by omega
          change (if h1 : m.1 + 1 < m.1 then x ⟨m.1 + 1, h1⟩
            else if h2 : m.1 + 1 = m.1 then b else r ⟨m.1 + 1 - (m.1 + 1), _⟩) = _
          simp [h1]
        rw [hdrop, hcast, hsucc]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun r _ => hpt x b r]
      simp only [Fin.val_castSucc]
      calc ∑ _x : Fin m.1 → Bool, ∑ b : Bool, ∑ r : Fin (N + 1 - 1 - m.1) → Bool,
            (if r ⟨0, by have := m.isLt; omega⟩ ≠ b then ‖pBin F (List.ofFn r)‖ else 0)
          = ∑ _x : Fin m.1 → Bool, ∑ r : Fin (N + 1 - 1 - m.1) → Bool, ∑ b : Bool,
              (if r ⟨0, by have := m.isLt; omega⟩ ≠ b then ‖pBin F (List.ofFn r)‖ else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ _x : Fin m.1 → Bool, ∑ r : Fin (N + 1 - 1 - m.1) → Bool, ‖pBin F (List.ofFn r)‖ := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun r _ => ?_
            cases r ⟨0, by have := m.isLt; omega⟩ <;> simp
        _ = ((2 ^ m.1 : ℕ) : ℝ) * ∑ r : Fin (N - m.1) → Bool, ‖pBin F (List.ofFn r)‖ := by
            simp
    rw [hswap] at havg
    have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (N + 1))
    have hpow : ∀ m : Fin N,
        (2 : ℝ)⁻¹ ^ (N + 1) * ((2 ^ m.1 : ℕ) : ℝ) = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (N - m.1)) := by
      intro m
      have hml := m.isLt
      push_cast
      rw [inv_pow, inv_pow]
      field_simp
      rw [← pow_succ, ← pow_add, show m.1 + 1 + (N - m.1) = N + 1 by omega]
    have hlhs :
        (2 : ℝ)⁻¹ ^ (N + 1) *
          ∑ m : Fin N, ((2 ^ m.1 : ℕ) : ℝ) *
            ∑ y : Fin (N - m.1) → Bool, ‖pBin F (List.ofFn y)‖ =
        (2 : ℝ)⁻¹ * ∑ m : Fin N, meanPBin F (N - m.1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, hpow m, mul_assoc]
      rfl
    have hrhs : (2 : ℝ)⁻¹ ^ (N + 1) * (((2 ^ (N + 1) : ℕ) : ℝ) * (8 * D_P)) = 8 * D_P := by
      push_cast
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hlhs, hrhs] at hmul
    linarith
  have hrev : ∑ m : Fin N, meanPBin F (m.1 + 1) = ∑ m : Fin N, meanPBin F (N - m.1) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hml := m.isLt
    congr 1
    simp only [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [Finset.sum_range_succ', meanPBin_zero,
    ← Fin.sum_univ_eq_sum_range (fun n => meanPBin F (n + 1)), hrev]
  linarith

private theorem hDict4_sep_factor_of_mem_taggedBinaryCode {I J : Set (List A4)} :
    ∀ z ∈ hMap4 '' taggedSourceCode I J, IsFactor (hDict4 .sep) z := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨p, s, hps⟩ := List.append_of_mem (taggedSourceCode_mem_has_sep w hw)
  have hw_eq : w = p ++ [TaggedLetter.sep] ++ s := by simpa [List.append_assoc] using hps
  rw [hw_eq, hMap4_append, hMap4_append]
  exact ⟨hMap4 p, hMap4 s, by simp [hMap4_cons, List.append_assoc]⟩

private theorem not_isFactor_hDict4_sep_hMap4_liftSigma (x : List Bool) :
    ¬ IsFactor (hDict4 .sep) (hMap4 (liftSigma x)) := by
  have hno_tt : ∀ u : List Bool, ¬ IsFactor [true, true] (hMap4 (liftSigma u)) := by
    intro u ⟨p, s, hps⟩
    induction u generalizing p with
    | nil =>
      simp [liftSigma, hMap4_nil] at hps
    | cons b u ih =>
      rw [show hMap4 (liftSigma (b :: u)) = hDict4 (.test b) ++ hMap4 (liftSigma u) by rfl] at hps
      cases b
      · cases p with
        | nil => simp [hDict4] at hps
        | cons b0 p' =>
          simp only [hDict4, List.cons_append, List.cons.injEq] at hps
          exact ih p' (by simpa [List.append_assoc] using hps.2)
      · cases p with
        | nil => simp [hDict4] at hps
        | cons b0 p' =>
          cases p' with
          | nil => simp [hDict4] at hps
          | cons b1 p'' =>
            simp only [hDict4, List.cons_append, List.cons.injEq] at hps
            exact ih p'' (by simpa [List.append_assoc] using hps.2.2)
  intro hfac
  have htt : IsFactor [true, true] (hDict4 .sep) := ⟨[], [false], rfl⟩
  exact hno_tt x (htt.trans hfac)

theorem binary_slice_equation
    {W : Set (List Bin)} (hW : IsCode W) (hWa : ∀ z ∈ W, IsFactor (hDict4 .sep) z)
    (F : BoundedThinComplexFactors Bin W) (w : List Bool) :
    (1 : ℂ) =
      (∑ k : Fin (w.length + 1),
        q0 F (w.take k) * pBin F (w.drop k)) +
      (∑ k : Fin w.length,
        if w[k] = true then
          q1 F (w.take k) * pBin F (false :: w.drop (k.val + 1))
        else 0) := by
  let x := hMap4 (liftSigma w)
  have h1 : (1 : ℂ) = wsMul (wsMul F.Q (wsChar (WordMonoid W))) F.P x := by
    have hu := congrFun (wsChar_univ_eq_Q_mul_Wstar_mul_P hW F) x
    simpa [wsChar_mem (Set.mem_univ x)] using hu
  have hno_Wstar : ∀ {u : List Bin}, IsFactor u x → u ∈ WordMonoid W → u = [] := by
    intro u hu ⟨ws, hws, hflat⟩
    cases ws with
    | nil => simpa using hflat.symm
    | cons z zs =>
      exfalso
      have hfac_z : IsFactor z u := ⟨[], zs.flatten, by simpa using hflat⟩
      have hfac_sep : IsFactor (hDict4 .sep) x :=
        (hWa z (hws z (by simp))).trans (hfac_z.trans hu)
      exact not_isFactor_hDict4_sep_hMap4_liftSigma w hfac_sep
  have hQP_eq : wsMul (wsMul F.Q (wsChar (WordMonoid W))) F.P x =
      ∑ i : Fin (x.length + 1), F.Q (x.take i) * F.P (x.drop i) := by
    rw [wsMul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hinner : wsMul F.Q (wsChar (WordMonoid W)) (x.take i) = F.Q (x.take i) := by
      rw [wsMul_apply]
      let idxLast : Fin ((x.take i).length + 1) := Fin.last (x.take i).length
      have hsingle : (∑ j : Fin ((x.take i).length + 1),
          F.Q ((x.take i).take j) * (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((x.take i).drop j)) =
          F.Q ((x.take i).take idxLast) *
            (wsChar (WordMonoid W) : WordSeries Bin ℂ) ((x.take i).drop idxLast) := by
        refine Finset.sum_eq_single idxLast (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ _) h)
        by_cases hmem : (x.take i).drop j ∈ WordMonoid W
        · exfalso
          have hfac : IsFactor ((x.take i).drop j) x :=
            (isFactor_of_suffix ⟨(x.take i).take j, List.take_append_drop _ _⟩).trans
              (isFactor_of_prefix ⟨x.drop i, List.take_append_drop _ _⟩)
          have hnil := hno_Wstar hfac hmem
          have hlen0 := congrArg List.length hnil
          simp only [List.length_drop, List.length_nil] at hlen0
          apply hj
          ext
          simp only [idxLast, Fin.val_last]
          omega
        · rw [wsChar_not_mem hmem, mul_zero]
      rw [hsingle]
      have ht_last : (x.take i).take idxLast = x.take i := by simp [idxLast]
      have hd_last : (x.take i).drop idxLast = [] := by simp [idxLast]
      rw [ht_last, hd_last, wsChar_mem (nil_mem_wordMonoid W), mul_one]
    rw [hinner]
  rw [hQP_eq] at h1
  let toSum : Fin (x.length + 1) → Fin (w.length + 1) ⊕ {k : Fin w.length // w[k] = true} :=
    fun i =>
      if h : ∃ k : Fin (w.length + 1), x.take i = hMap4 (liftSigma (w.take k)) then
        Sum.inl (Classical.choose h)
      else
        let h2 : ∃ k : Fin w.length, w[k] = true ∧
            x.take i = hMap4 (liftSigma (w.take k)) ++ [true] := by
          rcases hMap4_liftSigma_split_at w i (Nat.lt_succ_iff.mp i.2) with
              ⟨k, ht, _⟩ | ⟨k, hk, ht, _⟩
          · exact absurd ⟨k, ht⟩ h
          · exact ⟨k, hk, ht⟩
        Sum.inr ⟨Classical.choose h2, (Classical.choose_spec h2).1⟩
  let lenInl : Fin (w.length + 1) → Fin (x.length + 1) := fun k =>
    ⟨(hMap4 (liftSigma (w.take k))).length, by
      have hp : hMap4 (liftSigma (w.take k)) <+: x :=
        ⟨hMap4 (liftSigma (w.drop k)), by
          change hMap4 (liftSigma (w.take k)) ++ hMap4 (liftSigma (w.drop k)) = hMap4 (liftSigma w)
          rw [← hMap4_append, ← liftSigma_append, List.take_append_drop]⟩
      exact Nat.lt_succ_of_le hp.length_le⟩
  let lenInr : {k : Fin w.length // w[k] = true} → Fin (x.length + 1) := fun k =>
    ⟨(hMap4 (liftSigma (w.take k.1)) ++ [true]).length, by
      have hk_val : w.take (k.1.val + 1) = w.take k.1 ++ [true] := by
        have hts := List.take_succ_eq_append_getElem k.1.2
        have hkw : w[k.1.val] = true := k.2
        rw [hkw] at hts
        exact hts
      have hp : hMap4 (liftSigma (w.take k.1)) ++ [true] <+: x := by
        refine ⟨[false] ++ hMap4 (liftSigma (w.drop (k.1.val + 1))), ?_⟩
        have hsplit : w = w.take k.1 ++ [true] ++ w.drop (k.1.val + 1) := by
          rw [← hk_val, List.take_append_drop]
        conv_rhs => rw [show x = hMap4 (liftSigma w) by rfl, hsplit]
        simp only [liftSigma_append, hMap4_append, List.append_assoc]
        rfl
      exact Nat.lt_succ_of_le hp.length_le⟩
  let e : Fin (x.length + 1) ≃ Fin (w.length + 1) ⊕ {k : Fin w.length // w[k] = true} :=
    { toFun := toSum
      invFun := Sum.elim lenInl lenInr
      left_inv := fun i => by
        dsimp [toSum]
        by_cases h : ∃ k : Fin (w.length + 1), x.take i = hMap4 (liftSigma (w.take k))
        · rw [dif_pos h, Sum.elim_inl]
          ext
          let k₀ : Fin (w.length + 1) := Classical.choose h
          have hk₀ : x.take i = hMap4 (liftSigma (w.take k₀)) := Classical.choose_spec h
          change (hMap4 (liftSigma (w.take k₀))).length = i.1
          rw [← hk₀, List.length_take_of_le (Nat.lt_succ_iff.mp i.2)]
        · rw [dif_neg h, Sum.elim_inr]
          have h2 : ∃ k : Fin w.length, w[k] = true ∧
              x.take i = hMap4 (liftSigma (w.take k)) ++ [true] := by
            rcases hMap4_liftSigma_split_at w i (Nat.lt_succ_iff.mp i.2) with
                ⟨k, ht, _⟩ | ⟨k, hk, ht, _⟩
            · exact absurd ⟨k, ht⟩ h
            · exact ⟨k, hk, ht⟩
          ext
          let k₀ : Fin w.length := Classical.choose h2
          have hk₀ : x.take i = hMap4 (liftSigma (w.take k₀)) ++ [true] := (Classical.choose_spec h2).2
          change (hMap4 (liftSigma (w.take k₀)) ++ [true]).length = i.1
          rw [← hk₀, List.length_take_of_le (Nat.lt_succ_iff.mp i.2)]
      right_inv := fun s => by
        dsimp [toSum]
        rcases s with k | ⟨k, hk⟩
        · have hx_take : x.take (hMap4 (liftSigma (w.take k))).length =
              hMap4 (liftSigma (w.take k)) := by
            have hx_eq : hMap4 (liftSigma (w.take k)) ++ hMap4 (liftSigma (w.drop k)) = x := by
              change hMap4 (liftSigma (w.take k)) ++ hMap4 (liftSigma (w.drop k)) = hMap4 (liftSigma w)
              rw [← hMap4_append, ← liftSigma_append, List.take_append_drop]
            rw [← hx_eq]
            exact List.take_left
          have h : ∃ k' : Fin (w.length + 1),
              x.take (lenInl k).1 = hMap4 (liftSigma (w.take k')) := ⟨k, hx_take⟩
          change (if h : ∃ k' : Fin (w.length + 1),
              x.take (lenInl k).1 = hMap4 (liftSigma (w.take k')) then
            Sum.inl (Classical.choose h) else _) = Sum.inl k
          rw [dif_pos h]
          congr 1
          exact hMap4_liftSigma_split_inj_aligned w ((Classical.choose_spec h).symm.trans hx_take)
        · have hx_take : x.take (hMap4 (liftSigma (w.take k)) ++ [true]).length =
              hMap4 (liftSigma (w.take k)) ++ [true] := by
            have hk_val : w.take (k.val + 1) = w.take k ++ [true] := by
              have hts := List.take_succ_eq_append_getElem k.2
              have hkw : w[k.val] = true := hk
              rw [hkw] at hts
              exact hts
            have hsplit : w = w.take k ++ [true] ++ w.drop (k.val + 1) := by
              rw [← hk_val, List.take_append_drop]
            have hx_eq : (hMap4 (liftSigma (w.take k)) ++ [true]) ++
                ([false] ++ hMap4 (liftSigma (w.drop (k.val + 1)))) = x := by
              change _ = hMap4 (liftSigma w)
              conv_rhs => rw [hsplit]
              simp only [liftSigma_append, hMap4_append, List.append_assoc]
              rfl
            rw [← hx_eq]
            exact List.take_left
          have hnot : ¬ ∃ k' : Fin (w.length + 1),
              x.take (lenInr ⟨k, hk⟩).1 = hMap4 (liftSigma (w.take k')) := by
            rintro ⟨k', hk'⟩
            exact hMap4_liftSigma_aligned_ne_unaligned w k' k (hk'.symm.trans hx_take)
          have h2 : ∃ k' : Fin w.length, w[k'] = true ∧
              x.take (lenInr ⟨k, hk⟩).1 = hMap4 (liftSigma (w.take k')) ++ [true] :=
            ⟨k, hk, hx_take⟩
          let k₀ : Fin w.length := Classical.choose h2
          change (if h : ∃ k' : Fin (w.length + 1),
              x.take (lenInr ⟨k, hk⟩).1 = hMap4 (liftSigma (w.take k')) then
            Sum.inl (Classical.choose h) else
            Sum.inr (⟨k₀, (Classical.choose_spec h2).1⟩ : {k : Fin w.length // w[k] = true})) =
              (Sum.inr ⟨k, hk⟩ : Fin (w.length + 1) ⊕ {k : Fin w.length // w[k] = true})
          rw [dif_neg hnot]
          congr 1
          ext1
          exact hMap4_liftSigma_split_inj_unaligned w
            ((Classical.choose_spec h2).2.symm.trans hx_take) }
  rw [h1, ← e.symm.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hx_eq : hMap4 (liftSigma (w.take k)) ++ hMap4 (liftSigma (w.drop k)) = x := by
      change hMap4 (liftSigma (w.take k)) ++ hMap4 (liftSigma (w.drop k)) = hMap4 (liftSigma w)
      rw [← hMap4_append, ← liftSigma_append, List.take_append_drop]
    have ht : x.take (e.symm (Sum.inl k)) = hMap4 (liftSigma (w.take k)) := by
      change x.take (hMap4 (liftSigma (w.take k))).length = hMap4 (liftSigma (w.take k))
      rw [← hx_eq]
      exact List.take_left
    have hd : x.drop (e.symm (Sum.inl k)) = hMap4 (liftSigma (w.drop k)) := by
      change x.drop (hMap4 (liftSigma (w.take k))).length = hMap4 (liftSigma (w.drop k))
      rw [← hx_eq]
      exact List.drop_left
    rw [ht, hd]
    rfl
  · have hsub_eq :
        (∑ k : {k : Fin w.length // w[k] = true},
          F.Q (x.take (e.symm (Sum.inr k))) * F.P (x.drop (e.symm (Sum.inr k)))) =
        ∑ k : {k : Fin w.length // w[k] = true},
          q1 F (w.take k.1) * pBin F (false :: w.drop (k.1.val + 1)) := by
      refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ => ?_
      have hk_val : w.take (k.val + 1) = w.take k ++ [true] := by
        have hts := List.take_succ_eq_append_getElem k.2
        have hkw : w[k.val] = true := hk
        rw [hkw] at hts
        exact hts
      have hsplit : w = w.take k ++ [true] ++ w.drop (k.val + 1) := by
        rw [← hk_val, List.take_append_drop]
      have hx_eq : (hMap4 (liftSigma (w.take k)) ++ [true]) ++
          ([false] ++ hMap4 (liftSigma (w.drop (k.val + 1)))) = x := by
        change _ = hMap4 (liftSigma w)
        conv_rhs => rw [hsplit]
        simp only [liftSigma_append, hMap4_append, List.append_assoc]
        rfl
      have ht : x.take (e.symm (Sum.inr ⟨k, hk⟩)) = hMap4 (liftSigma (w.take k)) ++ [true] := by
        change x.take (hMap4 (liftSigma (w.take k)) ++ [true]).length =
          hMap4 (liftSigma (w.take k)) ++ [true]
        rw [← hx_eq]
        exact List.take_left
      have hd : x.drop (e.symm (Sum.inr ⟨k, hk⟩)) =
          hMap4 (liftSigma (false :: w.drop (k.val + 1))) := by
        change x.drop (hMap4 (liftSigma (w.take k)) ++ [true]).length =
          hMap4 (liftSigma (false :: w.drop (k.val + 1)))
        rw [← hx_eq, List.drop_left]
        rfl
      rw [ht, hd]
      rfl
    rw [hsub_eq]
    symm
    let p : Fin w.length → Prop := fun k => w[k] = true
    have hfilt : (∑ k : Fin w.length, if w[k] = true then
          q1 F (w.take k) * pBin F (false :: w.drop (k.val + 1))
        else 0) =
        ∑ k ∈ (Finset.univ.filter p),
          q1 F (w.take k) * pBin F (false :: w.drop (k.val + 1)) :=
      (Finset.sum_filter _ _).symm
    rw [hfilt]
    exact Finset.sum_subtype (Finset.univ.filter p) (by simp [p])
      (fun k => q1 F (w.take k) * pBin F (false :: w.drop (k.val + 1)))

private theorem slice_mean_inequality_gen
    {W : Set (List Bin)} (hW : IsCode W) (hWa : ∀ z ∈ W, IsFactor (hDict4 .sep) z)
    (F : BoundedThinComplexFactors Bin W) (n : ℕ) :
    1 ≤ ∑ k ∈ Finset.range (n + 1), (meanQ0 F k + meanQ1 F k) * meanPBin F (n - k) := by
  have hw_bound : ∀ w : Fin n → Bool, (1 : ℝ) ≤
      (∑ k : Fin (n + 1),
        ‖q0 F ((List.ofFn w).take k.1)‖ * ‖pBin F ((List.ofFn w).drop k.1)‖) +
      (∑ k : Fin n,
        if w k = true then
          ‖q1 F ((List.ofFn w).take k.1)‖ * ‖pBin F (false :: (List.ofFn w).drop (k.1 + 1))‖
        else 0) := by
    intro w
    have hwL_len : (List.ofFn w).length = n := List.length_ofFn
    have hseq := binary_slice_equation hW hWa F (List.ofFn w)
    have h1eq : (∑ k : Fin ((List.ofFn w).length + 1),
        q0 F ((List.ofFn w).take k) * pBin F ((List.ofFn w).drop k)) =
        ∑ k : Fin (n + 1),
          q0 F ((List.ofFn w).take k.1) * pBin F ((List.ofFn w).drop k.1) := by
      let e1 : Fin ((List.ofFn w).length + 1) ≃ Fin (n + 1) := finCongr (by rw [hwL_len])
      rw [← e1.symm.sum_comp]
      refine Finset.sum_congr rfl fun k _ => rfl
    have h2eq : (∑ k : Fin (List.ofFn w).length,
        if (List.ofFn w)[k] = true then
          q1 F ((List.ofFn w).take k) * pBin F (false :: (List.ofFn w).drop (k.val + 1))
        else 0) =
        ∑ k : Fin n,
          if w k = true then
            q1 F ((List.ofFn w).take k.1) * pBin F (false :: (List.ofFn w).drop (k.1 + 1))
          else 0 := by
      let e : Fin (List.ofFn w).length ≃ Fin n := finCongr hwL_len
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk_lt : (e.symm k).1 < (List.ofFn w).length := (e.symm k).isLt
      have hk_get : (List.ofFn w)[(e.symm k).1]'hk_lt = w k := by
        rw [List.getElem_ofFn]
        rfl
      change (if (List.ofFn w)[(e.symm k).1]'hk_lt = true then
          q1 F ((List.ofFn w).take k.1) * pBin F (false :: (List.ofFn w).drop (k.1 + 1))
        else 0) = _
      rw [hk_get]
    rw [h1eq, h2eq] at hseq
    have h1c : (1 : ℝ) = ‖(1 : ℂ)‖ := by
      rw [← Complex.ofReal_one, Complex.norm_real, Real.norm_eq_abs, abs_one]
    rw [h1c, hseq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [Complex.norm_mul]
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      by_cases hwk : w k = true
      · simp [hwk, Complex.norm_mul]
      · simp [hwk]
  have havg : ((2 ^ n : ℕ) : ℝ) ≤
      (∑ w : Fin n → Bool, ∑ k : Fin (n + 1),
        ‖q0 F ((List.ofFn w).take k.1)‖ * ‖pBin F ((List.ofFn w).drop k.1)‖) +
      (∑ w : Fin n → Bool, ∑ k : Fin n,
        if w k = true then
          ‖q1 F ((List.ofFn w).take k.1)‖ * ‖pBin F (false :: (List.ofFn w).drop (k.1 + 1))‖
        else 0) := by
    calc ((2 ^ n : ℕ) : ℝ) = ∑ _w : Fin n → Bool, (1 : ℝ) := by simp
      _ ≤ ∑ w : Fin n → Bool, _ := Finset.sum_le_sum fun w _ => hw_bound w
      _ = _ := Finset.sum_add_distrib
  have hS0 :
      (∑ w : Fin n → Bool, ∑ k : Fin (n + 1),
        ‖q0 F ((List.ofFn w).take k.1)‖ * ‖pBin F ((List.ofFn w).drop k.1)‖) =
      ∑ k : Fin (n + 1),
        (∑ x : Fin k.1 → Bool, ‖q0 F (List.ofFn x)‖) *
        (∑ y : Fin (n - k.1) → Bool, ‖pBin F (List.ofFn y)‖) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_le : k.1 ≤ n := Nat.lt_succ_iff.mp k.isLt
    let e := splitFinFunCut k.1 hk_le
    rw [← e.symm.sum_comp]
    simp_rw [Fintype.sum_prod_type]
    have hpt : ∀ x : Fin k.1 → Bool, ∀ y : Fin (n - k.1) → Bool,
        ‖q0 F ((List.ofFn (e.symm (x, y))).take k.1)‖ *
          ‖pBin F ((List.ofFn (e.symm (x, y))).drop k.1)‖ =
        ‖q0 F (List.ofFn x)‖ * ‖pBin F (List.ofFn y)‖ := by
      intro x y
      rw [ofFn_splitFinFunCut_take hk_le x y, ofFn_splitFinFunCut_drop hk_le x y]
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul]
  have hS1 :
      (∑ w : Fin n → Bool, ∑ k : Fin n,
        if w k = true then
          ‖q1 F ((List.ofFn w).take k.1)‖ * ‖pBin F (false :: (List.ofFn w).drop (k.1 + 1))‖
        else 0) =
      ∑ k : Fin n,
        (∑ x : Fin k.1 → Bool, ‖q1 F (List.ofFn x)‖) *
        (∑ r : Fin (n - 1 - k.1) → Bool, ‖pBin F (false :: List.ofFn r)‖) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    let e := splitFinFunAt k
    rw [← e.symm.sum_comp]
    simp_rw [Fintype.sum_prod_type]
    have hpt : ∀ x : Fin k.1 → Bool, ∀ b : Bool, ∀ r : Fin (n - 1 - k.1) → Bool,
        (if (e.symm (x, b, r)) k = true then
          ‖q1 F ((List.ofFn (e.symm (x, b, r))).take k.1)‖ *
            ‖pBin F (false :: (List.ofFn (e.symm (x, b, r))).drop (k.1 + 1))‖
        else 0) =
        (if b = true then ‖q1 F (List.ofFn x)‖ * ‖pBin F (false :: List.ofFn r)‖ else 0) := by
      intro x b r
      have hk_eq : (e.symm (x, b, r)) k = b := by simp [e, splitFinFunAt]
      rw [hk_eq, ofFn_splitFinFunAt_take k x b r, ofFn_splitFinFunAt_drop k x b r]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun r _ => hpt x b r]
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (Finset.sum_mul _ _ _).symm
    rw [Finset.sum_comm]
    calc ∑ r : Fin (n - 1 - k.1) → Bool, ∑ b : Bool,
          (if b = true then ‖q1 F (List.ofFn x)‖ * ‖pBin F (false :: List.ofFn r)‖ else 0)
        = ∑ r : Fin (n - 1 - k.1) → Bool,
            ‖q1 F (List.ofFn x)‖ * ‖pBin F (false :: List.ofFn r)‖ :=
          Finset.sum_congr rfl fun r _ => by simp
      _ = ‖q1 F (List.ofFn x)‖ *
            ∑ r : Fin (n - 1 - k.1) → Bool, ‖pBin F (false :: List.ofFn r)‖ :=
          (Finset.mul_sum _ _ _).symm
  rw [hS0, hS1] at havg
  have hmul := mul_le_mul_of_nonneg_left havg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n)
  have hlhs : (2 : ℝ)⁻¹ ^ n * ((2 ^ n : ℕ) : ℝ) = 1 := by
    push_cast
    rw [inv_pow, inv_mul_cancel₀ (by positivity)]
  have hpow_split : ∀ k : ℕ, k ≤ n → (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ (n - k) := by
    intro k hk
    rw [← pow_add, show k + (n - k) = n by omega]
  have hrhs0 :
      (2 : ℝ)⁻¹ ^ n *
        ∑ k : Fin (n + 1),
          (∑ x : Fin k.1 → Bool, ‖q0 F (List.ofFn x)‖) *
          (∑ y : Fin (n - k.1) → Bool, ‖pBin F (List.ofFn y)‖) =
      ∑ k ∈ Finset.range (n + 1), meanQ0 F k * meanPBin F (n - k) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun k => meanQ0 F k * meanPBin F (n - k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpow_split k.1 (Nat.lt_succ_iff.mp k.isLt)]
    simp only [meanQ0, meanPBin]
    ring
  have hrhs1 :
      (2 : ℝ)⁻¹ ^ n *
        ∑ k : Fin n,
          (∑ x : Fin k.1 → Bool, ‖q1 F (List.ofFn x)‖) *
          (∑ r : Fin (n - 1 - k.1) → Bool, ‖pBin F (false :: List.ofFn r)‖) ≤
      ∑ k ∈ Finset.range (n + 1), meanQ1 F k * meanPBin F (n - k) := by
    rw [Finset.mul_sum]
    have hterm_le : ∀ k : Fin n,
        (2 : ℝ)⁻¹ ^ n *
          ((∑ x : Fin k.1 → Bool, ‖q1 F (List.ofFn x)‖) *
           (∑ r : Fin (n - 1 - k.1) → Bool, ‖pBin F (false :: List.ofFn r)‖)) ≤
        meanQ1 F k.1 * meanPBin F (n - k.1) := by
      intro k
      have hk_lt := k.isLt
      have hdim : n - k.1 = (n - 1 - k.1) + 1 := by omega
      have hsub := sum_norm_cons_false_le (fun l => ‖pBin F l‖) (fun _ => norm_nonneg _)
        (n - 1 - k.1)
      have htail_mean :
          (2 : ℝ)⁻¹ ^ (n - k.1) *
            ∑ r : Fin (n - 1 - k.1) → Bool, ‖pBin F (false :: List.ofFn r)‖ ≤
          meanPBin F (n - k.1) := by
        rw [hdim]
        simp only [meanPBin]
        exact mul_le_mul_of_nonneg_left hsub (by positivity)
      rw [hpow_split k.1 (Nat.le_of_lt hk_lt)]
      have hrew : (2 : ℝ)⁻¹ ^ k.1 * (2 : ℝ)⁻¹ ^ (n - k.1) *
          ((∑ x : Fin k.1 → Bool, ‖q1 F (List.ofFn x)‖) *
           (∑ r : Fin (n - 1 - k.1) → Bool, ‖pBin F (false :: List.ofFn r)‖)) =
          meanQ1 F k.1 *
            ((2 : ℝ)⁻¹ ^ (n - k.1) *
              ∑ r : Fin (n - 1 - k.1) → Bool, ‖pBin F (false :: List.ofFn r)‖) := by
        simp only [meanQ1]
        ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left htail_mean (meanQ1_nonneg F k.1)
    calc ∑ k : Fin n, (2 : ℝ)⁻¹ ^ n *
            ((∑ x : Fin k.1 → Bool, ‖q1 F (List.ofFn x)‖) *
             (∑ r : Fin (n - 1 - k.1) → Bool, ‖pBin F (false :: List.ofFn r)‖))
        ≤ ∑ k : Fin n, meanQ1 F k.1 * meanPBin F (n - k.1) :=
          Finset.sum_le_sum fun k _ => hterm_le k
      _ = ∑ k ∈ Finset.range n, meanQ1 F k * meanPBin F (n - k) :=
          Fin.sum_univ_eq_sum_range (fun k => meanQ1 F k * meanPBin F (n - k)) n
      _ ≤ (∑ k ∈ Finset.range n, meanQ1 F k * meanPBin F (n - k)) +
            meanQ1 F n * meanPBin F (n - n) :=
          le_add_of_nonneg_right (mul_nonneg (meanQ1_nonneg F n) (meanPBin_nonneg F _))
      _ = ∑ k ∈ Finset.range (n + 1), meanQ1 F k * meanPBin F (n - k) :=
          (Finset.sum_range_succ (fun k => meanQ1 F k * meanPBin F (n - k)) n).symm
  rw [hlhs, mul_add, hrhs0] at hmul
  have hsum_add :
      (∑ k ∈ Finset.range (n + 1), meanQ0 F k * meanPBin F (n - k)) +
      (∑ k ∈ Finset.range (n + 1), meanQ1 F k * meanPBin F (n - k)) =
      ∑ k ∈ Finset.range (n + 1), (meanQ0 F k + meanQ1 F k) * meanPBin F (n - k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  linarith

private theorem horizon_product_bound_gen
    {I J : Set (List A4)}
    (hI_sub : I ⊆ taggedI isRedBool shortlexPosEncode)
    (hJ_sub : J ⊆ taggedJ isRedBool shortlexPosEncode)
    (hI0 : [] ∈ I) (hJ0 : [] ∈ J)
    (hW : IsCode (hMap4 '' taggedSourceCode I J))
    (N : ℕ)
    (hI_cliques : ∀ S : Finset (List Bool), IsLeftTest isRedBool S →
      (∀ u ∈ S, u.length ≤ N + 1) →
      ∀ u ∈ S, liftSigma u ++ List.replicate (cliqueIndexPos shortlexPosEncode S) .tag ∈ I)
    (hJ_cliques : ∀ T : Finset (List Bool), IsRightTest isRedBool T →
      (∀ u ∈ T, u.length ≤ N + 1) →
      ∀ u ∈ T, List.replicate (cliqueIndexPos shortlexPosEncode T) .tag ++ liftSigma u ∈ J)
    (F : BoundedThinComplexFactors Bin (hMap4 '' taggedSourceCode I J)) :
    let s := hDict4 .sep ++ F.Q_omitted ++ ([false] ++ hDict4 .sep)
    let t := hDict4 .sep ++ (F.P_omitted ++ [false] ++ hDict4 .sep)
    let D_Q := 2 * ((s.length + 1 : ℕ) : ℝ) * F.Q_bound
    let D_P := 2 * ((t.length + 1 : ℕ) : ℝ) * F.P_bound
    ((N + 1 : ℕ) : ℝ) ≤ (‖F.Q []‖ + 24 * D_Q) * (‖F.P []‖ + 16 * D_P) := by
  intro s t D_Q D_P
  obtain ⟨u_Q, hu_Q⟩ := exists_hMap4_eq_append_false F.Q_omitted
  obtain ⟨u_P, hu_P⟩ := exists_hMap4_eq_append_false F.P_omitted
  have hs_map : s = hMap4 ([TaggedLetter.sep] ++ u_Q ++ [TaggedLetter.sep]) := by
    simp only [s, hMap4_append, show hMap4 [.sep] = hDict4 .sep from by simp [hMap4_cons],
      hu_Q, List.append_assoc]
  have ht_map : t = hMap4 ([TaggedLetter.sep] ++ u_P ++ [TaggedLetter.sep]) := by
    simp only [t, hMap4_append, show hMap4 [.sep] = hDict4 .sep from by simp [hMap4_cons],
      hu_P, List.append_assoc]
  have hI : I ⊆ UnmarkedWords Bool := hI_sub.trans (taggedI_subset_unmarked _ _)
  have hJ : J ⊆ UnmarkedWords Bool := hJ_sub.trans (taggedJ_subset_unmarked _ _)
  have hsplit := binary_midSplit hI hJ hI0 hJ0
  have hQ_fac : IsFactor F.Q_omitted (hDict4 .sep ++ F.Q_omitted) := isFactor_append_right _ _
  have hP_fac : IsFactor F.P_omitted (F.P_omitted ++ [false] ++ hDict4 .sep) := by
    simpa [List.append_assoc] using isFactor_append_left F.P_omitted ([false] ++ hDict4 .sep)
  obtain ⟨_, _, _, _, _, _, _, hcutQ, hcutP⟩ :=
    forced_boundary_const_and_cut_bounds hW F hQ_fac hP_fac hsplit
  have hDQ_nonneg : 0 ≤ D_Q := by
    have := F.Q_bound_nonneg
    positivity
  have hDP_nonneg : 0 ≤ D_P := by
    have := F.P_bound_nonneg
    positivity
  have hcutQ' : ∀ x : List Bin,
      ‖∑ i : Fin x.length,
        F.Q (x.take i) *
          (wsChar (WordMonoid (hMap4 '' taggedSourceCode I J)) : WordSeries Bin ℂ)
            (x.drop i ++ s)‖ ≤ D_Q := by
    intro x
    simpa [s, D_Q, List.append_assoc] using hcutQ x
  have hcutP' : ∀ y : List Bin,
      ‖∑ i : Fin y.length,
        (wsChar (WordMonoid (hMap4 '' taggedSourceCode I J)) : WordSeries Bin ℂ)
          (t ++ y.take (i.val + 1)) * F.P (y.drop (i.val + 1))‖ ≤ D_P := by
    intro y
    simpa [t, D_P, List.append_assoc] using hcutP y
  have hleft := left_test_sum_bound_gen hI_sub hJ_sub hI0 hJ0 hI_cliques F hs_map D_Q hDQ_nonneg hcutQ'
  have hright := right_test_sum_bound_gen hI_sub hJ_sub hI0 hJ0 hJ_cliques F ht_map D_P hDP_nonneg hcutP'
  have hslice : ∀ n ∈ Finset.range (N + 1),
      (1 : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), (meanQ0 F k + meanQ1 F k) * meanPBin F (n - k) :=
    fun n _ => slice_mean_inequality_gen hW hDict4_sep_factor_of_mem_taggedBinaryCode F n
  have htri : ∀ n ∈ Finset.range (N + 1),
      (∑ k ∈ Finset.range (n + 1), (meanQ0 F k + meanQ1 F k) * meanPBin F (n - k)) =
      ∑ k ∈ Finset.range (N + 1),
        if k ≤ n then (meanQ0 F k + meanQ1 F k) * meanPBin F (n - k) else 0 := by
    intro n hn
    have hn_lt : n < N + 1 := Finset.mem_range.mp hn
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have hk_term : ∀ k ∈ Finset.range (N + 1),
      (∑ n ∈ Finset.range (N + 1),
        if k ≤ n then (meanQ0 F k + meanQ1 F k) * meanPBin F (n - k) else 0) ≤
      (meanQ0 F k + meanQ1 F k) * ∑ m ∈ Finset.range (N + 1), meanPBin F m := by
    intro k _
    have hsub :
        (∑ n ∈ (Finset.range (N + 1)).filter (fun n => k ≤ n), meanPBin F (n - k)) ≤
        ∑ m ∈ Finset.range (N + 1), meanPBin F m := by
      have himg : (∑ n ∈ (Finset.range (N + 1)).filter (fun n => k ≤ n), meanPBin F (n - k)) =
          ∑ m ∈ ((Finset.range (N + 1)).filter (fun n => k ≤ n)).image (fun n => n - k),
            meanPBin F m := by
        symm
        refine Finset.sum_image ?_
        intro n₁ hn₁ n₂ hn₂ hsub_eq
        simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
        have hk1 : k ≤ n₁ := hn₁.2
        have hk2 : k ≤ n₂ := hn₂.2
        have heq : n₁ - k = n₂ - k := hsub_eq
        omega
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => meanPBin_nonneg F m
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      omega
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsub (add_nonneg (meanQ0_nonneg F k) (meanQ1_nonneg F k))
  have hright_nonneg : 0 ≤ ∑ m ∈ Finset.range (N + 1), meanPBin F m :=
    Finset.sum_nonneg fun m _ => meanPBin_nonneg F m
  have hleft_rhs_nonneg : 0 ≤ ‖F.Q []‖ + 24 * D_Q :=
    add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) hDQ_nonneg)
  calc ((N + 1 : ℕ) : ℝ) = ∑ _n ∈ Finset.range (N + 1), (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.range (n + 1), (meanQ0 F k + meanQ1 F k) * meanPBin F (n - k) :=
        Finset.sum_le_sum fun n hn => hslice n hn
    _ = ∑ n ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.range (N + 1),
            if k ≤ n then (meanQ0 F k + meanQ1 F k) * meanPBin F (n - k) else 0 :=
        Finset.sum_congr rfl fun n hn => htri n hn
    _ = ∑ k ∈ Finset.range (N + 1),
          ∑ n ∈ Finset.range (N + 1),
            if k ≤ n then (meanQ0 F k + meanQ1 F k) * meanPBin F (n - k) else 0 :=
        Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          (meanQ0 F k + meanQ1 F k) * ∑ m ∈ Finset.range (N + 1), meanPBin F m :=
        Finset.sum_le_sum fun k hk => hk_term k hk
    _ = (∑ k ∈ Finset.range (N + 1), (meanQ0 F k + meanQ1 F k)) *
          (∑ m ∈ Finset.range (N + 1), meanPBin F m) := (Finset.sum_mul _ _ _).symm
    _ ≤ (‖F.Q []‖ + 24 * D_Q) * (‖F.P []‖ + 16 * D_P) :=
        mul_le_mul hleft hright hright_nonneg hleft_rhs_nonneg

end AdditionalCutsAndSlice

section MainTheorems

theorem binary_horizon_bound (F : BoundedThinComplexFactors Bin binaryCode) (N : ℕ) :
    let s := hDict4 .sep ++ F.Q_omitted ++ ([false] ++ hDict4 .sep)
    let t := hDict4 .sep ++ (F.P_omitted ++ [false] ++ hDict4 .sep)
    let D_Q := 2 * ((s.length + 1 : ℕ) : ℝ) * F.Q_bound
    let D_P := 2 * ((t.length + 1 : ℕ) : ℝ) * F.P_bound
    ((N + 1 : ℕ) : ℝ) ≤ (‖F.Q []‖ + 24 * D_Q) * (‖F.P []‖ + 16 * D_P) :=
  horizon_product_bound_gen Set.Subset.rfl Set.Subset.rfl (Or.inl rfl) (Or.inl rfl)
    binaryCode_isCode N
    (fun S hS _ u hu => Or.inr ⟨S, u, hS, hu, rfl⟩)
    (fun T hT _ u hu => Or.inr ⟨T, u, hT, hu, rfl⟩)
    F

/-- **Theorem 1 (Binary mathematical statement, §4):**
`binaryCode` is an infinite, nonregular, thin (nondense), maximal binary code for which
`W - 1 = P * (A - 1) * Q` has NO solution by bounded complex formal series with both supports thin. -/
theorem theorem_1_binary_math :
    binaryCode.Infinite ∧
    ¬ Language.IsRegular binaryCode ∧
    IsThin binaryCode ∧
    IsMaximalCode binaryCode ∧
    ¬ ∃ P Q : WordSeries Bin ℂ,
      IsBoundedComplex P ∧
      IsBoundedComplex Q ∧
      IsThin (wsSupport P) ∧
      IsThin (wsSupport Q) ∧
      wsSub (wsChar binaryCode) wsOne =
        wsMul (wsMul P (wsSub (wsAlpha Bin) wsOne)) Q := by
  refine ⟨binaryCode_infinite, binaryCode_not_isRegular, binaryCode_isThin,
    binaryCode_isMaximalCode, ?_⟩
  intro hex
  obtain ⟨F⟩ := BoundedThinComplexFactors.of_exists hex
  let s := hDict4 .sep ++ F.Q_omitted ++ ([false] ++ hDict4 .sep)
  let t := hDict4 .sep ++ (F.P_omitted ++ [false] ++ hDict4 .sep)
  let D_Q := 2 * ((s.length + 1 : ℕ) : ℝ) * F.Q_bound
  let D_P := 2 * ((t.length + 1 : ℕ) : ℝ) * F.P_bound
  obtain ⟨N, hN⟩ := exists_nat_gt ((‖F.Q []‖ + 24 * D_Q) * (‖F.P []‖ + 16 * D_P))
  have hle := binary_horizon_bound F N
  have hN1 : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
  linarith

/-- No rational bounded thin factorization exists for `binaryCode` either. -/
theorem binary_no_rat_factors :
    ¬ ∃ P Q : WordSeries Bin ℚ,
      IsBoundedRat P ∧
      IsBoundedRat Q ∧
      IsThin (wsSupport P) ∧
      IsThin (wsSupport Q) ∧
      wsSub (wsChar binaryCode) wsOne =
        wsMul (wsMul P (wsSub (wsAlpha Bin) wsOne)) Q :=
  no_rat_factors_of_no_complex_factors theorem_1_binary_math.2.2.2.2

/-- **Binary truncation tradeoff (§4.2):**
Every truncated regular maximal binary code `truncBinaryCode N` satisfies the uniform lower bound
`(L_P + 1)(L_Q + 1) ‖P‖_∞ ‖Q‖_∞ ≥ c * (N + 1)` with `c = (385 * 257)⁻¹` for arbitrary
unnormalized bounded thin complex factors `F`. -/
theorem binary_truncation_tradeoff :
    (∀ N : ℕ, IsMaximalCode (truncBinaryCode N) ∧ Language.IsRegular (truncBinaryCode N)) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (F : BoundedThinComplexFactors Bin (truncBinaryCode N)),
      c * ((N + 1 : ℕ) : ℝ) ≤
        ((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
          F.P_bound * F.Q_bound := by
  refine ⟨fun N => ⟨truncBinaryCode_isMaximalCode N, truncBinaryCode_isRegular N⟩,
    (385 * 257 : ℝ)⁻¹, by positivity, fun N F => ?_⟩
  have hprod := horizon_product_bound_gen
    (taggedITrunc_subset_taggedI isRedBool shortlexPosEncode N)
    (taggedJTrunc_subset_taggedJ isRedBool shortlexPosEncode N)
    (Or.inl rfl) (Or.inl rfl) (truncBinaryCode_isCode N) N
    (fun S hS hlen u hu => Or.inr ⟨S, u, hS, hlen, hu, rfl⟩)
    (fun T hT hlen u hu => Or.inr ⟨T, u, hT, hlen, hu, rfl⟩)
    F
  dsimp only at hprod
  let s := hDict4 .sep ++ F.Q_omitted ++ ([false] ++ hDict4 .sep)
  let t := hDict4 .sep ++ (F.P_omitted ++ [false] ++ hDict4 .sep)
  let D_Q := 2 * ((s.length + 1 : ℕ) : ℝ) * F.Q_bound
  let D_P := 2 * ((t.length + 1 : ℕ) : ℝ) * F.P_bound
  have hs_len : s.length = F.Q_omitted.length + 7 := by
    simp [s, hDict4]
  have ht_len : t.length = F.P_omitted.length + 7 := by
    simp [t, hDict4]
  have hs_le : ((s.length + 1 : ℕ) : ℝ) ≤ 8 * ((F.Q_omitted.length + 1 : ℕ) : ℝ) := by
    rw [hs_len]
    push_cast
    linarith
  have ht_le : ((t.length + 1 : ℕ) : ℝ) ≤ 8 * ((F.P_omitted.length + 1 : ℕ) : ℝ) := by
    rw [ht_len]
    push_cast
    linarith
  have hDQ_le : D_Q ≤ 16 * (((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound) := by
    dsimp [D_Q]
    have hmul_s : ((s.length + 1 : ℕ) : ℝ) * F.Q_bound ≤
        8 * ((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound :=
      mul_le_mul_of_nonneg_right hs_le F.Q_bound_nonneg
    linarith
  have hDP_le : D_P ≤ 16 * (((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound) := by
    dsimp [D_P]
    have hmul_t : ((t.length + 1 : ℕ) : ℝ) * F.P_bound ≤
        8 * ((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound :=
      mul_le_mul_of_nonneg_right ht_le F.P_bound_nonneg
    linarith
  have hLQ_ge1 : (1 : ℝ) ≤ ((F.Q_omitted.length + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hLP_ge1 : (1 : ℝ) ≤ ((F.P_omitted.length + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hQ0_le : ‖F.Q []‖ ≤ ((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound := by
    calc ‖F.Q []‖ ≤ F.Q_bound := F.Q_le []
      _ = 1 * F.Q_bound := (one_mul _).symm
      _ ≤ ((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound :=
        mul_le_mul_of_nonneg_right hLQ_ge1 F.Q_bound_nonneg
  have hP0_le : ‖F.P []‖ ≤ ((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound := by
    calc ‖F.P []‖ ≤ F.P_bound := F.P_le []
      _ = 1 * F.P_bound := (one_mul _).symm
      _ ≤ ((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound :=
        mul_le_mul_of_nonneg_right hLP_ge1 F.P_bound_nonneg
  have hleft_scale : ‖F.Q []‖ + 24 * D_Q ≤
      385 * (((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound) := by linarith
  have hright_scale : ‖F.P []‖ + 16 * D_P ≤
      257 * (((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound) := by linarith
  have hP_nonneg : 0 ≤ ‖F.P []‖ + 16 * D_P := by
    have := F.P_bound_nonneg
    positivity
  have hcombined :
      ((N + 1 : ℕ) : ℝ) ≤
        (385 * 257 : ℝ) *
          (((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
            F.P_bound * F.Q_bound) := by
    calc ((N + 1 : ℕ) : ℝ) ≤ (‖F.Q []‖ + 24 * D_Q) * (‖F.P []‖ + 16 * D_P) := hprod
      _ ≤ (385 * (((F.Q_omitted.length + 1 : ℕ) : ℝ) * F.Q_bound)) *
            (257 * (((F.P_omitted.length + 1 : ℕ) : ℝ) * F.P_bound)) :=
          mul_le_mul hleft_scale hright_scale hP_nonneg (by
            have := F.Q_bound_nonneg
            positivity)
      _ = (385 * 257 : ℝ) *
            (((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
              F.P_bound * F.Q_bound) := by ring
  have hmul_inv := mul_le_mul_of_nonneg_left hcombined
    (by positivity : (0 : ℝ) ≤ (385 * 257 : ℝ)⁻¹)
  calc (385 * 257 : ℝ)⁻¹ * ((N + 1 : ℕ) : ℝ)
      ≤ (385 * 257 : ℝ)⁻¹ *
          ((385 * 257 : ℝ) *
            (((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
              F.P_bound * F.Q_bound)) := hmul_inv
    _ = ((F.P_omitted.length + 1 : ℕ) : ℝ) * ((F.Q_omitted.length + 1 : ℕ) : ℝ) *
          F.P_bound * F.Q_bound := by
        rw [← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]

end MainTheorems

end BoundedCodeFactors
