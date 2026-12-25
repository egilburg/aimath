module

public import BinaryTransfer.Stability

@[expose] public section

/-!
# Five-Factor Overlap Bound (Section 5, Theorem 2)

This module formalizes **Theorem 2** (*Overlap delay in the five-factor middle*):
Over ANY alphabet `A`, for any 5-factor ordered factorization `A* = M₀ M₁ M₂ M₃ M₄`,
the following are equivalent:
1. `M 2` is free (`IsFreeSubmonoid (M 2)`),
2. `M 2` satisfies Krob's overlap bound `C(4, 4)` (`OverlapCond (M 2) 4 4`),
3. `M 2` satisfies `C(p, q)` for some finite pair `p, q : ℕ`.

Following Section 5 of the manuscript:
- Define `U := M₀ M₁ M₂ M₃` and `V := M₁ M₂ M₃ M₄`.
- Prove Krob's closure lemma: `U` is suffix-closed (`U_suffix_closed`), `V` is prefix-closed
  (`V_prefix_closed`), and `U ∩ V = M₁ M₂ M₃` (`U_inter_V_eq`).
- Analyze a depth-2 vertex `W` in a chain whose adjacent edge products all lie in `M 2`:
  `W ∈ U ∩ V`, so write `W = ℓ ++ m ++ r` with `ℓ ∈ M 1, m ∈ M 2, r ∈ M 3`.
  When `W ∉ M 2`, both `ℓ` and `r` are nonempty (`depth2_ends_nonempty`), every `M 2`-prefix
  of `W` has length `< ℓ.length` (`depth2_prefix_lt`), and every `M 2`-suffix of `W` has
  length `< r.length` (`depth2_suffix_lt`). Hence if `P, S ∈ M 2` are a prefix and suffix of `W`
  with `W.length ≤ P.length + S.length`, then `W ∈ M 2` (`depth2_mem_of_prefix_suffix_length`).
- Compress an 8-edge chain `u 0, ..., u 8` on the left (`u 2 ++ u 3 ++ u 4 ∈ M 2`) and on the
  right (`u 4 ++ u 5 ++ u 6 ∈ M 2`), and finish via `isFreeSubmonoid_iff_stable` and
  `overlapCond_implies_isFreeSubmonoid`.
-/

set_option autoImplicit false

namespace BinaryTransfer

open BinaryTransfer.Foundation

section FiveFactorOverlap

variable {A : Type*}

/-- Left four-factor product `U = M₀ M₁ M₂ M₃`. -/
def leftFour {M : Fin 5 → Set (List A)} : Set (List A) :=
  {w | ∃ m₀ m₁ m₂ m₃ : List A,
    m₀ ∈ M 0 ∧ m₁ ∈ M 1 ∧ m₂ ∈ M 2 ∧ m₃ ∈ M 3 ∧ m₀ ++ m₁ ++ m₂ ++ m₃ = w}

/-- Right four-factor product `V = M₁ M₂ M₃ M₄`. -/
def rightFour {M : Fin 5 → Set (List A)} : Set (List A) :=
  {w | ∃ m₁ m₂ m₃ m₄ : List A,
    m₁ ∈ M 1 ∧ m₂ ∈ M 2 ∧ m₃ ∈ M 3 ∧ m₄ ∈ M 4 ∧ m₁ ++ m₂ ++ m₃ ++ m₄ = w}

/-- Middle three-factor product `M₁ M₂ M₃`. -/
def midThree {M : Fin 5 → Set (List A)} : Set (List A) :=
  {w | ∃ m₁ m₂ m₃ : List A,
    m₁ ∈ M 1 ∧ m₂ ∈ M 2 ∧ m₃ ∈ M 3 ∧ m₁ ++ m₂ ++ m₃ = w}

/-- Krob's closure lemma (left side): `U = M₀ M₁ M₂ M₃` is suffix-closed. -/
theorem leftFour_suffix_closed {M : Fin 5 → Set (List A)} (hM : OrderedFactorization M)
    {x y : List A} (hxy : x ++ y ∈ leftFour (M := M)) :
    y ∈ leftFour (M := M) := by
  rcases hxy with ⟨m₀, m₁, m₂, m₃, hm₀, hm₁, hm₂, hm₃, hxy_eq⟩
  obtain ⟨t, ⟨htM, htflat⟩, _⟩ := hM.exists_unique y
  have ht_eq : t 0 ++ t 1 ++ t 2 ++ t 3 ++ t 4 = y := by
    simpa [List.ofFn_succ, List.append_assoc] using htflat
  let r := t 0 ++ t 1 ++ t 2 ++ t 3
  obtain ⟨t', ⟨ht'M, ht'flat⟩, _⟩ := hM.exists_unique (x ++ r)
  have ht'_eq : t' 0 ++ t' 1 ++ t' 2 ++ t' 3 ++ t' 4 = x ++ r := by
    simpa [List.ofFn_succ, List.append_assoc] using ht'flat
  have hflat₁ : (List.ofFn ![m₀, m₁, m₂, m₃, []]).flatten = x ++ y := by
    rw [flatten_ofFn_five, List.append_nil, hxy_eq]
  have hflat₂ : (List.ofFn ![t' 0, t' 1, t' 2, t' 3, t' 4 ++ t 4]).flatten = x ++ y := by
    rw [flatten_ofFn_five]
    calc
      t' 0 ++ t' 1 ++ t' 2 ++ t' 3 ++ (t' 4 ++ t 4)
        = (t' 0 ++ t' 1 ++ t' 2 ++ t' 3 ++ t' 4) ++ t 4 := by simp [List.append_assoc]
      _ = (x ++ r) ++ t 4 := by rw [ht'_eq]
      _ = x ++ (r ++ t 4) := List.append_assoc x r (t 4)
      _ = x ++ y := by rw [← ht_eq]
  have htuple : ![m₀, m₁, m₂, m₃, []] = ![t' 0, t' 1, t' 2, t' 3, t' 4 ++ t 4] := by
    apply hM.unique
    · intro i
      fin_cases i
      · exact hm₀
      · exact hm₁
      · exact hm₂
      · exact hm₃
      · exact (hM.isWordSubmonoid 4).nil_mem
    · intro i
      fin_cases i
      · exact ht'M 0
      · exact ht'M 1
      · exact ht'M 2
      · exact ht'M 3
      · exact (hM.isWordSubmonoid 4).append_mem (ht'M 4) (htM 4)
    · exact hflat₁.trans hflat₂.symm
  have h4 : [] = t' 4 ++ t 4 := congrFun htuple 4
  have ht4_nil : t 4 = [] := (List.append_eq_nil_iff.mp h4.symm).2
  refine ⟨t 0, t 1, t 2, t 3, htM 0, htM 1, htM 2, htM 3, ?_⟩
  rw [← ht_eq, ht4_nil, List.append_nil]

/-- Krob's closure lemma (right side): `V = M₁ M₂ M₃ M₄` is prefix-closed. -/
theorem rightFour_prefix_closed {M : Fin 5 → Set (List A)} (hM : OrderedFactorization M)
    {x y : List A} (hxy : x ++ y ∈ rightFour (M := M)) :
    x ∈ rightFour (M := M) := by
  rcases hxy with ⟨m₁, m₂, m₃, m₄, hm₁, hm₂, hm₃, hm₄, hxy_eq⟩
  obtain ⟨t, ⟨htM, htflat⟩, _⟩ := hM.exists_unique x
  have ht_eq : t 0 ++ (t 1 ++ t 2 ++ t 3 ++ t 4) = x := by
    have h := htflat
    simp only [List.ofFn_succ, Fin.isValue, List.flatten_cons] at h
    simpa [List.append_assoc] using h
  let r := t 1 ++ t 2 ++ t 3 ++ t 4
  obtain ⟨t', ⟨ht'M, ht'flat⟩, _⟩ := hM.exists_unique (r ++ y)
  have ht'_eq : t' 0 ++ t' 1 ++ t' 2 ++ t' 3 ++ t' 4 = r ++ y := by
    simpa [List.ofFn_succ, List.append_assoc] using ht'flat
  have hflat₁ : (List.ofFn ![[], m₁, m₂, m₃, m₄]).flatten = x ++ y := by
    rw [flatten_ofFn_five, List.nil_append, hxy_eq]
  have hflat₂ : (List.ofFn ![t 0 ++ t' 0, t' 1, t' 2, t' 3, t' 4]).flatten = x ++ y := by
    rw [flatten_ofFn_five]
    calc
      (t 0 ++ t' 0) ++ t' 1 ++ t' 2 ++ t' 3 ++ t' 4
        = t 0 ++ (t' 0 ++ t' 1 ++ t' 2 ++ t' 3 ++ t' 4) := by simp [List.append_assoc]
      _ = t 0 ++ (r ++ y) := by rw [ht'_eq]
      _ = (t 0 ++ r) ++ y := (List.append_assoc (t 0) r y).symm
      _ = x ++ y := by rw [← ht_eq]
  have htuple : ![[], m₁, m₂, m₃, m₄] = ![t 0 ++ t' 0, t' 1, t' 2, t' 3, t' 4] := by
    apply hM.unique
    · intro i
      fin_cases i
      · exact (hM.isWordSubmonoid 0).nil_mem
      · exact hm₁
      · exact hm₂
      · exact hm₃
      · exact hm₄
    · intro i
      fin_cases i
      · exact (hM.isWordSubmonoid 0).append_mem (htM 0) (ht'M 0)
      · exact ht'M 1
      · exact ht'M 2
      · exact ht'M 3
      · exact ht'M 4
    · exact hflat₁.trans hflat₂.symm
  have h0 : [] = t 0 ++ t' 0 := congrFun htuple 0
  have ht0_nil : t 0 = [] := (List.append_eq_nil_iff.mp h0.symm).1
  refine ⟨t 1, t 2, t 3, t 4, htM 1, htM 2, htM 3, htM 4, ?_⟩
  rw [← ht_eq, ht0_nil, List.nil_append]

/-- Intersection of `U` and `V` is `M₁ M₂ M₃`. -/
theorem leftFour_inter_rightFour {M : Fin 5 → Set (List A)} (hM : OrderedFactorization M) :
    leftFour (M := M) ∩ rightFour (M := M) = midThree (M := M) := by
  ext w
  constructor
  · rintro ⟨⟨m₀, m₁, m₂, m₃, hm₀, hm₁, hm₂, hm₃, hwU⟩,
        ⟨m'₁, m'₂, m'₃, m'₄, hm'₁, hm'₂, hm'₃, hm'₄, hwV⟩⟩
    have hflat₁ : (List.ofFn ![m₀, m₁, m₂, m₃, []]).flatten = w := by
      rw [flatten_ofFn_five, List.append_nil, hwU]
    have hflat₂ : (List.ofFn ![[], m'₁, m'₂, m'₃, m'₄]).flatten = w := by
      rw [flatten_ofFn_five, List.nil_append, hwV]
    have htuple : ![m₀, m₁, m₂, m₃, []] = ![[], m'₁, m'₂, m'₃, m'₄] := by
      apply hM.unique
      · intro i
        fin_cases i
        · exact hm₀
        · exact hm₁
        · exact hm₂
        · exact hm₃
        · exact (hM.isWordSubmonoid 4).nil_mem
      · intro i
        fin_cases i
        · exact (hM.isWordSubmonoid 0).nil_mem
        · exact hm'₁
        · exact hm'₂
        · exact hm'₃
        · exact hm'₄
      · exact hflat₁.trans hflat₂.symm
    have hm₀_nil : m₀ = [] := congrFun htuple 0
    refine ⟨m₁, m₂, m₃, hm₁, hm₂, hm₃, ?_⟩
    rw [← hwU, hm₀_nil, List.nil_append]
  · rintro ⟨m₁, m₂, m₃, hm₁, hm₂, hm₃, hw⟩
    refine ⟨⟨[], m₁, m₂, m₃, (hM.isWordSubmonoid 0).nil_mem, hm₁, hm₂, hm₃, ?_⟩,
      ⟨m₁, m₂, m₃, [], hm₁, hm₂, hm₃, (hM.isWordSubmonoid 4).nil_mem, ?_⟩⟩
    · simpa using hw
    · simpa using hw

section DepthTwoVertex

/-- A depth-2 chain vertex `W = u₂` with two preceding vertices `u₀, u₁` and two following
vertices `u₃, u₄`, where all four adjacent edge products `uⱼ ++ u_{j+1}` lie in `M 2`. -/
structure DepthTwoVertex (M : Fin 5 → Set (List A)) where
  u₀ : List A
  u₁ : List A
  W : List A
  u₃ : List A
  u₄ : List A
  h₀₁ : u₀ ++ u₁ ∈ M 2
  h₁₂ : u₁ ++ W ∈ M 2
  h₂₃ : W ++ u₃ ∈ M 2
  h₃₄ : u₃ ++ u₄ ∈ M 2

/-- Any depth-2 vertex `W` lies in `U ∩ V = M₁ M₂ M₃`. -/
theorem depth2_mem_midThree {M : Fin 5 → Set (List A)} (hM : OrderedFactorization M)
    (v : DepthTwoVertex M) :
    v.W ∈ midThree (M := M) := by
  have hU : v.W ∈ leftFour (M := M) := by
    apply leftFour_suffix_closed hM (x := v.u₁)
    refine ⟨[], [], v.u₁ ++ v.W, [], (hM.isWordSubmonoid 0).nil_mem,
      (hM.isWordSubmonoid 1).nil_mem, v.h₁₂, (hM.isWordSubmonoid 3).nil_mem, ?_⟩
    simp
  have hV : v.W ∈ rightFour (M := M) := by
    apply rightFour_prefix_closed hM (y := v.u₃)
    refine ⟨[], v.W ++ v.u₃, [], [], (hM.isWordSubmonoid 1).nil_mem, v.h₂₃,
      (hM.isWordSubmonoid 3).nil_mem, (hM.isWordSubmonoid 4).nil_mem, ?_⟩
    simp
  rw [← leftFour_inter_rightFour hM]
  exact ⟨hU, hV⟩

/-- If a depth-2 vertex `W ∉ M 2` is decomposed as `W = ℓ ++ m ++ r` with `ℓ ∈ M 1, m ∈ M 2, r ∈ M 3`,
then both `ℓ` and `r` are nonempty. -/
theorem depth2_ends_nonempty {M : Fin 5 → Set (List A)} (hM : OrderedFactorization M)
    (v : DepthTwoVertex M) (hnot : v.W ∉ M 2)
    {ℓ m r : List A} (hℓ : ℓ ∈ M 1) (hm : m ∈ M 2) (hr : r ∈ M 3)
    (hW : ℓ ++ m ++ r = v.W) :
    ℓ ≠ [] ∧ r ≠ [] := by
  constructor
  · intro hℓ_nil
    have hU_mem : v.u₀ ++ (v.u₁ ++ m) ∈ leftFour (M := M) := by
      refine ⟨[], [], (v.u₀ ++ v.u₁) ++ m, [],
        (hM.isWordSubmonoid 0).nil_mem,
        (hM.isWordSubmonoid 1).nil_mem,
        (hM.isWordSubmonoid 2).append_mem v.h₀₁ hm,
        (hM.isWordSubmonoid 3).nil_mem, ?_⟩
      simp [List.append_assoc]
    obtain ⟨m₀, m₁, m₂, m₃, hm₀, hm₁, hm₂, hm₃, hU_eq⟩ := leftFour_suffix_closed hM hU_mem
    have hW_eq : m ++ r = v.W := by
      simpa [hℓ_nil] using hW
    have hflat₁ : (List.ofFn ![m₀, m₁, m₂, m₃ ++ r, []]).flatten = v.u₁ ++ v.W := by
      rw [flatten_ofFn_five, List.append_nil]
      calc
        m₀ ++ m₁ ++ m₂ ++ (m₃ ++ r)
          = (m₀ ++ m₁ ++ m₂ ++ m₃) ++ r := by simp [List.append_assoc]
        _ = (v.u₁ ++ m) ++ r := by rw [hU_eq]
        _ = v.u₁ ++ (m ++ r) := List.append_assoc v.u₁ m r
        _ = v.u₁ ++ v.W := by rw [hW_eq]
    have hflat₂ : (List.ofFn ![[], [], v.u₁ ++ v.W, [], []]).flatten = v.u₁ ++ v.W := by
      rw [flatten_ofFn_five]
      simp
    have htuple : ![m₀, m₁, m₂, m₃ ++ r, []] = ![[], [], v.u₁ ++ v.W, [], []] := by
      apply hM.unique
      · intro i
        fin_cases i
        · exact hm₀
        · exact hm₁
        · exact hm₂
        · exact (hM.isWordSubmonoid 3).append_mem hm₃ hr
        · exact (hM.isWordSubmonoid 4).nil_mem
      · intro i
        fin_cases i
        · exact (hM.isWordSubmonoid 0).nil_mem
        · exact (hM.isWordSubmonoid 1).nil_mem
        · exact v.h₁₂
        · exact (hM.isWordSubmonoid 3).nil_mem
        · exact (hM.isWordSubmonoid 4).nil_mem
      · exact hflat₁.trans hflat₂.symm
    have h3 : m₃ ++ r = [] := congrFun htuple 3
    have hr_nil : r = [] := (List.append_eq_nil_iff.mp h3).2
    apply hnot
    rw [← hW_eq, hr_nil, List.append_nil]
    exact hm
  · intro hr_nil
    have hV_mem : (m ++ v.u₃) ++ v.u₄ ∈ rightFour (M := M) := by
      refine ⟨[], m ++ (v.u₃ ++ v.u₄), [], [],
        (hM.isWordSubmonoid 1).nil_mem,
        (hM.isWordSubmonoid 2).append_mem hm v.h₃₄,
        (hM.isWordSubmonoid 3).nil_mem,
        (hM.isWordSubmonoid 4).nil_mem, ?_⟩
      simp [List.append_assoc]
    obtain ⟨m₁, m₂, m₃, m₄, hm₁, hm₂, hm₃, hm₄, hV_eq⟩ := rightFour_prefix_closed hM hV_mem
    have hW_eq : ℓ ++ m = v.W := by
      simpa [hr_nil] using hW
    have hflat₁ : (List.ofFn ![[], ℓ ++ m₁, m₂, m₃, m₄]).flatten = v.W ++ v.u₃ := by
      rw [flatten_ofFn_five, List.nil_append]
      calc
        (ℓ ++ m₁) ++ m₂ ++ m₃ ++ m₄
          = ℓ ++ (m₁ ++ m₂ ++ m₃ ++ m₄) := by simp [List.append_assoc]
        _ = ℓ ++ (m ++ v.u₃) := by rw [hV_eq]
        _ = (ℓ ++ m) ++ v.u₃ := (List.append_assoc ℓ m v.u₃).symm
        _ = v.W ++ v.u₃ := by rw [hW_eq]
    have hflat₂ : (List.ofFn ![[], [], v.W ++ v.u₃, [], []]).flatten = v.W ++ v.u₃ := by
      rw [flatten_ofFn_five]
      simp
    have htuple : ![[], ℓ ++ m₁, m₂, m₃, m₄] = ![[], [], v.W ++ v.u₃, [], []] := by
      apply hM.unique
      · intro i
        fin_cases i
        · exact (hM.isWordSubmonoid 0).nil_mem
        · exact (hM.isWordSubmonoid 1).append_mem hℓ hm₁
        · exact hm₂
        · exact hm₃
        · exact hm₄
      · intro i
        fin_cases i
        · exact (hM.isWordSubmonoid 0).nil_mem
        · exact (hM.isWordSubmonoid 1).nil_mem
        · exact v.h₂₃
        · exact (hM.isWordSubmonoid 3).nil_mem
        · exact (hM.isWordSubmonoid 4).nil_mem
      · exact hflat₁.trans hflat₂.symm
    have h1 : ℓ ++ m₁ = [] := congrFun htuple 1
    have hℓ_nil : ℓ = [] := (List.append_eq_nil_iff.mp h1).1
    apply hnot
    rw [← hW_eq, hℓ_nil, List.nil_append]
    exact hm

/-- For a depth-2 vertex `W ∉ M 2` written `W = ℓ ++ m ++ r`, every prefix `P ∈ M 2` of `W`
satisfies `P.length < ℓ.length`. -/
theorem depth2_prefix_lt {M : Fin 5 → Set (List A)} (hM : OrderedFactorization M)
    (v : DepthTwoVertex M) (hnot : v.W ∉ M 2)
    {ℓ m r : List A} (hℓ : ℓ ∈ M 1) (hm : m ∈ M 2) (hr : r ∈ M 3)
    (hW : ℓ ++ m ++ r = v.W)
    {P : List A} (hP : P ∈ M 2) (hPW : P <+: v.W) :
    P.length < ℓ.length := by
  by_contra hle
  have hle' : ℓ.length ≤ P.length := Nat.le_of_not_lt hle
  rcases hPW with ⟨s, hs⟩
  have hEq : P ++ s = ℓ ++ (m ++ r) := by
    rw [hs, ← hW, List.append_assoc]
  have hℓ_ne : ℓ ≠ [] := (depth2_ends_nonempty hM v hnot hℓ hm hr hW).1
  rcases List.append_eq_append_iff.mp hEq with ⟨t, hℓ_eq, _⟩ | ⟨t, hP_eq, hts⟩
  · have hlen := congrArg List.length hℓ_eq
    simp only [List.length_append] at hlen
    have ht_nil : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ht_nil
    simp only [List.append_nil] at hℓ_eq
    have hflat₁ : (List.ofFn ![[], ℓ, [], [], []]).flatten = P := by
      rw [flatten_ofFn_five, hℓ_eq]
      simp
    have hflat₂ : (List.ofFn ![[], [], P, [], []]).flatten = P := by
      rw [flatten_ofFn_five]
      simp
    have htuple : ![[], ℓ, [], [], []] = ![[], [], P, [], []] := by
      apply hM.unique
      · intro i
        fin_cases i
        · exact (hM.isWordSubmonoid 0).nil_mem
        · exact hℓ
        · exact (hM.isWordSubmonoid 2).nil_mem
        · exact (hM.isWordSubmonoid 3).nil_mem
        · exact (hM.isWordSubmonoid 4).nil_mem
      · intro i
        fin_cases i
        · exact (hM.isWordSubmonoid 0).nil_mem
        · exact (hM.isWordSubmonoid 1).nil_mem
        · exact hP
        · exact (hM.isWordSubmonoid 3).nil_mem
        · exact (hM.isWordSubmonoid 4).nil_mem
      · exact hflat₁.trans hflat₂.symm
    exact hℓ_ne (congrFun htuple 1)
  · have htV_mem : t ++ s ∈ rightFour (M := M) := by
      refine ⟨[], m, r, [], (hM.isWordSubmonoid 1).nil_mem, hm, hr,
        (hM.isWordSubmonoid 4).nil_mem, ?_⟩
      simp [hts]
    obtain ⟨m₁, m₂, m₃, m₄, hm₁, hm₂, hm₃, hm₄, htV⟩ := rightFour_prefix_closed hM htV_mem
    have hflat₁ : (List.ofFn ![[], ℓ ++ m₁, m₂, m₃, m₄]).flatten = P := by
      rw [flatten_ofFn_five, List.nil_append]
      calc
        (ℓ ++ m₁) ++ m₂ ++ m₃ ++ m₄
          = ℓ ++ (m₁ ++ m₂ ++ m₃ ++ m₄) := by simp [List.append_assoc]
        _ = ℓ ++ t := by rw [htV]
        _ = P := hP_eq.symm
    have hflat₂ : (List.ofFn ![[], [], P, [], []]).flatten = P := by
      rw [flatten_ofFn_five]
      simp
    have htuple : ![[], ℓ ++ m₁, m₂, m₃, m₄] = ![[], [], P, [], []] := by
      apply hM.unique
      · intro i
        fin_cases i
        · exact (hM.isWordSubmonoid 0).nil_mem
        · exact (hM.isWordSubmonoid 1).append_mem hℓ hm₁
        · exact hm₂
        · exact hm₃
        · exact hm₄
      · intro i
        fin_cases i
        · exact (hM.isWordSubmonoid 0).nil_mem
        · exact (hM.isWordSubmonoid 1).nil_mem
        · exact hP
        · exact (hM.isWordSubmonoid 3).nil_mem
        · exact (hM.isWordSubmonoid 4).nil_mem
      · exact hflat₁.trans hflat₂.symm
    have h1 : ℓ ++ m₁ = [] := congrFun htuple 1
    exact hℓ_ne (List.append_eq_nil_iff.mp h1).1

/-- Symmetrically, for a depth-2 vertex `W ∉ M 2` written `W = ℓ ++ m ++ r`, every suffix
`S ∈ M 2` of `W` satisfies `S.length < r.length`. -/
theorem depth2_suffix_lt {M : Fin 5 → Set (List A)} (hM : OrderedFactorization M)
    (v : DepthTwoVertex M) (hnot : v.W ∉ M 2)
    {ℓ m r : List A} (hℓ : ℓ ∈ M 1) (hm : m ∈ M 2) (hr : r ∈ M 3)
    (hW : ℓ ++ m ++ r = v.W)
    {S : List A} (hS : S ∈ M 2) (hSW : S <:+ v.W) :
    S.length < r.length := by
  by_contra hle
  have hle' : r.length ≤ S.length := Nat.le_of_not_lt hle
  rcases hSW with ⟨p, hp⟩
  have hEq : p ++ S = (ℓ ++ m) ++ r := by
    rw [hp, ← hW]
  have hr_ne : r ≠ [] := (depth2_ends_nonempty hM v hnot hℓ hm hr hW).2
  rcases List.append_eq_append_iff.mp hEq with ⟨t, hlm_eq, hts⟩ | ⟨t, hp_eq, hts⟩
  · have htU_mem : p ++ t ∈ leftFour (M := M) := by
      refine ⟨[], ℓ, m, [], (hM.isWordSubmonoid 0).nil_mem, hℓ, hm,
        (hM.isWordSubmonoid 3).nil_mem, ?_⟩
      simp [hlm_eq]
    obtain ⟨m₀, m₁, m₂, m₃, hm₀, hm₁, hm₂, hm₃, htU⟩ := leftFour_suffix_closed hM htU_mem
    have hflat₁ : (List.ofFn ![m₀, m₁, m₂, m₃ ++ r, []]).flatten = S := by
      rw [flatten_ofFn_five, List.append_nil]
      calc
        m₀ ++ m₁ ++ m₂ ++ (m₃ ++ r)
          = (m₀ ++ m₁ ++ m₂ ++ m₃) ++ r := by simp [List.append_assoc]
        _ = t ++ r := by rw [htU]
        _ = S := hts.symm
    have hflat₂ : (List.ofFn ![[], [], S, [], []]).flatten = S := by
      rw [flatten_ofFn_five]
      simp
    have htuple : ![m₀, m₁, m₂, m₃ ++ r, []] = ![[], [], S, [], []] := by
      apply hM.unique
      · intro i
        fin_cases i
        · exact hm₀
        · exact hm₁
        · exact hm₂
        · exact (hM.isWordSubmonoid 3).append_mem hm₃ hr
        · exact (hM.isWordSubmonoid 4).nil_mem
      · intro i
        fin_cases i
        · exact (hM.isWordSubmonoid 0).nil_mem
        · exact (hM.isWordSubmonoid 1).nil_mem
        · exact hS
        · exact (hM.isWordSubmonoid 3).nil_mem
        · exact (hM.isWordSubmonoid 4).nil_mem
      · exact hflat₁.trans hflat₂.symm
    have h3 : m₃ ++ r = [] := congrFun htuple 3
    exact hr_ne (List.append_eq_nil_iff.mp h3).2
  · have hlen := congrArg List.length hts
    simp only [List.length_append] at hlen
    have ht_nil : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ht_nil
    simp only [List.nil_append] at hts
    have hflat₁ : (List.ofFn ![[], [], [], r, []]).flatten = S := by
      rw [flatten_ofFn_five, hts]
      simp
    have hflat₂ : (List.ofFn ![[], [], S, [], []]).flatten = S := by
      rw [flatten_ofFn_five]
      simp
    have htuple : ![[], [], [], r, []] = ![[], [], S, [], []] := by
      apply hM.unique
      · intro i
        fin_cases i
        · exact (hM.isWordSubmonoid 0).nil_mem
        · exact (hM.isWordSubmonoid 1).nil_mem
        · exact (hM.isWordSubmonoid 2).nil_mem
        · exact hr
        · exact (hM.isWordSubmonoid 4).nil_mem
      · intro i
        fin_cases i
        · exact (hM.isWordSubmonoid 0).nil_mem
        · exact (hM.isWordSubmonoid 1).nil_mem
        · exact hS
        · exact (hM.isWordSubmonoid 3).nil_mem
        · exact (hM.isWordSubmonoid 4).nil_mem
      · exact hflat₁.trans hflat₂.symm
    exact hr_ne (congrFun htuple 3)

/-- A depth-2 vertex `W` admitting a prefix `P ∈ M 2` and a suffix `S ∈ M 2` whose lengths sum
to at least `W.length` must lie in `M 2`. -/
theorem depth2_mem_of_prefix_suffix_length {M : Fin 5 → Set (List A)} (hM : OrderedFactorization M)
    (v : DepthTwoVertex M) {P S : List A}
    (hP : P ∈ M 2) (hPW : P <+: v.W)
    (hS : S ∈ M 2) (hSW : S <:+ v.W)
    (hlen : v.W.length ≤ P.length + S.length) :
    v.W ∈ M 2 := by
  by_contra hnot
  obtain ⟨ℓ, m, r, hℓ, hm, hr, hW⟩ := depth2_mem_midThree hM v
  have hP_lt := depth2_prefix_lt hM v hnot hℓ hm hr hW hP hPW
  have hS_lt := depth2_suffix_lt hM v hnot hℓ hm hr hW hS hSW
  have hW_len : v.W.length = ℓ.length + m.length + r.length := by
    rw [← hW]
    simp [List.length_append, Nat.add_assoc]
  omega

end DepthTwoVertex

section ChainCompression

/-- Left 3-vertex compression in a chain of length 8 (`u : Fin 9 → List A`):
`u 2 ++ u 3 ++ u 4 ∈ M 2`. -/
theorem chain8_compress_left {M : Fin 5 → Set (List A)} (hM : OrderedFactorization M)
    (u : Fin 9 → List A) (hu : ∀ j : Fin 8, u j.castSucc ++ u j.succ ∈ M 2) :
    u 2 ++ u 3 ++ u 4 ∈ M 2 := by
  let v : DepthTwoVertex M :=
    { u₀ := u 0
      u₁ := u 1
      W := u 2 ++ u 3 ++ u 4
      u₃ := u 5
      u₄ := u 6
      h₀₁ := hu 0
      h₁₂ := by
        have h12 : u 1 ++ u 2 ∈ M 2 := hu 1
        have h34 : u 3 ++ u 4 ∈ M 2 := hu 3
        simpa [List.append_assoc] using (hM.isWordSubmonoid 2).append_mem h12 h34
      h₂₃ := by
        have h23 : u 2 ++ u 3 ∈ M 2 := hu 2
        have h45 : u 4 ++ u 5 ∈ M 2 := hu 4
        simpa [List.append_assoc] using (hM.isWordSubmonoid 2).append_mem h23 h45
      h₃₄ := hu 5 }
  have hP : u 2 ++ u 3 ∈ M 2 := hu 2
  have hS : u 3 ++ u 4 ∈ M 2 := hu 3
  have hPW : u 2 ++ u 3 <+: v.W := ⟨u 4, rfl⟩
  have hSW : u 3 ++ u 4 <:+ v.W := ⟨u 2, by simp [v, List.append_assoc]⟩
  have hlen : v.W.length ≤ (u 2 ++ u 3).length + (u 3 ++ u 4).length := by
    simp [v, List.length_append]
  exact depth2_mem_of_prefix_suffix_length hM v hP hPW hS hSW hlen

/-- Right 3-vertex compression in a chain of length 8 (`u : Fin 9 → List A`):
`u 4 ++ u 5 ++ u 6 ∈ M 2`. -/
theorem chain8_compress_right {M : Fin 5 → Set (List A)} (hM : OrderedFactorization M)
    (u : Fin 9 → List A) (hu : ∀ j : Fin 8, u j.castSucc ++ u j.succ ∈ M 2) :
    u 4 ++ u 5 ++ u 6 ∈ M 2 := by
  let v : DepthTwoVertex M :=
    { u₀ := u 2
      u₁ := u 3
      W := u 4 ++ u 5 ++ u 6
      u₃ := u 7
      u₄ := u 8
      h₀₁ := hu 2
      h₁₂ := by
        have h34 : u 3 ++ u 4 ∈ M 2 := hu 3
        have h56 : u 5 ++ u 6 ∈ M 2 := hu 5
        simpa [List.append_assoc] using (hM.isWordSubmonoid 2).append_mem h34 h56
      h₂₃ := by
        have h45 : u 4 ++ u 5 ∈ M 2 := hu 4
        have h67 : u 6 ++ u 7 ∈ M 2 := hu 6
        simpa [List.append_assoc] using (hM.isWordSubmonoid 2).append_mem h45 h67
      h₃₄ := hu 7 }
  have hP : u 4 ++ u 5 ∈ M 2 := hu 4
  have hS : u 5 ++ u 6 ∈ M 2 := hu 5
  have hPW : u 4 ++ u 5 <+: v.W := ⟨u 6, rfl⟩
  have hSW : u 5 ++ u 6 <:+ v.W := ⟨u 4, by simp [v, List.append_assoc]⟩
  have hlen : v.W.length ≤ (u 4 ++ u 5).length + (u 5 ++ u 6).length := by
    simp [v, List.length_append]
  exact depth2_mem_of_prefix_suffix_length hM v hP hPW hS hSW hlen

/-- **(1) ⇒ (2) of Theorem 2**: if `M 2` is free in a 5-factor ordered factorization, then
`M 2` satisfies `C(4, 4)`. -/
theorem isFreeSubmonoid_implies_overlapCond_4_4 {M : Fin 5 → Set (List A)}
    (hM : OrderedFactorization M) (hfree : IsFreeSubmonoid (M 2)) :
    OverlapCond (M 2) 4 4 := by
  intro u hu
  have hstab : IsStable (M 2) := (isFreeSubmonoid_iff_stable (hM.isWordSubmonoid 2)).mp hfree
  have hp : u 2 ++ u 3 ∈ M 2 := hu 2
  have hpu : (u 2 ++ u 3) ++ u 4 ∈ M 2 := chain8_compress_left hM u hu
  have huq : u 4 ++ (u 5 ++ u 6) ∈ M 2 := by
    simpa [List.append_assoc] using chain8_compress_right hM u hu
  have hq : u 5 ++ u 6 ∈ M 2 := hu 5
  exact hstab (u 2 ++ u 3) (u 4) (u 5 ++ u 6) hp hpu huq hq

end ChainCompression

/-- **Theorem 2 (Five-factor overlap bound, Section 5)**:
For any ordered factorization `A* = M₀ M₁ M₂ M₃ M₄` over any alphabet `A`,
freeness of the middle factor `M₂` is equivalent to `C(4, 4)`, and also equivalent to
`∃ p q, C(p, q)`. -/
theorem theorem_2_five_factor_overlap_equiv {M : Fin 5 → Set (List A)}
    (hM : OrderedFactorization M) :
    (IsFreeSubmonoid (M 2) ↔ OverlapCond (M 2) 4 4) ∧
    (IsFreeSubmonoid (M 2) ↔ ∃ p q : ℕ, OverlapCond (M 2) p q) := by
  have h12 : IsFreeSubmonoid (M 2) → OverlapCond (M 2) 4 4 :=
    isFreeSubmonoid_implies_overlapCond_4_4 hM
  have h23 : OverlapCond (M 2) 4 4 → ∃ p q : ℕ, OverlapCond (M 2) p q :=
    fun h => ⟨4, 4, h⟩
  have h31 : (∃ p q : ℕ, OverlapCond (M 2) p q) → IsFreeSubmonoid (M 2) :=
    fun ⟨_, _, h⟩ => overlapCond_implies_isFreeSubmonoid (hM.isWordSubmonoid 2) h
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨fun h => h23 (h12 h), h31⟩⟩

end FiveFactorOverlap

end BinaryTransfer
