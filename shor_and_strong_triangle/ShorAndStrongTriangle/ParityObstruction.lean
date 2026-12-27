module

public import ShorAndStrongTriangle.CommonBorder
public import ShorAndStrongTriangle.ParityCore

/-!
# Opposing Parity Obstruction (Theorem 4, Corollary 5, and Cordero Catalogue)

This module formalizes:
1. **Theorem 4 (`t:criterion`, Opposing Parity Witnesses)**:
   - `theorem_4_no_cbc_completion`: if `leadDiffs B` contains an odd `δL` and positive even `εL`,
     and `tailDiffs B` contains an odd `δR` and positive even `εR` with
     `oddPartNat δL = oddPartNat εR` and `oddPartNat δR = oddPartNat εL`,
     then `B` admits no CBC completion at any order `n` (preserving distinct mod-`n` reductions).
   - `theorem_4_no_finite_maximal_completion`: under the same hypotheses, for any finite alphabet
     `A` with distinct letters `a ≠ b`, `{bayonetWord a b i j | (i, j) ∈ B}` admits no finite
     maximal completion `C : Set (List A)`.
2. **Corollary 5 (`c:shor`, Five-Word Obstruction Family and Shor's 16-Word Code)**:
   - `shorFive h := {(0, 0), (3, 0), (2 ^ h, 0), (0, 1), (0, 7)}` for `3 ≤ h`:
     `shorFive_isCode` (uniquely decipherable over any `a ≠ b`),
     `corollary_5_shor_family_no_cbc`, `corollary_5_shor_family`.
   - `shor16List` (Shor's 16-word code `Y1`): `shor16_isCode` (kernel-verified via `decide +kernel`),
     `shor16_no_cbc_completion`, `shor16_no_finite_maximal_completion`.
3. **All 66 Cordero Catalogue Codes (`Y1..Y38`, `Z1..Z25`, `P1..P3`)**:
   - `checkOpposingParity` with soundness `checkOpposingParity_no_cbc` and
     `checkOpposingParity_no_finite_maximal`.
   - `all_66_catalogue_codes_uncompletable` verified via pure `decide +kernel`.
-/

set_option autoImplicit false


@[expose] public section

namespace ShorAndStrongTriangle

open BinaryNonfreeFactorization BoundedCodeFactors

section Theorem4OpposingParity

/-- Differences of leading exponents in the same column `j`. -/
def leadDiffs (B : Set (ℕ × ℕ)) : Set ℕ :=
  { d : ℕ | ∃ i₁ i₂ j : ℕ, (i₁, j) ∈ B ∧ (i₂, j) ∈ B ∧ i₁ = i₂ + d ∧ 0 < d }

/-- Differences of trailing exponents in the same row `i`. -/
def tailDiffs (B : Set (ℕ × ℕ)) : Set ℕ :=
  { d : ℕ | ∃ i j₁ j₂ : ℕ, (i, j₁) ∈ B ∧ (i, j₂) ∈ B ∧ j₁ = j₂ + d ∧ 0 < d }

private lemma zmod_mem_toZModTable {n : ℕ} {T : List Bayonet.Cell} {B : Set (ℕ × ℕ)}
    (hEmbed : ∀ p ∈ B, (p.1 % n, p.2 % n) ∈ T) {i j : ℕ} (hij : (i, j) ∈ B) :
    ((i : ZMod n), (j : ZMod n)) ∈ toZModTable n T := by
  refine mem_toZModTable.mpr ⟨(i % n, j % n), hEmbed (i, j) hij, ?_⟩
  ext <;> simp [ZMod.natCast_mod]

private lemma zmod_ne_of_inj {n : ℕ} [NeZero n] {B : Set (ℕ × ℕ)}
    (hInj : ∀ p ∈ B, ∀ q ∈ B, (p.1 % n, p.2 % n) = (q.1 % n, q.2 % n) → p = q)
    {p q : ℕ × ℕ} (hp : p ∈ B) (hq : q ∈ B) (hne : p ≠ q) :
    ((p.1 : ZMod n), (p.2 : ZMod n)) ≠ ((q.1 : ZMod n), (q.2 : ZMod n)) := by
  intro heq
  apply hne
  apply hInj p hp q hq
  have h1 : p.1 % n = q.1 % n := by
    have hz : (p.1 : ZMod n) = (q.1 : ZMod n) := congrArg Prod.fst heq
    have hv := congrArg ZMod.val hz
    simpa [ZMod.val_natCast] using hv
  have h2 : p.2 % n = q.2 % n := by
    have hz : (p.2 : ZMod n) = (q.2 : ZMod n) := congrArg Prod.snd heq
    have hv := congrArg ZMod.val hz
    simpa [ZMod.val_natCast] using hv
  exact Prod.ext h1 h2

/-- **Theorem 4 (`t:criterion`, CBC form)**: If `leadDiffs B` contains an odd `δL` and positive
    even `εL`, and `tailDiffs B` contains an odd `δR` and positive even `εR` with
    `oddPartNat δL = oddPartNat εR` and `oddPartNat δR = oddPartNat εL`, then `B` admits NO
    CBC completion at any order `n` preserving distinct residue pairs on `B`. -/
theorem theorem_4_no_cbc_completion
    {B : Set (ℕ × ℕ)} {δL εL δR εR : ℕ}
    (hδL_odd : Odd δL) (hεL_even : Even εL) (hεL_pos : 0 < εL)
    (hδR_odd : Odd δR) (hεR_even : Even εR) (hεR_pos : 0 < εR)
    (hodd1 : oddPartNat δL = oddPartNat εR) (hodd2 : oddPartNat δR = oddPartNat εL)
    (hδL : δL ∈ leadDiffs B) (hεL : εL ∈ leadDiffs B)
    (hδR : δR ∈ tailDiffs B) (hεR : εR ∈ tailDiffs B)
    {n : ℕ} {T : List Bayonet.Cell} (hCBC : Bayonet.IsCBC n T)
    (hEmbed : ∀ p ∈ B, (p.1 % n, p.2 % n) ∈ T)
    (hInj : ∀ p ∈ B, ∀ q ∈ B, (p.1 % n, p.2 % n) = (q.1 % n, q.2 % n) → p = q) :
    False := by
  have hn : 0 < n := isCBC_pos hCBC
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let T₀ : Finset (ZMod n × ZMod n) := toZModTable n T
  obtain ⟨_, _, P, Q, h0P, h0Q, _, _, hcross⟩ := lemma_2_common_border hCBC
  have htile : ∀ c e : ZMod n, ZModTiling n (rightVisible P T₀ c) (leftVisible Q T₀ e) :=
    fun c e => (hcross JoinClosure.base JoinClosure.base c e).1
  rcases hδL with ⟨i₁, i₂, jL₁, hi₁B, hi₂B, hi₁_eq, hδL_pos⟩
  rcases hεL with ⟨i₃, i₄, jL₂, hi₃B, hi₄B, hi₃_eq, _⟩
  rcases hδR with ⟨iR₁, j₃, j₄, hj₃B, hj₄B, hj₃_eq, _⟩
  rcases hεR with ⟨iR₂, j₅, j₆, hj₅B, hj₆B, hj₅_eq, _⟩
  have hi₁_mem : (i₁ : ZMod n) ∈ leftVisible Q T₀ (jL₁ : ZMod n) :=
    mem_leftVisible.mpr ⟨(jL₁ : ZMod n), zmod_mem_toZModTable hEmbed hi₁B, by simpa using h0Q⟩
  have hi₂_mem : (i₂ : ZMod n) ∈ leftVisible Q T₀ (jL₁ : ZMod n) :=
    mem_leftVisible.mpr ⟨(jL₁ : ZMod n), zmod_mem_toZModTable hEmbed hi₂B, by simpa using h0Q⟩
  have hi₁₂_diff : (i₁ : ZMod n) - (i₂ : ZMod n) = (δL : ZMod n) := by
    rw [hi₁_eq, Nat.cast_add, add_sub_cancel_left]
  have hi₃_mem : (i₃ : ZMod n) ∈ leftVisible Q T₀ (jL₂ : ZMod n) :=
    mem_leftVisible.mpr ⟨(jL₂ : ZMod n), zmod_mem_toZModTable hEmbed hi₃B, by simpa using h0Q⟩
  have hi₄_mem : (i₄ : ZMod n) ∈ leftVisible Q T₀ (jL₂ : ZMod n) :=
    mem_leftVisible.mpr ⟨(jL₂ : ZMod n), zmod_mem_toZModTable hEmbed hi₄B, by simpa using h0Q⟩
  have hi₃₄_diff : (i₃ : ZMod n) - (i₄ : ZMod n) = (εL : ZMod n) := by
    rw [hi₃_eq, Nat.cast_add, add_sub_cancel_left]
  have hj₃_mem : (j₃ : ZMod n) ∈ rightVisible P T₀ (iR₁ : ZMod n) :=
    mem_rightVisible.mpr ⟨(iR₁ : ZMod n), zmod_mem_toZModTable hEmbed hj₃B, by simpa using h0P⟩
  have hj₄_mem : (j₄ : ZMod n) ∈ rightVisible P T₀ (iR₁ : ZMod n) :=
    mem_rightVisible.mpr ⟨(iR₁ : ZMod n), zmod_mem_toZModTable hEmbed hj₄B, by simpa using h0P⟩
  have hj₃₄_diff : (j₃ : ZMod n) - (j₄ : ZMod n) = (δR : ZMod n) := by
    rw [hj₃_eq, Nat.cast_add, add_sub_cancel_left]
  have hj₅_mem : (j₅ : ZMod n) ∈ rightVisible P T₀ (iR₂ : ZMod n) :=
    mem_rightVisible.mpr ⟨(iR₂ : ZMod n), zmod_mem_toZModTable hEmbed hj₅B, by simpa using h0P⟩
  have hj₆_mem : (j₆ : ZMod n) ∈ rightVisible P T₀ (iR₂ : ZMod n) :=
    mem_rightVisible.mpr ⟨(iR₂ : ZMod n), zmod_mem_toZModTable hEmbed hj₆B, by simpa using h0P⟩
  have hj₅₆_diff : (j₅ : ZMod n) - (j₆ : ZMod n) = (εR : ZMod n) := by
    rw [hj₅_eq, Nat.cast_add, add_sub_cancel_left]
  rcases Nat.even_or_odd n with hn_even | hn_odd
  · have hbal_L1 : IsParityBalanced (leftVisible Q T₀ (jL₁ : ZMod n)) :=
      parity_witness_forces_balanced hn_even (htile (iR₂ : ZMod n) (jL₁ : ZMod n)).comm
        hδL_odd hεR_even hεR_pos hodd1
        ⟨_, hi₁_mem, _, hi₂_mem, hi₁₂_diff⟩ ⟨_, hj₅_mem, _, hj₆_mem, hj₅₆_diff⟩
    have hbal_R1 : IsParityBalanced (rightVisible P T₀ (iR₁ : ZMod n)) :=
      parity_witness_forces_balanced hn_even (htile (iR₁ : ZMod n) (jL₂ : ZMod n))
        hδR_odd hεL_even hεL_pos hodd2
        ⟨_, hj₃_mem, _, hj₄_mem, hj₃₄_diff⟩ ⟨_, hi₃_mem, _, hi₄_mem, hi₃₄_diff⟩
    rcases zmodTiling_xor_parityBalanced hn_even (htile (iR₁ : ZMod n) (jL₁ : ZMod n)) with
      ⟨_, hnot⟩ | ⟨hnot, _⟩
    · exact hnot hbal_L1
    · exact hnot hbal_R1
  · have hj₅₆_ne : (j₅ : ZMod n) ≠ (j₆ : ZMod n) := by
      have hne_pair : (iR₂, j₅) ≠ (iR₂, j₆) := by
        intro h
        have := congrArg Prod.snd h
        omega
      have hz := zmod_ne_of_inj hInj hj₅B hj₆B hne_pair
      intro h
      apply hz
      exact Prod.ext rfl h
    let k : ℕ := εR.factorization 2
    have hεR_fac : εR = 2 ^ k * δL := by
      rw [← oddPartNat_of_odd hδL_odd, hodd1, two_pow_mul_oddPartNat]
    have hUV : ZModTiling n (leftVisible Q T₀ (jL₁ : ZMod n)) (rightVisible P T₀ (iR₂ : ZMod n)) :=
      (htile (iR₂ : ZMod n) (jL₁ : ZMod n)).comm
    have hcop_n : Nat.Coprime (2 ^ k) n := (Nat.coprime_two_left.mpr hn_odd).pow_left k
    have hU_dvd : (leftVisible Q T₀ (jL₁ : ZMod n)).card ∣ n :=
      ⟨(rightVisible P T₀ (iR₂ : ZMod n)).card, hUV.card_mul.symm⟩
    have hcop_U : Nat.Coprime (2 ^ k) (leftVisible Q T₀ (jL₁ : ZMod n)).card :=
      hcop_n.coprime_dvd_right hU_dvd
    obtain ⟨hUV', _⟩ := hUV.mul_coprime_left hcop_U
    have hdiff_eq :
        ((2 ^ k : ℕ) : ZMod n) * (i₁ : ZMod n) - ((2 ^ k : ℕ) : ZMod n) * (i₂ : ZMod n) =
          (j₅ : ZMod n) - (j₆ : ZMod n) := by
      rw [← mul_sub, hi₁₂_diff, ← Nat.cast_mul, ← hεR_fac, hj₅₆_diff]
    obtain ⟨_, hj_eq⟩ := hUV'.diff_disjoint
      (Finset.mem_image_of_mem _ hi₁_mem) (Finset.mem_image_of_mem _ hi₂_mem)
      hj₅_mem hj₆_mem hdiff_eq
    exact hj₅₆_ne hj_eq

/-- **Theorem 4 (`t:criterion`, Finite Maximal Code form)**: Under the same opposing-parity
    hypotheses on `B`, there is NO finite alphabet `A` with distinct letters `a ≠ b` and NO
    finite maximal code `C : Set (List A)` containing `{bayonetWord a b i j | (i, j) ∈ B}`. -/
theorem theorem_4_no_finite_maximal_completion
    {B : Set (ℕ × ℕ)} {δL εL δR εR : ℕ}
    (hδL_odd : Odd δL) (hεL_even : Even εL) (hεL_pos : 0 < εL)
    (hδR_odd : Odd δR) (hεR_even : Even εR) (hεR_pos : 0 < εR)
    (hodd1 : oddPartNat δL = oddPartNat εR) (hodd2 : oddPartNat δR = oddPartNat εL)
    (hδL : δL ∈ leadDiffs B) (hεL : εL ∈ leadDiffs B)
    (hδR : δR ∈ tailDiffs B) (hεR : εR ∈ tailDiffs B)
    {A : Type*} [Fintype A] {a b : A} (hab : a ≠ b)
    {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hSub : ∀ p ∈ B, bayonetWord a b p.1 p.2 ∈ C) :
    False := by
  obtain ⟨n, _, _, _, T, hCBC, hmap, huniq⟩ := lemma_1_necessary hC hCfin hab
  have hEmbed : ∀ p ∈ B, (p.1 % n, p.2 % n) ∈ T :=
    fun p hp => hmap p.1 p.2 (hSub p hp)
  have hInj : ∀ p ∈ B, ∀ q ∈ B, (p.1 % n, p.2 % n) = (q.1 % n, q.2 % n) → p = q := by
    intro p hp q hq heq
    have hmemT : (p.1 % n, p.2 % n) ∈ T := hEmbed p hp
    exact (huniq _ hmemT).unique
      ⟨hSub p hp, rfl, rfl⟩
      ⟨hSub q hq, (congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
  exact theorem_4_no_cbc_completion hδL_odd hεL_even hεL_pos hδR_odd hεR_even hεR_pos
    hodd1 hodd2 hδL hεL hδR hεR hCBC hEmbed hInj

end Theorem4OpposingParity

section BayonetCodeVerification

private def gapRunsNat (acc : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [acc]
  | p :: ps => (acc + p.1) :: gapRunsNat p.2 ps

private lemma gapRunsNat_ne_nil (acc : ℕ) (ps : List (ℕ × ℕ)) : gapRunsNat acc ps ≠ [] := by
  cases ps with
  | nil => simp [gapRunsNat]
  | cons _ _ => simp [gapRunsNat]

private lemma gapRunsNat_length (acc : ℕ) (ps : List (ℕ × ℕ)) :
    (gapRunsNat acc ps).length = ps.length + 1 := by
  induction ps generalizing acc with
  | nil => simp [gapRunsNat]
  | cons p ps ih => simp [gapRunsNat, ih]

private lemma gapRunsNat_add (acc : ℕ) (ps : List (ℕ × ℕ)) :
    gapRunsNat acc ps =
      match gapRunsNat 0 ps with
      | [] => []
      | r :: rs => (acc + r) :: rs := by
  cases ps with
  | nil => simp [gapRunsNat]
  | cons p ps => simp [gapRunsNat]

private def renderRunsA {A : Type*} (a b : A) : List ℕ → List A
  | [] => []
  | [x] => List.replicate x a
  | x :: y :: rest => List.replicate x a ++ b :: renderRunsA a b (y :: rest)

private lemma renderRunsA_cons_ne_nil {A : Type*} (a b : A) (x : ℕ) {rs : List ℕ}
    (hrs : rs ≠ []) :
    renderRunsA a b (x :: rs) = List.replicate x a ++ b :: renderRunsA a b rs := by
  cases rs with
  | nil => contradiction
  | cons _ _ => rfl

private lemma first_b_eq_gen {A : Type*} {a b : A} (hab : a ≠ b) :
    ∀ {m n : ℕ} {xs ys : List A},
      List.replicate m a ++ b :: xs = List.replicate n a ++ b :: ys → m = n ∧ xs = ys
  | 0, 0, _, _, h => by
    simp only [List.replicate_zero, List.nil_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, h⟩
  | 0, n + 1, _, _, h => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
      List.cons.injEq] at h
    exact False.elim (hab.symm h.1)
  | m + 1, 0, _, _, h => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
      List.cons.injEq] at h
    exact False.elim (hab h.1)
  | m + 1, n + 1, xs, ys, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨hm, hxy⟩ := first_b_eq_gen hab h
    exact ⟨congrArg Nat.succ hm, hxy⟩

private lemma first_b_ne_run_gen {A : Type*} {a b : A} (hab : a ≠ b) :
    ∀ {m n : ℕ} {xs : List A},
      List.replicate m a ++ b :: xs ≠ List.replicate n a
  | 0, 0, _, h => by simp at h
  | 0, n + 1, _, h => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons.injEq] at h
    exact hab.symm h.1
  | m + 1, 0, _, h => by simp at h
  | m + 1, n + 1, xs, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    exact first_b_ne_run_gen hab h

private lemma renderRunsA_injective {A : Type*} {a b : A} (hab : a ≠ b) :
    ∀ {rs₁ rs₂ : List ℕ}, rs₁ ≠ [] → rs₂ ≠ [] →
      renderRunsA a b rs₁ = renderRunsA a b rs₂ → rs₁ = rs₂ := by
  intro rs₁
  induction rs₁ with
  | nil => intro _ h1 _; contradiction
  | cons x xs ih =>
    intro rs₂ _ h2 h
    cases xs with
    | nil =>
      cases rs₂ with
      | nil => contradiction
      | cons y ys =>
        cases ys with
        | nil =>
          simp only [renderRunsA] at h
          have hlen := congrArg List.length h
          simp only [List.length_replicate] at hlen
          rw [hlen]
        | cons z zs =>
          simp only [renderRunsA] at h
          exact False.elim (first_b_ne_run_gen hab h.symm)
    | cons x' xs' =>
      cases rs₂ with
      | nil => contradiction
      | cons y ys =>
        cases ys with
        | nil =>
          simp only [renderRunsA] at h
          exact False.elim (first_b_ne_run_gen hab h)
        | cons y' ys' =>
          simp only [renderRunsA] at h
          obtain ⟨hxy, htail⟩ := first_b_eq_gen hab h
          rw [hxy, ih (by simp) (by simp) htail]

private lemma flatten_bayonetWord_eq_renderRunsA {A : Type*} (a b : A) :
    ∀ (acc : ℕ) (ps : List (ℕ × ℕ)),
      List.replicate acc a ++ (ps.map (fun p => bayonetWord a b p.1 p.2)).flatten =
        renderRunsA a b (gapRunsNat acc ps)
  | acc, [] => by simp [gapRunsNat, renderRunsA]
  | acc, p :: ps => by
    have ih := flatten_bayonetWord_eq_renderRunsA a b p.2 ps
    change List.replicate acc a ++
        ((List.replicate p.1 a ++ [b] ++ List.replicate p.2 a) ++
          (ps.map (fun p => bayonetWord a b p.1 p.2)).flatten) =
      renderRunsA a b ((acc + p.1) :: gapRunsNat p.2 ps)
    rw [renderRunsA_cons_ne_nil a b (acc + p.1) (gapRunsNat_ne_nil p.2 ps), ← ih]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [← List.append_assoc, ← List.replicate_add]

private lemma gapRunsNat_eq_of_flatten_eq {A : Type*} {a b : A} (hab : a ≠ b)
    {ps₁ ps₂ : List (ℕ × ℕ)}
    (h : (ps₁.map (fun p => bayonetWord a b p.1 p.2)).flatten =
      (ps₂.map (fun p => bayonetWord a b p.1 p.2)).flatten) :
    gapRunsNat 0 ps₁ = gapRunsNat 0 ps₂ := by
  apply renderRunsA_injective hab (gapRunsNat_ne_nil 0 ps₁) (gapRunsNat_ne_nil 0 ps₂)
  rw [← flatten_bayonetWord_eq_renderRunsA a b 0 ps₁,
      ← flatten_bayonetWord_eq_renderRunsA a b 0 ps₂]
  simpa using h

/-- Computable reachability-mask certificate for unique decipherability (`IsCode`) of a finite
    list `B` of bayonet exponent pairs. Bit `(d + M).toNat` of `reach` encodes whether residual
    trailing-exponent difference `d ∈ [-M, M]` is reachable from an ambiguous first split. -/
def checkBayonetReachCert (B : List (ℕ × ℕ)) (M reach : ℕ) : Bool :=
  B.all (fun p => p.2 ≤ M) &&
  !(reach.testBit M) &&
  (B.all fun p₁ => B.all fun p₂ =>
    if p₁ != p₂ && p₁.1 == p₂.1 then
      reach.testBit ((p₁.2 : Int) - p₂.2 + M).toNat
    else true) &&
  (B.all fun q₁ => B.all fun q₂ =>
    let d : Int := (q₂.1 : Int) - q₁.1
    if decide (-((M : Int)) ≤ d) && decide (d ≤ M) && reach.testBit (d + M).toNat then
      reach.testBit ((q₁.2 : Int) - q₂.2 + M).toNat
    else true)

private lemma bayonet_pairs_eq_of_reachCert {B : List (ℕ × ℕ)} {M reach : ℕ}
    (hcert : checkBayonetReachCert B M reach = true) :
    ∀ {ps₁ ps₂ : List (ℕ × ℕ)},
      (∀ p ∈ ps₁, p ∈ B) → (∀ q ∈ ps₂, q ∈ B) →
      gapRunsNat 0 ps₁ = gapRunsNat 0 ps₂ → ps₁ = ps₂ := by
  unfold checkBayonetReachCert at hcert
  rcases Bool.and_eq_true_iff.mp hcert with ⟨hcert123, h4⟩
  rcases Bool.and_eq_true_iff.mp hcert123 with ⟨hcert12, h3⟩
  rcases Bool.and_eq_true_iff.mp hcert12 with ⟨h1, h2n⟩
  have h2 : reach.testBit M = false := Bool.not_eq_true' _ |>.mp h2n
  have hbound : ∀ p ∈ B, p.2 ≤ M := fun p hp => by
    simpa using List.all_eq_true.mp h1 p hp
  have hstep : ∀ (p₁ p₂ : ℕ × ℕ) (ts₁ ts₂ : List (ℕ × ℕ)),
      p₁ ∈ B → p₂ ∈ B →
      (∀ r ∈ ts₁, r ∈ B) → (∀ r ∈ ts₂, r ∈ B) →
      reach.testBit ((p₁.2 : Int) - p₂.2 + M).toNat = true →
      gapRunsNat p₁.2 ts₁ = gapRunsNat p₂.2 ts₂ → False := by
    intro p₁ p₂ ts₁ ts₂ hp₁ hp₂ hts₁ hts₂ hbit hruns
    induction ts₁ generalizing p₁ p₂ ts₂ with
    | nil =>
      cases ts₂ with
      | nil =>
        simp only [gapRunsNat, List.cons.injEq, and_true] at hruns
        rw [hruns, sub_self, zero_add, Int.toNat_natCast] at hbit
        rw [hbit] at h2
        contradiction
      | cons q₂ qs₂ =>
        have hlen := congrArg List.length hruns
        simp [gapRunsNat_length] at hlen
    | cons q₁ qs₁ ih =>
      cases ts₂ with
      | nil =>
        have hlen := congrArg List.length hruns
        simp [gapRunsNat_length] at hlen
      | cons q₂ qs₂ =>
        have hq₁ : q₁ ∈ B := hts₁ q₁ List.mem_cons_self
        have hq₂ : q₂ ∈ B := hts₂ q₂ List.mem_cons_self
        simp only [gapRunsNat, List.cons.injEq] at hruns
        obtain ⟨hgap, htail⟩ := hruns
        have hd_eq : (q₂.1 : Int) - q₁.1 = (p₁.2 : Int) - p₂.2 := by omega
        have hp₁_le := hbound p₁ hp₁
        have hp₂_le := hbound p₂ hp₂
        have hcond : (decide (-((M : Int)) ≤ (q₂.1 : Int) - q₁.1) &&
            decide ((q₂.1 : Int) - q₁.1 ≤ M) &&
            reach.testBit ((q₂.1 : Int) - q₁.1 + M).toNat) = true := by
          rw [hd_eq]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨by omega, by omega⟩, hbit⟩
        have hchk := List.all_eq_true.mp (List.all_eq_true.mp h4 q₁ hq₁) q₂ hq₂
        dsimp only at hchk
        rw [ite_eq_left hcond] at hchk
        exact ih q₁ q₂ qs₂ hq₁ hq₂
          (fun r hr => hts₁ r (List.mem_cons_of_mem _ hr))
          (fun r hr => hts₂ r (List.mem_cons_of_mem _ hr))
          hchk htail
  intro ps₁
  induction ps₁ with
  | nil =>
    intro ps₂ _ _ hruns
    cases ps₂ with
    | nil => rfl
    | cons _ _ =>
      have hlen := congrArg List.length hruns
      simp [gapRunsNat_length] at hlen
  | cons p₁ ts₁ ih =>
    intro ps₂ hps₁ hps₂ hruns
    cases ps₂ with
    | nil =>
      have hlen := congrArg List.length hruns
      simp [gapRunsNat_length] at hlen
    | cons p₂ ts₂ =>
      have hp₁ : p₁ ∈ B := hps₁ p₁ List.mem_cons_self
      have hp₂ : p₂ ∈ B := hps₂ p₂ List.mem_cons_self
      simp only [gapRunsNat, Nat.zero_add, List.cons.injEq] at hruns
      obtain ⟨hfirst, htail⟩ := hruns
      by_cases hp12 : p₁ = p₂
      · subst hp12
        have hts_eq : gapRunsNat 0 ts₁ = gapRunsNat 0 ts₂ := by
          rw [gapRunsNat_add p₁.2 ts₁, gapRunsNat_add p₁.2 ts₂] at htail
          cases h1' : gapRunsNat 0 ts₁ with
          | nil => exact False.elim (gapRunsNat_ne_nil 0 ts₁ h1')
          | cons r₁ rs₁ =>
            cases h2' : gapRunsNat 0 ts₂ with
            | nil => exact False.elim (gapRunsNat_ne_nil 0 ts₂ h2')
            | cons r₂ rs₂ =>
              rw [h1', h2'] at htail
              simp only [List.cons.injEq] at htail
              have hr : r₁ = r₂ := Nat.add_left_cancel htail.1
              rw [hr, htail.2]
        congr 1
        exact ih (fun r hr => hps₁ r (List.mem_cons_of_mem _ hr))
          (fun r hr => hps₂ r (List.mem_cons_of_mem _ hr)) hts_eq
      · exfalso
        have hchk := List.all_eq_true.mp (List.all_eq_true.mp h3 p₁ hp₁) p₂ hp₂
        have hcond : (p₁ != p₂ && p₁.1 == p₂.1) = true := by
          simp [hp12, hfirst]
        rw [ite_eq_left hcond] at hchk
        exact hstep p₁ p₂ ts₁ ts₂ hp₁ hp₂
          (fun r hr => hps₁ r (List.mem_cons_of_mem _ hr))
          (fun r hr => hps₂ r (List.mem_cons_of_mem _ hr))
          hchk htail

theorem bayonet_isCode_of_reachCert {A : Type*} {a b : A} (hab : a ≠ b)
    {B : List (ℕ × ℕ)} {M reach : ℕ} (hcert : checkBayonetReachCert B M reach = true) :
    IsCode { bayonetWord a b p.1 p.2 | p ∈ B } := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, _, rfl⟩
    intro hnil
    have hlen := congrArg List.length hnil
    simp [length_bayonetWord] at hlen
  · intro ws₁ ws₂ h₁ h₂ hflat
    have hex : ∀ ws : List (List A),
        (∀ w ∈ ws, w ∈ { bayonetWord a b p.1 p.2 | p ∈ B }) →
        ∃ ps : List (ℕ × ℕ), (∀ p ∈ ps, p ∈ B) ∧ ps.map (fun p => bayonetWord a b p.1 p.2) = ws := by
      intro ws hws
      induction ws with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons w ws ih =>
        obtain ⟨p, hpB, rfl⟩ := hws w List.mem_cons_self
        obtain ⟨ps, hpsB, hmap⟩ := ih (fun u hu => hws u (List.mem_cons_of_mem _ hu))
        refine ⟨p :: ps, fun q hq => ?_, by simp [hmap]⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hpB
        · exact hpsB q hq
    obtain ⟨ps₁, hps₁, rfl⟩ := hex ws₁ h₁
    obtain ⟨ps₂, hps₂, rfl⟩ := hex ws₂ h₂
    have hruns := gapRunsNat_eq_of_flatten_eq hab hflat
    have hps_eq := bayonet_pairs_eq_of_reachCert hcert hps₁ hps₂ hruns
    rw [hps_eq]

end BayonetCodeVerification

section Corollary5Shor

lemma oddPartNat_two_pow (k : ℕ) : oddPartNat (2 ^ k) = 1 := by
  have h1 : 2 ^ k ≠ 0 := pow_ne_zero k (by decide)
  have hodd : Odd (oddPartNat (2 ^ k)) := odd_oddPartNat h1
  have hmul : 2 ^ ((2 ^ k).factorization 2) * oddPartNat (2 ^ k) = 2 ^ k :=
    two_pow_mul_oddPartNat (2 ^ k)
  have hdvd : oddPartNat (2 ^ k) ∣ 2 ^ k := ⟨2 ^ ((2 ^ k).factorization 2), by rw [mul_comm, hmul]⟩
  exact (Nat.dvd_prime_pow Nat.prime_two).mp hdvd |>.elim fun i ⟨_, hi⟩ => by
    rw [hi] at hodd ⊢
    rcases i with _ | i
    · rfl
    · exfalso
      have : Even (2 ^ (i + 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.succ_ne_zero i))
      exact (Nat.not_odd_iff_even.mpr this) hodd

/-- The five-word bayonet obstruction family `{(0, 0), (3, 0), (2^h, 0), (0, 1), (0, 7)}`. -/
def shorFive (h : ℕ) : Set (ℕ × ℕ) :=
  {(0, 0), (3, 0), (2 ^ h, 0), (0, 1), (0, 7)}

private lemma shorFive_witness_hypotheses {h : ℕ} (hh : 3 ≤ h) :
    Odd 3 ∧ Even (2 ^ h) ∧ 0 < 2 ^ h ∧ Odd 1 ∧ Even 6 ∧ 0 < 6 ∧
    oddPartNat 3 = oddPartNat 6 ∧ oddPartNat 1 = oddPartNat (2 ^ h) ∧
    3 ∈ leadDiffs (shorFive h) ∧ 2 ^ h ∈ leadDiffs (shorFive h) ∧
    1 ∈ tailDiffs (shorFive h) ∧ 6 ∈ tailDiffs (shorFive h) := by
  have h00 : (0, 0) ∈ shorFive h := by simp [shorFive]
  have h30 : (3, 0) ∈ shorFive h := by simp [shorFive]
  have h20 : (2 ^ h, 0) ∈ shorFive h := by simp [shorFive]
  have h01 : (0, 1) ∈ shorFive h := by simp [shorFive]
  have h07 : (0, 7) ∈ shorFive h := by simp [shorFive]
  have heven_pow : Even (2 ^ h) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have hpos_pow : 0 < 2 ^ h := pow_pos (by decide) h
  have hodd_3_6 : oddPartNat 3 = oddPartNat 6 := by
    have h6 : 6 = 2 * 3 := by norm_num
    rw [h6, oddPartNat_mul (by decide) (by decide),
      (show oddPartNat 2 = 1 from oddPartNat_two_pow 1), one_mul]
  have hodd_1_pow : oddPartNat 1 = oddPartNat (2 ^ h) := by
    rw [oddPartNat_of_odd (by decide : Odd 1), oddPartNat_two_pow h]
  refine ⟨by decide, heven_pow, hpos_pow, by decide, by decide, by decide,
    hodd_3_6, hodd_1_pow, ?_, ?_, ?_, ?_⟩
  · exact ⟨3, 0, 0, h30, h00, rfl, by decide⟩
  · exact ⟨2 ^ h, 0, 0, h20, h00, (Nat.zero_add _).symm, hpos_pow⟩
  · exact ⟨0, 1, 0, h01, h00, rfl, by decide⟩
  · exact ⟨0, 7, 1, h07, h01, rfl, by decide⟩

/-- **Corollary 5 (`c:shor`, CBC form)**: For every `h ≥ 3`, `shorFive h` admits no CBC
    completion at any order `n` preserving distinct mod-`n` reductions. -/
theorem corollary_5_shor_family_no_cbc (h : ℕ) (hh : 3 ≤ h)
    {n : ℕ} {T : List Bayonet.Cell} (hCBC : Bayonet.IsCBC n T)
    (hEmbed : ∀ p ∈ shorFive h, (p.1 % n, p.2 % n) ∈ T)
    (hInj : ∀ p ∈ shorFive h, ∀ q ∈ shorFive h,
      (p.1 % n, p.2 % n) = (q.1 % n, q.2 % n) → p = q) :
    False := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := shorFive_witness_hypotheses hh
  exact theorem_4_no_cbc_completion h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hCBC hEmbed hInj

/-- **Corollary 5 (`c:shor`, Finite Maximal Code form)**: For every `h ≥ 3`, `shorFive h` has
    no finite maximal completion over any finite alphabet `A` with `a ≠ b`. -/
theorem corollary_5_shor_family (h : ℕ) (hh : 3 ≤ h)
    {A : Type*} [Fintype A] {a b : A} (hab : a ≠ b)
    {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hSub : ∀ p ∈ shorFive h, bayonetWord a b p.1 p.2 ∈ C) :
    False := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := shorFive_witness_hypotheses hh
  exact theorem_4_no_finite_maximal_completion h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    hab hC hCfin hSub

private lemma shorFive_gap_inj {h : ℕ} (hh : 3 ≤ h)
    {p₁ q₁ p₂ q₂ : ℕ × ℕ}
    (hp₁ : p₁ ∈ shorFive h) (hq₁ : q₁ ∈ shorFive h)
    (hp₂ : p₂ ∈ shorFive h) (hq₂ : q₂ ∈ shorFive h)
    (hgap : p₁.2 + q₁.1 = p₂.2 + q₂.1) :
    p₁.2 = p₂.2 ∧ q₁.1 = q₂.1 := by
  have hM_cases : 2 ^ h = 8 ∨ 16 ≤ 2 ^ h := by
    rcases Nat.eq_or_lt_of_le hh with rfl | hh4
    · exact Or.inl (by norm_num)
    · right
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh4
  have hp1_j : p₁.2 = 0 ∨ p₁.2 = 1 ∨ p₁.2 = 7 := by
    rcases hp₁ with rfl | rfl | rfl | rfl | rfl <;> simp
  have hp2_j : p₂.2 = 0 ∨ p₂.2 = 1 ∨ p₂.2 = 7 := by
    rcases hp₂ with rfl | rfl | rfl | rfl | rfl <;> simp
  have hq1_i : q₁.1 = 0 ∨ q₁.1 = 3 ∨ q₁.1 = 2 ^ h := by
    rcases hq₁ with rfl | rfl | rfl | rfl | rfl <;> simp
  have hq2_i : q₂.1 = 0 ∨ q₂.1 = 3 ∨ q₂.1 = 2 ^ h := by
    rcases hq₂ with rfl | rfl | rfl | rfl | rfl <;> simp
  generalize 2 ^ h = M at hM_cases hq1_i hq2_i
  rcases hp1_j with hp1 | hp1 | hp1 <;> rcases hp2_j with hp2 | hp2 | hp2 <;>
    rcases hq1_i with hq1 | hq1 | hq1 <;> rcases hq2_i with hq2 | hq2 | hq2 <;>
    simp only [hp1, hp2, hq1, hq2] at hgap ⊢ <;>
    (rcases hM_cases with rfl | h16 <;> exact ⟨by omega, by omega⟩)

/-- For every `h ≥ 3` and any distinct letters `a ≠ b`, `{bayonetWord a b i j | (i, j) ∈ shorFive h}`
    is a uniquely decipherable code (`IsCode`). -/
theorem shorFive_isCode {h : ℕ} (hh : 3 ≤ h) {A : Type*} {a b : A} (hab : a ≠ b) :
    IsCode { bayonetWord a b p.1 p.2 | p ∈ shorFive h } := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, _, rfl⟩
    intro hnil
    have hlen := congrArg List.length hnil
    simp [length_bayonetWord] at hlen
  · intro ws₁ ws₂ h₁ h₂ hflat
    have hex : ∀ ws : List (List A),
        (∀ w ∈ ws, w ∈ { bayonetWord a b p.1 p.2 | p ∈ shorFive h }) →
        ∃ ps : List (ℕ × ℕ), (∀ p ∈ ps, p ∈ shorFive h) ∧
          ps.map (fun p => bayonetWord a b p.1 p.2) = ws := by
      intro ws hws
      induction ws with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons w ws ih =>
        obtain ⟨p, hpB, rfl⟩ := hws w List.mem_cons_self
        obtain ⟨ps, hpsB, hmap⟩ := ih (fun u hu => hws u (List.mem_cons_of_mem _ hu))
        refine ⟨p :: ps, fun q hq => ?_, by simp [hmap]⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hpB
        · exact hpsB q hq
    obtain ⟨ps₁, hps₁, rfl⟩ := hex ws₁ h₁
    obtain ⟨ps₂, hps₂, rfl⟩ := hex ws₂ h₂
    have hruns := gapRunsNat_eq_of_flatten_eq hab hflat
    have hpair_eq : ∀ {p q : ℕ × ℕ}, p ∈ shorFive h → q ∈ shorFive h →
        p.1 = q.1 → p.2 = q.2 → p = q := fun {p q} _ _ h1 h2 => Prod.ext h1 h2
    have hps_eq : ∀ (xs ys : List (ℕ × ℕ)) (acc : ℕ),
        (∀ p ∈ xs, p ∈ shorFive h) → (∀ q ∈ ys, q ∈ shorFive h) →
        gapRunsNat acc xs = gapRunsNat acc ys → xs = ys := by
      intro xs
      induction xs with
      | nil =>
        intro ys acc _ _ hr
        cases ys with
        | nil => rfl
        | cons _ _ =>
          have hlen := congrArg List.length hr
          simp [gapRunsNat_length] at hlen
      | cons p xs ih =>
        intro ys acc hxs hys hr
        cases ys with
        | nil =>
          have hlen := congrArg List.length hr
          simp [gapRunsNat_length] at hlen
        | cons q ys =>
          have hp : p ∈ shorFive h := hxs p List.mem_cons_self
          have hq : q ∈ shorFive h := hys q List.mem_cons_self
          simp only [gapRunsNat, List.cons.injEq] at hr
          obtain ⟨hhead, htail⟩ := hr
          have hpq1 : p.1 = q.1 := Nat.add_left_cancel hhead
          cases xs with
          | nil =>
            cases ys with
            | nil =>
              simp only [gapRunsNat, List.cons.injEq, and_true] at htail
              rw [hpair_eq hp hq hpq1 htail]
            | cons _ _ =>
              have hlen := congrArg List.length htail
              simp [gapRunsNat_length] at hlen
          | cons p' xs' =>
            cases ys with
            | nil =>
              have hlen := congrArg List.length htail
              simp [gapRunsNat_length] at hlen
            | cons q' ys' =>
              have hp' : p' ∈ shorFive h := hxs p' (List.mem_cons_of_mem _ List.mem_cons_self)
              have hq' : q' ∈ shorFive h := hys q' (List.mem_cons_of_mem _ List.mem_cons_self)
              have htail' := htail
              simp only [gapRunsNat, List.cons.injEq] at htail'
              obtain ⟨hpq2, hp'q'1⟩ := shorFive_gap_inj hh hp hp' hq hq' htail'.1
              have hpq : p = q := hpair_eq hp hq hpq1 hpq2
              have hxs_eq : p' :: xs' = q' :: ys' := by
                have htail0 : gapRunsNat 0 (p' :: xs') = gapRunsNat 0 (q' :: ys') := by
                  simp only [gapRunsNat, Nat.zero_add, hp'q'1, List.cons.injEq, true_and]
                  exact htail'.2
                exact ih (q' :: ys') 0
                  (fun r hr => hxs r (List.mem_cons_of_mem _ hr))
                  (fun r hr => hys r (List.mem_cons_of_mem _ hr)) htail0
              rw [hpq, hxs_eq]
    rw [hps_eq ps₁ ps₂ 0 hps₁ hps₂ hruns]

/-- Shor's 16-word bayonet code (`Y1` in Cordero's catalogue). -/
def shor16List : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (0, 7), (0, 13), (0, 14),
   (3, 0), (3, 2), (3, 4), (3, 6),
   (8, 0), (8, 2), (8, 4), (8, 6),
   (11, 0), (11, 1), (11, 2)]

theorem shor16_contains_shorFive : ∀ p ∈ shorFive 3, p ∈ shor16List := by
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem shor16_reachCert : checkBayonetReachCert shor16List 14 0x1c35b587 = true := by
  decide +kernel

/-- Shor's 16-word bayonet code is uniquely decipherable (`IsCode`) over any alphabet with `a ≠ b`. -/
theorem shor16_isCode {A : Type*} {a b : A} (hab : a ≠ b) :
    IsCode { bayonetWord a b p.1 p.2 | p ∈ shor16List } :=
  bayonet_isCode_of_reachCert hab shor16_reachCert

theorem shor16_no_cbc_completion {n : ℕ} {T : List Bayonet.Cell} (hCBC : Bayonet.IsCBC n T)
    (hEmbed : ∀ p ∈ shor16List, (p.1 % n, p.2 % n) ∈ T)
    (hInj : ∀ p ∈ shor16List, ∀ q ∈ shor16List,
      (p.1 % n, p.2 % n) = (q.1 % n, q.2 % n) → p = q) :
    False :=
  corollary_5_shor_family_no_cbc 3 le_rfl hCBC
    (fun p hp => hEmbed p (shor16_contains_shorFive p hp))
    (fun p hp q hq heq => hInj p (shor16_contains_shorFive p hp)
      q (shor16_contains_shorFive q hq) heq)

theorem shor16_no_finite_maximal_completion {A : Type*} [Fintype A] {a b : A} (hab : a ≠ b)
    {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hSub : ∀ p ∈ shor16List, bayonetWord a b p.1 p.2 ∈ C) :
    False :=
  corollary_5_shor_family 3 le_rfl hab hC hCfin
    (fun p hp => hSub p (shor16_contains_shorFive p hp))

end Corollary5Shor

section CorderoCatalogue66

/-- Computable odd part of a natural number, agreeing with `oddPartNat`. -/
def oddPartComputable (m : ℕ) : ℕ :=
  if m = 0 then 0
  else if m % 2 = 0 then oddPartComputable (m / 2)
  else m
termination_by m

theorem oddPartComputable_eq_oddPartNat (m : ℕ) : oddPartComputable m = oddPartNat m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    unfold oddPartComputable
    split_ifs with hm heven
    · subst hm; simp [oddPartNat]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      have hdiv_lt : m / 2 < m := Nat.div_lt_self hm_pos (by decide)
      have hdiv_ne : m / 2 ≠ 0 := by omega
      have hm_eq : m = 2 * (m / 2) := by omega
      rw [ih (m / 2) hdiv_lt]
      conv_rhs => rw [hm_eq, oddPartNat_mul (by decide) hdiv_ne,
        (show oddPartNat 2 = 1 from oddPartNat_two_pow 1), one_mul]
    · have hodd : Odd m := Nat.odd_iff.mpr (by omega)
      exact (oddPartNat_of_odd hodd).symm

def hasLeadDiff (B : List (ℕ × ℕ)) (d : ℕ) : Bool :=
  0 < d && B.any fun p => B.any fun q => p.2 == q.2 && p.1 == q.1 + d

def hasTailDiff (B : List (ℕ × ℕ)) (d : ℕ) : Bool :=
  0 < d && B.any fun p => B.any fun q => p.1 == q.1 && p.2 == q.2 + d

/-- Computable opposing-parity witness checker for a finite exponent list `B` and witness
    4-tuple `(δL, εL, δR, εR)`. -/
def checkOpposingParity (B : List (ℕ × ℕ)) (δL εL δR εR : ℕ) : Bool :=
  (δL % 2 == 1) && (εL % 2 == 0) && (0 < εL) &&
  (δR % 2 == 1) && (εR % 2 == 0) && (0 < εR) &&
  (oddPartComputable δL == oddPartComputable εR) &&
  (oddPartComputable δR == oddPartComputable εL) &&
  hasLeadDiff B δL && hasLeadDiff B εL &&
  hasTailDiff B δR && hasTailDiff B εR

private lemma leadDiff_of_hasLeadDiff {B : List (ℕ × ℕ)} {d : ℕ}
    (h : hasLeadDiff B d = true) : d ∈ leadDiffs { p | p ∈ B } := by
  simp only [hasLeadDiff, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    beq_iff_eq] at h
  obtain ⟨hd, p, hp, q, hq, hcol, hdiff⟩ := h
  exact ⟨p.1, q.1, p.2, hp, by rwa [hcol], hdiff, hd⟩

private lemma tailDiff_of_hasTailDiff {B : List (ℕ × ℕ)} {d : ℕ}
    (h : hasTailDiff B d = true) : d ∈ tailDiffs { p | p ∈ B } := by
  simp only [hasTailDiff, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    beq_iff_eq] at h
  obtain ⟨hd, p, hp, q, hq, hrow, hdiff⟩ := h
  exact ⟨p.1, p.2, q.2, hp, by rwa [hrow], hdiff, hd⟩

private lemma theorem_4_hypotheses_of_check {B : List (ℕ × ℕ)} {δL εL δR εR : ℕ}
    (h : checkOpposingParity B δL εL δR εR = true) :
    Odd δL ∧ Even εL ∧ 0 < εL ∧ Odd δR ∧ Even εR ∧ 0 < εR ∧
    oddPartNat δL = oddPartNat εR ∧ oddPartNat δR = oddPartNat εL ∧
    δL ∈ leadDiffs { p | p ∈ B } ∧ εL ∈ leadDiffs { p | p ∈ B } ∧
    δR ∈ tailDiffs { p | p ∈ B } ∧ εR ∈ tailDiffs { p | p ∈ B } := by
  simp only [checkOpposingParity, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  rw [oddPartComputable_eq_oddPartNat, oddPartComputable_eq_oddPartNat] at h7 h8
  exact ⟨Nat.odd_iff.mpr h1, Nat.even_iff.mpr h2, h3,
    Nat.odd_iff.mpr h4, Nat.even_iff.mpr h5, h6, h7, h8,
    leadDiff_of_hasLeadDiff h9, leadDiff_of_hasLeadDiff h10,
    tailDiff_of_hasTailDiff h11, tailDiff_of_hasTailDiff h12⟩

theorem checkOpposingParity_no_cbc {B : List (ℕ × ℕ)} {δL εL δR εR : ℕ}
    (hcheck : checkOpposingParity B δL εL δR εR = true)
    {n : ℕ} {T : List Bayonet.Cell} (hCBC : Bayonet.IsCBC n T)
    (hEmbed : ∀ p ∈ B, (p.1 % n, p.2 % n) ∈ T)
    (hInj : ∀ p ∈ B, ∀ q ∈ B, (p.1 % n, p.2 % n) = (q.1 % n, q.2 % n) → p = q) :
    False := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    theorem_4_hypotheses_of_check hcheck
  exact theorem_4_no_cbc_completion h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hCBC hEmbed hInj

theorem checkOpposingParity_no_finite_maximal {B : List (ℕ × ℕ)} {δL εL δR εR : ℕ}
    (hcheck : checkOpposingParity B δL εL δR εR = true)
    {A : Type*} [Fintype A] {a b : A} (hab : a ≠ b)
    {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hSub : ∀ p ∈ B, bayonetWord a b p.1 p.2 ∈ C) :
    False := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    theorem_4_hypotheses_of_check hcheck
  exact theorem_4_no_finite_maximal_completion h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    hab hC hCfin hSub

/-- Shared 9 bayonet words common to all 38 `Y`-codes in Cordero's catalogue. -/
def yCommon : List (ℕ × ℕ) :=
  [(0, 1), (0, 7), (0, 13), (0, 14), (8, 2), (8, 4), (8, 6), (11, 1), (11, 2)]

/-- All 66 Cordero catalogue codes (`Y1..Y38`, `Z1..Z25`, `P1..P3`) with their pinned opposing-parity
    witness 4-tuples `(δL, εL, δR, εR)` from `witnesses.json`. -/
def catalogue66 : List (String × List (ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ) :=
  [("Y1",  yCommon ++ [(0, 0), (3, 0), (3, 2), (3, 4), (3, 6), (8, 0), (11, 0)], 3, 8, 1, 6),
   ("Y2",  yCommon ++ [(0, 0), (3, 0), (3, 2), (3, 4), (3, 6), (8, 0), (11, 3)], 3, 8, 1, 6),
   ("Y3",  yCommon ++ [(0, 0), (3, 0), (3, 4), (3, 6), (3, 10), (8, 0), (11, 0)], 3, 8, 1, 6),
   ("Y4",  yCommon ++ [(0, 0), (3, 0), (3, 4), (3, 6), (3, 10), (8, 0), (11, 3)], 3, 8, 1, 6),
   ("Y5",  yCommon ++ [(0, 0), (3, 1), (3, 3), (3, 5), (3, 7), (8, 0), (11, 0)], 3, 8, 1, 6),
   ("Y6",  yCommon ++ [(0, 0), (3, 1), (3, 3), (3, 5), (3, 7), (8, 0), (11, 3)], 3, 8, 1, 6),
   ("Y7",  yCommon ++ [(0, 0), (3, 1), (3, 5), (3, 7), (3, 11), (8, 0), (11, 0)], 3, 8, 1, 6),
   ("Y8",  yCommon ++ [(0, 0), (3, 1), (3, 5), (3, 7), (3, 11), (8, 0), (11, 3)], 3, 8, 1, 6),
   ("Y9",  yCommon ++ [(0, 0), (3, 2), (3, 4), (3, 6), (3, 8), (8, 0), (11, 0)], 3, 8, 1, 6),
   ("Y10", yCommon ++ [(0, 0), (3, 2), (3, 4), (3, 6), (3, 8), (8, 0), (11, 3)], 3, 8, 1, 6),
   ("Y11", yCommon ++ [(0, 0), (3, 3), (3, 5), (3, 7), (3, 9), (8, 0), (11, 0)], 3, 8, 1, 6),
   ("Y12", yCommon ++ [(0, 0), (3, 3), (3, 5), (3, 7), (3, 9), (8, 0), (11, 3)], 3, 8, 1, 6),
   ("Y13", yCommon ++ [(0, 0), (3, 4), (3, 6), (3, 8), (3, 10), (8, 0), (11, 0)], 3, 8, 1, 6),
   ("Y14", yCommon ++ [(0, 0), (3, 4), (3, 6), (3, 8), (3, 10), (8, 0), (11, 3)], 3, 8, 1, 6),
   ("Y15", yCommon ++ [(0, 0), (3, 5), (3, 7), (3, 9), (3, 11), (8, 0), (11, 0)], 3, 8, 1, 6),
   ("Y16", yCommon ++ [(0, 0), (3, 5), (3, 7), (3, 9), (3, 11), (8, 0), (11, 3)], 3, 8, 1, 6),
   ("Y17", yCommon ++ [(1, 0), (3, 2), (3, 4), (3, 6), (4, 0), (9, 0), (12, 0)], 3, 8, 1, 6),
   ("Y18", yCommon ++ [(1, 0), (3, 4), (3, 6), (3, 10), (4, 0), (9, 0), (12, 0)], 3, 8, 1, 6),
   ("Y19", yCommon ++ [(2, 0), (3, 2), (3, 4), (3, 6), (5, 0), (10, 0), (13, 0)], 3, 8, 1, 6),
   ("Y20", yCommon ++ [(2, 0), (3, 2), (3, 4), (3, 6), (5, 8), (10, 0), (13, 0)], 3, 8, 1, 6),
   ("Y21", yCommon ++ [(2, 0), (3, 4), (3, 6), (3, 10), (5, 0), (10, 0), (13, 0)], 3, 8, 1, 6),
   ("Y22", yCommon ++ [(2, 0), (3, 4), (3, 6), (3, 10), (5, 8), (10, 0), (13, 0)], 3, 8, 1, 6),
   ("Y23", yCommon ++ [(3, 0), (3, 2), (3, 4), (3, 6), (6, 0), (11, 0), (14, 0)], 3, 8, 1, 6),
   ("Y24", yCommon ++ [(3, 0), (3, 2), (3, 4), (3, 6), (6, 0), (11, 3), (14, 0)], 3, 8, 1, 6),
   ("Y25", yCommon ++ [(3, 0), (3, 4), (3, 6), (3, 10), (6, 0), (11, 0), (14, 0)], 3, 8, 1, 6),
   ("Y26", yCommon ++ [(3, 0), (3, 4), (3, 6), (3, 10), (6, 0), (11, 3), (14, 0)], 3, 8, 1, 6),
   ("Y27", yCommon ++ [(3, 1), (3, 3), (3, 5), (3, 7), (6, 0), (11, 0), (14, 0)], 3, 8, 1, 6),
   ("Y28", yCommon ++ [(3, 1), (3, 3), (3, 5), (3, 7), (6, 0), (11, 3), (14, 0)], 3, 8, 1, 6),
   ("Y29", yCommon ++ [(3, 1), (3, 5), (3, 7), (3, 11), (6, 0), (11, 0), (14, 0)], 3, 8, 1, 6),
   ("Y30", yCommon ++ [(3, 1), (3, 5), (3, 7), (3, 11), (6, 0), (11, 3), (14, 0)], 3, 8, 1, 6),
   ("Y31", yCommon ++ [(3, 2), (3, 4), (3, 6), (3, 8), (6, 0), (11, 0), (14, 0)], 3, 8, 1, 6),
   ("Y32", yCommon ++ [(3, 2), (3, 4), (3, 6), (3, 8), (6, 0), (11, 3), (14, 0)], 3, 8, 1, 6),
   ("Y33", yCommon ++ [(3, 3), (3, 5), (3, 7), (3, 9), (6, 0), (11, 0), (14, 0)], 3, 8, 1, 6),
   ("Y34", yCommon ++ [(3, 3), (3, 5), (3, 7), (3, 9), (6, 0), (11, 3), (14, 0)], 3, 8, 1, 6),
   ("Y35", yCommon ++ [(3, 4), (3, 6), (3, 8), (3, 10), (6, 0), (11, 0), (14, 0)], 3, 8, 1, 6),
   ("Y36", yCommon ++ [(3, 4), (3, 6), (3, 8), (3, 10), (6, 0), (11, 3), (14, 0)], 3, 8, 1, 6),
   ("Y37", yCommon ++ [(3, 5), (3, 7), (3, 9), (3, 11), (6, 0), (11, 0), (14, 0)], 3, 8, 1, 6),
   ("Y38", yCommon ++ [(3, 5), (3, 7), (3, 9), (3, 11), (6, 0), (11, 3), (14, 0)], 3, 8, 1, 6),
   ("Z1",  [(0, 0), (0, 1), (0, 2), (0, 11), (0, 12), (3, 11), (3, 12), (5, 0), (5, 1), (5, 2), (8, 0), (8, 2), (8, 4), (8, 6), (13, 0), (13, 1), (13, 2)], 5, 8, 1, 10),
   ("Z2",  [(0, 0), (0, 1), (0, 2), (0, 11), (0, 12), (3, 11), (3, 12), (5, 0), (5, 1), (5, 2), (8, 1), (8, 3), (8, 5), (8, 7), (13, 0), (13, 1), (13, 2)], 5, 8, 1, 10),
   ("Z3",  [(0, 0), (0, 1), (0, 2), (0, 11), (0, 12), (3, 11), (3, 12), (5, 0), (5, 1), (5, 10), (8, 0), (8, 2), (8, 4), (8, 6), (13, 0), (13, 1), (13, 2)], 5, 8, 1, 10),
   ("Z4",  [(0, 0), (0, 1), (0, 2), (0, 11), (0, 12), (3, 11), (3, 12), (5, 0), (5, 1), (5, 10), (8, 1), (8, 3), (8, 5), (8, 7), (13, 0), (13, 1), (13, 2)], 5, 8, 1, 10),
   ("Z5",  [(0, 0), (0, 1), (0, 10), (0, 11), (0, 12), (3, 11), (3, 12), (5, 0), (5, 1), (5, 2), (8, 0), (8, 2), (8, 4), (8, 6), (13, 0), (13, 1), (13, 2)], 5, 8, 1, 10),
   ("Z6",  [(0, 0), (0, 1), (0, 10), (0, 11), (0, 12), (3, 11), (3, 12), (5, 0), (5, 1), (5, 2), (8, 1), (8, 3), (8, 5), (8, 7), (13, 0), (13, 1), (13, 2)], 5, 8, 1, 10),
   ("Z7",  [(0, 0), (0, 1), (0, 10), (0, 11), (0, 12), (3, 11), (3, 12), (5, 0), (5, 1), (5, 10), (8, 0), (8, 2), (8, 4), (8, 6), (13, 0), (13, 1), (13, 2)], 5, 8, 1, 10),
   ("Z8",  [(0, 0), (0, 1), (0, 10), (0, 11), (0, 12), (3, 11), (3, 12), (5, 0), (5, 1), (5, 10), (8, 1), (8, 3), (8, 5), (8, 7), (13, 0), (13, 1), (13, 2)], 5, 8, 1, 10),
   ("Z9",  [(0, 0), (0, 2), (0, 11), (0, 12), (1, 1), (3, 11), (3, 12), (5, 0), (5, 2), (6, 1), (8, 3), (8, 5), (8, 7), (9, 1), (13, 0), (13, 2), (14, 1)], 5, 8, 1, 10),
   ("Z10", [(0, 0), (0, 2), (0, 11), (0, 12), (1, 1), (3, 11), (3, 12), (5, 0), (5, 10), (6, 1), (8, 3), (8, 5), (8, 7), (9, 1), (13, 0), (13, 2), (14, 1)], 5, 8, 1, 10),
   ("Z11", [(0, 1), (0, 2), (0, 3), (0, 12), (0, 13), (3, 11), (3, 12), (5, 0), (5, 1), (5, 2), (8, 0), (8, 2), (8, 4), (8, 6), (13, 0), (13, 1), (13, 2)], 5, 8, 1, 10),
   ("Z12", [(0, 1), (0, 2), (0, 3), (0, 12), (0, 13), (3, 11), (3, 12), (5, 0), (5, 1), (5, 2), (8, 1), (8, 3), (8, 5), (8, 7), (13, 0), (13, 1), (13, 2)], 5, 8, 1, 10),
   ("Z13", [(0, 1), (0, 2), (0, 3), (0, 12), (0, 13), (3, 11), (3, 12), (5, 0), (5, 1), (5, 10), (8, 0), (8, 2), (8, 4), (8, 6), (13, 0), (13, 1), (13, 2)], 5, 8, 1, 10),
   ("Z14", [(0, 1), (0, 2), (0, 3), (0, 12), (0, 13), (3, 11), (3, 12), (5, 0), (5, 1), (5, 10), (8, 1), (8, 3), (8, 5), (8, 7), (13, 0), (13, 1), (13, 2)], 5, 8, 1, 10),
   ("Z15", [(0, 1), (0, 2), (0, 11), (0, 12), (0, 13), (3, 11), (3, 12), (5, 0), (5, 1), (5, 2), (8, 0), (8, 2), (8, 4), (8, 6), (13, 0), (13, 1), (13, 2)], 5, 8, 1, 10),
   ("Z16", [(0, 1), (0, 2), (0, 11), (0, 12), (0, 13), (3, 11), (3, 12), (5, 0), (5, 1), (5, 2), (8, 1), (8, 3), (8, 5), (8, 7), (13, 0), (13, 1), (13, 2)], 5, 8, 1, 10),
   ("Z17", [(0, 1), (0, 2), (0, 11), (0, 12), (0, 13), (3, 11), (3, 12), (5, 0), (5, 1), (5, 10), (8, 0), (8, 2), (8, 4), (8, 6), (13, 0), (13, 1), (13, 2)], 5, 8, 1, 10),
   ("Z18", [(0, 1), (0, 2), (0, 11), (0, 12), (0, 13), (3, 11), (3, 12), (5, 0), (5, 1), (5, 10), (8, 1), (8, 3), (8, 5), (8, 7), (13, 0), (13, 1), (13, 2)], 5, 8, 1, 10),
   ("Z19", [(0, 1), (0, 2), (0, 11), (0, 12), (1, 0), (3, 11), (3, 12), (5, 1), (5, 2), (6, 0), (8, 2), (8, 4), (8, 6), (9, 0), (13, 1), (13, 2), (14, 0)], 5, 8, 1, 10),
   ("Z20", [(0, 1), (0, 2), (0, 11), (0, 12), (1, 0), (3, 11), (3, 12), (5, 1), (5, 10), (6, 0), (8, 2), (8, 4), (8, 6), (9, 0), (13, 1), (13, 2), (14, 0)], 5, 8, 1, 10),
   ("Z21", [(0, 1), (0, 2), (0, 11), (0, 12), (1, 13), (3, 11), (3, 12), (5, 1), (5, 2), (6, 0), (8, 2), (8, 4), (8, 6), (9, 0), (13, 1), (13, 2), (14, 0)], 5, 8, 1, 10),
   ("Z22", [(0, 1), (0, 2), (0, 11), (0, 12), (2, 0), (3, 11), (3, 12), (5, 1), (5, 2), (7, 0), (8, 2), (8, 4), (8, 6), (10, 0), (13, 1), (13, 2), (15, 0)], 5, 8, 1, 10),
   ("Z23", [(0, 1), (0, 2), (0, 11), (0, 12), (2, 0), (3, 11), (3, 12), (5, 1), (5, 10), (7, 0), (8, 2), (8, 4), (8, 6), (10, 0), (13, 1), (13, 2), (15, 0)], 5, 8, 1, 10),
   ("Z24", [(0, 1), (0, 2), (0, 11), (0, 12), (2, 13), (3, 11), (3, 12), (5, 1), (5, 2), (7, 0), (8, 2), (8, 4), (8, 6), (10, 0), (13, 1), (13, 2), (15, 0)], 5, 8, 1, 10),
   ("Z25", [(0, 1), (0, 2), (0, 11), (0, 12), (2, 13), (3, 11), (3, 12), (5, 1), (5, 10), (7, 0), (8, 2), (8, 4), (8, 6), (10, 0), (13, 1), (13, 2), (15, 0)], 5, 8, 1, 10),
   ("P1",  [(0, 1), (0, 2), (0, 3), (0, 12), (0, 13), (3, 12), (3, 13), (5, 1), (5, 2), (5, 11), (8, 0), (8, 2), (8, 4), (8, 6), (13, 1), (13, 2), (13, 3), (16, 0)], 5, 8, 1, 10),
   ("P2",  [(0, 1), (0, 2), (0, 3), (0, 12), (0, 13), (3, 12), (3, 13), (5, 1), (5, 2), (5, 11), (8, 1), (8, 3), (8, 5), (8, 7), (13, 1), (13, 2), (13, 3), (16, 0)], 5, 8, 1, 10),
   ("P3",  [(0, 1), (0, 2), (0, 3), (0, 12), (0, 13), (3, 12), (3, 13), (5, 1), (5, 2), (5, 11), (8, 2), (8, 4), (8, 6), (8, 8), (13, 1), (13, 2), (13, 3), (16, 0)], 5, 8, 1, 10)]

theorem catalogue66_length : catalogue66.length = 66 := by decide +kernel

def checkAll66 : Bool :=
  catalogue66.all fun e =>
    checkOpposingParity e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2

theorem checkAll66_eq_true : checkAll66 = true := by decide +kernel

/-- **All 66 Cordero Catalogue Codes (`Y1..Y38`, `Z1..Z25`, `P1..P3`)**: None of the 66 codes
    admits a CBC completion at any order `n` preserving distinct mod-`n` reductions. -/
theorem all_66_catalogue_codes_no_cbc :
    ∀ entry ∈ catalogue66,
      ∀ {n : ℕ} {T : List Bayonet.Cell}, Bayonet.IsCBC n T →
      (∀ p ∈ entry.2.1, (p.1 % n, p.2 % n) ∈ T) →
      (∀ p ∈ entry.2.1, ∀ q ∈ entry.2.1,
        (p.1 % n, p.2 % n) = (q.1 % n, q.2 % n) → p = q) →
      False := by
  intro entry hentry n T hCBC hEmbed hInj
  have hchk := List.all_eq_true.mp checkAll66_eq_true entry hentry
  exact checkOpposingParity_no_cbc hchk hCBC hEmbed hInj

/-- **All 66 Cordero Catalogue Codes (`Y1..Y38`, `Z1..Z25`, `P1..P3`)**: None of the 66 codes
    admits a finite maximal completion over any finite alphabet `A` with `a ≠ b`. -/
theorem all_66_catalogue_codes_uncompletable {A : Type*} [Fintype A] {a b : A} (hab : a ≠ b) :
    ∀ entry ∈ catalogue66,
      ∀ {C : Set (List A)}, IsMaximalCode C → C.Finite →
      (∀ p ∈ entry.2.1, bayonetWord a b p.1 p.2 ∈ C) →
      False := by
  intro entry hentry C hC hCfin hSub
  have hchk := List.all_eq_true.mp checkAll66_eq_true entry hentry
  exact checkOpposingParity_no_finite_maximal hchk hab hC hCfin hSub

end CorderoCatalogue66

end ShorAndStrongTriangle
