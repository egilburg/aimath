import ShorAndStrongTriangle.BayonetWitnesses
import ShorAndStrongTriangle.BayonetCBC
import ShorAndStrongTriangle.CyclicTiling
import ShorAndStrongTriangle.CommonBorder
import ShorAndStrongTriangle.Cap4OneACensus

/-!
# Exact Order 144 for Cordero's Four 13-Word Catalogue Codes (Theorem 7, `t:144`)

This module formalizes **Theorem 7 (`t:144`)** of *Finite noncompletion of Shor's code and sharp
triangle violations for complete bayonet codes*:
1. **The four published 13-word bayonet seeds**: `X1Pairs`, `X2Pairs` (from `Cap4OneACensus`),
   `X3Pairs`, `X4Pairs`, unified by `xPairs : Order144.Variant → List Bayonet.Cell` and matching
   `Order144.published`.
2. **Upper bound (`theorem_7_upper`)**: Each `xPairs v` embeds literally in the `144`-CBC
   `Order144.table v`, whose short section through length `12` has exact cardinality `13` and
   consists precisely of `{bayonetWord false true p.1 p.2 | p ∈ xPairs v}`.
3. **Lower bound (`theorem_7_lower`)**: Any `n`-CBC `T` literally containing `xPairs v`
   satisfies `144 ≤ n`:
   - `13 ≤ n` by distinctness of the 13 cells;
   - `lemma_2_common_border` produces common-border factors `P, Q ⊆ ZMod n` (`0 ∈ P ∩ Q`,
     `P.card * Q.card = n`) and mutual cross-tilings of visible sets across `JoinClosure`;
   - Explicit literal and gap-join (`g ∈ {4, 5, 8}`) witnesses yield translates of
     `{0, 4, 5, 9} ⊆ L` and `{0, 2, 8, 10} ⊆ R₁`, `{0, 3, 6} ⊆ R₂` with
     `ZModTiling n R₁ L` and `ZModTiling n R₂ L`;
   - Sands' multiplier lemma (`ZModTiling.mul_coprime_left/right`) and `diff_disjoint` force
     `6 ∣ P.card`, `6 ∣ Q.card`, `8 ∣ n`, `9 ∣ n`, hence `72 ∣ n`;
   - At `n = 72`, `decide +kernel` restricts `L` to `{0, 4, 5, 9, 28, 29, 52, 53}` (forcing
     `L.card = 6` and `R₁.card = 12`) and eliminates all 6 two-element extensions of
     `{0, 4, 5, 9}` via their mandatory uncovered residues `{24, 24, 32, 28, 24, 24}`.
4. **Combined Theorem 7 (`theorem_7_144`) and finite-maximal-code corollaries**
   (`theorem_7_max_code_order_ge_144`, `X2_max_code_order_ge_144`): any finite maximal code
   containing `X_k` (in particular `X2`) has pure `a`-order `n ≥ 144`.
-/

set_option autoImplicit false

namespace ShorAndStrongTriangle

open WordCodeFoundations CodeSeriesFoundations ReutenauerFactorization

section SeedDefinitionsAndUpper

/-- The 13 `(i, j)` exponent pairs of Cordero's `X₁` seed (`a^i b a^j`). -/
def X1Pairs : List Bayonet.Cell :=
  [(0, 0), (0, 2), (0, 8), (0, 10), (1, 8), (1, 10),
   (4, 0), (4, 2), (5, 0), (5, 3), (5, 6), (9, 0), (9, 2)]

/-- The 13 `(i, j)` exponent pairs of Cordero's `X₃` seed (`a^i b a^j`). -/
def X3Pairs : List Bayonet.Cell :=
  [(0, 2), (0, 8), (0, 10), (1, 0), (1, 8), (1, 10),
   (4, 2), (5, 0), (5, 3), (5, 6), (6, 0), (9, 2), (10, 0)]

/-- The 13 `(i, j)` exponent pairs of Cordero's `X₄` seed (`a^i b a^j`). -/
def X4Pairs : List Bayonet.Cell :=
  [(0, 2), (0, 8), (0, 10), (1, 8), (1, 10), (2, 0),
   (4, 2), (5, 3), (5, 6), (6, 0), (7, 0), (9, 2), (11, 0)]

/-- Unified indexing of Cordero's four 13-word bayonet seeds by `Order144.Variant`. -/
def xPairs : Order144.Variant → List Bayonet.Cell
  | .base => X1Pairs
  | .rowZero => X2Pairs
  | .columnOne => X3Pairs
  | .columnTwo => X4Pairs

theorem xPairs_eq_published (v : Order144.Variant) :
    xPairs v = Order144.published v := by
  cases v <;> rfl

theorem xPairs_nodup (v : Order144.Variant) : (xPairs v).Nodup := by
  cases v <;> decide +kernel

theorem xPairs_length (v : Order144.Variant) : (xPairs v).length = 13 := by
  cases v <;> decide +kernel

theorem xPairs_bounds (v : Order144.Variant) :
    ∀ p ∈ xPairs v, p.1 ≤ 11 ∧ p.2 ≤ 11 ∧ p.1 + p.2 + 1 ≤ 12 := by
  cases v <;> decide +kernel

private theorem renderToken_mixed_eq_bayonetWord (n : ℕ) (p : Bayonet.Cell) :
    Bayonet.renderToken n (.mixed p) = bayonetWord false true p.1 p.2 := by
  rcases p with ⟨i, j⟩
  simp [Bayonet.renderToken, Bayonet.run, bayonetWord]

/-- **Theorem 7 (Upper Bound)**: Each of Cordero's four 13-word seeds `xPairs v` embeds literally
in the `144`-CBC `Order144.table v`, whose short section through length `12` has length `13` and
equals `{bayonetWord false true p.1 p.2 | p ∈ xPairs v}`. -/
theorem theorem_7_upper (v : Order144.Variant) :
    ∃ T : List Bayonet.Cell,
      Bayonet.IsCBC 144 T ∧
      (∀ p ∈ xPairs v, p ∈ T) ∧
      (Bayonet.shortLiteral 144 T 12).length = 13 ∧
      (∀ w : Bayonet.Word,
        w ∈ Bayonet.shortLiteral 144 T 12 ↔
          w ∈ (xPairs v).map (fun p => bayonetWord false true p.1 p.2)) := by
  refine ⟨Order144.table v, Order144.complete_bayonet_code v, ?_,
    Order144.short_literal_count v, ?_⟩
  · intro p hp
    rw [xPairs_eq_published v] at hp
    have hshort : p ∈ Order144.short v := (Order144.short_published v p).mpr hp
    exact (List.mem_filter.mp hshort).1
  · intro w
    rw [Order144.short_literal_published v w, xPairs_eq_published v]
    simp only [List.mem_map, renderToken_mixed_eq_bayonetWord]

end SeedDefinitionsAndUpper

section LowerBoundHelpers

private theorem card_ge_13_of_embed {v : Order144.Variant} {n : ℕ} {T : List Bayonet.Cell}
    (hCBC : Bayonet.IsCBC n T) (hSub : ∀ p ∈ xPairs v, p ∈ T) :
    13 ≤ n := by
  have hsub_fin : (xPairs v).toFinset ⊆ T.toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (hSub p (List.mem_toFinset.mp hp))
  have hcard_le := Finset.card_le_card hsub_fin
  rw [List.toFinset_card_of_nodup (xPairs_nodup v), xPairs_length v,
    List.toFinset_card_of_nodup (isCBC_nodup hCBC), isCBC_length hCBC] at hcard_le
  exact hcard_le

private theorem mem_toZModTable_cell {n : ℕ} {T : List Bayonet.Cell} (i j : ℕ)
    (hmem : (i, j) ∈ T) :
    ((i : ZMod n), (j : ZMod n)) ∈ toZModTable n T :=
  mem_toZModTable.mpr ⟨(i, j), hmem, rfl⟩

private theorem mem_gapJoin_nat {n : ℕ} {T : List Bayonet.Cell}
    (i₁ j₁ i₂ j₂ g : ℕ) (h1 : (i₁, j₁) ∈ T) (h2 : (i₂, j₂) ∈ T) (hgap : j₁ + i₂ = g) :
    ((i₁ : ZMod n), (j₂ : ZMod n)) ∈
      gapJoin (toZModTable n T) (toZModTable n T) (g : ZMod n) := by
  refine mem_gapJoin.mpr ⟨(j₁ : ZMod n), (i₂ : ZMod n),
    mem_toZModTable_cell i₁ j₁ h1, mem_toZModTable_cell i₂ j₂ h2, ?_⟩
  rw [← hgap]
  push_cast
  rfl

private theorem joinClosure_witnesses (v : Order144.Variant) {n : ℕ} {T : List Bayonet.Cell}
    (hSub : ∀ p ∈ xPairs v, p ∈ T) :
    (∃ TL : Finset (ZMod n × ZMod n), JoinClosure T TL ∧
      ∃ sL : ZMod n, ∀ a ∈ ([0, 4, 5, 9] : List ℕ),
        (sL + (a : ZMod n), (0 : ZMod n)) ∈ TL) ∧
    (∃ TR1 : Finset (ZMod n × ZMod n), JoinClosure T TR1 ∧
      ∃ c1 sR1 : ZMod n, ∀ b ∈ ([0, 2, 8, 10] : List ℕ),
        (c1, sR1 + (b : ZMod n)) ∈ TR1) ∧
    (∃ TR2 : Finset (ZMod n × ZMod n), JoinClosure T TR2 ∧
      ∃ c2 : ZMod n, ∀ b ∈ ([0, 3, 6] : List ℕ),
        (c2, (b : ZMod n)) ∈ TR2) := by
  have hmem : ∀ p, p ∈ xPairs v → p ∈ T := hSub
  cases v with
  | base =>
    refine ⟨⟨toZModTable n T, JoinClosure.base, 0, ?_⟩,
      ⟨toZModTable n T, JoinClosure.base, 0, 0, ?_⟩,
      ⟨toZModTable n T, JoinClosure.base, 5, ?_⟩⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · simpa using mem_toZModTable_cell (n := n) 0 0 (hmem (0, 0) (by decide))
      · simpa using mem_toZModTable_cell (n := n) 4 0 (hmem (4, 0) (by decide))
      · simpa using mem_toZModTable_cell (n := n) 5 0 (hmem (5, 0) (by decide))
      · simpa using mem_toZModTable_cell (n := n) 9 0 (hmem (9, 0) (by decide))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · simpa using mem_toZModTable_cell (n := n) 0 0 (hmem (0, 0) (by decide))
      · simpa using mem_toZModTable_cell (n := n) 0 2 (hmem (0, 2) (by decide))
      · simpa using mem_toZModTable_cell (n := n) 0 8 (hmem (0, 8) (by decide))
      · simpa using mem_toZModTable_cell (n := n) 0 10 (hmem (0, 10) (by decide))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · simpa using mem_toZModTable_cell (n := n) 5 0 (hmem (5, 0) (by decide))
      · simpa using mem_toZModTable_cell (n := n) 5 3 (hmem (5, 3) (by decide))
      · simpa using mem_toZModTable_cell (n := n) 5 6 (hmem (5, 6) (by decide))
  | rowZero =>
    refine ⟨⟨gapJoin (toZModTable n T) (toZModTable n T) (5 : ZMod n),
        JoinClosure.join JoinClosure.base JoinClosure.base 5, 0, ?_⟩,
      ⟨toZModTable n T, JoinClosure.base, 0, 1, ?_⟩,
      ⟨toZModTable n T, JoinClosure.base, 5, ?_⟩⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · simpa using mem_gapJoin_nat (n := n) 0 1 4 0 5
          (hmem (0, 1) (by decide)) (hmem (4, 0) (by decide)) rfl
      · simpa using mem_gapJoin_nat (n := n) 4 0 5 0 5
          (hmem (4, 0) (by decide)) (hmem (5, 0) (by decide)) rfl
      · simpa using mem_gapJoin_nat (n := n) 5 0 5 0 5
          (hmem (5, 0) (by decide)) (hmem (5, 0) (by decide)) rfl
      · simpa using mem_gapJoin_nat (n := n) 9 0 5 0 5
          (hmem (9, 0) (by decide)) (hmem (5, 0) (by decide)) rfl
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · simpa using mem_toZModTable_cell (n := n) 0 1 (hmem (0, 1) (by decide))
      · rw [show (1 : ZMod n) + (2 : ℕ) = (3 : ℕ) by norm_cast]
        simpa using mem_toZModTable_cell (n := n) 0 3 (hmem (0, 3) (by decide))
      · rw [show (1 : ZMod n) + (8 : ℕ) = (9 : ℕ) by norm_cast]
        simpa using mem_toZModTable_cell (n := n) 0 9 (hmem (0, 9) (by decide))
      · rw [show (1 : ZMod n) + (10 : ℕ) = (11 : ℕ) by norm_cast]
        simpa using mem_toZModTable_cell (n := n) 0 11 (hmem (0, 11) (by decide))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · simpa using mem_toZModTable_cell (n := n) 5 0 (hmem (5, 0) (by decide))
      · simpa using mem_toZModTable_cell (n := n) 5 3 (hmem (5, 3) (by decide))
      · simpa using mem_toZModTable_cell (n := n) 5 6 (hmem (5, 6) (by decide))
  | columnOne =>
    refine ⟨⟨toZModTable n T, JoinClosure.base, 1, ?_⟩,
      ⟨gapJoin (toZModTable n T) (toZModTable n T) (4 : ZMod n),
        JoinClosure.join JoinClosure.base JoinClosure.base 4, 5, 0, ?_⟩,
      ⟨toZModTable n T, JoinClosure.base, 5, ?_⟩⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · simpa using mem_toZModTable_cell (n := n) 1 0 (hmem (1, 0) (by decide))
      · rw [show (1 : ZMod n) + (4 : ℕ) = (5 : ℕ) by norm_cast]
        simpa using mem_toZModTable_cell (n := n) 5 0 (hmem (5, 0) (by decide))
      · rw [show (1 : ZMod n) + (5 : ℕ) = (6 : ℕ) by norm_cast]
        simpa using mem_toZModTable_cell (n := n) 6 0 (hmem (6, 0) (by decide))
      · rw [show (1 : ZMod n) + (9 : ℕ) = (10 : ℕ) by norm_cast]
        simpa using mem_toZModTable_cell (n := n) 10 0 (hmem (10, 0) (by decide))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · simpa using mem_gapJoin_nat (n := n) 5 3 1 0 4
          (hmem (5, 3) (by decide)) (hmem (1, 0) (by decide)) rfl
      · simpa using mem_gapJoin_nat (n := n) 5 0 4 2 4
          (hmem (5, 0) (by decide)) (hmem (4, 2) (by decide)) rfl
      · simpa using mem_gapJoin_nat (n := n) 5 3 1 8 4
          (hmem (5, 3) (by decide)) (hmem (1, 8) (by decide)) rfl
      · simpa using mem_gapJoin_nat (n := n) 5 3 1 10 4
          (hmem (5, 3) (by decide)) (hmem (1, 10) (by decide)) rfl
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · simpa using mem_toZModTable_cell (n := n) 5 0 (hmem (5, 0) (by decide))
      · simpa using mem_toZModTable_cell (n := n) 5 3 (hmem (5, 3) (by decide))
      · simpa using mem_toZModTable_cell (n := n) 5 6 (hmem (5, 6) (by decide))
  | columnTwo =>
    refine ⟨⟨toZModTable n T, JoinClosure.base, 2, ?_⟩,
      ⟨gapJoin (toZModTable n T) (toZModTable n T) (8 : ZMod n),
        JoinClosure.join JoinClosure.base JoinClosure.base 8, 0, 0, ?_⟩,
      ⟨gapJoin (toZModTable n T) (toZModTable n T) (8 : ZMod n),
        JoinClosure.join JoinClosure.base JoinClosure.base 8, 5, ?_⟩⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · simpa using mem_toZModTable_cell (n := n) 2 0 (hmem (2, 0) (by decide))
      · rw [show (2 : ZMod n) + (4 : ℕ) = (6 : ℕ) by norm_cast]
        simpa using mem_toZModTable_cell (n := n) 6 0 (hmem (6, 0) (by decide))
      · rw [show (2 : ZMod n) + (5 : ℕ) = (7 : ℕ) by norm_cast]
        simpa using mem_toZModTable_cell (n := n) 7 0 (hmem (7, 0) (by decide))
      · rw [show (2 : ZMod n) + (9 : ℕ) = (11 : ℕ) by norm_cast]
        simpa using mem_toZModTable_cell (n := n) 11 0 (hmem (11, 0) (by decide))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · simpa using mem_gapJoin_nat (n := n) 0 2 6 0 8
          (hmem (0, 2) (by decide)) (hmem (6, 0) (by decide)) rfl
      · simpa using mem_gapJoin_nat (n := n) 0 8 0 2 8
          (hmem (0, 8) (by decide)) (hmem (0, 2) (by decide)) rfl
      · simpa using mem_gapJoin_nat (n := n) 0 8 0 8 8
          (hmem (0, 8) (by decide)) (hmem (0, 8) (by decide)) rfl
      · simpa using mem_gapJoin_nat (n := n) 0 8 0 10 8
          (hmem (0, 8) (by decide)) (hmem (0, 10) (by decide)) rfl
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · simpa using mem_gapJoin_nat (n := n) 5 6 2 0 8
          (hmem (5, 6) (by decide)) (hmem (2, 0) (by decide)) rfl
      · simpa using mem_gapJoin_nat (n := n) 5 3 5 3 8
          (hmem (5, 3) (by decide)) (hmem (5, 3) (by decide)) rfl
      · simpa using mem_gapJoin_nat (n := n) 5 3 5 6 8
          (hmem (5, 3) (by decide)) (hmem (5, 6) (by decide)) rfl

private theorem zmod_natCast_ne_zero {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (k : ZMod n) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hdvd : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp h
  exact absurd (Nat.le_of_dvd hk0 hdvd) (by omega)

private theorem collision_mul_right {n m : ℕ} [NeZero n] {U V : Finset (ZMod n)}
    (hUV : ZModTiling n U V) (hcop : Nat.Coprime m V.card)
    {u₁ u₂ v₁ v₂ : ZMod n} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V)
    (heq : u₁ - u₂ = (m : ZMod n) * (v₁ - v₂)) :
    u₁ - u₂ = 0 := by
  have htile := (hUV.mul_coprime_right hcop).1
  have hdiff : u₁ - u₂ = (m : ZMod n) * v₁ - (m : ZMod n) * v₂ := by
    rw [heq, mul_sub]
  have ⟨hu, _⟩ := htile.diff_disjoint hu₁ hu₂
    (Finset.mem_image_of_mem _ hv₁) (Finset.mem_image_of_mem _ hv₂) hdiff
  rw [hu, sub_self]

private theorem collision_mul_left {n m : ℕ} [NeZero n] {U V : Finset (ZMod n)}
    (hUV : ZModTiling n U V) (hcop : Nat.Coprime m U.card)
    {u₁ u₂ v₁ v₂ : ZMod n} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hv₁ : v₁ ∈ V) (hv₂ : v₂ ∈ V)
    (heq : (m : ZMod n) * (u₁ - u₂) = v₁ - v₂) :
    v₁ - v₂ = 0 := by
  have htile := (hUV.mul_coprime_left hcop).1
  have hdiff : (m : ZMod n) * u₁ - (m : ZMod n) * u₂ = v₁ - v₂ := by
    rw [← mul_sub, heq]
  have ⟨_, hv⟩ := htile.diff_disjoint
    (Finset.mem_image_of_mem _ hu₁) (Finset.mem_image_of_mem _ hu₂) hv₁ hv₂ hdiff
  rw [hv, sub_self]

private theorem tiling_divisibility {n : ℕ} (hn13 : 13 ≤ n)
    {R1 R2 L : Finset (ZMod n)} (hCard : R1.card = R2.card)
    (h1 : ZModTiling n R1 L) (h2 : ZModTiling n R2 L)
    (hL : ∀ a ∈ ([0, 4, 5, 9] : List ℕ), (a : ZMod n) ∈ L)
    (hR1 : ∀ b ∈ ([0, 2, 8, 10] : List ℕ), (b : ZMod n) ∈ R1)
    (hR2 : ∀ b ∈ ([0, 3, 6] : List ℕ), (b : ZMod n) ∈ R2) :
    6 ∣ R1.card ∧ 6 ∣ L.card ∧ 72 ∣ n := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hL0 : (0 : ZMod n) ∈ L := by simpa using hL 0 (by simp)
  have hL4 : (4 : ZMod n) ∈ L := by simpa using hL 4 (by simp)
  have hL5 : (5 : ZMod n) ∈ L := by simpa using hL 5 (by simp)
  have hL9 : (9 : ZMod n) ∈ L := by simpa using hL 9 (by simp)
  have hR10 : (0 : ZMod n) ∈ R1 := by simpa using hR1 0 (by simp)
  have hR12 : (2 : ZMod n) ∈ R1 := by simpa using hR1 2 (by simp)
  have hR18 : (8 : ZMod n) ∈ R1 := by simpa using hR1 8 (by simp)
  have hR20 : (0 : ZMod n) ∈ R2 := by simpa using hR2 0 (by simp)
  have hR23 : (3 : ZMod n) ∈ R2 := by simpa using hR2 3 (by simp)
  have h2L : 2 ∣ L.card := by
    by_contra hnd
    have hcop : Nat.Coprime 2 L.card := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd
    have h0 := collision_mul_right h1 hcop hR12 hR10 hL5 hL4 (by norm_num)
    rw [sub_zero] at h0
    exact zmod_natCast_ne_zero (n := n) (k := 2) (by omega) (by omega) (by simpa using h0)
  have h2R : 2 ∣ R1.card := by
    by_contra hnd
    have hcop : Nat.Coprime 2 R1.card := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd
    have h0 := collision_mul_left h1 hcop hR12 hR10 hL4 hL0 (by norm_num)
    rw [sub_zero] at h0
    exact zmod_natCast_ne_zero (n := n) (k := 4) (by omega) (by omega) (by simpa using h0)
  have h3L : 3 ∣ L.card := by
    by_contra hnd
    have hcop : Nat.Coprime 3 L.card := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnd
    have h0 := collision_mul_right h2 hcop hR23 hR20 hL5 hL4 (by norm_num)
    rw [sub_zero] at h0
    exact zmod_natCast_ne_zero (n := n) (k := 3) (by omega) (by omega) (by simpa using h0)
  have h3R : 3 ∣ R1.card := by
    by_contra hnd
    have hcop : Nat.Coprime 3 R2.card :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (hCard ▸ hnd)
    have h0 := collision_mul_left h2 hcop hR23 hR20 hL9 hL0 (by norm_num)
    rw [sub_zero] at h0
    exact zmod_natCast_ne_zero (n := n) (k := 9) (by omega) (by omega) (by simpa using h0)
  have h6R : 6 ∣ R1.card := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2R h3R
  have h6L : 6 ∣ L.card := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2L h3L
  have hmul : R1.card * L.card = n := h1.card_mul
  have h4n : 4 ∣ n := by
    rw [← hmul]
    exact mul_dvd_mul h2R h2L
  have h9n : 9 ∣ n := by
    rw [← hmul]
    exact mul_dvd_mul h3R h3L
  have h8n : 8 ∣ n := by
    by_contra h8
    rcases h4n with ⟨k, hk⟩
    have hk_odd : ¬ 2 ∣ k := by
      rintro ⟨m, rfl⟩
      exact h8 ⟨m, by omega⟩
    let r : ℕ := k + 2
    have hcop_rk : Nat.Coprime r k := by
      have hg : Nat.gcd (k + 2) k = Nat.gcd 2 k := by
        rw [Nat.gcd_comm, show k + 2 = 2 + k from Nat.add_comm k 2,
          Nat.gcd_add_self_right, Nat.gcd_comm]
      rw [Nat.Coprime, hg]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hk_odd
    have hcop_r4 : Nat.Coprime r 4 := by
      have hr_odd : ¬ 2 ∣ r := by
        intro h2r
        apply hk_odd
        have : r = k + 2 := rfl
        omega
      have hc2 : Nat.Coprime 2 r := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hr_odd
      simpa using hc2.symm.pow_right 2
    have hcop_rn : Nat.Coprime r n := by
      rw [hk]
      exact hcop_r4.mul_right hcop_rk
    have hcop_rL : Nat.Coprime r L.card :=
      hcop_rn.coprime_dvd_right (Dvd.intro_left R1.card hmul)
    have hmul4 : (r : ZMod n) * ((4 : ZMod n) - (0 : ZMod n)) = (8 : ZMod n) - (0 : ZMod n) := by
      rw [sub_zero, sub_zero]
      have hnat : r * 4 = n + 8 := by dsimp [r]; omega
      have hcast : ((r * 4 : ℕ) : ZMod n) = ((n + 8 : ℕ) : ZMod n) := congrArg Nat.cast hnat
      push_cast at hcast
      simpa using hcast
    have h0 := collision_mul_right h1 hcop_rL hR18 hR10 hL4 hL0 hmul4.symm
    rw [sub_zero] at h0
    exact zmod_natCast_ne_zero (n := n) (k := 8) (by omega) (by omega) (by simpa using h0)
  have h72n : 72 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h8n h9n
  exact ⟨h6R, h6L, h72n⟩

end LowerBoundHelpers

section Eliminate72

private theorem zmod72_coprime_mul_gcd :
    ∀ d : Fin 72, Nat.gcd d.1 72 ∈ ([2, 3, 6, 8] : List ℕ) →
      ∃ r : Fin 72, Nat.Coprime r.1 72 ∧ (r.1 * d.1) % 72 = Nat.gcd d.1 72 := by
  decide +kernel

private theorem zmod72_allowed_leads :
    ∀ x : Fin 72,
      (∀ a ∈ ([0, 4, 5, 9] : List ℕ),
        Nat.gcd ((x.1 + 72 - a) % 72) 72 ∉ ([2, 3, 6, 8] : List ℕ)) →
      x.1 ∈ ([0, 4, 5, 9, 28, 29, 52, 53] : List ℕ) := by
  decide +kernel

private def isMandatoryHole72 (L : List ℕ) (h : ℕ) : Bool :=
  !(L.any fun l => ([0, 2, 8, 10] : List ℕ).any fun t => (t + l) % 72 == h % 72) &&
  L.all fun l =>
    L.any fun l' =>
      ([0, 2, 8, 10] : List ℕ).any fun t =>
        L.any fun l'' => (h + (72 - l % 72) + l') % 72 == (t + l'') % 72

private def candList72 (b28 b29 b52 b53 : Bool) : List ℕ :=
  [0, 4, 5, 9] ++
    (if b28 then [28] else []) ++
    (if b29 then [29] else []) ++
    (if b52 then [52] else []) ++
    (if b53 then [53] else [])

private theorem candList72_lt :
    ∀ b28 b29 b52 b53 : Bool, ∀ a ∈ candList72 b28 b29 b52 b53, a < 72 := by
  decide +kernel

private theorem candList72_nodup :
    ∀ b28 b29 b52 b53 : Bool, (candList72 b28 b29 b52 b53).Nodup := by
  intro b28 b29 b52 b53
  cases b28 <;> cases b29 <;> cases b52 <;> cases b53 <;> decide +kernel

private theorem candList72_check :
    ∀ b28 b29 b52 b53 : Bool,
      (candList72 b28 b29 b52 b53).length = 6 →
      ∃ h : ℕ, isMandatoryHole72 (candList72 b28 b29 b52 b53) h = true := by
  intro b28 b29 b52 b53 hlen
  cases b28 <;> cases b29 <;> cases b52 <;> cases b53 <;> simp [candList72] at hlen ⊢
  all_goals
    first
    | exact ⟨24, by decide +kernel⟩
    | exact ⟨32, by decide +kernel⟩

private theorem mandatoryHole_impossible {R L : Finset (ZMod 72)}
    (htile : ZModTiling 72 R L)
    (hR : ∀ t ∈ ([0, 2, 8, 10] : List ℕ), (t : ZMod 72) ∈ R)
    {Llist : List ℕ} (hL_lt : ∀ a ∈ Llist, a < 72)
    (hL_iff : ∀ x : ZMod 72, x ∈ L ↔ x.val ∈ Llist)
    {h : ℕ} (hhole : isMandatoryHole72 Llist h = true) :
    False := by
  simp only [isMandatoryHole72, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_false, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hhole
  rcases hhole with ⟨hnotcov, hmeet⟩
  obtain ⟨⟨r, l⟩, ⟨hr, hl, hrl⟩, _⟩ := htile (h : ZMod 72)
  have hl_mem : l.val ∈ Llist := (hL_iff l).mp hl
  have hnot_t : ∀ t ∈ ([0, 2, 8, 10] : List ℕ), r ≠ (t : ZMod 72) := by
    intro t ht heq
    apply hnotcov l.val hl_mem
    refine ⟨t, ht, ?_⟩
    have hsum : ((t + l.val : ℕ) : ZMod 72) = (h : ZMod 72) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ← heq, hrl]
    have hval := congrArg ZMod.val hsum
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
  obtain ⟨l'n, hl'n, t, ht, l''n, hl''n, heq_mod⟩ := hmeet l.val hl_mem
  have hl'_lt : l'n < 72 := hL_lt l'n hl'n
  have hl''_lt : l''n < 72 := hL_lt l''n hl''n
  have hl' : (l'n : ZMod 72) ∈ L :=
    (hL_iff (l'n : ZMod 72)).mpr (by simpa [ZMod.val_natCast_of_lt hl'_lt] using hl'n)
  have hl'' : (l''n : ZMod 72) ∈ L :=
    (hL_iff (l''n : ZMod 72)).mpr (by simpa [ZMod.val_natCast_of_lt hl''_lt] using hl''n)
  have heq_zmod : ((h + (72 - l.val % 72) + l'n : ℕ) : ZMod 72) = ((t + l''n : ℕ) : ZMod 72) := by
    apply ZMod.val_injective 72
    rw [ZMod.val_natCast, ZMod.val_natCast]
    exact heq_mod
  have hsub_l : ((72 - l.val % 72 : ℕ) : ZMod 72) = -l := by
    have hl_lt : l.val < 72 := ZMod.val_lt l
    rw [Nat.mod_eq_of_lt hl_lt, Nat.cast_sub hl_lt.le]
    have h72 : ((72 : ℕ) : ZMod 72) = 0 := by decide
    rw [h72, zero_sub, ZMod.natCast_zmod_val]
  have hr_eq : r + (l'n : ZMod 72) = (t : ZMod 72) + (l''n : ZMod 72) := by
    have hr_sub : r = (h : ZMod 72) - l := eq_sub_of_add_eq hrl
    push_cast at heq_zmod
    rw [hsub_l, ← sub_eq_add_neg, ← hr_sub] at heq_zmod
    exact heq_zmod
  have ⟨hrt, _⟩ := htile.inj hr (hR t ht) hl' hl'' hr_eq
  exact hnot_t t ht hrt

private theorem tiling_elim_72 {R1 R2 L : Finset (ZMod 72)}
    (h1 : ZModTiling 72 R1 L) (h2 : ZModTiling 72 R2 L)
    (h6L : 6 ∣ L.card)
    (hL : ∀ a ∈ ([0, 4, 5, 9] : List ℕ), (a : ZMod 72) ∈ L)
    (hR1 : ∀ b ∈ ([0, 2, 8, 10] : List ℕ), (b : ZMod 72) ∈ R1)
    (hR2 : ∀ b ∈ ([0, 3, 6] : List ℕ), (b : ZMod 72) ∈ R2) :
    False := by
  have hL_allowed : ∀ x ∈ L, x.val ∈ ([0, 4, 5, 9, 28, 29, 52, 53] : List ℕ) := by
    intro x hx
    apply zmod72_allowed_leads ⟨x.val, ZMod.val_lt x⟩
    intro a ha hg
    have ha_lt : a < 72 := by
      rcases List.mem_cons.mp ha with rfl | ha <;> try omega
      rcases List.mem_cons.mp ha with rfl | ha <;> try omega
      rcases List.mem_cons.mp ha with rfl | ha <;> try omega
      rcases List.mem_cons.mp ha with rfl | ha <;> simp_all
    have hdiff_val : ((x.val + 72 - a) % 72) = (x - (a : ZMod 72)).val := by
      have hcast : ((x.val + 72 - a : ℕ) : ZMod 72) = x - (a : ZMod 72) := by
        have hle : a ≤ x.val + 72 := by omega
        rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val,
          show ((72 : ℕ) : ZMod 72) = 0 by decide, add_zero]
      have hv := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast] at hv
    rw [hdiff_val] at hg
    obtain ⟨r, hr_cop, hr_mul⟩ := zmod72_coprime_mul_gcd ⟨(x - (a : ZMod 72)).val, ZMod.val_lt _⟩ hg
    have hL_dvd : L.card ∣ 72 := Dvd.intro_left R1.card h1.card_mul
    have hcop_rL : Nat.Coprime r.1 L.card := hr_cop.coprime_dvd_right hL_dvd
    have ha_mem : (a : ZMod 72) ∈ L := hL a ha
    have hmul_zmod : (r.1 : ZMod 72) * (x - (a : ZMod 72)) =
        ((Nat.gcd (x - (a : ZMod 72)).val 72 : ℕ) : ZMod 72) := by
      have hc : ((r.1 * (x - (a : ZMod 72)).val : ℕ) : ZMod 72) =
          (((r.1 * (x - (a : ZMod 72)).val) % 72 : ℕ) : ZMod 72) := by
        apply ZMod.val_injective 72
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod]
      rw [hr_mul] at hc
      push_cast at hc
      simpa [ZMod.natCast_zmod_val] using hc
    have hR10 : (0 : ZMod 72) ∈ R1 := by simpa using hR1 0 (by simp)
    have hR12 : (2 : ZMod 72) ∈ R1 := by simpa using hR1 2 (by simp)
    have hR18 : (8 : ZMod 72) ∈ R1 := by simpa using hR1 8 (by simp)
    have hR20 : (0 : ZMod 72) ∈ R2 := by simpa using hR2 0 (by simp)
    have hR23 : (3 : ZMod 72) ∈ R2 := by simpa using hR2 3 (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with hg2 | hg3 | hg6 | hg8
    · rw [hg2] at hmul_zmod
      have h0 := collision_mul_right h1 hcop_rL hR12 hR10 hx ha_mem
        (by simpa [sub_zero] using hmul_zmod.symm)
      rw [sub_zero] at h0
      exact absurd h0 (by decide)
    · rw [hg3] at hmul_zmod
      have h0 := collision_mul_right h2 hcop_rL hR23 hR20 hx ha_mem
        (by simpa [sub_zero] using hmul_zmod.symm)
      rw [sub_zero] at h0
      exact absurd h0 (by decide)
    · rw [hg6] at hmul_zmod
      have h0 := collision_mul_right h1 hcop_rL hR18 hR12 hx ha_mem
        (by
          have h82 : (8 : ZMod 72) - (2 : ZMod 72) = (6 : ZMod 72) := by decide
          rw [h82]; exact hmul_zmod.symm)
      have h82 : (8 : ZMod 72) - (2 : ZMod 72) ≠ 0 := by decide
      exact h82 h0
    · rw [hg8] at hmul_zmod
      have h0 := collision_mul_right h1 hcop_rL hR18 hR10 hx ha_mem
        (by simpa [sub_zero] using hmul_zmod.symm)
      rw [sub_zero] at h0
      exact absurd h0 (by decide)
  have hL_le8 : L.card ≤ 8 := by
    let U : Finset (ZMod 72) := ([0, 4, 5, 9, 28, 29, 52, 53] : List ℕ).map Nat.cast |>.toFinset
    have hsub : L ⊆ U := by
      intro x hx
      have hv := hL_allowed x hx
      simp only [U, List.mem_toFinset, List.mem_map]
      exact ⟨x.val, hv, ZMod.natCast_zmod_val x⟩
    have hU : U.card ≤ 8 := by
      refine (List.toFinset_card_le _).trans ?_
      simp
    exact (Finset.card_le_card hsub).trans hU
  have hL_pos : 0 < L.card := h1.card_pos_right
  have hL_eq6 : L.card = 6 := by
    rcases h6L with ⟨m, hm⟩
    have : m = 1 := by omega
    omega
  let b28 : Bool := decide ((28 : ZMod 72) ∈ L)
  let b29 : Bool := decide ((29 : ZMod 72) ∈ L)
  let b52 : Bool := decide ((52 : ZMod 72) ∈ L)
  let b53 : Bool := decide ((53 : ZMod 72) ∈ L)
  let Llist := candList72 b28 b29 b52 b53
  have hL_iff : ∀ x : ZMod 72, x ∈ L ↔ x.val ∈ Llist := by
    intro x
    constructor
    · intro hx
      have hv := hL_allowed x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      have hcast : (x.val : ZMod 72) = x := ZMod.natCast_zmod_val x
      rcases hv with h0 | h4 | h5 | h9 | h28 | h29 | h52 | h53
      · simp [Llist, candList72, h0]
      · simp [Llist, candList72, h4]
      · simp [Llist, candList72, h5]
      · simp [Llist, candList72, h9]
      · have hx28 : ((28 : ℕ) : ZMod 72) ∈ L := by rw [← h28, hcast]; exact hx
        have hb : b28 = true := decide_eq_true (by simpa using hx28)
        simp [Llist, candList72, h28, hb]
      · have hx29 : ((29 : ℕ) : ZMod 72) ∈ L := by rw [← h29, hcast]; exact hx
        have hb : b29 = true := decide_eq_true (by simpa using hx29)
        simp [Llist, candList72, h29, hb]
      · have hx52 : ((52 : ℕ) : ZMod 72) ∈ L := by rw [← h52, hcast]; exact hx
        have hb : b52 = true := decide_eq_true (by simpa using hx52)
        simp [Llist, candList72, h52, hb]
      · have hx53 : ((53 : ℕ) : ZMod 72) ∈ L := by rw [← h53, hcast]; exact hx
        have hb : b53 = true := decide_eq_true (by simpa using hx53)
        simp [Llist, candList72, h53, hb]
    · intro hx
      have hcast : (x.val : ZMod 72) = x := ZMod.natCast_zmod_val x
      simp only [Llist, candList72, List.mem_append] at hx
      rcases hx with (((h | h) | h) | h) | h
      · rw [← hcast]; exact hL x.val h
      · have hb : b28 = true := by cases h28 : b28 <;> simp [h28] at h; rfl
        have hv : x.val = 28 := by cases h28 : b28 <;> simp [h28] at h; exact h
        rw [← hcast, hv]; exact of_decide_eq_true hb
      · have hb : b29 = true := by cases h29 : b29 <;> simp [h29] at h; rfl
        have hv : x.val = 29 := by cases h29 : b29 <;> simp [h29] at h; exact h
        rw [← hcast, hv]; exact of_decide_eq_true hb
      · have hb : b52 = true := by cases h52 : b52 <;> simp [h52] at h; rfl
        have hv : x.val = 52 := by cases h52 : b52 <;> simp [h52] at h; exact h
        rw [← hcast, hv]; exact of_decide_eq_true hb
      · have hb : b53 = true := by cases h53 : b53 <;> simp [h53] at h; rfl
        have hv : x.val = 53 := by cases h53 : b53 <;> simp [h53] at h; exact h
        rw [← hcast, hv]; exact of_decide_eq_true hb
  have hL_len6 : Llist.length = 6 := by
    have hfin : L = (Llist.map (fun a : ℕ => (a : ZMod 72))).toFinset := by
      ext x
      rw [hL_iff x, List.mem_toFinset, List.mem_map]
      constructor
      · intro hx
        exact ⟨x.val, hx, ZMod.natCast_zmod_val x⟩
      · rintro ⟨a, ha, rfl⟩
        rwa [ZMod.val_natCast_of_lt (candList72_lt b28 b29 b52 b53 a ha)]
    have hnodup_map : (Llist.map (fun a : ℕ => (a : ZMod 72))).Nodup := by
      refine (candList72_nodup b28 b29 b52 b53).map_on ?_
      intro a ha b hb heq
      have ha_lt := candList72_lt b28 b29 b52 b53 a ha
      have hb_lt := candList72_lt b28 b29 b52 b53 b hb
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hv
    have hcard_map : (Llist.map (fun a : ℕ => (a : ZMod 72))).length = L.card := by
      rw [hfin, List.toFinset_card_of_nodup hnodup_map]
    simpa [hL_eq6] using hcard_map
  obtain ⟨h, hhole⟩ := candList72_check b28 b29 b52 b53 hL_len6
  exact mandatoryHole_impossible h1 hR1 (candList72_lt b28 b29 b52 b53) hL_iff hhole

end Eliminate72

section MainTheorems

/-- **Theorem 7 (Lower Bound)**: Every `n`-CBC literally containing `xPairs v` (for any
`v : Order144.Variant`, corresponding to Cordero's `X₁, X₂, X₃, X₄`) satisfies `144 ≤ n`. -/
theorem theorem_7_lower (v : Order144.Variant) {n : ℕ} {T : List Bayonet.Cell}
    (hCBC : Bayonet.IsCBC n T) (hSub : ∀ p ∈ xPairs v, p ∈ T) :
    144 ≤ n := by
  have hn13 : 13 ≤ n := card_ge_13_of_embed hCBC hSub
  have hn : 0 < n := by omega
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨_, _, P, Q, h0P, h0Q, _, _, hCross⟩ := lemma_2_common_border hCBC
  obtain ⟨⟨TL, hTL_jc, sL, hTL_mem⟩,
    ⟨TR1, hTR1_jc, c1, sR1, hTR1_mem⟩,
    ⟨TR2, hTR2_jc, c2, hTR2_mem⟩⟩ := joinClosure_witnesses v hSub
  obtain ⟨hT1L, hR1_card, hL_card⟩ := hCross hTR1_jc hTL_jc c1 0
  obtain ⟨hT2L, hR2_card, _⟩ := hCross hTR2_jc hTL_jc c2 0
  let L0 := leftVisible Q TL 0
  let R10 := rightVisible P TR1 c1
  let R2 := rightVisible P TR2 c2
  let L := L0.image (· + (-sL))
  let R1 := R10.image (· + (-sR1))
  have hL_inj : Function.Injective (fun x : ZMod n => x + (-sL)) := fun x y h => add_right_cancel h
  have hR1_inj : Function.Injective (fun x : ZMod n => x + (-sR1)) := fun x y h => add_right_cancel h
  have hL_card' : L.card = Q.card := by
    rw [Finset.card_image_of_injective L0 hL_inj, hL_card]
  have hR1_card' : R1.card = P.card := by
    rw [Finset.card_image_of_injective R10 hR1_inj, hR1_card]
  have hCard : R1.card = R2.card := by rw [hR1_card', hR2_card]
  have htile1 : ZModTiling n R1 L := (hT1L.translate_left (-sR1)).translate_right (-sL)
  have htile2 : ZModTiling n R2 L := hT2L.translate_right (-sL)
  have hL_mem : ∀ a ∈ ([0, 4, 5, 9] : List ℕ), (a : ZMod n) ∈ L := by
    intro a ha
    refine Finset.mem_image.mpr ⟨sL + (a : ZMod n), ?_, by ring⟩
    exact mem_leftVisible.mpr ⟨0, hTL_mem a ha, by simpa using h0Q⟩
  have hR1_mem : ∀ b ∈ ([0, 2, 8, 10] : List ℕ), (b : ZMod n) ∈ R1 := by
    intro b hb
    refine Finset.mem_image.mpr ⟨sR1 + (b : ZMod n), ?_, by ring⟩
    exact mem_rightVisible.mpr ⟨c1, hTR1_mem b hb, by simpa using h0P⟩
  have hR2_mem : ∀ b ∈ ([0, 3, 6] : List ℕ), (b : ZMod n) ∈ R2 := by
    intro b hb
    exact mem_rightVisible.mpr ⟨c2, hTR2_mem b hb, by simpa using h0P⟩
  obtain ⟨_, h6L, h72n⟩ := tiling_divisibility hn13 hCard htile1 htile2 hL_mem hR1_mem hR2_mem
  rcases h72n with ⟨m, hm⟩
  have hm_ge1 : 1 ≤ m := by omega
  rcases Nat.eq_or_lt_of_le hm_ge1 with hm1 | hm2
  · have hn72 : n = 72 := by omega
    subst hn72
    exact absurd (tiling_elim_72 htile1 htile2 h6L hL_mem hR1_mem hR2_mem) id
  · omega

/-- Modular variant of `theorem_7_lower`: if `13 ≤ n` and `T` is an `n`-CBC containing
`(p.1 % n, p.2 % n)` for all `p ∈ xPairs v`, then `144 ≤ n`. -/
theorem theorem_7_lower_mod (v : Order144.Variant) {n : ℕ} {T : List Bayonet.Cell}
    (hCBC : Bayonet.IsCBC n T) (hn13 : 13 ≤ n)
    (hSub : ∀ p ∈ xPairs v, (p.1 % n, p.2 % n) ∈ T) :
    144 ≤ n := by
  refine theorem_7_lower v hCBC fun p hp => ?_
  have hb := xPairs_bounds v p hp
  have h1 : p.1 % n = p.1 := Nat.mod_eq_of_lt (by omega)
  have h2 : p.2 % n = p.2 := Nat.mod_eq_of_lt (by omega)
  simpa [h1, h2] using hSub p hp

/-- **Theorem 7 (`t:144`)**: For each of Cordero's four 13-word seeds `xPairs v`,
there exists a `144`-CBC `T` literally containing `xPairs v` whose short section through
length `12` has length `13` and equals `{bayonetWord false true p.1 p.2 | p ∈ xPairs v}`,
and `144` is the least order of any `n`-CBC literally containing `xPairs v`. -/
theorem theorem_7_144 (v : Order144.Variant) :
    (∃ T : List Bayonet.Cell,
      Bayonet.IsCBC 144 T ∧
      (∀ p ∈ xPairs v, p ∈ T) ∧
      (Bayonet.shortLiteral 144 T 12).length = 13 ∧
      (∀ w : Bayonet.Word,
        w ∈ Bayonet.shortLiteral 144 T 12 ↔
          w ∈ (xPairs v).map (fun p => bayonetWord false true p.1 p.2))) ∧
    (∀ (n : ℕ) (T : List Bayonet.Cell),
      Bayonet.IsCBC n T → (∀ p ∈ xPairs v, p ∈ T) → 144 ≤ n) :=
  ⟨theorem_7_upper v, fun _ _ hCBC hSub => theorem_7_lower v hCBC hSub⟩

/-- **Finite-Maximal-Code Corollary of Theorem 7**: Every finite maximal code `C` over a finite
alphabet `A` containing `{a^i b a^j | (i, j) ∈ xPairs v}` for distinct letters `a ≠ b` has
unique pure `a`-order `n ≥ 144`. -/
theorem theorem_7_max_code_order_ge_144
    {A : Type*} [Fintype A] {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {a b : A} (hab : a ≠ b) (v : Order144.Variant)
    (hSeed : ∀ p ∈ xPairs v, bayonetWord a b p.1 p.2 ∈ C) :
    ∃ n : ℕ, 144 ≤ n ∧
      List.replicate n a ∈ C ∧
      (∀ m : ℕ, 1 ≤ m → List.replicate m a ∈ C → m = n) := by
  obtain ⟨n, _, hn_mem, hn_uniq, T, hT, hmap, huniq⟩ := lemma_1_necessary hC hCfin hab
  have h13 : 13 ≤ n := by
    have hinj : ∀ p ∈ xPairs v, ∀ q ∈ xPairs v,
        (p.1 % n, p.2 % n) = (q.1 % n, q.2 % n) → p = q := by
      intro p hp q hq heq
      have hpT : (p.1 % n, p.2 % n) ∈ T := hmap p.1 p.2 (hSeed p hp)
      obtain ⟨u, _, hu_uniq⟩ := huniq _ hpT
      have h1 : p = u := hu_uniq p ⟨hSeed p hp, rfl, rfl⟩
      have h2 : q = u := hu_uniq q ⟨hSeed q hq,
        congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm⟩
      exact h1.trans h2.symm
    have hcard_le : (xPairs v).toFinset.card ≤ T.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun p => (p.1 % n, p.2 % n)) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, List.mem_toFinset] at hp ⊢
        exact hmap p.1 p.2 (hSeed p hp)
      · intro p hp q hq heq
        rw [Finset.mem_coe, List.mem_toFinset] at hp hq
        exact hinj p hp q hq heq
    rw [List.toFinset_card_of_nodup (xPairs_nodup v), xPairs_length v,
      List.toFinset_card_of_nodup (isCBC_nodup hT), isCBC_length hT] at hcard_le
    exact hcard_le
  have h144 : 144 ≤ n :=
    theorem_7_lower_mod v hT h13 (fun p hp => hmap p.1 p.2 (hSeed p hp))
  exact ⟨n, h144, hn_mem, hn_uniq⟩

/-- **Theorem 8 Entry Corollary (`X2`)**: Any binary finite maximal code `C` containing `X2`
has unique pure `a`-order `n ≥ 144`. -/
theorem X2_max_code_order_ge_144
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : {w | w ∈ X2} ⊆ C) :
    ∃ n : ℕ, 144 ≤ n ∧
      List.replicate n AB.a ∈ C ∧
      (∀ m : ℕ, 1 ≤ m → List.replicate m AB.a ∈ C → m = n) :=
  theorem_7_max_code_order_ge_144 hC hCfin (by decide : AB.a ≠ AB.b) .rowZero
    (fun p hp => hX2 (List.mem_map.mpr ⟨p, hp, rfl⟩))

end MainTheorems

#print axioms ShorAndStrongTriangle.theorem_7_upper
#print axioms ShorAndStrongTriangle.theorem_7_lower
#print axioms ShorAndStrongTriangle.theorem_7_144
#print axioms ShorAndStrongTriangle.theorem_7_max_code_order_ge_144
#print axioms ShorAndStrongTriangle.X2_max_code_order_ge_144

end ShorAndStrongTriangle
