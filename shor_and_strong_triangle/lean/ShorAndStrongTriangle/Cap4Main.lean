import ShorAndStrongTriangle.Cap4EliminationOrder3
import ShorAndStrongTriangle.Cap4EliminationSmall
import ShorAndStrongTriangle.Cap4EliminationBranchC

/-!
# Theorem 8 (`t:cap`): No Binary Finite Maximal Code Containing `X2` Has `b`-Cap ≤ 4

This module assembles the final proof of Theorem 8 (`t:cap`) from `shor_and_strong_triangle.tex`:
1. `theorem_8_cap4`: Over the canonical binary alphabet `AB = {a, b}`, any finite maximal code
   `C` containing the 13-word seed `X2` and satisfying `∀ w ∈ C, bCount w ≤ 4` leads to `False`.
2. `theorem_8_cap4_binary`: Polymorphic wrapper over any two-letter alphabet `{a, b}` (`a ≠ b`).
-/

set_option autoImplicit false
set_option Elab.async false

namespace ShorAndStrongTriangle

open WordCodeFoundations CodeSeriesFoundations ReutenauerFactorization

/-- **Theorem 8 (`t:cap`)**: No binary finite maximal code `C : Set (List AB)` containing `X2`
    has at most 4 occurrences of `b` in every codeword (at any `a`-order `n`). -/
theorem theorem_8_cap4
    {C : Set (List AB)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : ∀ w ∈ X2, w ∈ C) (hCap : ∀ w ∈ C, bCount w ≤ 4) :
    False := by
  obtain ⟨m, ⟨hm_ge1, hm_mem⟩, _⟩ := exists_unique_pure_power hC hCfin AB.b
  have hm_ne1 : m ≠ 1 := by
    intro h1
    subst h1
    exact b_not_mem_of_X2 (fun w hw => hX2 w hw) hC.isCode (by simpa using hm_mem)
  have hm_le4 : m ≤ 4 := by
    have h := hCap (List.replicate m AB.b) hm_mem
    rwa [bCount_replicate_b] at h
  have hm_cases : m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm_cases with rfl | rfl | rfl
  · obtain ⟨P, Q, hPp, hQp, hP0, hQ0, heq⟩ := reutenauer_factorization_fps hC hCfin
    obtain ⟨hd1, he1⟩ := one_le_bDeg_of_X2 hC hCfin (fun w hw => hX2 w hw) hPp hQp hP0 hQ0 heq
    have hsum_le := bDeg_sum_add_one_le hC hCfin hPp hQp hP0 hQ0 heq hCap
    have hsum_cases : bDeg P + bDeg Q = 2 ∨ bDeg P + bDeg Q = 3 := by omega
    rcases hsum_cases with hsum2 | hsum3
    · have hd : bDeg P = 1 := by omega
      have he : bDeg Q = 1 := by omega
      exact cap3_m2_impossible hC hCfin hX2 hCap hPp hQp hP0 hQ0 heq hd he
    · obtain ⟨_, hbr⟩ :=
        cap4_m2_branches_of_sum_eq_3 hC hCfin (fun w hw => hX2 w hw) hCap hm_mem hPp hQp hP0 hQ0
          heq hsum3
      rcases hbr with
          ⟨hd, he, hP0_eq, hQ0_eq, hP1_eq, hQ1_eq⟩
        | ⟨hd, he, hP0_eq, hQ0_eq, hP1_eq, hQ1_eq⟩
        | ⟨hd, he, hP0_eq, hQ0_eq, hP1_eq, hQ1_eq⟩
        | ⟨hd, he, hP0_eq, hQ0_eq, hP1_eq, hQ1_eq⟩
      · exact cap4_m2_branchA_impossible hC hCfin hX2 hCap hm_mem hPp hQp hP0 hQ0 heq
          hd he hP0_eq hQ0_eq hP1_eq hQ1_eq
      · exact cap4_m2_branchB_impossible hC hCfin hX2 hCap hm_mem hPp hQp hP0 hQ0 heq
          hd he hP0_eq hQ0_eq hP1_eq hQ1_eq
      · exact cap4_m2_branchC_impossible hC hCfin hX2 hCap hm_mem hPp hQp hP0 hQ0 heq
          hd he hP0_eq hQ0_eq hP1_eq hQ1_eq
      · exact cap4_m2_branchD_impossible hC hCfin hX2 hCap hm_mem hPp hQp hP0 hQ0 heq
          hd he hP0_eq hQ0_eq hP1_eq hQ1_eq
  · exact cap4_m3_impossible hC hCfin hX2 hCap hm_mem
  · exact cap4_m4_impossible hC hCfin hX2 hCap hm_mem

private theorem flatten_map_map {α β : Type*} (f : α → β) (ws : List (List α)) :
    (ws.map (List.map f)).flatten = ws.flatten.map f := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, ih]

private theorem isCode_preimage_map {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {D : Set (List β)} (hD : IsCode D) : IsCode ((List.map f) ⁻¹' D) := by
  refine ⟨fun x hx hnil => hD.ne_nil hx (by simp [hnil]), fun ws₁ ws₂ h₁ h₂ hflat => ?_⟩
  have hflat' : (ws₁.map (List.map f)).flatten = (ws₂.map (List.map f)).flatten := by
    rw [flatten_map_map, flatten_map_map, hflat]
  have hmap_eq := hD.unique
    (fun _ hx => by rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩; exact h₁ w hw)
    (fun _ hy => by rcases List.mem_map.mp hy with ⟨w, hw, rfl⟩; exact h₂ w hw)
    hflat'
  exact (List.map_injective_iff.mpr (List.map_injective_iff.mpr hf)) hmap_eq

/-- Polymorphic binary-alphabet wrapper for **Theorem 8 (`t:cap`)**: no finite maximal code `C`
    over a two-element alphabet `{a, b}` (`a ≠ b`) containing the `X2` seed over `(a, b)` has
    at most 4 occurrences of `b` in every codeword. -/
theorem theorem_8_cap4_binary
    {A : Type*} [DecidableEq A] {a b : A} (hab : a ≠ b) (hbin : ∀ x : A, x = a ∨ x = b)
    {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    (hX2 : ∀ ij ∈ X2Pairs, bayonetWord a b ij.1 ij.2 ∈ C)
    (hCap : ∀ w ∈ C, w.count b ≤ 4) :
    False := by
  let toAB : A → AB := fun x => if x = a then AB.a else AB.b
  let ofAB : AB → A | AB.a => a | AB.b => b
  have hto_of : ∀ c : AB, toAB (ofAB c) = c := by
    intro c; cases c <;> simp [toAB, ofAB, hab.symm]
  have hof_to : ∀ x : A, ofAB (toAB x) = x := fun x => by
    rcases hbin x with rfl | rfl <;> simp [toAB, ofAB, hab.symm]
  have hof_inj : Function.Injective ofAB := Function.LeftInverse.injective hto_of
  have hto_inj : Function.Injective toAB := Function.LeftInverse.injective hof_to
  let C' : Set (List AB) := (List.map ofAB) ⁻¹' C
  have hC'_max : IsMaximalCode C' := by
    refine ⟨isCode_preimage_map hof_inj hC.isCode, fun D hD hsub => ?_⟩
    let D' : Set (List A) := (List.map toAB) ⁻¹' D
    have hCD' : C ⊆ D' := fun w hw => hsub <| by
      change (w.map toAB).map ofAB ∈ C
      simpa [List.map_map, Function.comp_def, hof_to] using hw
    have hD'_eq : D' = C := hC.2 D' (isCode_preimage_map hto_inj hD) hCD'
    ext w
    refine ⟨fun hw => ?_, fun hw => hsub hw⟩
    have hwD' : w.map ofAB ∈ D' := by
      change (w.map ofAB).map toAB ∈ D
      simpa [List.map_map, Function.comp_def, hto_of] using hw
    rwa [hD'_eq] at hwD'
  have hC'_fin : C'.Finite := hCfin.preimage (List.map_injective_iff.mpr hof_inj).injOn
  have hX2' : ∀ w ∈ X2, w ∈ C' := by
    intro w hw
    simp only [X2, List.mem_map] at hw
    rcases hw with ⟨ij, hij, rfl⟩
    change (bayonetWord AB.a AB.b ij.1 ij.2).map ofAB ∈ C
    simpa [bayonetWord, List.map_replicate, ofAB] using hX2 ij hij
  have hCap' : ∀ w ∈ C', bCount w ≤ 4 := by
    intro w hw
    have hcnt : bCount w = (w.map ofAB).count b := by
      change w.count AB.b = (w.map ofAB).count (ofAB AB.b)
      exact (List.count_map_of_injective w ofAB hof_inj AB.b).symm
    rw [hcnt]
    exact hCap (w.map ofAB) hw
  exact theorem_8_cap4 hC'_max hC'_fin hX2' hCap'

end ShorAndStrongTriangle

#print axioms ShorAndStrongTriangle.theorem_8_cap4
#print axioms ShorAndStrongTriangle.theorem_8_cap4_binary
