module

public import BinaryTransfer

@[expose] public section

set_option autoImplicit false

namespace BinaryTransferPalomar

open BinaryTransfer.Foundation
open BinaryTransfer
open Computability

private def abEquivFin2 : AB ≃ Fin 2 where
  toFun
    | .a => 0
    | .b => 1
  invFun
    | ⟨0, _⟩ => .a
    | ⟨1, _⟩ => .b
  left_inv c := by cases c <;> rfl
  right_inv c := by
    rcases c with ⟨n, hn⟩
    match n, hn with
    | 0, _ => rfl
    | 1, _ => rfl

private def sigma4EquivFin4 : Sigma4 ≃ Fin 4 where
  toFun
    | .x => 0
    | .y => 1
    | .z => 2
    | .t => 3
  invFun
    | ⟨0, _⟩ => .x
    | ⟨1, _⟩ => .y
    | ⟨2, _⟩ => .z
    | ⟨3, _⟩ => .t
  left_inv c := by cases c <;> rfl
  right_inv c := by
    rcases c with ⟨n, hn⟩
    match n, hn with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl

private theorem map_symm_map {A B : Type*} (e : A ≃ B) (w : List A) :
    (w.map e).map e.symm = w := by
  simp [List.map_map]

private theorem map_map_symm {A B : Type*} (e : A ≃ B) (w : List B) :
    (w.map e.symm).map e = w := by
  simp [List.map_map]

private theorem flatten_map_listMap {A B : Type*} (f : A → B) (ws : List (List A)) :
    (ws.map (List.map f)).flatten = ws.flatten.map f := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

private theorem listMap_injective {A B : Type*} (e : A ≃ B) :
    Function.Injective (List.map e) := by
  intro u v h
  have := congrArg (List.map e.symm) h
  rw [map_symm_map, map_symm_map] at this
  exact this

private theorem mem_image_map_iff {A B : Type*} (e : A ≃ B) {M : Set (List A)} {w : List B} :
    w ∈ List.map e '' M ↔ w.map e.symm ∈ M := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa [map_symm_map] using hu
  · intro hw
    exact ⟨w.map e.symm, hw, map_map_symm e w⟩

private theorem extendHom_singleton_eq_map {A B : Type*} (f : A → B) (w : List A) :
    extendHom (fun a => [f a]) w = w.map f := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [extendHom_cons, ih]

private theorem isWordSubmonoid_image_iff {A B : Type*} (e : A ≃ B) {M : Set (List A)} :
    IsWordSubmonoid (List.map e '' M) ↔ IsWordSubmonoid M := by
  constructor
  · rintro ⟨hnil, happ⟩
    refine ⟨?_, fun u v hu hv => ?_⟩
    · exact (mem_image_map_iff e).mp hnil
    · have h := happ (u.map e) (v.map e) ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      rw [← List.map_append] at h
      have h' := (mem_image_map_iff e).mp h
      simpa [map_symm_map] using h'
  · rintro ⟨hnil, happ⟩
    refine ⟨⟨[], hnil, rfl⟩, ?_⟩
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u ++ v, happ u v hu hv, List.map_append⟩

private theorem wordMonoid_image_eq {A B : Type*} (e : A ≃ B) (X : Set (List A)) :
    WordMonoid (List.map e '' X) = List.map e '' WordMonoid X := by
  ext w
  constructor
  · rintro ⟨ws, hws, rfl⟩
    refine ⟨(ws.map (List.map e.symm)).flatten, ?_, ?_⟩
    · refine ⟨ws.map (List.map e.symm), ?_, rfl⟩
      intro y hy
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      exact (mem_image_map_iff e).mp (hws z hz)
    · rw [← flatten_map_listMap, List.map_map]
      congr 1
      have : (List.map e ∘ List.map e.symm) = id := by
        funext u; exact map_map_symm e u
      simp [this]
  · rintro ⟨u, ⟨ws, hws, rfl⟩, rfl⟩
    refine ⟨ws.map (List.map e), ?_, flatten_map_listMap e ws⟩
    intro y hy
    rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
    exact ⟨z, hws z hz, rfl⟩

private theorem indecomposable_image_iff {A B : Type*} (e : A ≃ B) {M : Set (List A)} {w : List B} :
    Indecomposable (List.map e '' M) w ↔ Indecomposable M (w.map e.symm) := by
  constructor
  · rintro ⟨hwM, hwne, hno⟩
    refine ⟨(mem_image_map_iff e).mp hwM, by simpa using hwne, ?_⟩
    intro u v hu hv hune hvne heq
    apply hno (u.map e) (v.map e) ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      (by simpa using hune) (by simpa using hvne)
    rw [← List.map_append, heq, map_map_symm]
  · rintro ⟨hwM, hwne, hno⟩
    refine ⟨(mem_image_map_iff e).mpr hwM, ?_, ?_⟩
    · intro hnil
      subst hnil
      exact hwne rfl
    · intro u v hu hv hune hvne heq
      apply hno (u.map e.symm) (v.map e.symm)
        ((mem_image_map_iff e).mp hu) ((mem_image_map_iff e).mp hv)
        (by simpa using hune) (by simpa using hvne)
      rw [← List.map_append, heq]

private theorem setOf_indecomposable_image {A B : Type*} (e : A ≃ B) (M : Set (List A)) :
    {w | Indecomposable (List.map e '' M) w} = List.map e '' {w | Indecomposable M w} := by
  ext w
  simp only [Set.mem_ofPred_eq, mem_image_map_iff, indecomposable_image_iff]

private theorem isCode_image_iff {A B : Type*} (e : A ≃ B) {X : Set (List A)} :
    IsCode (List.map e '' X) ↔ IsCode X := by
  constructor
  · rintro ⟨hne, huniq⟩
    refine ⟨fun x hx => ?_, fun ws₁ ws₂ h₁ h₂ hflat => ?_⟩
    · have h := hne (x.map e) ⟨x, hx, rfl⟩
      simpa using h
    · have heq := huniq (ws₁.map (List.map e)) (ws₂.map (List.map e))
        (by rintro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact ⟨x, h₁ x hx, rfl⟩)
        (by rintro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact ⟨x, h₂ x hx, rfl⟩)
        (by rw [flatten_map_listMap, flatten_map_listMap, hflat])
      exact List.map_injective_iff.mpr (listMap_injective e) heq
  · rintro ⟨hne, huniq⟩
    refine ⟨?_, fun ws₁ ws₂ h₁ h₂ hflat => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      simpa using hne x hx
    · have heq := huniq (ws₁.map (List.map e.symm)) (ws₂.map (List.map e.symm))
        (by
          rintro y hy
          rcases List.mem_map.mp hy with ⟨w, hw, rfl⟩
          exact (mem_image_map_iff e).mp (h₁ w hw))
        (by
          rintro y hy
          rcases List.mem_map.mp hy with ⟨w, hw, rfl⟩
          exact (mem_image_map_iff e).mp (h₂ w hw))
        (by rw [flatten_map_listMap, flatten_map_listMap, hflat])
      exact List.map_injective_iff.mpr (listMap_injective e.symm) heq

private theorem isFreeSubmonoid_image_iff {A B : Type*} (e : A ≃ B) {M : Set (List A)} :
    IsFreeSubmonoid (List.map e '' M) ↔ IsFreeSubmonoid M := by
  unfold IsFreeSubmonoid
  rw [isWordSubmonoid_image_iff, setOf_indecomposable_image, isCode_image_iff]

private theorem isFinitelyGenerated_image_iff {A B : Type*} (e : A ≃ B) {M : Set (List A)} :
    IsFinitelyGenerated (List.map e '' M) ↔ IsFinitelyGenerated M := by
  classical
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨S.image (List.map e.symm), ?_⟩
    have hset : ((S.image (List.map e.symm) : Finset (List A)) : Set (List A)) =
        List.map e.symm '' (S : Set (List B)) := by
      simp
    rw [hset, wordMonoid_image_eq e.symm, hS]
    ext u
    simp only [mem_image_map_iff, Equiv.symm_symm, map_symm_map]
  · rintro ⟨S, hS⟩
    refine ⟨S.image (List.map e), ?_⟩
    have hset : ((S.image (List.map e) : Finset (List B)) : Set (List B)) =
        List.map e '' (S : Set (List A)) := by
      simp
    rw [hset, wordMonoid_image_eq e, hS]

private theorem isRegular_image_iff {A B : Type*} (e : A ≃ B) {M : Set (List A)} :
    Language.IsRegular (List.map e '' M) ↔ Language.IsRegular M := by
  constructor
  · intro h
    have heq : M = extendHom (fun a => [e a]) ⁻¹' (List.map e '' M) := by
      ext w
      rw [Set.mem_preimage, extendHom_singleton_eq_map, mem_image_map_iff, map_symm_map]
    rw [heq]
    exact isRegular_preimage_hom (fun a => [e a]) h
  · intro h
    have heq : List.map e '' M = extendHom (fun b => [e.symm b]) ⁻¹' M := by
      ext w
      rw [Set.mem_preimage, extendHom_singleton_eq_map, mem_image_map_iff]
    rw [heq]
    exact isRegular_preimage_hom (fun b => [e.symm b]) h

private theorem orderedFactorization_image_iff {A B : Type*} (e : A ≃ B) {n : ℕ}
    {M : Fin n → Set (List A)} :
    OrderedFactorization (fun i => List.map e '' M i) ↔ OrderedFactorization M := by
  constructor
  · rintro ⟨hsub, huniq⟩
    refine ⟨fun i => (isWordSubmonoid_image_iff e).mp (hsub i), fun w => ?_⟩
    obtain ⟨t, ⟨htM, htflat⟩, htuniq⟩ := huniq (w.map e)
    refine ⟨fun i => (t i).map e.symm, ⟨fun i => (mem_image_map_iff e).mp (htM i), ?_⟩, ?_⟩
    · have h1 : (List.ofFn (fun i => (t i).map e.symm)).flatten =
          ((List.ofFn t).map (List.map e.symm)).flatten := by
        rw [List.map_ofFn]; rfl
      rw [h1, flatten_map_listMap, htflat, map_symm_map]
    · rintro t' ⟨ht'M, ht'flat⟩
      have hteq := htuniq (fun i => (t' i).map e) ⟨fun i => ⟨t' i, ht'M i, rfl⟩, ?_⟩
      · funext i
        have := congrArg (List.map e.symm) (congrFun hteq i)
        simpa [map_symm_map] using this
      · have h1 : (List.ofFn (fun i => (t' i).map e)).flatten =
            ((List.ofFn t').map (List.map e)).flatten := by
          rw [List.map_ofFn]; rfl
        rw [h1, flatten_map_listMap, ht'flat]
  · rintro ⟨hsub, huniq⟩
    refine ⟨fun i => (isWordSubmonoid_image_iff e).mpr (hsub i), fun w => ?_⟩
    obtain ⟨t, ⟨htM, htflat⟩, htuniq⟩ := huniq (w.map e.symm)
    refine ⟨fun i => (t i).map e, ⟨fun i => ⟨t i, htM i, rfl⟩, ?_⟩, ?_⟩
    · have h1 : (List.ofFn (fun i => (t i).map e)).flatten =
          ((List.ofFn t).map (List.map e)).flatten := by
        rw [List.map_ofFn]; rfl
      rw [h1, flatten_map_listMap, htflat, map_map_symm]
    · rintro t' ⟨ht'M, ht'flat⟩
      have hteq := htuniq (fun i => (t' i).map e.symm)
        ⟨fun i => (mem_image_map_iff e).mp (ht'M i), ?_⟩
      · funext i
        have := congrArg (List.map e) (congrFun hteq i)
        simpa [map_map_symm] using this
      · have h1 : (List.ofFn (fun i => (t' i).map e.symm)).flatten =
            ((List.ofFn t').map (List.map e.symm)).flatten := by
          rw [List.map_ofFn]; rfl
        rw [h1, flatten_map_listMap, ht'flat]

private theorem prefix_map_iff {A B : Type*} (e : A ≃ B) {u v : List A} :
    u.map e <+: v.map e ↔ u <+: v := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.map e.symm, ?_⟩
    have := congrArg (List.map e.symm) hs
    simpa [List.map_append, map_symm_map] using this
  · rintro ⟨s, rfl⟩
    exact ⟨s.map e, List.map_append.symm⟩

private theorem suffix_map_iff {A B : Type*} (e : A ≃ B) {u v : List A} :
    u.map e <:+ v.map e ↔ u <:+ v := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p.map e.symm, ?_⟩
    have := congrArg (List.map e.symm) hp
    simpa [List.map_append, map_symm_map] using this
  · rintro ⟨p, rfl⟩
    exact ⟨p.map e, List.map_append.symm⟩

private theorem sigma4_L4_image :
    List.map sigma4EquivFin4 '' Sigma4.L4 =
      {w : List (Fin 4) |
        (¬([2, 3] <+: w) ∧ ([1] <+: w → [1, 2, 3] <+: w)) ∧
        (¬([0, 1] <:+ w) ∧ ([2] <:+ w → [0, 1, 2] <:+ w))} := by
  ext w
  rw [mem_image_map_iff]
  have hw : w = (w.map sigma4EquivFin4.symm).map sigma4EquivFin4 :=
    (map_map_symm sigma4EquivFin4 w).symm
  conv_rhs => rw [hw]
  change (Sigma4.LeftTest4 (w.map sigma4EquivFin4.symm) ∧
      Sigma4.RightTest4 (w.map sigma4EquivFin4.symm)) ↔ _
  unfold Sigma4.LeftTest4 Sigma4.RightTest4
  have hyzt : ([1, 2, 3] : List (Fin 4)) = [Sigma4.y, Sigma4.z, Sigma4.t].map sigma4EquivFin4 := rfl
  have hxyz : ([0, 1, 2] : List (Fin 4)) = [Sigma4.x, Sigma4.y, Sigma4.z].map sigma4EquivFin4 := rfl
  have hzt : ([2, 3] : List (Fin 4)) = [Sigma4.z, Sigma4.t].map sigma4EquivFin4 := rfl
  have hxy : ([0, 1] : List (Fin 4)) = [Sigma4.x, Sigma4.y].map sigma4EquivFin4 := rfl
  have hy : ([1] : List (Fin 4)) = [Sigma4.y].map sigma4EquivFin4 := rfl
  have hz : ([2] : List (Fin 4)) = [Sigma4.z].map sigma4EquivFin4 := rfl
  simp only [Set.mem_ofPred_eq]
  rw [hyzt, hxyz, hzt, hxy, hy, hz]
  simp only [prefix_map_iff sigma4EquivFin4, suffix_map_iff sigma4EquivFin4]

private theorem sigma4_factor4_image :
    (fun i : Fin 5 => List.map sigma4EquivFin4 '' Sigma4.factor4 i) =
      ![WordMonoid {[2, 3]}, WordMonoid {[1]},
        {w : List (Fin 4) |
          (¬([2, 3] <+: w) ∧ ([1] <+: w → [1, 2, 3] <+: w)) ∧
          (¬([0, 1] <:+ w) ∧ ([2] <:+ w → [0, 1, 2] <:+ w))},
        WordMonoid {[2]}, WordMonoid {[0, 1]}] := by
  funext i
  fin_cases i
  · change List.map sigma4EquivFin4 '' WordMonoid {[Sigma4.z, Sigma4.t]} = WordMonoid {[2, 3]}
    rw [← wordMonoid_image_eq, Set.image_singleton]; rfl
  · change List.map sigma4EquivFin4 '' WordMonoid {[Sigma4.y]} = WordMonoid {[1]}
    rw [← wordMonoid_image_eq, Set.image_singleton]; rfl
  · exact sigma4_L4_image
  · change List.map sigma4EquivFin4 '' WordMonoid {[Sigma4.z]} = WordMonoid {[2]}
    rw [← wordMonoid_image_eq, Set.image_singleton]; rfl
  · change List.map sigma4EquivFin4 '' WordMonoid {[Sigma4.x, Sigma4.y]} = WordMonoid {[0, 1]}
    rw [← wordMonoid_image_eq, Set.image_singleton]; rfl

private theorem pi_flatten_dBlock (rs : List ℕ) :
    AB.pi (rs.map AB.dBlock).flatten = rs.map AB.typeOfRun := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, AB.pi_dBlock_append, ih]

private theorem ab_K3_image :
    List.map abEquivFin2 '' AB.K3 =
      {w : List (Fin 2) | ∃ rs : List ℕ,
        (rs.map (fun j => List.replicate j (0 : Fin 2) ++ [1])).flatten = w ∧
        rs.map (fun j => match j with | 0 => (1 : Fin 4) | 1 => 2 | 2 => 3 | _ + 3 => 0) ∈
          {v : List (Fin 4) |
            (¬([2, 3] <+: v) ∧ ([1] <+: v → [1, 2, 3] <+: v)) ∧
            (¬([0, 1] <:+ v) ∧ ([2] <:+ v → [0, 1, 2] <:+ v))}} := by
  have htype : (fun j => match j with | 0 => (1 : Fin 4) | 1 => 2 | 2 => 3 | _ + 3 => 0) =
      sigma4EquivFin4 ∘ AB.typeOfRun := by
    funext j
    rcases j with _ | _ | _ | j <;> rfl
  have hdblock : (fun j => List.replicate j (0 : Fin 2) ++ [1]) =
      List.map abEquivFin2 ∘ AB.dBlock := by
    funext j
    simp [Function.comp, AB.dBlock, abEquivFin2]
  ext w
  simp only [Set.mem_ofPred_eq, ← sigma4_L4_image, htype, hdblock]
  constructor
  · rintro ⟨u, ⟨⟨ws, hws, rfl⟩, hpi⟩, rfl⟩
    let rs : List ℕ := ws.map (fun d => d.length - 1)
    have hws_eq : rs.map AB.dBlock = ws := by
      dsimp [rs]
      rw [List.map_map]
      clear hpi
      induction ws with
      | nil => rfl
      | cons d ds ih =>
        obtain ⟨j, rfl⟩ := hws d (by simp)
        simp only [List.map_cons, Function.comp_apply, AB.dBlock, List.length_append,
          List.length_replicate, List.length_cons, List.length_nil, Nat.add_sub_cancel]
        congr 1
        exact ih (fun x hx => hws x (by simp [hx]))
    refine ⟨rs, ?_, ?_⟩
    · rw [← List.map_map (f := AB.dBlock) (g := List.map abEquivFin2), hws_eq, flatten_map_listMap]
    · rw [← List.map_map (f := AB.typeOfRun) (g := sigma4EquivFin4), ← pi_flatten_dBlock, hws_eq]
      exact ⟨AB.pi ws.flatten, hpi, rfl⟩
  · rintro ⟨rs, rfl, hmem⟩
    refine ⟨(rs.map AB.dBlock).flatten, ⟨?_, ?_⟩, ?_⟩
    · exact ⟨rs.map AB.dBlock, by
        intro d hd
        rcases List.mem_map.mp hd with ⟨j, _, rfl⟩
        exact ⟨j, rfl⟩, rfl⟩
    · rw [pi_flatten_dBlock]
      rw [← List.map_map (f := AB.typeOfRun) (g := sigma4EquivFin4)] at hmem
      have h := (mem_image_map_iff sigma4EquivFin4).mp hmem
      rw [map_symm_map] at h
      exact h
    · rw [← flatten_map_listMap, List.map_map]

private theorem ab_factor2_image :
    (fun i : Fin 5 => List.map abEquivFin2 '' AB.factor2 i) =
      ![WordMonoid {[0, 1, 0, 0, 1]},
        WordMonoid {[1]},
        {w : List (Fin 2) | ∃ rs : List ℕ,
          (rs.map (fun j => List.replicate j (0 : Fin 2) ++ [1])).flatten = w ∧
          rs.map (fun j => match j with | 0 => (1 : Fin 4) | 1 => 2 | 2 => 3 | _ + 3 => 0) ∈
            {v : List (Fin 4) |
              (¬([2, 3] <+: v) ∧ ([1] <+: v → [1, 2, 3] <+: v)) ∧
              (¬([0, 1] <:+ v) ∧ ([2] <:+ v → [0, 1, 2] <:+ v))}},
        WordMonoid {[0, 1]},
        WordMonoid {[0], [0, 0, 0, 1, 1]}] := by
  funext i
  fin_cases i
  · change List.map abEquivFin2 '' WordMonoid {[AB.a, AB.b, AB.a, AB.a, AB.b]} =
      WordMonoid {[0, 1, 0, 0, 1]}
    rw [← wordMonoid_image_eq, Set.image_singleton]; rfl
  · change List.map abEquivFin2 '' WordMonoid {[AB.b]} = WordMonoid {[1]}
    rw [← wordMonoid_image_eq, Set.image_singleton]; rfl
  · exact ab_K3_image
  · change List.map abEquivFin2 '' WordMonoid {[AB.a, AB.b]} = WordMonoid {[0, 1]}
    rw [← wordMonoid_image_eq, Set.image_singleton]; rfl
  · change List.map abEquivFin2 '' WordMonoid {[AB.a], [AB.a, AB.a, AB.a, AB.b, AB.b]} =
      WordMonoid {[0], [0, 0, 0, 1, 1]}
    rw [← wordMonoid_image_eq]
    congr 1
    ext w
    simp [abEquivFin2]

/-- **Section 1 (Stability criterion, eq. 1)**: a word submonoid `M ⊆ A*` is free
if and only if it satisfies `p, pu, uq, q ∈ M → u ∈ M`. -/
theorem section_1_stability_criterion {A : Type*} {M : Set (List A)}
    (hM : IsWordSubmonoid M) :
    IsFreeSubmonoid M ↔ IsStable M :=
  BinaryTransfer.isFreeSubmonoid_iff_stable hM

/-- **Theorem 1 (Binary transfer, Section 2)**: Let `A` be a finite alphabet containing
`x : A`, and let `A* = M₀ ⋯ Mₙ₋₁` be an ordered factorization with `n ≥ 1` such that
every nonempty word in `M (n - 1)` begins with `x`. Then there exist an ordered
factorization `{0, 1}* = N₀ ⋯ Nₙ₋₁` over `Fin 2` and an injective monoid morphism
`e : List A → List (Fin 2)` such that for every `i : Fin n`:
- `e ⁻¹' (N i) = M i`,
- `IsFreeSubmonoid (N i) ↔ IsFreeSubmonoid (M i)`,
- `Language.IsRegular (N i) ↔ Language.IsRegular (M i)`. -/
theorem theorem_1_binary_transfer {A : Type*} [Fintype A] (x : A)
    {n : ℕ} (hn : 1 ≤ n) {M : Fin n → Set (List A)} (hM : OrderedFactorization M)
    (hx_init : ∀ w ∈ M ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, w ≠ [] → ∃ t : List A, w = x :: t) :
    ∃ (N : Fin n → Set (List (Fin 2))) (e : List A → List (Fin 2)),
      e [] = [] ∧
      (∀ u v, e (u ++ v) = e u ++ e v) ∧
      Function.Injective e ∧
      OrderedFactorization N ∧
      (∀ i : Fin n, e ⁻¹' (N i) = M i) ∧
      (∀ i : Fin n, IsFreeSubmonoid (N i) ↔ IsFreeSubmonoid (M i)) ∧
      (∀ i : Fin n, Language.IsRegular (N i) ↔ Language.IsRegular (M i)) := by
  obtain ⟨N₀, e₀, he₀_nil, he₀_app, he₀_inj, hN₀, hpre₀, hfree₀, hreg₀⟩ :=
    BinaryTransfer.theorem_1_binary_transfer x hn hM hx_init
  refine ⟨fun i => List.map abEquivFin2 '' N₀ i, fun w => (e₀ w).map abEquivFin2,
    by simp [he₀_nil],
    fun u v => by simp [he₀_app],
    (listMap_injective abEquivFin2).comp he₀_inj,
    (orderedFactorization_image_iff abEquivFin2).mpr hN₀,
    fun i => ?_,
    fun i => (isFreeSubmonoid_image_iff abEquivFin2).trans (hfree₀ i),
    fun i => (isRegular_image_iff abEquivFin2).trans (hreg₀ i)⟩
  ext w
  simp only [Set.mem_preimage, mem_image_map_iff, map_symm_map]
  change w ∈ e₀ ⁻¹' N₀ i ↔ w ∈ M i
  rw [hpre₀ i]

/-- **Section 3 (Four-letter ordered factorization, eq. 2)**: Over `Fin 4`
(`0 = x, 1 = y, 2 = z, 3 = t`), `Σ* = (zt)* y* L z* (xy)*` is an ordered factorization
into five regular submonoids whose four outer factors are free and whose middle factor `L`
is nonfree, has infinitely many indecomposables, and is not finitely generated. -/
theorem section_3_four_letter_factorization :
    let x : Fin 4 := 0
    let y : Fin 4 := 1
    let z : Fin 4 := 2
    let t : Fin 4 := 3
    let L : Set (List (Fin 4)) :=
      {w | (¬([z, t] <+: w) ∧ ([y] <+: w → [y, z, t] <+: w)) ∧
           (¬([x, y] <:+ w) ∧ ([z] <:+ w → [x, y, z] <:+ w))}
    let M : Fin 5 → Set (List (Fin 4)) :=
      ![WordMonoid {[z, t]}, WordMonoid {[y]}, L, WordMonoid {[z]}, WordMonoid {[x, y]}]
    OrderedFactorization M ∧
    (∀ i : Fin 5, Language.IsRegular (M i)) ∧
    IsFreeSubmonoid (M 0) ∧
    IsFreeSubmonoid (M 1) ∧
    ¬ IsFreeSubmonoid (M 2) ∧
    ({w | Indecomposable (M 2) w}).Infinite ∧
    ¬ IsFinitelyGenerated (M 2) ∧
    IsFreeSubmonoid (M 3) ∧
    IsFreeSubmonoid (M 4) := by
  intro x y z t L M
  have hM : M = fun i : Fin 5 => List.map sigma4EquivFin4 '' Sigma4.factor4 i :=
    sigma4_factor4_image.symm
  have hMi : ∀ i : Fin 5, M i = List.map sigma4EquivFin4 '' Sigma4.factor4 i :=
    fun i => congrFun hM i
  refine ⟨hM ▸ (orderedFactorization_image_iff sigma4EquivFin4).mpr Sigma4.orderedFactorization_fourLetter,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [show (M i : Language (Fin 4)) = (List.map sigma4EquivFin4 '' Sigma4.factor4 i : Set (List (Fin 4))) from hMi i]
    rw [isRegular_image_iff]
    fin_cases i
    · exact isRegular_wordMonoid (isRegular_singleton [Sigma4.z, Sigma4.t])
    · exact isRegular_wordMonoid (isRegular_singleton [Sigma4.y])
    · exact Sigma4.L4_isRegular
    · exact isRegular_wordMonoid (isRegular_singleton [Sigma4.z])
    · exact isRegular_wordMonoid (isRegular_singleton [Sigma4.x, Sigma4.y])
  · rw [hMi 0]; exact (isFreeSubmonoid_image_iff sigma4EquivFin4).mpr (isFreeSubmonoid_singleton (by simp))
  · rw [hMi 1]; exact (isFreeSubmonoid_image_iff sigma4EquivFin4).mpr (isFreeSubmonoid_singleton (by simp))
  · rw [hMi 2, isFreeSubmonoid_image_iff]
    exact Sigma4.L4_not_isFreeSubmonoid
  · rw [hMi 2, setOf_indecomposable_image]
    exact Sigma4.L4_infinite_indecomposables.image
      (fun u _ v _ h => listMap_injective sigma4EquivFin4 h)
  · rw [hMi 2, isFinitelyGenerated_image_iff]
    exact Sigma4.L4_not_isFinitelyGenerated
  · rw [hMi 3]; exact (isFreeSubmonoid_image_iff sigma4EquivFin4).mpr (isFreeSubmonoid_singleton (by simp))
  · rw [hMi 4]; exact (isFreeSubmonoid_image_iff sigma4EquivFin4).mpr (isFreeSubmonoid_singleton (by simp))

/-- **Section 3 (Explicit binary instance)**: Over `Fin 2` (`0 = a, 1 = b`), the displayed
product `{a, b}* = (abaab)* b* π⁻¹(L) (ab)* {a, a³b²}*` is an ordered factorization into
five regular submonoids whose four outer factors are free and whose middle factor is
nonfree, has infinitely many indecomposables, is not finitely generated, and fails every
finite overlap condition `C(p, q)`. -/
theorem section_3_explicit_binary_instance :
    let a : Fin 2 := 0
    let b : Fin 2 := 1
    let x : Fin 4 := 0
    let y : Fin 4 := 1
    let z : Fin 4 := 2
    let t : Fin 4 := 3
    let L : Set (List (Fin 4)) :=
      {w | (¬([z, t] <+: w) ∧ ([y] <+: w → [y, z, t] <+: w)) ∧
           (¬([x, y] <:+ w) ∧ ([z] <:+ w → [x, y, z] <:+ w))}
    let typeOfRun : ℕ → Fin 4 := fun j =>
      match j with
      | 0 => y
      | 1 => z
      | 2 => t
      | _ + 3 => x
    let K3 : Set (List (Fin 2)) :=
      {w | ∃ rs : List ℕ,
        (rs.map (fun j => List.replicate j a ++ [b])).flatten = w ∧
        rs.map typeOfRun ∈ L}
    let N : Fin 5 → Set (List (Fin 2)) :=
      ![WordMonoid {[a, b, a, a, b]},
        WordMonoid {[b]},
        K3,
        WordMonoid {[a, b]},
        WordMonoid {[a], [a, a, a, b, b]}]
    OrderedFactorization N ∧
    (∀ i : Fin 5, Language.IsRegular (N i)) ∧
    IsFreeSubmonoid (N 0) ∧
    IsFreeSubmonoid (N 1) ∧
    ¬ IsFreeSubmonoid (N 2) ∧
    ({w | Indecomposable (N 2) w}).Infinite ∧
    ¬ IsFinitelyGenerated (N 2) ∧
    IsFreeSubmonoid (N 3) ∧
    IsFreeSubmonoid (N 4) ∧
    (∀ p q : ℕ, ¬ OverlapCond (N 2) p q) := by
  intro a b x y z t L typeOfRun K3 N
  have hN : N = fun i : Fin 5 => List.map abEquivFin2 '' AB.factor2 i :=
    ab_factor2_image.symm
  have hNi : ∀ i : Fin 5, N i = List.map abEquivFin2 '' AB.factor2 i :=
    fun i => congrFun hN i
  have hord : OrderedFactorization N :=
    hN ▸ (orderedFactorization_image_iff abEquivFin2).mpr AB.orderedFactorization_binary
  have hnfree2 : ¬ IsFreeSubmonoid (N 2) := by
    rw [hNi 2, isFreeSubmonoid_image_iff]
    exact AB.K3_not_isFreeSubmonoid
  refine ⟨hord, ?_, ?_, ?_, hnfree2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [show (N i : Language (Fin 2)) = (List.map abEquivFin2 '' AB.factor2 i : Set (List (Fin 2))) from hNi i]
    rw [isRegular_image_iff]
    fin_cases i
    · exact AB.K1_isRegular
    · exact AB.K2_isRegular
    · exact AB.K3_isRegular
    · exact AB.K4_isRegular
    · exact AB.K5_isRegular
  · rw [hNi 0]; exact (isFreeSubmonoid_image_iff abEquivFin2).mpr AB.K1_isFree
  · rw [hNi 1]; exact (isFreeSubmonoid_image_iff abEquivFin2).mpr AB.K2_isFree
  · rw [hNi 2, setOf_indecomposable_image]
    exact AB.K3_infinite_indecomposables.image
      (fun u _ v _ h => listMap_injective abEquivFin2 h)
  · rw [hNi 2, isFinitelyGenerated_image_iff]
    exact not_isFinitelyGenerated_of_infinite_indecomposables
      (AB.orderedFactorization_binary.isWordSubmonoid 2) AB.K3_infinite_indecomposables
  · rw [hNi 3]; exact (isFreeSubmonoid_image_iff abEquivFin2).mpr AB.K4_isFree
  · rw [hNi 4]; exact (isFreeSubmonoid_image_iff abEquivFin2).mpr AB.K5_isFree
  · intro p q hC
    exact hnfree2 ((BinaryTransfer.theorem_2_five_factor_overlap_equiv hord).2.mpr ⟨p, q, hC⟩)

/-- **Section 3 (Binary instance from Theorem 1)**: Instantiating Theorem 1 on the
four-letter factorization produces a regular binary five-factor ordered factorization
with an injective pullback morphism, free outer factors, and a nonfree, infinitely
generated middle factor failing every finite overlap condition. -/
theorem section_3_binary_instance_from_transfer :
    let x : Fin 4 := 0
    let y : Fin 4 := 1
    let z : Fin 4 := 2
    let t : Fin 4 := 3
    let L : Set (List (Fin 4)) :=
      {w | (¬([z, t] <+: w) ∧ ([y] <+: w → [y, z, t] <+: w)) ∧
           (¬([x, y] <:+ w) ∧ ([z] <:+ w → [x, y, z] <:+ w))}
    let M : Fin 5 → Set (List (Fin 4)) :=
      ![WordMonoid {[z, t]}, WordMonoid {[y]}, L, WordMonoid {[z]}, WordMonoid {[x, y]}]
    ∃ (N : Fin 5 → Set (List (Fin 2))) (e : List (Fin 4) → List (Fin 2)),
      e [] = [] ∧
      (∀ u v, e (u ++ v) = e u ++ e v) ∧
      Function.Injective e ∧
      OrderedFactorization N ∧
      (∀ i : Fin 5, Language.IsRegular (N i)) ∧
      (∀ i : Fin 5, e ⁻¹' (N i) = M i) ∧
      IsFreeSubmonoid (N 0) ∧
      IsFreeSubmonoid (N 1) ∧
      ¬ IsFreeSubmonoid (N 2) ∧
      ¬ IsFinitelyGenerated (N 2) ∧
      IsFreeSubmonoid (N 3) ∧
      IsFreeSubmonoid (N 4) ∧
      (∀ p q : ℕ, ¬ OverlapCond (N 2) p q) := by
  intro x y z t L M
  have hM : M = fun i : Fin 5 => List.map sigma4EquivFin4 '' Sigma4.factor4 i :=
    sigma4_factor4_image.symm
  obtain ⟨N₀, e₀, he₀_nil, he₀_app, he₀_inj, hN₀, hreg₀, hpre₀,
    h0, h1, h2, hnfg2, h3, h4, _⟩ := BinaryTransfer.binary_instance_summary
  let N : Fin 5 → Set (List (Fin 2)) := fun i => List.map abEquivFin2 '' N₀ i
  let e : List (Fin 4) → List (Fin 2) := fun w => (e₀ (w.map sigma4EquivFin4.symm)).map abEquivFin2
  have hord : OrderedFactorization N := (orderedFactorization_image_iff abEquivFin2).mpr hN₀
  have h2' : ¬ IsFreeSubmonoid (N 2) := by
    rw [isFreeSubmonoid_image_iff]; exact h2
  refine ⟨N, e,
    by simp [e, he₀_nil],
    fun u v => by simp [e, he₀_app],
    ((listMap_injective abEquivFin2).comp he₀_inj).comp (listMap_injective sigma4EquivFin4.symm),
    hord,
    fun i => (isRegular_image_iff abEquivFin2).mpr (hreg₀ i),
    fun i => ?_,
    (isFreeSubmonoid_image_iff abEquivFin2).mpr h0,
    (isFreeSubmonoid_image_iff abEquivFin2).mpr h1,
    h2',
    by rw [isFinitelyGenerated_image_iff]; exact hnfg2,
    (isFreeSubmonoid_image_iff abEquivFin2).mpr h3,
    (isFreeSubmonoid_image_iff abEquivFin2).mpr h4,
    fun p q hC => h2' ((BinaryTransfer.theorem_2_five_factor_overlap_equiv hord).2.mpr ⟨p, q, hC⟩)⟩
  rw [congrFun hM i]
  ext w
  simp only [Set.mem_preimage, N, e, mem_image_map_iff, map_symm_map]
  change w.map sigma4EquivFin4.symm ∈ e₀ ⁻¹' N₀ i ↔ w.map sigma4EquivFin4.symm ∈ Sigma4.factor4 i
  rw [hpre₀ i]

/-- **Section 3 (Unary alphabet minimality)**: Over any empty or unary alphabet
(`Subsingleton A`), an ordered factorization has at most one nontrivial factor,
any nontrivial factor equals the entire free monoid `Set.univ`, and every factor
is free. -/
theorem section_3_unary_alphabet_minimality {A : Type*} [Subsingleton A]
    {n : ℕ} {M : Fin n → Set (List A)} (hM : OrderedFactorization M) :
    (∀ i j : Fin n, NontrivialSubmonoid (M i) → NontrivialSubmonoid (M j) → i = j) ∧
    (∀ i : Fin n, NontrivialSubmonoid (M i) → M i = Set.univ) ∧
    (∀ i : Fin n, IsFreeSubmonoid (M i)) :=
  let h := BinaryTransfer.Foundation.orderedFactorization_all_free_of_subsingleton hM
  ⟨h.1, fun _ hi => BinaryTransfer.Foundation.orderedFactorization_nontrivial_eq_univ_of_subsingleton hM hi, h.2⟩

/-- **Theorem 2 (Five-factor overlap bound, Section 4)**: For any ordered factorization
`A* = M₀ M₁ M₂ M₃ M₄` over any alphabet `A`, freeness of the middle factor `M₂` is
equivalent to `C(4, 4)` and to `∃ p q, C(p, q)`. -/
theorem theorem_2_five_factor_overlap_equiv {A : Type*} {M : Fin 5 → Set (List A)}
    (hM : OrderedFactorization M) :
    (IsFreeSubmonoid (M 2) ↔ OverlapCond (M 2) 4 4) ∧
    (IsFreeSubmonoid (M 2) ↔ ∃ p q : ℕ, OverlapCond (M 2) p q) :=
  BinaryTransfer.theorem_2_five_factor_overlap_equiv hM

/-- **Section 4 (Overlap pullback)**: For every slot `i`, if `e : List A → List B`
preserves concatenation and satisfies `e ⁻¹' (N i) = M i`, then `C(p, q)` for `N i`
implies `C(p, q)` for `M i`. -/
theorem section_4_overlap_pullback {A B : Type*} {n : ℕ}
    {M : Fin n → Set (List A)} {N : Fin n → Set (List B)}
    (e : List A → List B) (he_app : ∀ u v, e (u ++ v) = e u ++ e v)
    (hpre : ∀ i : Fin n, e ⁻¹' (N i) = M i)
    (i : Fin n) (p q : ℕ) :
    OverlapCond (N i) p q → OverlapCond (M i) p q :=
  BinaryTransfer.transfer_overlapCond_pullback e he_app hpre i p q

/-- **Section 4 (Direct overlap counterexample)**: For any monoid morphism
`e : List (Fin 4) → List (Fin 2)` pulling back `N` to the four-letter middle `L`,
`N` fails every finite overlap condition `C(p, q)` directly via the chain
`e(x), e(yz), e(t)` with empty padding. -/
theorem section_4_binary_middle_direct_counterexample {N : Set (List (Fin 2))}
    (e : List (Fin 4) → List (Fin 2))
    (he_app : ∀ u v, e (u ++ v) = e u ++ e v)
    (hpre : e ⁻¹' N =
      {w : List (Fin 4) |
        (¬([2, 3] <+: w) ∧ ([1] <+: w → [1, 2, 3] <+: w)) ∧
        (¬([0, 1] <:+ w) ∧ ([2] <:+ w → [0, 1, 2] <:+ w))}) :
    ∀ p q : ℕ, ¬ OverlapCond N p q := by
  let N₀ : Set (List AB) := List.map abEquivFin2.symm '' N
  let e₀ : List Sigma4 → List AB := fun w => (e (w.map sigma4EquivFin4)).map abEquivFin2.symm
  have he₀_app : ∀ u v, e₀ (u ++ v) = e₀ u ++ e₀ v := fun u v => by
    simp [e₀, he_app]
  have hpre₀ : e₀ ⁻¹' N₀ = Sigma4.L4 := by
    ext w
    simp only [Set.mem_preimage, N₀, e₀, mem_image_map_iff, Equiv.symm_symm, map_map_symm]
    have hmem : e (w.map sigma4EquivFin4) ∈ N ↔ w.map sigma4EquivFin4 ∈ e ⁻¹' N := Iff.rfl
    rw [hmem, hpre, ← sigma4_L4_image, mem_image_map_iff, map_symm_map]
  intro p q hC
  have hC₀ : OverlapCond N₀ p q :=
    BinaryTransfer.overlapCond_pullback (List.map abEquivFin2)
      (fun u v => List.map_append)
      (by
        ext u
        simp only [Set.mem_preimage, N₀, mem_image_map_iff, Equiv.symm_symm])
      hC
  exact BinaryTransfer.binary_middle_direct_counterexample e₀ he₀_app hpre₀ p q hC₀

end BinaryTransferPalomar
