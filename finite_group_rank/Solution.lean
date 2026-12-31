module

public import FiniteGroupRankConjecture

@[expose] public section

set_option autoImplicit false

/-!
# Solution: Perrin's rank conjecture for bifix codes

Proves all 8 Comparator targets of `Challenge.lean` unconditionally from the
`FiniteGroupRankConjecture` library (no `sorry`, no custom axioms).
-/

namespace FiniteGroupRankConjecturePalomar

open FiniteGroupRankConjecture

/-- **Target 1 (§§1–2): Uniform lower bound, empty-code remark, and `r_H ≥ k` link**. -/
theorem uniform_lower_bound :
    (∀ {α : Type*} (X : Finset (List α)), X.Nonempty →
      IsPrefixCode (X : Set (List α)) → ∀ (d k : ℕ),
      HasSyntacticGroupRank (X : Set (List α)) d k →
        k ≤ 1 + Nat.choose (X.card - 1) d ∧
        (k = 0 ∨ k = 1 → 1 ≤ X.card) ∧
        (k = 2 → d + 1 ≤ X.card) ∧
        (3 ≤ k → d + 2 ≤ X.card)) ∧
    (let X : Finset (List (Fin 2)) := ∅
     let A : PartialDetAuto (Fin 2) Unit := ⟨fun _ _ => none, (), fun _ => True⟩
     let e : Unit → Option Unit := pOne
     X.card = 0 ∧
     IsBifixCode (X : Set (List (Fin 2))) ∧
     IsTrimMinimalFor A (X : Set (List (Fin 2))) ∧
     IsIdempotent A e ∧
     (pIm e).ncard = 1 ∧
     HasMinGenCount (⊥ : Subgroup (Equiv.Perm (pIm e))) 0 ∧
     ((⊥ : Subgroup (Equiv.Perm (pIm e))) : Set (Equiv.Perm (pIm e))) =
       maxSubgroupPermSet A e) ∧
    (∀ {α Q : Type*} [Fintype α] [DecidableEq α] [Fintype Q] [DecidableEq Q]
      (A : PartialDetAuto α Q) (e : Q → Option Q), IsIdempotent A e →
      IsSCCFolded A e →
      ∀ (H : Subgroup (Equiv.Perm (pIm e))),
        (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e →
        ∀ {k r : ℕ}, HasMinGenCount H k → HasFreeRank (maxPreimageSubgroup A e) r →
        k ≤ r) ∧
    (let X : Finset (List (Fin 2)) := {[(0 : Fin 2)], [1]}
     let A : PartialDetAuto (Fin 2) Unit := ⟨fun _ _ => some (), (), fun _ => True⟩
     let e : Unit → Option Unit := pOne
     let H : Subgroup (Equiv.Perm (pIm e)) := ⊥
     X.card = 2 ∧
     IsBifixCode (X : Set (List (Fin 2))) ∧
     IsTrimMinimalFor A (X : Set (List (Fin 2))) ∧
     IsIdempotent A e ∧
     (pIm e).ncard = 1 ∧
     (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e ∧
     IsTransitivePermSet (H : Set (Equiv.Perm (pIm e))) ∧
     HasMinGenCount H 0 ∧
     HasFreeRank (maxPreimageSubgroup A e) 2) :=
  ⟨fun X hne hcode d k hrank => uniform_lower_bound_of_rank X hne hcode d k hrank,
   empty_code_remark,
   fun A e he hfold H hH _ _ hk hr => minGenCount_le_freeRank_of_folded A e he hfold H hH hk hr,
   different_ranks_example⟩

/-- **Target 2 (§3): Binary template, rank-2 sharpness family, and cyclic one-word codes**. -/
theorem binary_template_and_rank_two :
    (∀ (N : ℕ) [NeZero N] (D : Finset (ZMod N)) (A : Equiv.Perm (ZMod N)),
      (binaryCode N D A).card = D.card + 1 ∧
      IsBifixCode (binaryCode N D A : Set (List (Fin 2)))) ∧
    (∀ (N M : ℕ) [NeZero N] (D : Finset (ZMod N)) (A : Equiv.Perm (ZMod N)),
      M ≤ N - 1 →
      (∀ j ∈ D, N - 1 - (A j).val ≤ M) →
      (∀ l : ℕ, 1 ≤ l → l ≤ M → ∃ j ∈ D, l ≤ N - 1 - (A j).val) →
      (∀ l : Fin M, (-(l.val + 1 : ℕ) : ZMod N) ∈ D) →
      IsTrimMinimalFor (binaryDecoder N M D A) (binaryCode N D A : Set (List (Fin 2)))) ∧
    (∀ (N M : ℕ) [NeZero N] (D : Finset (ZMod N)) (A : Equiv.Perm (ZMod N)),
      (∀ j ∈ D, N - 1 - (A j).val ≤ M) →
      ∀ q : ZMod N ⊕ Fin M,
        evalWord (binaryDecoder N M D A) q (binaryMoveWord N) =
          match q with
          | Sum.inl j => if j ∈ D then some (Sum.inl (A j)) else none
          | Sum.inr _ => none) ∧
    (∀ (N : ℕ) [NeZero N], 3 ≤ N →
      (rank2Code N).card = N + 1 ∧
      IsBifixCode (rank2Code N : Set (List (Fin 2))) ∧
      HasSyntacticGroupRank (rank2Code N : Set (List (Fin 2))) N 2 ∧
      (∃ (Q : Type) (_ : Fintype Q) (A : PartialDetAuto (Fin 2) Q) (e : Q → Option Q)
        (H : Subgroup (Equiv.Perm (pIm e))),
          IsTrimMinimalFor A (rank2Code N : Set (List (Fin 2))) ∧
          IsIdempotent A e ∧
          (pIm e).ncard = N ∧
          (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e ∧
          IsTransitivePermSet (H : Set (Equiv.Perm (pIm e))) ∧
          HasMinGenCount H 2 ∧
          Nonempty (H ≃* Equiv.Perm (ZMod N)))) ∧
    (∀ (d : ℕ) [NeZero d],
      (cyclicCode d).card = 1 ∧
      IsBifixCode (cyclicCode d : Set (List (Fin 2))) ∧
      HasSyntacticGroupRank (cyclicCode d : Set (List (Fin 2))) d (if d = 1 then 0 else 1) ∧
      (∃ (Q : Type) (_ : Fintype Q) (A : PartialDetAuto (Fin 2) Q) (e : Q → Option Q)
        (H : Subgroup (Equiv.Perm (pIm e))),
          IsTrimMinimalFor A (cyclicCode d : Set (List (Fin 2))) ∧
          IsIdempotent A e ∧
          (pIm e).ncard = d ∧
          (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e ∧
          IsTransitivePermSet (H : Set (Equiv.Perm (pIm e))) ∧
          HasMinGenCount H (if d = 1 then 0 else 1) ∧
          Nonempty (H ≃* Multiplicative (ZMod d)))) :=
  ⟨fun N _ D A => ⟨(binaryCode_card N D A).trans (Nat.add_comm 1 D.card), binaryCode_isBifixCode N D A⟩,
   fun N M _ D A hM hrem hreach htail => binaryDecoder_isTrimMinimalFor N M D A hM hrem hreach htail,
   fun N M _ D A hrem q => binaryMoveWord_eval N M D A hrem q,
   fun N _ hN => rank2_sharpness N hN,
   fun d _ => cyclicCode_rank d⟩

open scoped Classical in
/-- **Target 3 (§4): Explicit ten-word binary bifix counterexample (`d = 8, k = 3, |H| = 32`)**. -/
theorem ten_word_counterexample :
    tenWordCode.card = 10 ∧
    IsBifixCode (tenWordCode : Set (List (Fin 2))) ∧
    HasSyntacticGroupRank (tenWordCode : Set (List (Fin 2))) 8 3 ∧
    tenWordCode.card < 1 + 8 * (3 - 1) ∧
    (∃ (Q : Type) (_ : Fintype Q) (A : PartialDetAuto (Fin 2) Q) (e : Q → Option Q)
      (H : Subgroup (Equiv.Perm (pIm e))),
        IsTrimMinimalFor A (tenWordCode : Set (List (Fin 2))) ∧
        IsIdempotent A e ∧
        (pIm e).ncard = 8 ∧
        (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e ∧
        IsTransitivePermSet (H : Set (Equiv.Perm (pIm e))) ∧
        Fintype.card H = 32 ∧
        HasMinGenCount H 3) ∧
    (∀ (α : Type) (X : Finset (List α)), X.Nonempty →
      IsBifixCode (X : Set (List α)) →
      HasSyntacticGroupRank (X : Set (List α)) 8 3 →
      10 ≤ X.card) :=
  let h := FiniteGroupRankConjecture.ten_word_counterexample
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
   fun _ X hne hbif hrank => (uniform_lower_bound_of_rank X hne hbif.1 8 3 hrank).2.2.2 le_rfl⟩

open scoped Classical in
/-- **Target 4 (§§4–5): Even-`N` idempotent and omission-graph tree-access reduction**. -/
theorem even_omission_graph :
    (∀ (m : ℕ) [NeZero m], 2 ≤ m →
      ∀ (A : Equiv.Perm (ZMod (2 * m))), A 0 = 0 →
      ∀ (ord : ℕ), 0 < ord → A ^ ord = 1 →
      let N := 2 * m
      let D := nonzeroMarks N
      let B := binaryDecoder N (N - 2) D A
      let f := wordPow (binaryMoveWord N) ord
      let ew := f ++ List.replicate m 1 ++ f ++ List.replicate m 1
      let e := syntaxMorph B ew
      IsTrimMinimalFor B (binaryCode N D A : Set (List (Fin 2))) ∧
      IsIdempotent B e ∧
      (∀ q : ZMod N ⊕ Fin (N - 2), e q =
        match q with
        | Sum.inl x => if x ∈ evenActiveSet m then some (Sum.inl x) else none
        | Sum.inr _ => none) ∧
      pIm e = Sum.inl '' evenActiveSet m ∧
      (pIm e).ncard = 2 * m - 2) ∧
    (∀ (m : ℕ) [NeZero m], 2 ≤ m →
      ∀ (A : Equiv.Perm (ZMod (2 * m))), A 0 = 0 →
      ∀ (ord : ℕ), 0 < ord → A ^ ord = 1 →
      ∀ (P : ZMod (2 * m) → Prop),
        P (m : ZMod (2 * m)) →
        (∀ j ∈ nonzeroMarks (2 * m), P j → P (A j)) →
        (∀ j ∈ nonzeroMarks (2 * m), P j → P (-j)) →
      ∀ (t : ZMod (2 * m) → Equiv.Perm (ZMod (2 * m))),
        t (m : ZMod (2 * m)) = 1 →
        (∀ j ∈ nonzeroMarks (2 * m), P j → ∀ x : ZMod (2 * m),
          x ∈ evenActiveSet m ↔ t j x ≠ 0 ∧ t j x ≠ j) →
      ∀ (G : Subgroup (Equiv.Perm (evenActiveSet m))),
        (∀ j ∈ nonzeroMarks (2 * m), P j → ∀ (h : ∀ x, x ∈ evenActiveSet m ↔
            ((t (A j))⁻¹ * A * t j) x ∈ evenActiveSet m),
          ({ toFun := fun x => ⟨((t (A j))⁻¹ * A * t j) x.1, (h x.1).mp x.2⟩
             invFun := fun x => ⟨((t (A j))⁻¹ * A * t j)⁻¹ x.1,
               (h (((t (A j))⁻¹ * A * t j)⁻¹ x.1)).mpr
                 (Eq.ndrec (motive := fun z => z ∈ evenActiveSet m) x.2
                   (Equiv.apply_symm_apply ((t (A j))⁻¹ * A * t j) x.1).symm)⟩
             left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply ((t (A j))⁻¹ * A * t j) x.1)
             right_inv := fun x => Subtype.ext (Equiv.apply_symm_apply ((t (A j))⁻¹ * A * t j) x.1) } : Equiv.Perm (evenActiveSet m)) ∈ G) →
        (∀ j ∈ nonzeroMarks (2 * m), P j → ∀ (h : ∀ x, x ∈ evenActiveSet m ↔
            ((t (-j))⁻¹ * Equiv.addRight (-j) * t j) x ∈ evenActiveSet m),
          ({ toFun := fun x => ⟨((t (-j))⁻¹ * Equiv.addRight (-j) * t j) x.1, (h x.1).mp x.2⟩
             invFun := fun x => ⟨((t (-j))⁻¹ * Equiv.addRight (-j) * t j)⁻¹ x.1,
               (h (((t (-j))⁻¹ * Equiv.addRight (-j) * t j)⁻¹ x.1)).mpr
                 (Eq.ndrec (motive := fun z => z ∈ evenActiveSet m) x.2
                   (Equiv.apply_symm_apply ((t (-j))⁻¹ * Equiv.addRight (-j) * t j) x.1).symm)⟩
             left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply ((t (-j))⁻¹ * Equiv.addRight (-j) * t j) x.1)
             right_inv := fun x => Subtype.ext (Equiv.apply_symm_apply ((t (-j))⁻¹ * Equiv.addRight (-j) * t j) x.1) } : Equiv.Perm (evenActiveSet m)) ∈ G) →
      let N := 2 * m
      let D := nonzeroMarks N
      let B := binaryDecoder N (N - 2) D A
      ∀ (π : Equiv.Perm (ZMod N)) (hπ : ∀ x, x ∈ evenActiveSet m ↔ π x ∈ evenActiveSet m),
        (∃ w : List (Fin 2), ∀ x ∈ evenActiveSet m, evalWord B (Sum.inl x) w = some (Sum.inl (π x))) →
        ({ toFun := fun x => ⟨π x.1, (hπ x.1).mp x.2⟩
           invFun := fun x => ⟨π⁻¹ x.1,
             (hπ (π⁻¹ x.1)).mpr
               (Eq.ndrec (motive := fun z => z ∈ evenActiveSet m) x.2
                 (Equiv.apply_symm_apply π x.1).symm)⟩
           left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply π x.1)
           right_inv := fun x => Subtype.ext (Equiv.apply_symm_apply π x.1) } : Equiv.Perm (evenActiveSet m)) ∈ G) :=
  ⟨fun m _ hm A hA0 ord hord_pos hAord => even_idempotent_props m hm A hA0 ord hord_pos hAord,
   fun m _ hm A hA0 ord hord_pos hAord P hPb hPA hPB t htb htm G hGA hGB π hπ hw =>
     even_omission_tree_gen m hm A hA0 ord hord_pos hAord P hPb hPA hPB t htb htm G hGA hGB π hπ hw⟩

/-- **Target 5 (§§5–6): Infinite binary bifix family over two copies of `GF(t^h)`**. -/
theorem projective_line_field_family (k m : ℕ) (hk : 3 ≤ k)
    (hm : 1 ≤ m) (ht_ge : 4 * (2 * k - 2) ≤ 2 ^ m) :
    let h := 2 * k - 2
    let t := 2 ^ m
    let q := t ^ h
    ∃ (X : Finset (List (Fin 2))) (F : Type) (_ : Field F) (_ : Fintype F)
      (K : Subfield F) (_ : Fintype K),
      X.card = 2 * q + 2 ∧
      IsBifixCode (X : Set (List (Fin 2))) ∧
      Fintype.card K = t ∧
      Fintype.card F = q ∧
      Module.finrank K F = h ∧
      (∃ (Q : Type) (_ : Fintype Q) (A : PartialDetAuto (Fin 2) Q) (e : Q → Option Q)
        (H : Subgroup (Equiv.Perm (pIm e)))
        (Gtarget : Subgroup (Equiv.Perm (Fin 2 × F)))
        (Gmon : Subgroup (Equiv.Perm (F × F))),
          IsTrimMinimalFor A (X : Set (List (Fin 2))) ∧
          IsIdempotent A e ∧
          (pIm e).ncard = 2 * q ∧
          (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e ∧
          IsTransitivePermSet (H : Set (Equiv.Perm (pIm e))) ∧
          (Gtarget : Set (Equiv.Perm (Fin 2 × F))) = {g | IsTargetGroupPerm K g} ∧
          (Gmon : Set (Equiv.Perm (F × F))) = {g | IsMonomialAffinePerm K g} ∧
          Nonempty (H ≃* Gtarget) ∧
          Nonempty (H ≃* Gmon) ∧
          HasMinGenCount H k) := by
  obtain ⟨X, F, hF, hfinF, K, hfinK, hcard, hbif, hcardK, hcardF, hdim,
    Q, hfinQ, A, e, H, htrim, he, hdeg, hHeq, htrans, hT, hM, hrank⟩ :=
    projective_line_field_family_thm k m hk hm ht_ge
  exact ⟨X, F, hF, hfinF, K, hfinK, hcard, hbif, hcardK, hcardF, hdim,
    Q, hfinQ, A, e, H, targetGroup K, monomialAffineGroup K,
    htrim, he, hdeg, hHeq, htrans, rfl, rfl, hT, hM, hrank⟩

/-- **Target 6 (§7): Exact minimum generator count `k` of `(K* ≀ C_2) ⋉ F^2`**. -/
theorem monomial_group_generator_count {F : Type*} [Field F] [CharP F 2] [Fintype F]
    (K : Subfield F) [Fintype K] (k : ℕ) (hk : 3 ≤ k)
    (hdim : Module.finrank K F = 2 * k - 2)
    (hK_ge : 4 ≤ Fintype.card K)
    (Gmon : Subgroup (Equiv.Perm (F × F)))
    (hGmon : (Gmon : Set (Equiv.Perm (F × F))) = {g | IsMonomialAffinePerm K g}) :
    HasMinGenCount Gmon k := by
  have heq : Gmon = monomialAffineGroup K := SetLike.ext' hGmon
  rw [heq]
  exact monomialAffineGroup_minGenCount K k hk hdim hK_ge

/-- **Target 7 (§§5–7): Infinite family for every rank `k ≥ 3` with arbitrarily large `d`**. -/
theorem infinite_family_all_ranks (k : ℕ) (hk : 3 ≤ k) :
    ∀ M : ℕ, ∃ (X : Finset (List (Fin 2))) (d : ℕ),
      M ≤ d ∧ X.card = d + 2 ∧
      IsBifixCode (X : Set (List (Fin 2))) ∧
      HasSyntacticGroupRank (X : Set (List (Fin 2))) d k :=
  infinite_family_all_ranks_thm k hk

/-- **Target 8 (§8): Best additive and multiplicative coefficients for `k = 2` and all `k ≥ 3`**. -/
theorem best_coefficients_corollary :
    (∀ k : ℕ, 3 ≤ k →
      AdditiveBoundHolds k 2 ∧
      (∀ b : ℤ, AdditiveBoundHolds k b → b ≤ 2) ∧
      MultiplicativeBoundHolds k 1 ∧
      (∀ f : ℝ, MultiplicativeBoundHolds k f → f ≤ 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ M : ℕ,
        ∃ (X : Finset (List (Fin 2))) (d : ℕ),
          M ≤ d ∧ X.card = d + 2 ∧
          IsBifixCode (X : Set (List (Fin 2))) ∧
          HasSyntacticGroupRank (X : Set (List (Fin 2))) d k ∧
          ((X.card : ℝ) - 1) / (d : ℝ) = 1 + 1 / (d : ℝ) ∧
          ((X.card : ℝ) - 1) / (d : ℝ) < 1 + ε)) ∧
    (AdditiveBoundHolds 2 1 ∧
      (∀ b : ℤ, AdditiveBoundHolds 2 b → b ≤ 1) ∧
      MultiplicativeBoundHolds 2 1 ∧
      (∀ f : ℝ, MultiplicativeBoundHolds 2 f → f ≤ 1) ∧
      (∀ ε : ℝ, 0 < ε → ∀ M : ℕ,
        ∃ (X : Finset (List (Fin 2))) (d : ℕ),
          M ≤ d ∧ X.card = d + 1 ∧
          IsBifixCode (X : Set (List (Fin 2))) ∧
          HasSyntacticGroupRank (X : Set (List (Fin 2))) d 2 ∧
          ((X.card : ℝ) - 1) / (d : ℝ) = 1)) :=
  best_coefficients_corollary_thm

end FiniteGroupRankConjecturePalomar
