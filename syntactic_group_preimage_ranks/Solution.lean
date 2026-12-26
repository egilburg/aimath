module

public import SyntacticGroupPreimageRanks

@[expose] public section

set_option autoImplicit false

/-!
# Solution: Preimage ranks of syntactic groups

Proves all 8 Comparator targets of `Challenge.lean` unconditionally from the
`SyntacticGroupPreimageRanks` library (no `sorry`, no custom axioms).
-/

namespace SyntacticGroupPreimageRanksPalomar

open SyntacticGroupPreimageRanks

/-- **Section 1 (Syntactic monoid, minimal decoder, and faithful local action)**. -/
theorem section_1_syntactic_monoid_and_faithful_action {α Q : Type*}
    (X : Finset (List α)) (hcode : IsPrefixCode (X : Set (List α)))
    (A : PartialDetAuto α Q) (htrim : IsTrimMinimalFor A (X : Set (List α)))
    (e : Q → Option Q) (he : IsIdempotent A e) :
    (∀ u v : List α, syntaxMorph A u = syntaxMorph A v ↔
      ∀ x y : List α, x ++ u ++ y ∈ starSet (X : Set (List α)) ↔
        x ++ v ++ y ∈ starSet (X : Set (List α))) ∧
    Finite Q ∧
    (pIm e).Finite ∧
    (∀ q : Q, A.accept q ↔ q = A.start) ∧
    (∀ q : Q, e q = some q ↔ q ∈ pIm e) ∧
    (∀ h : Q → Option Q, InMaxSubgroup A e h →
      ∃! σ : Equiv.Perm (pIm e), ∀ q : pIm e, h q.1 = some (σ q).1) ∧
    (∀ h₁ h₂ : Q → Option Q, InMaxSubgroup A e h₁ → InMaxSubgroup A e h₂ →
      (∀ q : pIm e, h₁ q.1 = h₂ q.1) → h₁ = h₂) ∧
    (1 ∈ maxSubgroupPermSet A e) ∧
    (∀ σ τ : Equiv.Perm (pIm e),
      σ ∈ maxSubgroupPermSet A e → τ ∈ maxSubgroupPermSet A e →
        σ * τ ∈ maxSubgroupPermSet A e ∧ σ⁻¹ ∈ maxSubgroupPermSet A e) := by
  classical
  have hsyn := syntaxMorph_eq_iff A (X : Set (List α)) htrim
  have hprops : Finite Q ∧ (∀ q : Q, A.accept q ↔ q = A.start) := by
    by_cases hne : X.Nonempty
    · -- Restrict `α` to the finite set of letters appearing in `X` (trimness forces all
      -- live transitions of `A` to carry letters from `X`).
      let S : Finset α := X.biUnion List.toFinset
      let α' := {a : α // a ∈ S}
      have hmem_S : ∀ {w : List α}, w ∈ X → ∀ a ∈ w, a ∈ S := fun {w} hw a ha =>
        Finset.mem_biUnion.mpr ⟨w, hw, List.mem_toFinset.mpr ha⟩
      have hstar_S : ∀ {w : List α}, w ∈ starSet (X : Set (List α)) → ∀ a ∈ w, a ∈ S := by
        rintro _ ⟨l, hl, rfl⟩ a ha
        obtain ⟨u, hu, hau⟩ := List.mem_flatten.mp ha
        exact hmem_S (hl u hu) a hau
      have hstep_S : ∀ {q q' : Q} {a : α}, A.step q a = some q' → a ∈ S := by
        intro q q' a hstep
        obtain ⟨u, hu⟩ := htrim.1 q
        obtain ⟨v, qf, hqv, haccf⟩ := htrim.2.1 q'
        have hmem_star : u ++ a :: v ∈ starSet (X : Set (List α)) :=
          (htrim.2.2.1 (u ++ a :: v)).mp ⟨qf, by
            rw [evalWord_append, hu, Option.bind_some]
            change evalOpt A.step (A.step q a) v = some qf
            rw [hstep]; exact hqv, haccf⟩
        exact hstar_S hmem_star a (by simp)
      let liftW (w : List α') : List α := w.map Subtype.val
      let toW (w : List α) (h : ∀ a ∈ w, a ∈ S) : List α' :=
        w.pmap Subtype.mk h
      have liftW_toW : ∀ (w : List α) (h : ∀ a ∈ w, a ∈ S), liftW (toW w h) = w := by
        intro w; induction w with
        | nil => intro _; rfl
        | cons a as ih =>
          intro h; exact congrArg (a :: ·) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))
      have liftW_append : ∀ u v : List α', liftW (u ++ v) = liftW u ++ liftW v :=
        fun u v => List.map_append ..
      let X' : Finset (List α') :=
        X.attach.image (fun x => toW x.1 (fun a ha => hmem_S x.2 a ha))
      have hX'ne : X'.Nonempty := by
        obtain ⟨x, hx⟩ := hne
        exact ⟨_, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩⟩
      have hmem_X' : ∀ w : List α', w ∈ X' ↔ liftW w ∈ X := by
        intro w; constructor
        · intro hw
          obtain ⟨⟨x, hx⟩, _, rfl⟩ := Finset.mem_image.mp hw
          simpa [liftW_toW] using hx
        · intro hw
          refine Finset.mem_image.mpr ⟨⟨liftW w, hw⟩, Finset.mem_attach _ _, ?_⟩
          apply List.map_injective_iff.mpr Subtype.val_injective
          exact liftW_toW _ _
      have hcode' : IsPrefixCode (X' : Set (List α')) := by
        refine ⟨fun w hw hnil => hcode.1 (liftW w) ((hmem_X' w).mp hw) (by rw [hnil]; rfl), ?_⟩
        intro u hu v hv ⟨t, ht⟩
        have hpref : liftW u <+: liftW v := ⟨liftW t, by rw [← liftW_append, ht]⟩
        have heq := hcode.2 (liftW u) ((hmem_X' u).mp hu) (liftW v) ((hmem_X' v).mp hv) hpref
        exact List.map_injective_iff.mpr Subtype.val_injective heq
      let A' : PartialDetAuto α' Q :=
        ⟨fun q a => A.step q a.1, A.start, A.accept⟩
      have heval' : ∀ (q : Q) (w : List α'), evalWord A' q w = evalWord A q (liftW w) := by
        intro q w; induction w generalizing q with
        | nil => rfl
        | cons a as ih =>
          change evalOpt A'.step (A.step q a.1) as = evalOpt A.step (A.step q a.1) (liftW as)
          cases A.step q a.1 with
          | none => simp [evalOpt_none]
          | some r => exact ih r
      have heval_S : ∀ {q q' : Q} {w : List α}, evalWord A q w = some q' → ∀ a ∈ w, a ∈ S := by
        intro q q' w; induction w generalizing q with
        | nil => intro _ a ha; simp at ha
        | cons c cs ih =>
          intro hev a ha
          change evalOpt A.step (A.step q c) cs = some q' at hev
          cases hs : A.step q c with
          | none => rw [hs, evalOpt_none] at hev; exact nomatch hev
          | some r =>
            rw [hs] at hev
            rcases List.mem_cons.mp ha with rfl | hmem
            · exact hstep_S hs
            · exact ih hev a hmem
      have hstar' : ∀ w : List α',
          w ∈ starSet (X' : Set (List α')) ↔ liftW w ∈ starSet (X : Set (List α)) := by
        intro w; constructor
        · rintro ⟨l, hl, rfl⟩
          refine ⟨l.map liftW, fun u hu => ?_, ?_⟩
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
            exact (hmem_X' x).mp (hl x hx)
          · exact List.map_flatten.symm
        · rintro ⟨l, hl, hlw⟩
          have hlS : ∀ x ∈ l, ∀ a ∈ x, a ∈ S := fun x hx a ha => hmem_S (hl x hx) a ha
          let l' : List (List α') := l.attach.map (fun x => toW x.1 (hlS x.1 x.2))
          have hflat : liftW l'.flatten = l.flatten := by
            simp only [l', liftW, List.map_flatten, List.map_map, Function.comp_def]
            congr 1
            change l.attach.map (fun x => liftW (toW x.1 (hlS x.1 x.2))) = l
            simp [liftW_toW]
          have hw_eq : l'.flatten = w :=
            List.map_injective_iff.mpr Subtype.val_injective (hflat.trans hlw)
          refine ⟨l', fun u hu => ?_, hw_eq⟩
          obtain ⟨⟨x, hx⟩, _, rfl⟩ := List.mem_map.mp hu
          exact (hmem_X' _).mpr (by simpa [liftW_toW] using hl x hx)
      have htrim' : IsTrimMinimalFor A' (X' : Set (List α')) := by
        refine ⟨fun q => ?_, fun q => ?_, fun w => ?_, fun p q hpq => ?_⟩
        · obtain ⟨u, hu⟩ := htrim.1 q
          have huS := heval_S hu
          exact ⟨toW u huS, by rw [heval', liftW_toW]; exact hu⟩
        · obtain ⟨v, qf, hqv, haccf⟩ := htrim.2.1 q
          have hvS := heval_S hqv
          exact ⟨toW v hvS, qf, by rw [heval', liftW_toW]; exact hqv, haccf⟩
        · constructor
          · rintro ⟨qf, hqf, haccf⟩
            rw [heval'] at hqf
            exact (hstar' w).mpr ((htrim.2.2.1 (liftW w)).mp ⟨qf, hqf, haccf⟩)
          · intro hw
            obtain ⟨qf, hqf, haccf⟩ := (htrim.2.2.1 (liftW w)).mpr ((hstar' w).mp hw)
            exact ⟨qf, by rwa [heval'], haccf⟩
        · refine htrim.2.2.2 p q fun v => ?_
          constructor
          · rintro ⟨qf, hqv, haccf⟩
            have hvS := heval_S hqv
            have h := (hpq (toW v hvS)).mp ⟨qf, by rw [heval', liftW_toW]; exact hqv, haccf⟩
            obtain ⟨qf', hqv', haccf'⟩ := h
            exact ⟨qf', by rwa [heval', liftW_toW] at hqv', haccf'⟩
          · rintro ⟨qf, hqv, haccf⟩
            have hvS := heval_S hqv
            have h := (hpq (toW v hvS)).mpr ⟨qf, by rw [heval', liftW_toW]; exact hqv, haccf⟩
            obtain ⟨qf', hqv', haccf'⟩ := h
            exact ⟨qf', by rwa [heval', liftW_toW] at hqv', haccf'⟩
      obtain ⟨huniq, _, _, hfinQ, _, _⟩ := trimMinimal_of_prefixCode_props X' hX'ne hcode' A' htrim'
      exact ⟨hfinQ, huniq⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have hstar_empty : ∀ w : List α, w ∈ starSet ((∅ : Finset (List α)) : Set (List α)) ↔ w = [] := by
        intro w; constructor
        · rintro ⟨l, hl, rfl⟩
          cases l with
          | nil => rfl
          | cons x _ => exact False.elim (by simpa using hl x (List.mem_cons_self ..))
        · rintro rfl; exact nil_mem_starSet _
      have hall_eq : ∀ q : Q, q = A.start := fun q => by
        obtain ⟨u, hu⟩ := htrim.1 q
        obtain ⟨v, qf, hqv, haccf⟩ := htrim.2.1 q
        have huv : u ++ v = [] := (hstar_empty _).mp ((htrim.2.2.1 (u ++ v)).mp
          ⟨qf, by rw [evalWord_append, hu, Option.bind_some]; exact hqv, haccf⟩)
        have hu0 : u = [] := (List.append_eq_nil_iff.mp huv).1
        subst hu0
        simp [evalWord, evalOpt] at hu
        exact hu.symm
      refine ⟨Finite.of_injective (fun _ : Q => ()) (fun a b _ => (hall_eq a).trans (hall_eq b).symm),
        fun q => ?_⟩
      rw [hall_eq q]
      simp only [iff_true]
      obtain ⟨qf, hqf, haccf⟩ := (htrim.2.2.1 []).mpr (nil_mem_starSet _)
      simp [evalWord, evalOpt] at hqf
      rwa [← hqf] at haccf
  have : Finite Q := hprops.1
  have hfinI : (pIm e).Finite := Set.toFinite _
  obtain ⟨h1H, hlaws⟩ := maxSubgroupPermSet_group_laws he
  exact ⟨hsyn, hprops.1, hfinI, hprops.2, pIm_eq_fix he.2,
    fun h hh => inMaxSubgroup_restrict_unique_perm he hh,
    fun h₁ h₂ hh₁ hh₂ ha => inMaxSubgroup_faithful he hh₁ hh₂ ha,
    h1H, hlaws⟩

/-- **Section 2 (Five-word counterexample)**. -/
theorem section_2_five_word_counterexample :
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
    (fiveWordCode.card - 1 : ℕ) < 3 * (3 - 1) :=
  five_word_counterexample

/-- **Section 3.1 (Graph loop generation, free basis, Nielsen–Schreier, and Schreier's formula)**. -/
theorem section_3_graph_rank_and_schreier :
    (∀ {α : Type*} (K : Subgroup (FreeGroup α)), ∃ B : Set K, Nonempty (K ≃* FreeGroup B)) ∧
    (∀ {α : Type*} (K : Subgroup (FreeGroup α)) (r₁ r₂ : ℕ),
      HasFreeRank K r₁ → HasFreeRank K r₂ → r₁ = r₂) ∧
    (∀ {V E α : Type*} [Fintype V] [Fintype E]
      (g : LabeledGraph V E α), IsStronglyConnected g →
        dirLoopSubgroup g = closedWalkSubgroup g ∧
        ∃ r : ℕ, HasFreeRank (closedWalkSubgroup g) r ∧
          r ≤ Fintype.card E + 1 - Fintype.card V ∧
          (IsFolded g → r = Fintype.card E + 1 - Fintype.card V)) ∧
    (∀ {α : Type*} (K H : Subgroup (FreeGroup α)) (s : ℕ),
      K ≤ H → HasFreeRank H s → K.relIndex H ≠ 0 →
        ∃ r : ℕ, HasFreeRank K r ∧
          (r : ℤ) - 1 = (K.relIndex H : ℤ) * ((s : ℤ) - 1)) :=
  ⟨fun K => subgroup_is_free K,
   fun _ _ _ h₁ h₂ => hasFreeRank_unique h₁ h₂,
   fun g hsc => finite_stronglyConnected_rank g hsc,
   fun K H s hle hs hk => schreier_index_rank K H s hle hs hk⟩

/-- **Section 3 (Main Theorem — sharp upper bound for finite prefix codes)**. -/
theorem section_3_prefix_code_upper_bound {α : Type*} [Fintype α] [DecidableEq α]
    (X : Finset (List α)) (hXne : X.Nonempty) (hcode : IsPrefixCode (X : Set (List α))) :
    (∃ (Q : Type) (_ : Fintype Q) (A : PartialDetAuto α Q),
      IsTrimMinimalFor A (X : Set (List α))) ∧
    ∀ {Q : Type*} (A : PartialDetAuto α Q), IsTrimMinimalFor A (X : Set (List α)) →
      ∀ (e : Q → Option Q), IsIdempotent A e → 0 < (pIm e).ncard →
      ∀ (H G : Subgroup (Equiv.Perm (pIm e))),
        (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e → G ≤ H →
        ∃ rH rG : ℕ,
          HasFreeRank (maxPreimageSubgroup A e) rH ∧
          HasFreeRank (preimageSubgroup A e (G : Set (Equiv.Perm (pIm e)))) rG ∧
          (rG : ℤ) - 1 =
            ((preimageSubgroup A e (G : Set (Equiv.Perm (pIm e)))).relIndex
              (maxPreimageSubgroup A e) : ℤ) * ((rH : ℤ) - 1) ∧
          (preimageSubgroup A e (G : Set (Equiv.Perm (pIm e)))).relIndex
              (maxPreimageSubgroup A e) ≤ G.relIndex H ∧
          (rG : ℤ) - 1 ≤ (G.relIndex H : ℤ) * (Nat.choose (X.card - 1) (pIm e).ncard : ℤ) ∧
          (G.relIndex H : ℤ) * (Nat.choose (X.card - 1) (pIm e).ncard : ℤ) ≤
            (G.index : ℤ) * (Nat.choose (X.card - 1) (pIm e).ncard : ℤ) :=
  ⟨exists_trimMinimalFor X hXne hcode,
   fun A htrim e he hd H G hH hGH =>
     prefix_code_upper_bound X hXne hcode A htrim e he hd H G hH hGH⟩

/-- **Section 3 (Minimality Corollary)**. -/
theorem section_3_minimality_corollary {α Q : Type*} [Fintype α] [DecidableEq α]
    (X : Finset (List α)) (hXne : X.Nonempty) (hcode : IsPrefixCode (X : Set (List α)))
    (A : PartialDetAuto α Q) (htrim : IsTrimMinimalFor A (X : Set (List α)))
    (e : Q → Option Q) (he : IsIdempotent A e) (hd : 0 < (pIm e).ncard)
    (H : Subgroup (Equiv.Perm (pIm e)))
    (hH : (H : Set (Equiv.Perm (pIm e))) = maxSubgroupPermSet A e)
    (rH : ℕ) (hrH : HasFreeRank (maxPreimageSubgroup A e) rH) :
    (¬ IsCyclic H → 3 ≤ (pIm e).ncard) ∧
    ((pIm e).ncard = X.card - 1 →
      rH ≤ 2 ∧ (pIm e).ncard * ((rH : ℤ) - 1) ≤ (X.card - 1 : ℤ)) ∧
    (X.card - 1 < (pIm e).ncard →
      rH ≤ 1 ∧ (pIm e).ncard * ((rH : ℤ) - 1) ≤ (X.card - 1 : ℤ)) ∧
    (¬ IsCyclic H → (X.card - 1 : ℤ) < (pIm e).ncard * ((rH : ℤ) - 1) →
      3 ≤ (pIm e).ncard ∧ (pIm e).ncard < X.card - 1 ∧ 5 ≤ X.card) :=
  minimality_corollary X hXne hcode A htrim e he hd H hH rH hrH

/-- **Section 4 (Simultaneous sharpness family `X_m` for every `m ≥ 2`)**. -/
theorem section_4_simultaneous_sharpness_family (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    (sharpBifixCode m).card = m + 1 ∧
    IsBifixCode (sharpBifixCode m : Set (List (Fin 2))) ∧
    IsTrimMinimalFor (sharpDecoder m) (sharpBifixCode m : Set (List (Fin 2))) ∧
    (∀ q : ZMod m ⊕ Fin (m - 1),
      syntaxMorph (sharpDecoder m) (sharpL m) q =
        match q with
        | Sum.inl i => if i = 1 then none else some (Sum.inl i)
        | Sum.inr _ => none) ∧
    ∀ (I : Finset (ZMod m)), I.Nonempty →
      ∃ z : List (Fin 2),
        let e := syntaxMorph (sharpDecoder m) z
        IsIdempotent (sharpDecoder m) e ∧
        pIm e = Sum.inl '' (I : Set (ZMod m)) ∧
        (pIm e).ncard = I.card ∧
        maxSubgroupPermSet (sharpDecoder m) e = Set.univ ∧
        ∀ (G : Subgroup (Equiv.Perm (I : Set (ZMod m)))),
          let Gimg : Set (Equiv.Perm (pIm e)) :=
            {τ | ∃ σ ∈ G, ∀ (i : I) (hmem : Sum.inl i.1 ∈ pIm e),
              (τ ⟨Sum.inl i.1, hmem⟩).1 = Sum.inl (σ i).1}
          let K := preimageSubgroup (sharpDecoder m) e Gimg
          let B := sharpBSubgroup m (I : Set (ZMod m)) G
          K = Subgroup.comap (sharpPsi m) B ∧
          ∃ rG : ℕ,
            HasFreeRank K rG ∧
            (rG : ℤ) - 1 = (K.index : ℤ) ∧
            K.index = B.index ∧
            B.index = Nat.choose m I.card * G.index :=
  simultaneous_sharpness_family m hm

/-- **Section 4 (Concrete `X_4` instance)**. -/
theorem section_4_x4_instance :
    sharpBifixCode 4 =
      {[1, 1, 1, 1], [0, 1, 1], [1, 0, 1, 1, 1], [1, 1, 0, 1], [1, 1, 1, 0]} ∧
    (sharpBifixCode 4).card = 5 ∧
    IsBifixCode (sharpBifixCode 4 : Set (List (Fin 2))) ∧
    ∃ z : List (Fin 2),
      let e := syntaxMorph (sharpDecoder 4) z
      IsIdempotent (sharpDecoder 4) e ∧
      (pIm e).ncard = 3 ∧
      maxSubgroupPermSet (sharpDecoder 4) e = Set.univ ∧
      HasFreeRank (maxPreimageSubgroup (sharpDecoder 4) e) 5 ∧
      (sharpBifixCode 4).card - 1 = 4 ∧
      (sharpBifixCode 4).card - 1 < 3 * (5 - 1) :=
  x4_instance

/-- **Section 4 (Boundary sharpness cases: `m = d = 1` and `d > m ≥ 0`)**. -/
theorem section_4_boundary_sharpness :
    ((boundaryCode 1 1).card = 2 ∧
     IsBifixCode (boundaryCode 1 1 : Set (List (Fin 2))) ∧
     IsTrimMinimalFor (boundaryDecoder 1 1) (boundaryCode 1 1 : Set (List (Fin 2))) ∧
     IsIdempotent (boundaryDecoder 1 1) pOne ∧
     (pIm (pOne : ZMod 1 → Option (ZMod 1))).ncard = 1 ∧
     maxSubgroupPermSet (boundaryDecoder 1 1) pOne = Set.univ ∧
     maxPreimageSubgroup (boundaryDecoder 1 1) pOne = ⊤ ∧
     HasFreeRank (maxPreimageSubgroup (boundaryDecoder 1 1) pOne) 2) ∧
    (∀ (m d : ℕ) [NeZero d], m < d →
      (boundaryCode m d).card = m + 1 ∧
      IsBifixCode (boundaryCode m d : Set (List (Fin (m + 1)))) ∧
      IsTrimMinimalFor (boundaryDecoder m d) (boundaryCode m d : Set (List (Fin (m + 1)))) ∧
      IsIdempotent (boundaryDecoder m d) pOne ∧
      (pIm (pOne : ZMod d → Option (ZMod d))).ncard = d ∧
      maxPreimageSubgroup (boundaryDecoder m d) pOne = Subgroup.zpowers (FreeGroup.of 0) ∧
      HasFreeRank (maxPreimageSubgroup (boundaryDecoder m d) pOne) 1 ∧
      ((1 : ℤ) - 1 = (Nat.choose m d : ℤ))) :=
  boundary_sharpness

end SyntacticGroupPreimageRanksPalomar
