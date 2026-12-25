module

public import DecidingAbstractFreeness.Computability
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace DecidingAbstractFreeness

open Encodable

/-! ### 1. Universal `OneSidedTM Bool` for `HaltingCode` -/

section UniversalBoolTM

private lemma rePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun a => p a ∧ q a) := by
  have h : Partrec (fun a => (Part.assert (p a) fun _ => Part.some ()).bind
      (fun _ => Part.assert (q a) fun _ => Part.some ())) :=
    hp.bind (hq.comp Computable.fst).to₂
  refine h.dom_re.of_eq fun a => ?_
  rw [Part.bind_dom]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(Part.dom_iff_mem.mp h1).elim (fun _ hm => (Part.mem_assert_iff.mp hm).1),
      (Part.dom_iff_mem.mp h2).elim (fun _ hm => (Part.mem_assert_iff.mp hm).1)⟩
  · rintro ⟨hp1, hp2⟩
    refine ⟨Part.dom_iff_mem.mpr ⟨(), Part.mem_assert_iff.mpr ⟨hp1, Part.mem_some_iff.mpr rfl⟩⟩,
      Part.dom_iff_mem.mpr ⟨(), Part.mem_assert_iff.mpr ⟨hp2, Part.mem_some_iff.mpr rfl⟩⟩⟩

private lemma primrec_replicate_true : Primrec (fun n : ℕ => List.replicate n true) := by
  have h : (fun n : ℕ => List.replicate n true) =
      Nat.rec ([] : List Bool) (fun _ acc => true :: acc) := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  rw [h]
  exact Primrec.nat_rec₁ [] (Primrec.list_cons.comp (Primrec.const true) Primrec.snd).to₂

private lemma haltingCode_oneSidedTM :
    ∃ M : OneSidedTM Bool, ∀ n : ℕ, M.Accepts (List.replicate n true) ↔ HaltingCode n := by
  have hrep : PrimrecPred (fun w : List Bool => w = List.replicate w.length true) :=
    Primrec.eq.comp Primrec.id (primrec_replicate_true.comp Primrec.list_length)
  have hhalt : REPred (fun w : List Bool => HaltingCode w.length) :=
    rePred_haltingCode.comp Primrec.list_length.to_comp
  have hre : REPred (fun w : List Bool => w = List.replicate w.length true ∧ HaltingCode w.length) :=
    rePred_and hrep.computablePred.to_re hhalt
  obtain ⟨M, hM, _, _⟩ := rePred_to_oneSidedTM _ hre
  refine ⟨M, fun n => ?_⟩
  rw [hM (List.replicate n true)]
  simp

end UniversalBoolTM

/-! ### 2. `OneSidedTM` to `HasBinaryPCPSolution` -/

section BinaryPCP

private inductive MPCPSym (Q Γ : Type)
  | delim
  | wall
  | tape (a : Γ)
  | state (q : Q)
  | endMark
  deriving DecidableEq

private def mpcpSymEquiv {Q Γ : Type} :
    MPCPSym Q Γ ≃ Unit ⊕ Unit ⊕ Γ ⊕ Q ⊕ Unit where
  toFun
    | .delim => Sum.inl ()
    | .wall => Sum.inr (Sum.inl ())
    | .tape a => Sum.inr (Sum.inr (Sum.inl a))
    | .state q => Sum.inr (Sum.inr (Sum.inr (Sum.inl q)))
    | .endMark => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  invFun
    | Sum.inl () => .delim
    | Sum.inr (Sum.inl ()) => .wall
    | Sum.inr (Sum.inr (Sum.inl a)) => .tape a
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => .state q
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .endMark
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ | _ <;> rfl

private instance instFintypeMPCPSym {Q Γ : Type} [Fintype Q] [Fintype Γ] :
    Fintype (MPCPSym Q Γ) :=
  Fintype.ofEquiv _ mpcpSymEquiv.symm

private structure MPCPInstance (Sym : Type) where
  start : List Sym × List Sym
  rest : List (List Sym × List Sym)
  start_ne : start.1 ≠ [] ∧ start.2 ≠ []
  rest_ne : ∀ p ∈ rest, p.1 ≠ [] ∧ p.2 ≠ []

private def HasMPCPSolution {Sym : Type} (mp : MPCPInstance Sym) : Prop :=
  ∃ rest : List (List Sym × List Sym),
    (∀ p ∈ rest, p ∈ mp.rest) ∧
    mp.start.1 ++ rest.flatMap Prod.fst = mp.start.2 ++ rest.flatMap Prod.snd

private def HasPCPSolution {Sym : Type} (tiles : List (List Sym × List Sym)) : Prop :=
  ∃ chosen : List (List Sym × List Sym),
    chosen ≠ [] ∧
    (∀ p ∈ chosen, p ∈ tiles) ∧
    chosen.flatMap Prod.fst = chosen.flatMap Prod.snd ∧
    (∀ p ∈ tiles, p.1 ≠ [] ∧ p.2 ≠ [])

private inductive PCPSym (Sym : Type)
  | char (s : Sym)
  | star
  | endSym
  deriving DecidableEq

private def pcpSymEquiv {Sym : Type} : PCPSym Sym ≃ Sym ⊕ Unit ⊕ Unit where
  toFun
    | .char s => Sum.inl s
    | .star => Sum.inr (Sum.inl ())
    | .endSym => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl s => .char s
    | Sum.inr (Sum.inl ()) => .star
    | Sum.inr (Sum.inr ()) => .endSym
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

private instance instFintypePCPSym {Sym : Type} [Fintype Sym] : Fintype (PCPSym Sym) :=
  Fintype.ofEquiv _ pcpSymEquiv.symm

private def leftStar {Sym : Type} : List Sym → List (PCPSym Sym)
  | [] => []
  | s :: ss => .star :: .char s :: leftStar ss

private def rightStar {Sym : Type} : List Sym → List (PCPSym Sym)
  | [] => []
  | s :: ss => .char s :: .star :: rightStar ss

private lemma leftStar_append {Sym : Type} (u v : List Sym) :
    leftStar (u ++ v) = leftStar u ++ leftStar v := by
  induction u with
  | nil => rfl
  | cons s u ih => simp [leftStar, ih]

private lemma rightStar_append {Sym : Type} (u v : List Sym) :
    rightStar (u ++ v) = rightStar u ++ rightStar v := by
  induction u with
  | nil => rfl
  | cons s u ih => simp [rightStar, ih]

private lemma leftStar_concat_star {Sym : Type} (u : List Sym) :
    leftStar u ++ [.star] = .star :: rightStar u := by
  induction u with
  | nil => rfl
  | cons s u ih =>
    simp only [leftStar, rightStar, List.cons_append]
    congr 2

private lemma leftStar_inj {Sym : Type} : Function.Injective (leftStar (Sym := Sym)) := by
  intro u v h
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp [leftStar] at h
  | cons a u ih =>
    cases v with
    | nil => simp [leftStar] at h
    | cons b v =>
      simp only [leftStar, List.cons.injEq, PCPSym.char.injEq, true_and] at h
      rcases h with ⟨rfl, htail⟩
      rw [ih htail]

private lemma leftStar_ne_nil {Sym : Type} {u : List Sym} (hu : u ≠ []) : leftStar u ≠ [] := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons _ _ => simp [leftStar]

private lemma rightStar_ne_nil {Sym : Type} {u : List Sym} (hu : u ≠ []) : rightStar u ≠ [] := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons _ _ => simp [rightStar]

private lemma leftStar_length {Sym : Type} (u : List Sym) : (leftStar u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons _ u ih => simp [leftStar, ih]; omega

private lemma rightStar_length {Sym : Type} (u : List Sym) : (rightStar u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons _ u ih => simp [rightStar, ih]; omega

private lemma leftStar_getElem_star_iff {Sym : Type} (u : List Sym) (i : ℕ)
    (hi : i < (leftStar u).length) :
    (leftStar u)[i] = .star ↔ i % 2 = 0 := by
  induction u generalizing i with
  | nil => simp [leftStar] at hi
  | cons a u ih =>
    rcases i with _ | _ | i
    · simp [leftStar]
    · simp [leftStar]
    · have hi' : i < (leftStar u).length := by
        simp only [leftStar, List.length_cons] at hi
        omega
      have hmod : (i + 2) % 2 = 0 ↔ i % 2 = 0 := by omega
      change (leftStar u)[i]'hi' = PCPSym.star ↔ (i + 2) % 2 = 0
      rw [ih i hi', hmod]

private lemma leftStar_no_endSym {Sym : Type} (u : List Sym) :
    .endSym ∉ leftStar u := by
  induction u with
  | nil => simp [leftStar]
  | cons _ u ih => simp [leftStar, ih]

private lemma rightStar_no_endSym {Sym : Type} (u : List Sym) :
    .endSym ∉ rightStar u := by
  induction u with
  | nil => simp [rightStar]
  | cons _ u ih => simp [rightStar, ih]

private lemma leftStar_getLast_ne_star {Sym : Type} {u : List Sym} (hu : u ≠ []) :
    ∃ s, (leftStar u).getLast (leftStar_ne_nil hu) = .char s := by
  induction u with
  | nil => exact (hu rfl).elim
  | cons a u ih =>
    cases u with
    | nil => exact ⟨a, rfl⟩
    | cons b u =>
      have hub : b :: u ≠ [] := List.cons_ne_nil _ _
      obtain ⟨s, hs⟩ := ih hub
      refine ⟨s, ?_⟩
      simpa [leftStar] using hs

private lemma rightStar_getLast {Sym : Type} {u : List Sym} (hu : u ≠ []) :
    (rightStar u).getLast (rightStar_ne_nil hu) = .star := by
  induction u with
  | nil => exact (hu rfl).elim
  | cons a u ih =>
    cases u with
    | nil => rfl
    | cons b u =>
      have hub : b :: u ≠ [] := List.cons_ne_nil _ _
      simpa [rightStar] using ih hub

private lemma append_endSym_eq {α : Type*} {x : α} {A B C D : List α}
    (hA : x ∉ A) (hB : x ∉ B) (heq : A ++ x :: C = B ++ x :: D) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b B =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exfalso
      exact hB (heq.1 ▸ List.mem_cons_self)
  | cons a A ih =>
    cases B with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exfalso
      exact hA (heq.1.symm ▸ List.mem_cons_self)
    | cons b B =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      have hA' : x ∉ A := fun h => hA (List.mem_cons_of_mem _ h)
      have hB' : x ∉ B := fun h => hB (List.mem_cons_of_mem _ h)
      rw [ih hA' hB' htail]

private lemma split_first_mem {α : Type*} [DecidableEq α] {x : α} {L : List α} (hx : x ∈ L) :
    ∃ L₁ L₂, L = L₁ ++ x :: L₂ ∧ x ∉ L₁ := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hy : y = x
    · subst hy
      exact ⟨[], ys, rfl, List.not_mem_nil⟩
    · have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm hy)
      obtain ⟨L₁, L₂, hys, hno⟩ := ih hx'
      exact ⟨y :: L₁, L₂, by simp [hys], fun h =>
        (List.mem_cons.mp h).elim (fun hxy => hy hxy.symm) hno⟩

private lemma map_leftStar_flatMap {Sym : Type} (L : List (List Sym × List Sym)) :
    (L.map (fun p => (leftStar p.1, rightStar p.2))).flatMap Prod.fst =
      leftStar (L.flatMap Prod.fst) := by
  induction L with
  | nil => rfl
  | cons q qs ih => simp [List.flatMap_cons, leftStar_append, ih]

private lemma map_rightStar_flatMap {Sym : Type} (L : List (List Sym × List Sym)) :
    (L.map (fun p => (leftStar p.1, rightStar p.2))).flatMap Prod.snd =
      rightStar (L.flatMap Prod.snd) := by
  induction L with
  | nil => rfl
  | cons q qs ih => simp [List.flatMap_cons, rightStar_append, ih]

private lemma map_pullback {α β : Type*} (f : α → β) {S : List α} {L : List β}
    (hL : ∀ b ∈ L, b ∈ S.map f) :
    ∃ R : List α, (∀ a ∈ R, a ∈ S) ∧ L = R.map f := by
  induction L with
  | nil => exact ⟨[], fun _ h => (List.not_mem_nil h).elim, rfl⟩
  | cons b bs ih =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (hL b List.mem_cons_self)
    obtain ⟨R, hR, hbs⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    exact ⟨a :: R, fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ ha) (hR x),
      by simp [hbs]⟩

private lemma even_flatMap_rightStar {Sym : Type} {S : List (List Sym × List Sym)}
    {L : List (List (PCPSym Sym) × List (PCPSym Sym))}
    (hL : ∀ p ∈ L, p ∈ S.map (fun q => (leftStar q.1, rightStar q.2))) :
    Even (L.flatMap Prod.snd).length := by
  induction L with
  | nil => exact ⟨0, rfl⟩
  | cons p ps ih =>
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp (hL p List.mem_cons_self)
    obtain ⟨k, hk⟩ := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr))
    rw [List.flatMap_cons, List.length_append, rightStar_length]
    exact ⟨q.2.length + k, by omega⟩

private def mpcpToPCP {Sym : Type} (mp : MPCPInstance Sym) :
    List (List (PCPSym Sym) × List (PCPSym Sym)) :=
  (leftStar mp.start.1, .star :: rightStar mp.start.2) ::
  ([.star, .endSym], [.endSym]) ::
  mp.rest.map (fun p => (leftStar p.1, rightStar p.2))

private lemma mpcpToPCP_ne {Sym : Type} (mp : MPCPInstance Sym) :
    ∀ p ∈ mpcpToPCP mp, p.1 ≠ [] ∧ p.2 ≠ [] := by
  intro p hp
  simp only [mpcpToPCP, List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | rfl | ⟨q, hq, rfl⟩
  · exact ⟨leftStar_ne_nil mp.start_ne.1, List.cons_ne_nil _ _⟩
  · exact ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _⟩
  · have hqne := mp.rest_ne q hq
    exact ⟨leftStar_ne_nil hqne.1, rightStar_ne_nil hqne.2⟩

private lemma mpcp_iff_pcp {Sym : Type} (mp : MPCPInstance Sym) :
    HasMPCPSolution mp ↔ HasPCPSolution (mpcpToPCP mp) := by
  classical
  let startTile : List (PCPSym Sym) × List (PCPSym Sym) :=
    (leftStar mp.start.1, .star :: rightStar mp.start.2)
  let closeTile : List (PCPSym Sym) × List (PCPSym Sym) :=
    ([.star, .endSym], [.endSym])
  let regTiles := mp.rest.map (fun p => (leftStar p.1, rightStar p.2))
  constructor
  · rintro ⟨rest, hmem, heq⟩
    refine ⟨[startTile] ++ rest.map (fun p => (leftStar p.1, rightStar p.2)) ++ [closeTile],
      by simp, ?_, ?_, mpcpToPCP_ne mp⟩
    · intro p hp
      simp only [List.mem_append, List.mem_singleton, List.mem_map] at hp
      rcases hp with (rfl | ⟨q, hq, hqp⟩) | rfl
      · simp [mpcpToPCP, startTile]
      · simp only [mpcpToPCP, List.mem_cons, List.mem_map]
        right; right
        exact ⟨q, hmem q hq, hqp⟩
      · simp [mpcpToPCP, closeTile]
    · simp only [List.flatMap_append, List.flatMap_singleton, map_leftStar_flatMap,
        map_rightStar_flatMap, startTile, closeTile]
      have hL : leftStar mp.start.1 ++ leftStar (rest.flatMap Prod.fst) ++ [.star, .endSym] =
          (leftStar (mp.start.1 ++ rest.flatMap Prod.fst) ++ [.star]) ++ [.endSym] := by
        simp [leftStar_append, List.append_assoc]
      have hR : (.star :: rightStar mp.start.2) ++ rightStar (rest.flatMap Prod.snd) ++ [.endSym] =
          (.star :: rightStar (mp.start.2 ++ rest.flatMap Prod.snd)) ++ [.endSym] := by
        simp [rightStar_append, List.append_assoc]
      rw [hL, hR, heq, leftStar_concat_star]
  · rintro ⟨chosen, hne, hmem, heq, _⟩
    cases chosen with
    | nil => exact (hne rfl).elim
    | cons p₀ tail =>
      have hp₀ : p₀ ∈ mpcpToPCP mp := hmem p₀ List.mem_cons_self
      have hfst_head : ((p₀ :: tail).flatMap Prod.fst).head? = some .star := by
        have hp₀_fst : p₀.1.head? = some .star := by
          simp only [mpcpToPCP, List.mem_cons, List.mem_map] at hp₀
          rcases hp₀ with rfl | rfl | ⟨q, hq, rfl⟩
          · cases h : mp.start.1 with
            | nil => exact (mp.start_ne.1 h).elim
            | cons s _ => simp [leftStar]
          · rfl
          · cases h : q.1 with
            | nil => exact ((mp.rest_ne q hq).1 h).elim
            | cons s _ => simp [leftStar]
        cases h1 : p₀.1 with
        | nil => simp [h1] at hp₀_fst
        | cons a as =>
          simp only [h1, List.head?_cons, Option.some.injEq] at hp₀_fst
          subst hp₀_fst
          simp [List.flatMap_cons, h1]
      have hsnd_head : ((p₀ :: tail).flatMap Prod.snd).head? = some .star :=
        heq ▸ hfst_head
      have hp₀_eq : p₀ = startTile := by
        simp only [mpcpToPCP, List.mem_cons, List.mem_map] at hp₀
        rcases hp₀ with rfl | rfl | ⟨q, hq, rfl⟩
        · rfl
        · exfalso; simp [List.flatMap_cons] at hsnd_head
        · exfalso
          have hqne := (mp.rest_ne q hq).2
          cases h2 : q.2 with
          | nil => exact (hqne h2).elim
          | cons s _ => simp [List.flatMap_cons, rightStar, h2] at hsnd_head
      subst hp₀_eq
      have hclose_mem : closeTile ∈ tail := by
        by_contra hno
        have hall : ∀ p ∈ startTile :: tail,
            (∃ s, p.1.getLast? = some (.char s)) ∧ p.2.getLast? = some .star := by
          intro p hp
          have hpm : p ∈ mpcpToPCP mp := hmem p hp
          simp only [mpcpToPCP, List.mem_cons, List.mem_map] at hpm
          rcases hpm with rfl | rfl | ⟨q, hq, rfl⟩
          · refine ⟨?_, ?_⟩
            · obtain ⟨s, hs⟩ := leftStar_getLast_ne_star mp.start_ne.1
              exact ⟨s, by rw [List.getLast?_eq_some_getLast (leftStar_ne_nil mp.start_ne.1)]; exact congrArg some hs⟩
            · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
              cases h2 : mp.start.2 with
              | nil => exact (mp.start_ne.2 h2).elim
              | cons b bs =>
                have hrne : rightStar (b :: bs) ≠ [] := rightStar_ne_nil (List.cons_ne_nil _ _)
                rw [List.getLast_cons hrne]
                exact congrArg some (rightStar_getLast (List.cons_ne_nil _ _))
          · exfalso
            rcases List.mem_cons.mp hp with hst | htail
            · have hmem_end : .endSym ∈ closeTile.1 := by simp [closeTile]
              have hmem_end' : .endSym ∈ startTile.1 := hst ▸ hmem_end
              exact leftStar_no_endSym mp.start.1 hmem_end'
            · exact hno htail
          · have hqne := mp.rest_ne q hq
            refine ⟨?_, ?_⟩
            · obtain ⟨s, hs⟩ := leftStar_getLast_ne_star hqne.1
              exact ⟨s, by rw [List.getLast?_eq_some_getLast (leftStar_ne_nil hqne.1)]; exact congrArg some hs⟩
            · rw [List.getLast?_eq_some_getLast (rightStar_ne_nil hqne.2)]
              exact congrArg some (rightStar_getLast hqne.2)
        have hlast_fst : ∀ L : List (List (PCPSym Sym) × List (PCPSym Sym)),
            L ≠ [] → (∀ p ∈ L, ∃ s, p.1.getLast? = some (.char s)) →
            ∃ s, (L.flatMap Prod.fst).getLast? = some (.char s) := by
          intro L hLne hL
          induction L using List.reverseRecOn with
          | nil => exact (hLne rfl).elim
          | append_singleton L p _ =>
            obtain ⟨s, hs⟩ := hL p (by simp)
            have hpne : p.1 ≠ [] := fun h => by simp [h] at hs
            rw [List.flatMap_append, List.flatMap_singleton, List.getLast?_append_of_ne_nil _ hpne]
            exact ⟨s, hs⟩
        have hlast_snd : ∀ L : List (List (PCPSym Sym) × List (PCPSym Sym)),
            L ≠ [] → (∀ p ∈ L, p.2.getLast? = some .star) →
            (L.flatMap Prod.snd).getLast? = some .star := by
          intro L hLne hL
          induction L using List.reverseRecOn with
          | nil => exact (hLne rfl).elim
          | append_singleton L p _ =>
            have hp := hL p (by simp)
            have hpne : p.2 ≠ [] := fun h => by simp [h] at hp
            rw [List.flatMap_append, List.flatMap_singleton, List.getLast?_append_of_ne_nil _ hpne]
            exact hp
        obtain ⟨s, hs⟩ := hlast_fst (startTile :: tail) (List.cons_ne_nil _ _) (fun p hp => (hall p hp).1)
        have hst := hlast_snd (startTile :: tail) (List.cons_ne_nil _ _) (fun p hp => (hall p hp).2)
        rw [heq, hst] at hs
        cases hs
      obtain ⟨mid, after, rfl, hno_close⟩ := split_first_mem hclose_mem
      have hmid_mem : ∀ p ∈ mid, p ∈ startTile :: regTiles := by
        intro p hp
        have hpm : p ∈ mpcpToPCP mp := hmem p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
        simp only [mpcpToPCP, List.mem_cons, List.mem_map] at hpm
        rcases hpm with rfl | rfl | ⟨q, hq, rfl⟩
        · exact List.mem_cons_self
        · exact (hno_close hp).elim
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
      have hfst_no_end : .endSym ∉ (startTile :: mid).flatMap Prod.fst ++ [.star] := by
        intro h
        simp only [List.mem_append, List.mem_flatMap, List.mem_singleton] at h
        rcases h with ⟨p, hp, hmem_p⟩ | hst
        · have hp' : p ∈ startTile :: regTiles := by
            rcases List.mem_cons.mp hp with h | hpm
            · rw [h]; exact List.mem_cons_self
            · exact hmid_mem p hpm
          rcases List.mem_cons.mp hp' with hst | hpr
          · rw [hst] at hmem_p
            exact leftStar_no_endSym mp.start.1 hmem_p
          · rcases List.mem_map.mp hpr with ⟨q, _, hqp⟩
            rw [← hqp] at hmem_p
            exact leftStar_no_endSym q.1 hmem_p
        · cases hst
      have hsnd_no_end : .endSym ∉ (startTile :: mid).flatMap Prod.snd := by
        intro h
        simp only [List.mem_flatMap] at h
        rcases h with ⟨p, hp, hmem_p⟩
        have hp' : p ∈ startTile :: regTiles := by
          rcases List.mem_cons.mp hp with h | hpm
          · rw [h]; exact List.mem_cons_self
          · exact hmid_mem p hpm
        rcases List.mem_cons.mp hp' with hst | hpr
        · rw [hst] at hmem_p
          dsimp [startTile] at hmem_p
          rcases List.mem_cons.mp hmem_p with h1 | h2
          · cases h1
          · exact rightStar_no_endSym mp.start.2 h2
        · rcases List.mem_map.mp hpr with ⟨q, _, hqp⟩
          rw [← hqp] at hmem_p
          exact rightStar_no_endSym q.2 hmem_p
      have heq_prefix : (startTile :: mid).flatMap Prod.fst ++ [.star] =
          (startTile :: mid).flatMap Prod.snd := by
        apply append_endSym_eq hfst_no_end hsnd_no_end
        have h1 : (startTile :: (mid ++ closeTile :: after)).flatMap Prod.fst =
            ((startTile :: mid).flatMap Prod.fst ++ [.star]) ++
              .endSym :: after.flatMap Prod.fst := by
          simp [closeTile, List.flatMap_cons, List.flatMap_append, List.append_assoc]
        have h2 : (startTile :: (mid ++ closeTile :: after)).flatMap Prod.snd =
            (startTile :: mid).flatMap Prod.snd ++
              .endSym :: after.flatMap Prod.snd := by
          simp [closeTile, List.flatMap_cons, List.flatMap_append, List.append_assoc]
        rw [← h1, ← h2]
        exact heq
      have hfst_star : ∀ L : List (List (PCPSym Sym) × List (PCPSym Sym)),
          (∀ p ∈ L, p ∈ startTile :: regTiles) →
          Even (L.flatMap Prod.fst).length ∧
            ∀ i (hi : i < (L.flatMap Prod.fst).length),
              (L.flatMap Prod.fst)[i] = .star ↔ i % 2 = 0 := by
        intro L hL
        induction L with
        | nil => exact ⟨⟨0, rfl⟩, fun i hi => by simp at hi⟩
        | cons p L ih =>
          have hp_mem := hL p List.mem_cons_self
          have ⟨u, hu⟩ : ∃ u, p.1 = leftStar u := by
            rcases List.mem_cons.mp hp_mem with rfl | hpr
            · exact ⟨mp.start.1, rfl⟩
            · rcases List.mem_map.mp hpr with ⟨q, _, rfl⟩
              exact ⟨q.1, rfl⟩
          obtain ⟨⟨k, hk⟩, hstar⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
          have hflat : (p :: L).flatMap Prod.fst = leftStar u ++ L.flatMap Prod.fst := by
            rw [List.flatMap_cons, hu]
          have hlen_eq : ((p :: L).flatMap Prod.fst).length = 2 * u.length + (k + k) := by
            rw [hflat, List.length_append, leftStar_length, hk]
          refine ⟨⟨u.length + k, by omega⟩, fun i hi => ?_⟩
          have hi' : i < (leftStar u ++ L.flatMap Prod.fst).length := hflat ▸ hi
          have hget : ((p :: L).flatMap Prod.fst)[i]'hi =
              (leftStar u ++ L.flatMap Prod.fst)[i]'hi' := by
            simp only [hflat]
          rw [hget]
          by_cases hiu : i < (leftStar u).length
          · rw [List.getElem_append_left hiu]
            exact leftStar_getElem_star_iff u i hiu
          · have hge : (leftStar u).length ≤ i := le_of_not_gt hiu
            rw [List.getElem_append_right hge]
            have hiL : i - (leftStar u).length < (L.flatMap Prod.fst).length := by
              rw [List.length_append] at hi'
              omega
            have hge2 : 2 * u.length ≤ i := by rw [leftStar_length] at hge; exact hge
            have hsub_mod : (i - (leftStar u).length) % 2 = 0 ↔ i % 2 = 0 := by
              rw [leftStar_length]; omega
            rw [hstar (i - (leftStar u).length) hiL, hsub_mod]
      have hstart_not_mid : startTile ∉ mid := by
        intro hsm
        obtain ⟨m₁, m₂, rfl, hno_st⟩ := split_first_mem hsm
        have hm₁_reg : ∀ p ∈ m₁, p ∈ regTiles := fun p hp =>
          (List.mem_cons.mp (hmid_mem p (List.mem_append_left _ hp))).resolve_left
            (fun h => hno_st (h ▸ hp))
        have hm₁_even : Even (m₁.flatMap Prod.snd).length := even_flatMap_rightStar hm₁_reg
        obtain ⟨⟨k₁, hk₁⟩, hstar_fst⟩ := hfst_star (startTile :: (m₁ ++ startTile :: m₂))
          (fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact List.mem_cons_self
            · exact hmid_mem p hp')
        let A := (startTile :: m₁).flatMap Prod.snd
        let B := (startTile :: m₂).flatMap Prod.snd
        have hA_len : A.length % 2 = 1 := by
          dsimp [A]
          rw [List.flatMap_cons, List.length_append]
          simp only [startTile, List.length_cons, rightStar_length]
          obtain ⟨k, hk⟩ := hm₁_even
          omega
        have hB_head : B.head? = some .star := by
          simp [B, List.flatMap_cons, startTile]
        have hB_ne : B ≠ [] := fun h => by simp [h] at hB_head
        have heq_AB : (startTile :: (m₁ ++ startTile :: m₂)).flatMap Prod.fst ++ [.star] = A ++ B := by
          rw [heq_prefix]
          simp [A, B, List.flatMap_cons, List.flatMap_append, List.append_assoc]
        have hidx_lt : A.length < (A ++ B).length := by
          rw [List.length_append]
          exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil hB_ne)
        have hidx_star : (A ++ B)[A.length]'hidx_lt = .star := by
          have hB_eq : ∃ bs, B = .star :: bs := by
            cases hB : B with
            | nil => exact (hB_ne hB).elim
            | cons b bs =>
              rw [hB] at hB_head
              simp only [List.head?_cons, Option.some.injEq] at hB_head
              exact ⟨bs, hB_head ▸ rfl⟩
          obtain ⟨bs, hB_eq⟩ := hB_eq
          rw [List.getElem_append_right le_rfl]
          simp [hB_eq]
        have hidx_fst_lt : A.length < ((startTile :: (m₁ ++ startTile :: m₂)).flatMap Prod.fst ++ [(PCPSym.star : PCPSym Sym)]).length := by
          rw [heq_AB]; exact hidx_lt
        have hidx_fst : ((startTile :: (m₁ ++ startTile :: m₂)).flatMap Prod.fst ++ [(PCPSym.star : PCPSym Sym)])[A.length]'hidx_fst_lt = .star := by
          have hc : ∀ {xs ys : List (PCPSym Sym)} (he : xs = ys) (hi : A.length < xs.length),
              xs[A.length]'hi = ys[A.length]'(he ▸ hi) := fun he _ => by subst he; rfl
          rw [hc heq_AB hidx_fst_lt]
          exact hidx_star
        have hA_lt_or_eq : A.length < ((startTile :: (m₁ ++ startTile :: m₂)).flatMap Prod.fst).length ∨
            A.length = ((startTile :: (m₁ ++ startTile :: m₂)).flatMap Prod.fst).length := by
          rw [List.length_append, List.length_singleton] at hidx_fst_lt
          omega
        rcases hA_lt_or_eq with hlt | heq_len
        · have hidx_fst' : ((startTile :: (m₁ ++ startTile :: m₂)).flatMap Prod.fst)[A.length]'hlt = .star := by
            rw [← List.getElem_append_left hlt (bs := [(PCPSym.star : PCPSym Sym)])]
            exact hidx_fst
          have hmod := (hstar_fst A.length hlt).mp hidx_fst'
          omega
        · have hk₁' : ((startTile :: (m₁ ++ startTile :: m₂)).flatMap Prod.fst).length = k₁ + k₁ := hk₁
          omega
      have hmid_reg : ∀ p ∈ mid, p ∈ regTiles := fun p hp =>
        (List.mem_cons.mp (hmid_mem p hp)).resolve_left (fun h => hstart_not_mid (h ▸ hp))
      obtain ⟨rest, hrest_mem, rfl⟩ :=
        map_pullback (fun q : List Sym × List Sym => (leftStar q.1, rightStar q.2)) hmid_reg
      simp only [List.flatMap_cons, map_leftStar_flatMap, map_rightStar_flatMap, startTile,
        List.cons_append] at heq_prefix
      have heq_ls : leftStar (mp.start.1 ++ rest.flatMap Prod.fst) ++ [.star] =
          leftStar (mp.start.2 ++ rest.flatMap Prod.snd) ++ [.star] := by
        rw [leftStar_append, heq_prefix, ← rightStar_append, ← leftStar_concat_star]
      exact ⟨rest, hrest_mem, leftStar_inj (List.append_cancel_right heq_ls)⟩

-- Fixed-length binary encoding of finite PCP
section PCPToBinary

private def encodeFinSym (N : ℕ) (i : Fin N) : List Bool :=
  List.replicate (i.1 + 1) false ++ [true] ++ List.replicate (N - i.1) false

private lemma encodeFinSym_length (N : ℕ) (i : Fin N) :
    (encodeFinSym N i).length = N + 2 := by
  simp only [encodeFinSym, List.length_append, List.length_replicate, List.length_singleton]
  have := i.isLt
  omega

private lemma encodeFinSym_ne_nil (N : ℕ) (i : Fin N) :
    encodeFinSym N i ≠ [] := by
  intro h
  have := encodeFinSym_length N i
  rw [h] at this
  simp at this

private lemma encodeFinSym_inj (N : ℕ) : Function.Injective (encodeFinSym N) := by
  intro i j h
  have hi : (encodeFinSym N i)[i.1 + 1]? = some true := by
    simp [encodeFinSym]
  have hj : (encodeFinSym N j)[j.1 + 1]? = some true := by
    simp [encodeFinSym]
  have hij : i.1 = j.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · rw [h] at hi
      have hlt : i.1 + 1 < (List.replicate (j.1 + 1) false).length := by simp [h1]
      rw [encodeFinSym, List.append_assoc, List.getElem?_append_left hlt] at hi
      simp [h1] at hi
    · rw [← h] at hj
      have hlt : j.1 + 1 < (List.replicate (i.1 + 1) false).length := by simp [h2]
      rw [encodeFinSym, List.append_assoc, List.getElem?_append_left hlt] at hj
      simp [h2] at hj
  exact Fin.ext hij

private def encodeSymList {Sym : Type} [Fintype Sym] (e : Sym ≃ Fin (Fintype.card Sym))
    (u : List Sym) : List Bool :=
  u.flatMap (fun s => encodeFinSym (Fintype.card Sym) (e s))

private lemma encodeSymList_append {Sym : Type} [Fintype Sym]
    (e : Sym ≃ Fin (Fintype.card Sym)) (u v : List Sym) :
    encodeSymList e (u ++ v) = encodeSymList e u ++ encodeSymList e v :=
  List.flatMap_append

private lemma encodeSymList_ne_nil {Sym : Type} [Fintype Sym]
    (e : Sym ≃ Fin (Fintype.card Sym)) {u : List Sym} (hu : u ≠ []) :
    encodeSymList e u ≠ [] := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons s _ =>
    simp [encodeSymList, List.flatMap_cons, encodeFinSym_ne_nil]

private lemma encodeSymList_inj {Sym : Type} [Fintype Sym]
    (e : Sym ≃ Fin (Fintype.card Sym)) : Function.Injective (encodeSymList e) := by
  intro u v h
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons s vs =>
      have hne := encodeSymList_ne_nil e (List.cons_ne_nil s vs)
      exact (hne (by simpa [encodeSymList] using h.symm)).elim
  | cons a u ih =>
    cases v with
    | nil =>
      have hne := encodeSymList_ne_nil e (List.cons_ne_nil a u)
      exact (hne (by simpa [encodeSymList] using h)).elim
    | cons b v =>
      simp only [encodeSymList, List.flatMap_cons] at h
      have heq_head : encodeFinSym (Fintype.card Sym) (e a) =
          encodeFinSym (Fintype.card Sym) (e b) := by
        have ht := congrArg (List.take (Fintype.card Sym + 2)) h
        simpa [encodeFinSym_length] using ht
      have heq_tail : u.flatMap (fun s => encodeFinSym (Fintype.card Sym) (e s)) =
          v.flatMap (fun s => encodeFinSym (Fintype.card Sym) (e s)) := by
        rw [heq_head] at h
        exact List.append_cancel_left h
      have hab : a = b := e.injective (encodeFinSym_inj _ heq_head)
      rw [hab, ih heq_tail]

private lemma map_encodeSymList_flatMap_fst {Sym : Type} [Fintype Sym]
    (e : Sym ≃ Fin (Fintype.card Sym)) (L : List (List Sym × List Sym)) :
    (L.map (fun p => (encodeSymList e p.1, encodeSymList e p.2))).flatMap Prod.fst =
      encodeSymList e (L.flatMap Prod.fst) := by
  induction L with
  | nil => rfl
  | cons p ps ih => simp [List.flatMap_cons, encodeSymList_append, ih]

private lemma map_encodeSymList_flatMap_snd {Sym : Type} [Fintype Sym]
    (e : Sym ≃ Fin (Fintype.card Sym)) (L : List (List Sym × List Sym)) :
    (L.map (fun p => (encodeSymList e p.1, encodeSymList e p.2))).flatMap Prod.snd =
      encodeSymList e (L.flatMap Prod.snd) := by
  induction L with
  | nil => rfl
  | cons p ps ih => simp [List.flatMap_cons, encodeSymList_append, ih]

private lemma idxs_flatMap_fst {α : Type*} (L : List (List α × List α)) (idxs : List (Fin L.length)) :
    (idxs.flatMap fun i => (L[i]).1) = (idxs.map fun i => L[i]).flatMap Prod.fst := by
  induction idxs with
  | nil => rfl
  | cons i is ih => rw [List.flatMap_cons, List.map_cons, List.flatMap_cons, ih]

private lemma idxs_flatMap_snd {α : Type*} (L : List (List α × List α)) (idxs : List (Fin L.length)) :
    (idxs.flatMap fun i => (L[i]).2) = (idxs.map fun i => L[i]).flatMap Prod.snd := by
  induction idxs with
  | nil => rfl
  | cons i is ih => rw [List.flatMap_cons, List.map_cons, List.flatMap_cons, ih]

private lemma hasPCPSolution_map_encode {Sym : Type} [Fintype Sym]
    (e : Sym ≃ Fin (Fintype.card Sym))
    (tiles : List (List Sym × List Sym)) :
    HasPCPSolution tiles ↔
      HasBinaryPCPSolution (tiles.map fun p => (encodeSymList e p.1, encodeSymList e p.2)) := by
  let binTiles : BinaryPCPInstance :=
    tiles.map fun p => (encodeSymList e p.1, encodeSymList e p.2)
  constructor
  · rintro ⟨chosen, hne, hmem, heq, htiles_ne⟩
    have hchosen_idxs : ∀ L : List (List Sym × List Sym),
        (∀ p ∈ L, p ∈ tiles) →
        ∃ idxs : List (Fin binTiles.length),
          idxs.map (fun i => binTiles[i]) =
            L.map (fun p => (encodeSymList e p.1, encodeSymList e p.2)) := by
      intro L hL
      induction L with
      | nil => exact ⟨[], rfl⟩
      | cons p ps ih =>
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hL p List.mem_cons_self)
        obtain ⟨idxs, hidxs⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        let i : Fin binTiles.length := ⟨k, by simp [binTiles, hk]⟩
        refine ⟨i :: idxs, ?_⟩
        simp only [List.map_cons, List.cons.injEq]
        refine ⟨?_, hidxs⟩
        simp [binTiles, i, hget]
    obtain ⟨idxs, hidxs⟩ := hchosen_idxs chosen hmem
    refine ⟨idxs, ?_, ?_, ?_⟩
    · intro h0
      rw [h0, List.map_nil] at hidxs
      cases chosen with
      | nil => exact hne rfl
      | cons _ _ => simp at hidxs
    · rw [idxs_flatMap_fst binTiles idxs, idxs_flatMap_snd binTiles idxs, hidxs,
        map_encodeSymList_flatMap_fst, map_encodeSymList_flatMap_snd, heq]
    · intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact ⟨encodeSymList_ne_nil e (htiles_ne q hq).1,
        encodeSymList_ne_nil e (htiles_ne q hq).2⟩
  · rintro ⟨idxs, hne, heq, hbin_ne⟩
    have hex_chosen : ∀ L : List (Fin binTiles.length),
        ∃ chosen : List (List Sym × List Sym),
          (∀ p ∈ chosen, p ∈ tiles) ∧
          L.map (fun i => binTiles[i]) =
            chosen.map (fun p => (encodeSymList e p.1, encodeSymList e p.2)) := by
      intro L
      induction L with
      | nil => exact ⟨[], ⟨by simp, rfl⟩⟩
      | cons i is ih =>
        have hi : i.1 < tiles.length := by simpa [binTiles] using i.isLt
        obtain ⟨ps, hps, hmap⟩ := ih
        refine ⟨tiles[i.1] :: ps, fun q hq =>
          (List.mem_cons.mp hq).elim (fun h => h ▸ List.getElem_mem hi) (hps q), ?_⟩
        simp only [List.map_cons, List.cons.injEq]
        exact ⟨by simp [binTiles], hmap⟩
    obtain ⟨chosen, hmem, hmap⟩ := hex_chosen idxs
    refine ⟨chosen, ?_, hmem, ?_, ?_⟩
    · intro h0
      rw [h0, List.map_nil] at hmap
      cases idxs with
      | nil => exact hne rfl
      | cons _ _ => simp at hmap
    · apply encodeSymList_inj e
      rw [← map_encodeSymList_flatMap_fst, ← map_encodeSymList_flatMap_snd, ← hmap]
      rw [← idxs_flatMap_fst binTiles idxs, ← idxs_flatMap_snd binTiles idxs]
      exact heq
    · intro q hq
      have hq' := hbin_ne (encodeSymList e q.1, encodeSymList e q.2)
        (List.mem_map.mpr ⟨q, hq, rfl⟩)
      constructor
      · intro h1; apply hq'.1; simp [encodeSymList, h1]
      · intro h2; apply hq'.2; simp [encodeSymList, h2]

end PCPToBinary

-- Concrete `OneSidedTM Bool` → `MPCP` construction
section TMToMPCP

open Classical in
private noncomputable def tmRestTiles (M : OneSidedTM Bool) :
    List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)) :=
  let allΓ : List M.Γ := (Finset.univ : Finset M.Γ).toList
  let allQ : List M.State := (Finset.univ : Finset M.State).toList
  let copyTiles : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)) :=
    [([.delim], [.delim]), ([.wall], [.wall])] ++ allΓ.map (fun a => ([.tape a], [.tape a]))
  let stepZeroTiles :=
    allQ.flatMap fun q => allΓ.filterMap fun a =>
      match M.step q true a with
      | some (q', a', .stay) => some ([.wall, .state q, .tape a], [.wall, .state q', .tape a'])
      | some (q', a', .right) => some ([.wall, .state q, .tape a], [.wall, .tape a', .state q'])
      | _ => none
  let stepPosTiles :=
    allΓ.flatMap fun c => allQ.flatMap fun q => allΓ.filterMap fun a =>
      match M.step q false a with
      | some (q', a', .stay) => some ([.tape c, .state q, .tape a], [.tape c, .state q', .tape a'])
      | some (q', a', .right) => some ([.tape c, .state q, .tape a], [.tape c, .tape a', .state q'])
      | some (q', a', .left) => some ([.tape c, .state q, .tape a], [.state q', .tape c, .tape a'])
      | none => none
  let stepEndTiles :=
    allΓ.flatMap fun c => allQ.filterMap fun q =>
      match M.step q false M.blank with
      | some (q', a', .stay) => some ([.tape c, .state q, .delim], [.tape c, .state q', .tape a', .delim])
      | some (q', a', .right) => some ([.tape c, .state q, .delim], [.tape c, .tape a', .state q', .delim])
      | some (q', a', .left) => some ([.tape c, .state q, .delim], [.state q', .tape c, .tape a', .delim])
      | none => none
  let acceptTiles :=
    allΓ.map (fun c => ([.tape c, .state M.accept], [.state M.accept])) ++
    allΓ.map (fun a => ([.state M.accept, .tape a], [.state M.accept])) ++
    [([.wall, .state M.accept, .delim], [.endMark]), ([.endMark, .endMark], [.endMark])]
  copyTiles ++ stepZeroTiles ++ stepPosTiles ++ stepEndTiles ++ acceptTiles

private lemma tmRestTiles_ne (M : OneSidedTM Bool) :
    ∀ p ∈ tmRestTiles M, p.1 ≠ [] ∧ p.2 ≠ [] := by
  intro p hp
  dsimp [tmRestTiles] at hp
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map,
    List.mem_flatMap, List.mem_filterMap, or_assoc] at hp
  rcases hp with rfl | rfl | ⟨_, _, h⟩ | ⟨q, _, a, _, h⟩ | ⟨c, _, q, _, a, _, h⟩ |
    ⟨c, _, q, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | rfl | rfl
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩
  · rw [← h]; exact ⟨by simp, by simp⟩
  · split at h <;> cases h <;> exact ⟨by simp, by simp⟩
  · split at h <;> cases h <;> exact ⟨by simp, by simp⟩
  · split at h <;> cases h <;> exact ⟨by simp, by simp⟩
  · rw [← h]; exact ⟨by simp, by simp⟩
  · rw [← h]; exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩
  · exact ⟨by simp, by simp⟩

private noncomputable def tmToMPCP (M : OneSidedTM Bool) (w : List Bool) :
    MPCPInstance (MPCPSym M.State M.Γ) where
  start := ([.delim],
    [.delim, .wall, .state M.start] ++ w.map (fun b => .tape (M.embed b)) ++ [.tape M.blank, .delim])
  rest := tmRestTiles M
  start_ne := ⟨by simp, by simp⟩
  rest_ne := tmRestTiles_ne M

private lemma mem_tmRestTiles_delim (M : OneSidedTM Bool) :
    ([.delim], [.delim]) ∈ tmRestTiles M := by
  simp [tmRestTiles]

private lemma mem_tmRestTiles_wall (M : OneSidedTM Bool) :
    ([.wall], [.wall]) ∈ tmRestTiles M := by
  simp [tmRestTiles]

private lemma mem_tmRestTiles_tape (M : OneSidedTM Bool) (a : M.Γ) :
    ([.tape a], [.tape a]) ∈ tmRestTiles M := by
  simp [tmRestTiles]

private lemma mem_tmRestTiles_stepZero (M : OneSidedTM Bool)
    {q q' : M.State} {a a' : M.Γ} {d : TMDir}
    (h : M.step q true a = some (q', a', d)) :
    ([.wall, .state q, .tape a],
      match d with
      | .stay => [.wall, .state q', .tape a']
      | .right => [.wall, .tape a', .state q']
      | .left => []) ∈ tmRestTiles M := by
  have hd : d ≠ .left := M.no_left_at_zero q a q' a' d h
  simp only [tmRestTiles, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    Finset.mem_toList, Finset.mem_univ, true_and]
  left; left; left; right
  cases d with
  | left => exact (hd rfl).elim
  | stay => exact ⟨q, a, by simp [h]⟩
  | right => exact ⟨q, a, by simp [h]⟩

private lemma mem_tmRestTiles_stepPos (M : OneSidedTM Bool)
    {c a a' : M.Γ} {q q' : M.State} {d : TMDir}
    (h : M.step q false a = some (q', a', d)) :
    ([.tape c, .state q, .tape a],
      match d with
      | .stay => [.tape c, .state q', .tape a']
      | .right => [.tape c, .tape a', .state q']
      | .left => [.state q', .tape c, .tape a']) ∈ tmRestTiles M := by
  simp only [tmRestTiles, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    Finset.mem_toList, Finset.mem_univ, true_and]
  left; left; right
  cases d with
  | stay => exact ⟨c, q, a, by simp [h]⟩
  | right => exact ⟨c, q, a, by simp [h]⟩
  | left => exact ⟨c, q, a, by simp [h]⟩

private lemma mem_tmRestTiles_stepEnd (M : OneSidedTM Bool)
    {c a' : M.Γ} {q q' : M.State} {d : TMDir}
    (h : M.step q false M.blank = some (q', a', d)) :
    ([.tape c, .state q, .delim],
      match d with
      | .stay => [.tape c, .state q', .tape a', .delim]
      | .right => [.tape c, .tape a', .state q', .delim]
      | .left => [.state q', .tape c, .tape a', .delim]) ∈ tmRestTiles M := by
  simp only [tmRestTiles, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    Finset.mem_toList, Finset.mem_univ, true_and]
  left; right
  cases d with
  | stay => exact ⟨c, q, by simp [h]⟩
  | right => exact ⟨c, q, by simp [h]⟩
  | left => exact ⟨c, q, by simp [h]⟩

private lemma mem_tmRestTiles_eatLeft (M : OneSidedTM Bool) (c : M.Γ) :
    ([.tape c, .state M.accept], [.state M.accept]) ∈ tmRestTiles M := by
  simp [tmRestTiles]

private lemma mem_tmRestTiles_eatRight (M : OneSidedTM Bool) (a : M.Γ) :
    ([.state M.accept, .tape a], [.state M.accept]) ∈ tmRestTiles M := by
  simp [tmRestTiles]

private lemma mem_tmRestTiles_collapse (M : OneSidedTM Bool) :
    ([.wall, .state M.accept, .delim], [.endMark]) ∈ tmRestTiles M := by
  simp [tmRestTiles]

private lemma mem_tmRestTiles_close (M : OneSidedTM Bool) :
    ([.endMark, .endMark], [.endMark]) ∈ tmRestTiles M := by
  simp [tmRestTiles]

private def cfgStr (M : OneSidedTM Bool) (c : M.Cfg) (L : ℕ) : List (MPCPSym M.State M.Γ) :=
  [.wall] ++
  ((List.range c.head).map fun i => .tape (c.tape i)) ++
  [.state c.state] ++
  ((List.range (L - c.head)).map fun i => .tape (c.tape (c.head + i))) ++
  [.delim]

private lemma cfgStr_init (M : OneSidedTM Bool) (w : List Bool) :
    (tmToMPCP M w).start.2 = [.delim] ++ cfgStr M (M.initCfg w) (w.length + 1) := by
  simp only [tmToMPCP, cfgStr, OneSidedTM.initCfg, List.range_zero, List.map_nil,
    List.append_nil, Nat.sub_zero, Nat.zero_add, List.range_succ, List.map_append,
    List.map_singleton, OneSidedTM.initTape]
  have hw : (List.range w.length).map (fun i =>
      (MPCPSym.tape (if h : i < w.length then M.embed w[i] else M.blank) : MPCPSym M.State M.Γ)) =
      w.map (fun b => .tape (M.embed b)) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp [h1]
  have hw_end : (if h : w.length < w.length then M.embed w[w.length] else M.blank) = M.blank := by
    simp
  rw [hw, hw_end]
  simp [List.append_assoc]

private lemma tm_runSteps_add {Γ₀ : Type} (M : OneSidedTM Γ₀) (t₁ t₂ : ℕ) (c : M.Cfg) :
    M.runSteps (t₁ + t₂) c = (M.runSteps t₁ c).bind (M.runSteps t₂) := by
  induction t₁ generalizing c with
  | zero => simp [OneSidedTM.runSteps]
  | succ t₁ ih =>
    rw [Nat.add_right_comm, OneSidedTM.runSteps, OneSidedTM.runSteps]
    cases M.stepCfg c with
    | none => rfl
    | some c' => exact ih c'

private lemma map_copy_fst {Q Γ : Type} (ts : List Γ) :
    (ts.map (fun a => ([MPCPSym.tape a], [MPCPSym.tape a]) : Γ →
      List (MPCPSym Q Γ) × List (MPCPSym Q Γ))).flatMap Prod.fst = ts.map .tape := by
  induction ts with
  | nil => rfl
  | cons a ts ih => simp [List.flatMap_cons, ih]

private lemma map_copy_snd {Q Γ : Type} (ts : List Γ) :
    (ts.map (fun a => ([MPCPSym.tape a], [MPCPSym.tape a]) : Γ →
      List (MPCPSym Q Γ) × List (MPCPSym Q Γ))).flatMap Prod.snd = ts.map .tape := by
  induction ts with
  | nil => rfl
  | cons a ts ih => simp [List.flatMap_cons, ih]

-- Completeness helper: one TM step simulated by MPCP tiles
private lemma mpcp_complete_step (M : OneSidedTM Bool) {c c' : M.Cfg} {L : ℕ}
    (hL : 1 ≤ L) (hle : c.head ≤ L) (hblank : ∀ i ≥ L, c.tape i = M.blank)
    (hstep : M.stepCfg c = some c') :
    ∃ (L' : ℕ) (pref : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ))),
      (∀ p ∈ pref, p ∈ tmRestTiles M) ∧
      1 ≤ L' ∧ c'.head ≤ L' ∧ (∀ i ≥ L', c'.tape i = M.blank) ∧
      pref.flatMap Prod.fst = cfgStr M c L ∧
      pref.flatMap Prod.snd = cfgStr M c' L' := by
  dsimp [OneSidedTM.stepCfg] at hstep
  cases hs : M.step c.state (decide (c.head = 0)) (c.tape c.head) with
  | none => rw [hs] at hstep; cases hstep
  | some val =>
    rcases val with ⟨q', a', d⟩
    rw [hs] at hstep
    simp only [Option.some.injEq] at hstep
    subst c'
    by_cases h0 : c.head = 0
    · have h0d : decide (c.head = 0) = true := decide_eq_true h0
      rw [h0d] at hs
      have hs0 : M.step c.state true (c.tape 0) = some (q', a', d) := h0 ▸ hs
      have hd : d ≠ .left := M.no_left_at_zero _ _ _ _ _ hs0
      let stepTile : List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ) :=
        ([.wall, .state c.state, .tape (c.tape 0)],
          match d with
          | .stay => [.wall, .state q', .tape a']
          | .right => [.wall, .tape a', .state q']
          | .left => [])
      let tailCopy : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)) :=
        (List.range (L - 1)).map fun i => ([.tape (c.tape (1 + i))], [.tape (c.tape (1 + i))])
      let pref : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)) :=
        [stepTile] ++ tailCopy ++ [([.delim], [.delim])]
      refine ⟨L, pref, ?_, hL, ?_, ?_, ?_, ?_⟩
      · intro p hp
        simp only [pref, List.mem_append, List.mem_singleton, tailCopy, List.mem_map] at hp
        rcases hp with (rfl | ⟨i, _, rfl⟩) | rfl
        · cases d with
          | left => exact (hd rfl).elim
          | stay => exact mem_tmRestTiles_stepZero M hs0
          | right => exact mem_tmRestTiles_stepZero M hs0
        · exact mem_tmRestTiles_tape M _
        · exact mem_tmRestTiles_delim M
      · cases d with
        | left => exact (hd rfl).elim
        | stay => simp only [h0]; omega
        | right => simp only [h0]; omega
      · intro i hi
        change Function.update c.tape c.head a' i = M.blank
        rw [Function.update_of_ne (by omega)]
        exact hblank i hi
      · have htail_fst : tailCopy.flatMap Prod.fst =
            (List.range (L - 1)).map (fun i => MPCPSym.tape (c.tape (1 + i))) := by
          simpa [tailCopy, List.map_map, Function.comp_def] using
            map_copy_fst (Q := M.State) ((List.range (L - 1)).map fun i => c.tape (1 + i))
        have hrange : List.range (L - 0) = 0 :: (List.range (L - 1)).map (1 + ·) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
          rw [Nat.sub_zero, Nat.add_comm 1 m, List.range_succ_eq_map]
          simp [Nat.add_comm]
        simp only [pref, List.flatMap_append, List.flatMap_singleton, htail_fst, stepTile]
        simp only [cfgStr, h0, List.range_zero, List.map_nil, List.append_nil]
        rw [hrange]
        simp [List.map_map, Function.comp_def]
      · have htail_snd : tailCopy.flatMap Prod.snd =
            (List.range (L - 1)).map (fun i => MPCPSym.tape (c.tape (1 + i))) := by
          simpa [tailCopy, List.map_map, Function.comp_def] using
            map_copy_snd (Q := M.State) ((List.range (L - 1)).map fun i => c.tape (1 + i))
        simp only [pref, List.flatMap_append, List.flatMap_singleton, htail_snd, stepTile]
        cases d with
        | left => exact (hd rfl).elim
        | stay =>
          simp only [cfgStr, h0, List.range_zero, List.map_nil, List.append_nil]
          have hrange : (List.range (L - 0)).map (fun i =>
              (MPCPSym.tape (Function.update c.tape 0 a' (0 + i)) : MPCPSym M.State M.Γ)) =
              .tape a' :: (List.range (L - 1)).map (fun i => .tape (c.tape (1 + i))) := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
            rw [Nat.sub_zero, Nat.add_comm 1 m, List.range_succ_eq_map]
            simp only [List.map_cons, Nat.zero_add, Function.update_self, List.map_map,
              Function.comp_def, List.cons.injEq, true_and]
            congr 1
            funext i
            rw [show i.succ = 1 + i by omega, Function.update_of_ne (by omega)]
          rw [hrange]
          simp
        | right =>
          simp only [cfgStr, h0, Nat.zero_add]
          have h1 : (List.range 1).map (fun i =>
              (MPCPSym.tape (Function.update c.tape 0 a' i) : MPCPSym M.State M.Γ)) =
              [.tape a'] := by
            simp [List.range_one]
          have h2 : (List.range (L - 1)).map (fun i =>
              (MPCPSym.tape (Function.update c.tape 0 a' (1 + i)) : MPCPSym M.State M.Γ)) =
              (List.range (L - 1)).map (fun i => .tape (c.tape (1 + i))) := by
            congr 1
            funext i
            rw [Function.update_of_ne (by omega)]
          rw [h1, h2]
          simp
    · have h0d : decide (c.head = 0) = false := decide_eq_false h0
      rw [h0d] at hs
      obtain ⟨h, hh⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hh' : c.head = h + 1 := hh
      let leftCopy : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)) :=
        (List.range h).map fun i => ([.tape (c.tape i)], [.tape (c.tape i)])
      by_cases hlt : c.head < L
      · have hsh : M.step c.state false (c.tape (h + 1)) = some (q', a', d) := hh' ▸ hs
        let stepTile : List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ) :=
          ([.tape (c.tape h), .state c.state, .tape (c.tape (h + 1))],
            match d with
            | .stay => [.tape (c.tape h), .state q', .tape a']
            | .right => [.tape (c.tape h), .tape a', .state q']
            | .left => [.state q', .tape (c.tape h), .tape a'])
        let rightCopy : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)) :=
          (List.range (L - (h + 2))).map fun i =>
            ([.tape (c.tape (h + 2 + i))], [.tape (c.tape (h + 2 + i))])
        let pref : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)) :=
          [([.wall], [.wall])] ++ leftCopy ++ [stepTile] ++ rightCopy ++ [([.delim], [.delim])]
        refine ⟨L, pref, ?_, hL, ?_, ?_, ?_, ?_⟩
        · intro p hp
          simp only [pref, List.mem_append, List.mem_singleton, leftCopy, rightCopy,
            List.mem_map] at hp
          rcases hp with (((rfl | ⟨i, _, rfl⟩) | rfl) | ⟨i, _, rfl⟩) | rfl
          · exact mem_tmRestTiles_wall M
          · exact mem_tmRestTiles_tape M _
          · cases d <;> exact mem_tmRestTiles_stepPos M hsh
          · exact mem_tmRestTiles_tape M _
          · exact mem_tmRestTiles_delim M
        · cases d <;> simp only [] <;> omega
        · intro i hi
          change Function.update c.tape c.head a' i = M.blank
          rw [Function.update_of_ne (by omega)]
          exact hblank i hi
        · have hl_fst : leftCopy.flatMap Prod.fst =
              (List.range h).map (fun i => MPCPSym.tape (c.tape i)) := by
            simpa [leftCopy, List.map_map, Function.comp_def] using
              map_copy_fst (Q := M.State) ((List.range h).map fun i => c.tape i)
          have hr_fst : rightCopy.flatMap Prod.fst =
              (List.range (L - (h + 2))).map (fun i => MPCPSym.tape (c.tape (h + 2 + i))) := by
            simpa [rightCopy, List.map_map, Function.comp_def] using
              map_copy_fst (Q := M.State) ((List.range (L - (h + 2))).map fun i => c.tape (h + 2 + i))
          simp only [pref, List.flatMap_append, List.flatMap_singleton, hl_fst, hr_fst, stepTile]
          have hleft : (List.range c.head).map (fun i => (MPCPSym.tape (c.tape i) : MPCPSym M.State M.Γ)) =
              (List.range h).map (fun i => .tape (c.tape i)) ++ [.tape (c.tape h)] := by
            rw [hh', List.range_succ, List.map_append, List.map_singleton]
          have hright : (List.range (L - c.head)).map (fun i =>
              (MPCPSym.tape (c.tape (c.head + i)) : MPCPSym M.State M.Γ)) =
              .tape (c.tape (h + 1)) ::
                (List.range (L - (h + 2))).map (fun i => .tape (c.tape (h + 2 + i))) := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show h + 2 ≤ L by omega)
            have hL1 : L - c.head = m + 1 := by omega
            have hL2 : L - (h + 2) = m := by omega
            rw [hL1, hL2, List.range_succ_eq_map]
            simp only [hh', List.map_cons, Nat.add_zero, List.map_map, Function.comp_def,
              List.cons.injEq, true_and]
            congr 1
            funext i
            rw [show h + 1 + i.succ = h + 2 + i by omega]
          simp only [cfgStr]
          rw [hleft, hright, ← hh']
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        · have hl_snd : leftCopy.flatMap Prod.snd =
              (List.range h).map (fun i => MPCPSym.tape (c.tape i)) := by
            simpa [leftCopy, List.map_map, Function.comp_def] using
              map_copy_snd (Q := M.State) ((List.range h).map fun i => c.tape i)
          have hr_snd : rightCopy.flatMap Prod.snd =
              (List.range (L - (h + 2))).map (fun i => MPCPSym.tape (c.tape (h + 2 + i))) := by
            simpa [rightCopy, List.map_map, Function.comp_def] using
              map_copy_snd (Q := M.State) ((List.range (L - (h + 2))).map fun i => c.tape (h + 2 + i))
          simp only [pref, List.flatMap_append, List.flatMap_singleton, hl_snd, hr_snd, stepTile]
          have hl_upd : (List.range h).map (fun i =>
              (MPCPSym.tape (Function.update c.tape c.head a' i) : MPCPSym M.State M.Γ)) =
              (List.range h).map (fun i => .tape (c.tape i)) := by
            apply List.map_congr_left
            intro i hi
            rw [List.mem_range] at hi
            rw [Function.update_of_ne (by omega)]
          have hr_upd : (List.range (L - (h + 2))).map (fun i =>
              (MPCPSym.tape (Function.update c.tape c.head a' (h + 2 + i)) : MPCPSym M.State M.Γ)) =
              (List.range (L - (h + 2))).map (fun i => .tape (c.tape (h + 2 + i))) := by
            apply List.map_congr_left
            intro i _
            rw [Function.update_of_ne (by omega)]
          cases d with
          | stay =>
            simp only [cfgStr, hh']
            have hL1 : (List.range (L - (h + 1))).map (fun i =>
                (MPCPSym.tape (Function.update c.tape (h + 1) a' (h + 1 + i)) : MPCPSym M.State M.Γ)) =
                .tape a' :: (List.range (L - (h + 2))).map (fun i => .tape (c.tape (h + 2 + i))) := by
              obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show h + 2 ≤ L by omega)
              have he1 : L - (h + 1) = m + 1 := by omega
              have he2 : L - (h + 2) = m := by omega
              rw [he1, he2, List.range_succ_eq_map]
              simp only [List.map_cons, Nat.add_zero, Function.update_self, List.map_map,
                Function.comp_def, List.cons.injEq, true_and]
              congr 1
              funext i
              rw [Function.update_of_ne (by omega)]
              congr 2
              omega
            rw [List.range_succ, List.map_append, List.map_singleton]
            simp only [← hh', Function.update_of_ne (show h ≠ c.head by omega), hl_upd]
            rw [hh', hL1]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          | right =>
            simp only [cfgStr, hh']
            have h1 : (List.range (h + 1 + 1)).map (fun i =>
                (MPCPSym.tape (Function.update c.tape (h + 1) a' i) : MPCPSym M.State M.Γ)) =
                (List.range h).map (fun i => .tape (c.tape i)) ++ [.tape (c.tape h), .tape a'] := by
              rw [List.range_succ, List.range_succ, List.map_append, List.map_append,
                List.map_singleton, List.map_singleton]
              rw [← hh', hl_upd, Function.update_of_ne (show h ≠ c.head by omega),
                Function.update_self]
              simp only [List.append_assoc, List.cons_append, List.nil_append]
            rw [h1, show h + 1 + 1 = h + 2 by rfl, ← hh', hr_upd]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          | left =>
            simp only [cfgStr, hh', Nat.add_sub_cancel]
            have h1 : (List.range (L - h)).map (fun i =>
                (MPCPSym.tape (Function.update c.tape (h + 1) a' (h + i)) : MPCPSym M.State M.Γ)) =
                [.tape (c.tape h), .tape a'] ++
                  (List.range (L - (h + 2))).map (fun i => .tape (c.tape (h + 2 + i))) := by
              obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show h + 2 ≤ L by omega)
              have he1 : L - h = m + 2 := by omega
              have he2 : L - (h + 2) = m := by omega
              rw [he1, he2, List.range_succ_eq_map, List.range_succ_eq_map]
              simp only [List.map_cons, Nat.add_zero, Function.update_of_ne (show h ≠ h + 1 by omega),
                List.map_map, Function.comp_def, Function.update_self, List.cons_append,
                List.cons.injEq, true_and]
              congr 1
              funext i
              rw [Function.update_of_ne (by omega)]
              congr 2
              omega
            rw [← hh', hl_upd, hh', h1]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
      · have hceq : c.head = L := by omega
        have hblank_c : c.tape c.head = M.blank := hblank c.head (by omega)
        have hsh : M.step c.state false M.blank = some (q', a', d) := hblank_c ▸ hs
        let stepTile : List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ) :=
          ([.tape (c.tape h), .state c.state, .delim],
            match d with
            | .stay => [.tape (c.tape h), .state q', .tape a', .delim]
            | .right => [.tape (c.tape h), .tape a', .state q', .delim]
            | .left => [.state q', .tape (c.tape h), .tape a', .delim])
        let pref : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)) :=
          [([.wall], [.wall])] ++ leftCopy ++ [stepTile]
        refine ⟨L + 1, pref, ?_, by omega, ?_, ?_, ?_, ?_⟩
        · intro p hp
          simp only [pref, List.mem_append, List.mem_singleton, leftCopy, List.mem_map] at hp
          rcases hp with (rfl | ⟨i, _, rfl⟩) | rfl
          · exact mem_tmRestTiles_wall M
          · exact mem_tmRestTiles_tape M _
          · cases d <;> exact mem_tmRestTiles_stepEnd M hsh
        · cases d <;> simp only [] <;> omega
        · intro i hi
          change Function.update c.tape c.head a' i = M.blank
          rw [Function.update_of_ne (by omega)]
          exact hblank i (by omega)
        · have hl_fst : leftCopy.flatMap Prod.fst =
              (List.range h).map (fun i => MPCPSym.tape (c.tape i)) := by
            simpa [leftCopy, List.map_map, Function.comp_def] using
              map_copy_fst (Q := M.State) ((List.range h).map fun i => c.tape i)
          simp only [pref, List.flatMap_append, List.flatMap_singleton, hl_fst, stepTile]
          simp only [cfgStr, hceq, Nat.sub_self, List.range_zero, List.map_nil, List.append_nil]
          have hL_eq : L = h + 1 := by omega
          rw [hL_eq, List.range_succ, List.map_append, List.map_singleton]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        · have hl_snd : leftCopy.flatMap Prod.snd =
              (List.range h).map (fun i => MPCPSym.tape (c.tape i)) := by
            simpa [leftCopy, List.map_map, Function.comp_def] using
              map_copy_snd (Q := M.State) ((List.range h).map fun i => c.tape i)
          simp only [pref, List.flatMap_append, List.flatMap_singleton, hl_snd, stepTile]
          have hL_eq : L = h + 1 := by omega
          have hl_upd : (List.range h).map (fun i =>
              (MPCPSym.tape (Function.update c.tape c.head a' i) : MPCPSym M.State M.Γ)) =
              (List.range h).map (fun i => .tape (c.tape i)) := by
            apply List.map_congr_left
            intro i hi
            rw [List.mem_range] at hi
            rw [Function.update_of_ne (by omega)]
          cases d with
          | stay =>
            simp only [cfgStr, hh', hL_eq, Nat.add_sub_cancel_left, List.range_one, List.map_singleton,
              Nat.add_zero, Function.update_self]
            rw [List.range_succ, List.map_append, List.map_singleton]
            simp only [← hh', hl_upd, Function.update_of_ne (show h ≠ c.head by omega)]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          | right =>
            simp only [cfgStr, hh', hL_eq, Nat.sub_self, List.range_zero, List.map_nil, List.append_nil]
            rw [List.range_succ, List.range_succ, List.map_append, List.map_append,
              List.map_singleton, List.map_singleton]
            rw [← hh', hl_upd, Function.update_of_ne (show h ≠ c.head by omega),
              Function.update_self]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          | left =>
            have hdiff2 : L + 1 - h = 2 := by omega
            have hsub1 : c.head - 1 = h := by omega
            have hpair2 : (List.range 2).map (fun i =>
                (MPCPSym.tape (Function.update c.tape c.head a' (h + i)) : MPCPSym M.State M.Γ)) =
                [.tape (c.tape h), .tape a'] := by
              rw [List.range_succ, List.range_one, List.map_append, List.map_singleton]
              simp [hh', Function.update_self]
            simp only [cfgStr, hsub1, hdiff2]
            rw [hl_upd, hpair2]
            simp only [List.append_assoc, List.cons_append, List.nil_append]

private def acceptStr (M : OneSidedTM Bool) (left right : List M.Γ) :
    List (MPCPSym M.State M.Γ) :=
  [.wall] ++ left.map .tape ++ [.state M.accept] ++ right.map .tape ++ [.delim]

private lemma mpcp_accept_collapse (M : OneSidedTM Bool) (left right : List M.Γ) :
    ∃ tail : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)),
      (∀ p ∈ tail, p ∈ tmRestTiles M) ∧
      tail.flatMap Prod.fst = acceptStr M left right ++ tail.flatMap Prod.snd := by
  have hleft_step : ∀ (xs : List M.Γ) (x : M.Γ) (ys : List M.Γ),
      ∃ seg : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)),
        (∀ p ∈ seg, p ∈ tmRestTiles M) ∧
        seg.flatMap Prod.fst = acceptStr M (xs ++ [x]) ys ∧
        seg.flatMap Prod.snd = acceptStr M xs ys := by
    intro xs x ys
    let seg : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)) :=
      [([.wall], [.wall])] ++
      (xs.map fun a => ([.tape a], [.tape a])) ++
      [([.tape x, .state M.accept], [.state M.accept])] ++
      (ys.map fun a => ([.tape a], [.tape a])) ++
      [([.delim], [.delim])]
    refine ⟨seg, ?_, ?_, ?_⟩
    · intro p hp
      simp only [seg, List.mem_append, List.mem_singleton, List.mem_map] at hp
      rcases hp with (((rfl | ⟨_, _, rfl⟩) | rfl) | ⟨_, _, rfl⟩) | rfl
      · exact mem_tmRestTiles_wall M
      · exact mem_tmRestTiles_tape M _
      · exact mem_tmRestTiles_eatLeft M _
      · exact mem_tmRestTiles_tape M _
      · exact mem_tmRestTiles_delim M
    · simp [seg, acceptStr, List.flatMap_append, map_copy_fst, List.append_assoc]
    · simp [seg, acceptStr, List.flatMap_append, map_copy_snd, List.append_assoc]
  have hleft_red : ∀ (xs ys : List M.Γ),
      ∃ seg : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)),
        (∀ p ∈ seg, p ∈ tmRestTiles M) ∧
        seg.flatMap Prod.fst ++ acceptStr M [] ys =
          acceptStr M xs ys ++ seg.flatMap Prod.snd := by
    intro xs ys
    induction xs using List.reverseRecOn with
    | nil => exact ⟨[], fun _ h => (List.not_mem_nil h).elim, by simp⟩
    | append_singleton xs x ih =>
      obtain ⟨seg1, hm1, hf1, hs1⟩ := hleft_step xs x ys
      obtain ⟨seg2, hm2, heq2⟩ := ih
      refine ⟨seg1 ++ seg2, fun p hp =>
        (List.mem_append.mp hp).elim (hm1 p) (hm2 p), ?_⟩
      rw [List.flatMap_append, List.flatMap_append, hf1, hs1, List.append_assoc, heq2,
        ← List.append_assoc]
  have hright_step : ∀ (a : M.Γ) (ys : List M.Γ),
      ∃ seg : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)),
        (∀ p ∈ seg, p ∈ tmRestTiles M) ∧
        seg.flatMap Prod.fst = acceptStr M [] (a :: ys) ∧
        seg.flatMap Prod.snd = acceptStr M [] ys := by
    intro a ys
    let seg : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)) :=
      [([.wall], [.wall]), ([.state M.accept, .tape a], [.state M.accept])] ++
      (ys.map fun b => ([.tape b], [.tape b])) ++ [([.delim], [.delim])]
    refine ⟨seg, ?_, ?_, ?_⟩
    · intro p hp
      simp only [seg, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map] at hp
      rcases hp with (((rfl | rfl) | ⟨_, _, rfl⟩) | rfl)
      · exact mem_tmRestTiles_wall M
      · exact mem_tmRestTiles_eatRight M _
      · exact mem_tmRestTiles_tape M _
      · exact mem_tmRestTiles_delim M
    · simp [seg, acceptStr, List.flatMap_append, map_copy_fst, List.append_assoc]
    · simp [seg, acceptStr, List.flatMap_append, map_copy_snd, List.append_assoc]
  have hright_red : ∀ (ys : List M.Γ),
      ∃ seg : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)),
        (∀ p ∈ seg, p ∈ tmRestTiles M) ∧
        seg.flatMap Prod.fst ++ acceptStr M [] [] =
          acceptStr M [] ys ++ seg.flatMap Prod.snd := by
    intro ys
    induction ys with
    | nil => exact ⟨[], fun _ h => (List.not_mem_nil h).elim, by simp⟩
    | cons a ys ih =>
      obtain ⟨seg1, hm1, hf1, hs1⟩ := hright_step a ys
      obtain ⟨seg2, hm2, heq2⟩ := ih
      refine ⟨seg1 ++ seg2, fun p hp =>
        (List.mem_append.mp hp).elim (hm1 p) (hm2 p), ?_⟩
      rw [List.flatMap_append, List.flatMap_append, hf1, hs1, List.append_assoc, heq2,
        ← List.append_assoc]
  obtain ⟨segL, hmL, heqL⟩ := hleft_red left right
  obtain ⟨segR, hmR, heqR⟩ := hright_red right
  let segEnd : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)) :=
    [([.wall, .state M.accept, .delim], [.endMark]), ([.endMark, .endMark], [.endMark])]
  have hmEnd : ∀ p ∈ segEnd, p ∈ tmRestTiles M := by
    intro p hp
    simp only [segEnd, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact mem_tmRestTiles_collapse M
    · exact mem_tmRestTiles_close M
  have heqEnd : segEnd.flatMap Prod.fst = acceptStr M [] [] ++ segEnd.flatMap Prod.snd := by
    simp [segEnd, acceptStr]
  refine ⟨segL ++ segR ++ segEnd, fun p hp => ?_, ?_⟩
  · simp only [List.mem_append] at hp
    rcases hp with (h | h) | h
    · exact hmL p h
    · exact hmR p h
    · exact hmEnd p h
  · rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append]
    calc (segL.flatMap Prod.fst ++ segR.flatMap Prod.fst) ++ segEnd.flatMap Prod.fst
        = segL.flatMap Prod.fst ++ (segR.flatMap Prod.fst ++ acceptStr M [] []) ++
            segEnd.flatMap Prod.snd := by rw [heqEnd]; simp [List.append_assoc]
      _ = (segL.flatMap Prod.fst ++ acceptStr M [] right) ++ segR.flatMap Prod.snd ++
            segEnd.flatMap Prod.snd := by rw [heqR]; simp [List.append_assoc]
      _ = acceptStr M left right ++ (segL.flatMap Prod.snd ++ segR.flatMap Prod.snd ++
            segEnd.flatMap Prod.snd) := by rw [heqL]; simp [List.append_assoc]

private lemma mpcp_complete (M : OneSidedTM Bool) (w : List Bool)
    (hacc : M.Accepts w) : HasMPCPSolution (tmToMPCP M w) := by
  rcases hacc with ⟨T, cf, hrun, hst⟩
  have htrace : ∀ t c, M.runSteps t (M.initCfg w) = some c →
      ∃ (L : ℕ) (pref : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ))),
        (∀ p ∈ pref, p ∈ tmRestTiles M) ∧
        1 ≤ L ∧ c.head ≤ L ∧ (∀ i ≥ L, c.tape i = M.blank) ∧
        (tmToMPCP M w).start.1 ++ pref.flatMap Prod.fst ++ cfgStr M c L =
          (tmToMPCP M w).start.2 ++ pref.flatMap Prod.snd := by
    intro t
    induction t with
    | zero =>
      intro c hc
      simp only [OneSidedTM.runSteps, Option.some.injEq] at hc
      subst c
      refine ⟨w.length + 1, [], fun _ h => (List.not_mem_nil h).elim, by omega,
        by simp [OneSidedTM.initCfg],
        fun i hi => by simp [OneSidedTM.initCfg, OneSidedTM.initTape]; intro h; omega, ?_⟩
      rw [cfgStr_init]
      simp [tmToMPCP]
    | succ t ih =>
      intro c hc
      rw [tm_runSteps_add M t 1] at hc
      cases hr : M.runSteps t (M.initCfg w) with
      | none => rw [hr] at hc; simp at hc
      | some cprev =>
        rw [hr, Option.bind_some] at hc
        cases hsc : M.stepCfg cprev with
        | none => rw [OneSidedTM.runSteps, hsc] at hc; simp at hc
        | some c0 =>
          rw [OneSidedTM.runSteps, hsc, Option.bind_some, OneSidedTM.runSteps, Option.some.injEq] at hc
          subst c0
          obtain ⟨L, pref, hmem, hL, hle, hblank, heq⟩ := ih cprev hr
          obtain ⟨L', pref', hmem', hL', hle', hblank', hfst', hsnd'⟩ :=
            mpcp_complete_step M hL hle hblank hsc
          refine ⟨L', pref ++ pref', fun p hp =>
            (List.mem_append.mp hp).elim (hmem p) (hmem' p), hL', hle', hblank', ?_⟩
          rw [List.flatMap_append, List.flatMap_append]
          calc (tmToMPCP M w).start.1 ++ (pref.flatMap Prod.fst ++ pref'.flatMap Prod.fst) ++
                cfgStr M c L'
              = ((tmToMPCP M w).start.1 ++ pref.flatMap Prod.fst ++ cfgStr M cprev L) ++
                  cfgStr M c L' := by
                rw [hfst']
                simp [List.append_assoc]
            _ = (tmToMPCP M w).start.2 ++ (pref.flatMap Prod.snd ++ pref'.flatMap Prod.snd) := by
                rw [← List.append_assoc, heq, hsnd', List.append_assoc]
  obtain ⟨L, pref, hmem, hL, hle, hblank, heq⟩ := htrace T cf hrun
  let leftL := (List.range cf.head).map (fun i => cf.tape i)
  let rightL := (List.range (L - cf.head)).map (fun i => cf.tape (cf.head + i))
  have hcfg_eq : cfgStr M cf L = acceptStr M leftL rightL := by
    simp only [cfgStr, acceptStr, leftL, rightL, hst, List.map_map, Function.comp_def]
  obtain ⟨tail, htail_mem, heq_tail⟩ := mpcp_accept_collapse M leftL rightL
  refine ⟨pref ++ tail, fun p hp => (List.mem_append.mp hp).elim (hmem p) (htail_mem p), ?_⟩
  rw [List.flatMap_append, List.flatMap_append, ← List.append_assoc, heq_tail, ← hcfg_eq]
  have heq' := congrArg (· ++ tail.flatMap Prod.snd) heq
  simpa [List.append_assoc] using heq'

private lemma tmRestTiles_fst_cases (M : OneSidedTM Bool)
    {p : List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)} (hp : p ∈ tmRestTiles M) :
    p = ([.delim], [.delim]) ∨
    p = ([.wall], [.wall]) ∨
    (∃ a, p = ([.tape a], [.tape a])) ∨
    (∃ q a q' a' d, M.step q true a = some (q', a', d) ∧
      p.1 = [.wall, .state q, .tape a] ∧
      p.2 = match d with
        | .stay => [.wall, .state q', .tape a']
        | .right => [.wall, .tape a', .state q']
        | .left => []) ∨
    (∃ c q a q' a' d, M.step q false a = some (q', a', d) ∧
      p.1 = [.tape c, .state q, .tape a] ∧
      p.2 = match d with
        | .stay => [.tape c, .state q', .tape a']
        | .right => [.tape c, .tape a', .state q']
        | .left => [.state q', .tape c, .tape a']) ∨
    (∃ c q q' a' d, M.step q false M.blank = some (q', a', d) ∧
      p.1 = [.tape c, .state q, .delim] ∧
      p.2 = match d with
        | .stay => [.tape c, .state q', .tape a', .delim]
        | .right => [.tape c, .tape a', .state q', .delim]
        | .left => [.state q', .tape c, .tape a', .delim]) ∨
    (∃ c, p = ([.tape c, .state M.accept], [.state M.accept])) ∨
    (∃ a, p = ([.state M.accept, .tape a], [.state M.accept])) ∨
    p = ([.wall, .state M.accept, .delim], [.endMark]) ∨
    p = ([.endMark, .endMark], [.endMark]) := by
  dsimp [tmRestTiles] at hp
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map,
    List.mem_flatMap, List.mem_filterMap, or_assoc] at hp
  rcases hp with rfl | rfl | ⟨a, _, h⟩ | ⟨q, _, a, _, h⟩ | ⟨c, _, q, _, a, _, h⟩ |
    ⟨c, _, q, _, h⟩ | ⟨c, _, h⟩ | ⟨a, _, h⟩ | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨a, h.symm⟩))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨q, a, ?_⟩)))
    cases hs : M.step q true a with
    | none => rw [hs] at h; simp at h
    | some val =>
      rcases val with ⟨q', a', d⟩
      rw [hs] at h
      cases d with
      | left => exact (M.no_left_at_zero _ _ _ _ _ hs rfl).elim
      | stay => simp at h; exact ⟨q', a', .stay, rfl, by rw [← h], by rw [← h]⟩
      | right => simp at h; exact ⟨q', a', .right, rfl, by rw [← h], by rw [← h]⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, a, ?_⟩))))
    cases hs : M.step q false a with
    | none => rw [hs] at h; simp at h
    | some val =>
      rcases val with ⟨q', a', d⟩
      rw [hs] at h
      cases d <;> simp at h <;> exact ⟨q', a', _, rfl, by rw [← h], by rw [← h]⟩
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, ?_⟩)))))
    cases hs : M.step q false M.blank with
    | none => rw [hs] at h; simp at h
    | some val =>
      rcases val with ⟨q', a', d⟩
      rw [hs] at h
      cases d <;> simp at h <;> exact ⟨q', a', _, rfl, by rw [← h], by rw [← h]⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, h.symm⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, h.symm⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))

private lemma tmRestTiles_no_start_state (M : OneSidedTM Bool) {q : M.State} (hq : q ≠ M.accept)
    (r : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)))
    (hr : ∀ p ∈ r, p ∈ tmRestTiles M)
    (tail : List (MPCPSym M.State M.Γ)) :
    r.flatMap Prod.fst ≠ .state q :: tail := by
  intro h
  cases r with
  | nil => simp at h
  | cons p ps =>
    rw [List.flatMap_cons] at h
    have hp := tmRestTiles_fst_cases M (hr p List.mem_cons_self)
    rcases hp with rfl | rfl | ⟨a, rfl⟩ | ⟨_, _, _, _, _, _, h1, _⟩ |
      ⟨_, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, h1, _⟩ | ⟨c, rfl⟩ | ⟨a, rfl⟩ | rfl | rfl
    · simp at h
    · simp at h
    · simp at h
    · simp [h1] at h
    · simp [h1] at h
    · simp [h1] at h
    · simp at h
    · simp only [List.cons_append, List.cons.injEq, MPCPSym.state.injEq] at h
      exact hq h.1.symm
    · simp at h
    · simp at h

private lemma consume_delim (M : OneSidedTM Bool)
    (r : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)))
    (hr : ∀ p ∈ r, p ∈ tmRestTiles M) (tail : List (MPCPSym M.State M.Γ))
    (heq : r.flatMap Prod.fst = .delim :: tail) :
    ∃ r', r = ([.delim], [.delim]) :: r' ∧ r'.flatMap Prod.fst = tail := by
  cases r with
  | nil => simp at heq
  | cons p r' =>
    rw [List.flatMap_cons] at heq
    have hp := tmRestTiles_fst_cases M (hr p List.mem_cons_self)
    rcases hp with rfl | rfl | ⟨a, rfl⟩ | ⟨_, _, _, _, _, _, h1, _⟩ |
      ⟨_, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, h1, _⟩ | ⟨c, rfl⟩ | ⟨a, rfl⟩ | rfl | rfl
    · simp only [List.singleton_append, List.cons.injEq, true_and] at heq
      exact ⟨r', rfl, heq⟩
    · simp at heq
    · simp at heq
    · simp [h1] at heq
    · simp [h1] at heq
    · simp [h1] at heq
    · simp at heq
    · simp at heq
    · simp at heq
    · simp at heq

private lemma consume_tapes_delim (M : OneSidedTM Bool) (ts : List M.Γ)
    (r : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)))
    (hr : ∀ p ∈ r, p ∈ tmRestTiles M) (tail : List (MPCPSym M.State M.Γ))
    (heq : r.flatMap Prod.fst = ts.map .tape ++ [.delim] ++ tail) :
    ∃ r', r = (ts.map fun a => ([.tape a], [.tape a])) ++ [([.delim], [.delim])] ++ r' ∧
      r'.flatMap Prod.fst = tail := by
  induction ts generalizing r with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.singleton_append] at heq
    obtain ⟨r', rfl, hr'⟩ := consume_delim M r hr tail heq
    exact ⟨r', by simp, hr'⟩
  | cons a ts ih =>
    cases r with
    | nil => simp at heq
    | cons p r' =>
      rw [List.flatMap_cons] at heq
      have hp := tmRestTiles_fst_cases M (hr p List.mem_cons_self)
      rcases hp with rfl | rfl | ⟨b, rfl⟩ | ⟨_, _, _, _, _, _, h1, _⟩ |
        ⟨c, q, x, q', a', d, _, h1, _⟩ | ⟨c, q, q', a', d, _, h1, _⟩ |
        ⟨c, rfl⟩ | ⟨x, rfl⟩ | rfl | rfl
      · simp at heq
      · simp at heq
      · simp only [List.map_cons, List.cons_append, List.cons.injEq,
          MPCPSym.tape.injEq] at heq
        rcases heq with ⟨rfl, htail⟩
        obtain ⟨r'', hr'', hrem⟩ := ih r' (fun q' hq' => hr q' (List.mem_cons_of_mem _ hq')) htail
        exact ⟨r'', by simp [hr''], hrem⟩
      · simp [h1] at heq
      · exfalso
        rw [h1] at heq
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
        cases ts <;> simp at heq
      · exfalso
        rw [h1] at heq
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
        cases ts <;> simp at heq
      · exfalso
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
        cases ts <;> simp at heq
      · simp at heq
      · simp at heq
      · simp at heq

private lemma consume_tapes_before_state (M : OneSidedTM Bool) (ts : List M.Γ) (cPrev : M.Γ)
    {q : M.State} (_hq : q ≠ M.accept)
    (r : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ)))
    (hr : ∀ p ∈ r, p ∈ tmRestTiles M) (tail : List (MPCPSym M.State M.Γ))
    (heq : r.flatMap Prod.fst = ts.map .tape ++ [.tape cPrev, .state q] ++ tail) :
    ∃ r', r = (ts.map fun a => ([.tape a], [.tape a])) ++ r' ∧
      r'.flatMap Prod.fst = [.tape cPrev, .state q] ++ tail := by
  induction ts generalizing r with
  | nil => exact ⟨r, by simp, by simpa using heq⟩
  | cons a ts ih =>
    cases r with
    | nil => simp at heq
    | cons p r' =>
      rw [List.flatMap_cons] at heq
      have hp := tmRestTiles_fst_cases M (hr p List.mem_cons_self)
      rcases hp with rfl | rfl | ⟨b, rfl⟩ | ⟨_, _, _, _, _, _, h1, _⟩ |
        ⟨c, q0, x, q', a', d, _, h1, _⟩ | ⟨c, q0, q', a', d, _, h1, _⟩ |
        ⟨c, rfl⟩ | ⟨x, rfl⟩ | rfl | rfl
      · simp at heq
      · simp at heq
      · simp only [List.map_cons, List.cons_append, List.cons.injEq,
          MPCPSym.tape.injEq] at heq
        rcases heq with ⟨rfl, htail⟩
        obtain ⟨r'', hr'', hrem⟩ := ih r' (fun q' hq' => hr q' (List.mem_cons_of_mem _ hq')) htail
        exact ⟨r'', by simp [hr''], hrem⟩
      · simp [h1] at heq
      · exfalso
        rw [h1] at heq
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
        cases ts <;> simp at heq
      · exfalso
        rw [h1] at heq
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
        cases ts <;> simp at heq
      · exfalso
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
        cases ts <;> simp at heq
      · simp at heq
      · simp at heq
      · simp at heq

private lemma mpcp_sound_aux (M : OneSidedTM Bool) :
    ∀ (n : ℕ) (c : M.Cfg) (L : ℕ),
      1 ≤ L → c.head ≤ L → (∀ i ≥ L, c.tape i = M.blank) →
      ∀ (rest : List (List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ))),
        (∀ p ∈ rest, p ∈ tmRestTiles M) →
        rest.length ≤ n →
        rest.flatMap Prod.fst = cfgStr M c L ++ rest.flatMap Prod.snd →
        ∃ t cf, M.runSteps t c = some cf ∧ cf.state = M.accept := by
  intro n
  induction n with
  | zero =>
    intro c L hL hle hblank rest _ hlen heq
    have hr0 : rest = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hr0
    simp [cfgStr] at heq
  | succ n ih =>
    intro c L hL hle hblank rest hmem hlen heq
    by_cases hacc : c.state = M.accept
    · exact ⟨0, c, rfl, hacc⟩
    · by_cases h0 : c.head = 0
      · have hrange : List.range (L - 0) = 0 :: (List.range (L - 1)).map (1 + ·) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
          rw [Nat.sub_zero, Nat.add_comm 1 m, List.range_succ_eq_map]
          simp [Nat.add_comm]
        have hcfg_eq : cfgStr M c L =
            [.wall, .state c.state, .tape (c.tape 0)] ++
              ((List.range (L - 1)).map fun i => .tape (c.tape (1 + i))) ++ [.delim] := by
          simp only [cfgStr, h0, List.range_zero, List.map_nil, List.append_nil]
          rw [hrange]
          simp [List.map_map, Function.comp_def]
        rw [hcfg_eq] at heq
        cases rest with
        | nil => simp at heq
        | cons p₀ r₁ =>
          rw [List.flatMap_cons] at heq
          have hp₀ := tmRestTiles_fst_cases M (hmem p₀ List.mem_cons_self)
          rcases hp₀ with rfl | rfl | ⟨a, rfl⟩ | ⟨q, a, q', a', d, hs, h1, h2⟩ |
            ⟨_, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, h1, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl
          · simp at heq
          · exfalso
            simp only [List.cons_append, List.cons.injEq] at heq
            exact tmRestTiles_no_start_state M hacc r₁
              (fun p hp => hmem p (List.mem_cons_of_mem _ hp)) _ heq.2
          · simp at heq
          · rw [h1] at heq
            simp only [List.cons_append, List.cons.injEq, MPCPSym.state.injEq,
              MPCPSym.tape.injEq, true_and] at heq
            rcases heq with ⟨rfl, rfl, hrem⟩
            have hrem' : r₁.flatMap Prod.fst =
                ((List.range (L - 1)).map fun i => MPCPSym.tape (c.tape (1 + i))) ++
                  [.delim] ++ (p₀.2 ++ r₁.flatMap Prod.snd) := by
              simpa [List.append_assoc] using hrem
            obtain ⟨r₂, hr₁_eq, hr₂⟩ := consume_tapes_delim M
              ((List.range (L - 1)).map fun i => c.tape (1 + i)) r₁
              (fun p hp => hmem p (List.mem_cons_of_mem _ hp))
              (p₀.2 ++ r₁.flatMap Prod.snd) (by simpa [List.map_map, Function.comp_def] using hrem')
            have hd : d ≠ .left := M.no_left_at_zero _ _ _ _ _ hs
            let c' : M.Cfg := ⟨q', match d with | .stay => 0 | .right => 1 | .left => 0,
              Function.update c.tape 0 a'⟩
            have hstepCfg : M.stepCfg c = some c' := by
              simp only [OneSidedTM.stepCfg, h0, decide_true, hs, c']
              cases d <;> rfl
            have hr₁_snd : (p₀ :: r₁).flatMap Prod.snd = cfgStr M c' L ++ r₂.flatMap Prod.snd := by
              have htail_snd : ((List.range (L - 1)).map fun i =>
                  (([MPCPSym.tape (c.tape (1 + i))], [MPCPSym.tape (c.tape (1 + i))]) :
                    List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ))).flatMap Prod.snd =
                  (List.range (L - 1)).map (fun i => MPCPSym.tape (c.tape (1 + i))) := by
                simpa [List.map_map, Function.comp_def] using
                  map_copy_snd (Q := M.State) ((List.range (L - 1)).map fun i => c.tape (1 + i))
              rw [List.flatMap_cons, hr₁_eq, List.flatMap_append, List.flatMap_append,
                List.flatMap_singleton, List.map_map, Function.comp_def, htail_snd, h2]
              have hupd_tail : (List.range (L - 1)).map (fun i =>
                  (MPCPSym.tape (c.tape (1 + i)) : MPCPSym M.State M.Γ)) =
                  (List.range (L - 1)).map (fun i => MPCPSym.tape (c'.tape (1 + i))) := by
                apply List.map_congr_left
                intro i _
                simp [c']
              cases d with
              | left => exact (hd rfl).elim
              | stay =>
                have hrange' : (List.range (L - 0)).map (fun i =>
                    (MPCPSym.tape (c'.tape (0 + i)) : MPCPSym M.State M.Γ)) =
                    MPCPSym.tape a' :: (List.range (L - 1)).map (fun i => MPCPSym.tape (c'.tape (1 + i))) := by
                  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
                  rw [Nat.sub_zero, Nat.add_comm 1 m, List.range_succ_eq_map]
                  simp only [List.map_cons, Nat.zero_add, c', Function.update_self,
                    List.map_map, Function.comp_def, List.cons.injEq, true_and]
                  congr 1
                  funext i
                  rw [show i.succ = 1 + i by omega]
                rw [hupd_tail]
                dsimp [cfgStr, c'] at hrange' ⊢
                rw [hrange']
                simp only [List.map_nil, List.nil_append, List.append_assoc, List.cons_append]
              | right =>
                simp only [cfgStr, c', List.range_one, List.map_singleton, Function.update_self]
                dsimp [c'] at hupd_tail
                rw [hupd_tail]
                simp only [List.append_assoc, List.cons_append, List.nil_append]
            have hr₂_eq : r₂.flatMap Prod.fst = cfgStr M c' L ++ r₂.flatMap Prod.snd := by
              have hleft : p₀.2 ++ r₁.flatMap Prod.snd = (p₀ :: r₁).flatMap Prod.snd := by
                simp [List.flatMap_cons]
              rw [hleft, hr₁_snd] at hr₂
              exact hr₂
            have hlen₂ : r₂.length ≤ n := by
              have : r₂.length < (p₀ :: r₁).length := by
                rw [List.length_cons, hr₁_eq, List.length_append, List.length_append]
                simp
              omega
            have hle' : c'.head ≤ L := by (cases d <;> simp [c']); omega
            have hblank' : ∀ i ≥ L, c'.tape i = M.blank := by
              intro i hi
              simp only [c']
              rw [Function.update_of_ne (by omega)]
              exact hblank i hi
            obtain ⟨t, cf, hrun, hst⟩ := ih c' L hL hle' hblank' r₂
              (fun p hp => by
                apply hmem p
                rw [List.mem_cons]; right
                rw [hr₁_eq]; simp [hp])
              hlen₂ hr₂_eq
            exact ⟨t + 1, cf, by rw [OneSidedTM.runSteps, hstepCfg, Option.bind_some, hrun], hst⟩
          · rw [h1] at heq; simp at heq
          · rw [h1] at heq; simp at heq
          · simp at heq
          · simp at heq
          · simp at heq
          · simp at heq
      · obtain ⟨h, hh⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have hh' : c.head = h + 1 := hh
        have hcfg_eq : cfgStr M c L =
            [.wall] ++ ((List.range h).map fun i => .tape (c.tape i)) ++
              [.tape (c.tape h), .state c.state] ++
              ((List.range (L - c.head)).map fun i => .tape (c.tape (c.head + i))) ++ [.delim] := by
          simp only [cfgStr]
          rw [hh', List.range_succ, List.map_append, List.map_singleton]
          simp [List.append_assoc]
        rw [hcfg_eq] at heq
        cases rest with
        | nil => simp at heq
        | cons p₀ r₁ =>
          rw [List.flatMap_cons] at heq
          have hp₀ := tmRestTiles_fst_cases M (hmem p₀ List.mem_cons_self)
          have hnot_wall_state : p₀ = ([.wall], [.wall]) := by
            rcases hp₀ with rfl | rfl | ⟨a, rfl⟩ | ⟨q, a, q', a', d, hs, h1, _⟩ |
              ⟨_, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, h1, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl
            · simp at heq
            · rfl
            · simp at heq
            · exfalso
              rw [h1] at heq
              cases h with
              | zero => simp at heq
              | succ m =>
                rw [List.range_succ_eq_map] at heq
                simp at heq
            · rw [h1] at heq; simp at heq
            · rw [h1] at heq; simp at heq
            · simp at heq
            · simp at heq
            · exfalso
              cases h with
              | zero => simp at heq
              | succ m =>
                rw [List.range_succ_eq_map] at heq
                simp at heq
            · simp at heq
          subst hnot_wall_state
          simp only [List.cons_append, List.cons.injEq, true_and] at heq
          have hr₁_eq0 : r₁.flatMap Prod.fst =
              ((List.range h).map fun i => MPCPSym.tape (c.tape i)) ++
                [.tape (c.tape h), .state c.state] ++
                (((List.range (L - c.head)).map fun i => .tape (c.tape (c.head + i))) ++
                  [.delim] ++ ([.wall] ++ r₁.flatMap Prod.snd)) := by
            simpa [List.append_assoc] using heq
          obtain ⟨r₂, hr₁_eq, hr₂⟩ := consume_tapes_before_state M
            ((List.range h).map fun i => c.tape i) (c.tape h) hacc r₁
            (fun p hp => hmem p (List.mem_cons_of_mem _ hp))
            (((List.range (L - c.head)).map fun i => .tape (c.tape (c.head + i))) ++
              [.delim] ++ ([.wall] ++ r₁.flatMap Prod.snd))
            (by simpa [List.map_map, Function.comp_def] using hr₁_eq0)
          cases r₂ with
          | nil => simp at hr₂
          | cons p₁ r₃ =>
            rw [List.flatMap_cons] at hr₂
            have hr₂_mem : p₁ ∈ tmRestTiles M := by
              apply hmem p₁
              rw [List.mem_cons]; right
              rw [hr₁_eq]; simp
            have hp₁ := tmRestTiles_fst_cases M hr₂_mem
            rcases hp₁ with rfl | rfl | ⟨b, rfl⟩ | ⟨_, _, _, _, _, _, h1, _⟩ |
              ⟨cPrev, q, a, q', a', d, hs, h1, h2⟩ | ⟨cPrev, q, q', a', d, hs, h1, h2⟩ |
              ⟨cPrev, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl
            · simp at hr₂
            · simp at hr₂
            · exfalso
              simp only [List.cons_append, List.cons.injEq] at hr₂
              exact tmRestTiles_no_start_state M hacc r₃
                (fun p hp => by
                  apply hmem p
                  rw [List.mem_cons]; right
                  rw [hr₁_eq]; simp [hp])
                _ hr₂.2
            · rw [h1] at hr₂; simp at hr₂
            · rw [h1] at hr₂
              simp only [List.cons_append, List.cons.injEq, MPCPSym.tape.injEq,
                MPCPSym.state.injEq] at hr₂
              rcases hr₂ with ⟨rfl, rfl, hrem⟩
              have hlt : c.head < L := by
                by_contra hge
                have heqL : L - c.head = 0 := by omega
                simp [heqL] at hrem
              obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show h + 2 ≤ L by omega)
              have hL1 : L - c.head = m + 1 := by omega
              have hL2 : L - (h + 2) = m := by omega
              have hright : (List.range (L - c.head)).map (fun i =>
                  (MPCPSym.tape (c.tape (c.head + i)) : MPCPSym M.State M.Γ)) =
                  .tape (c.tape c.head) ::
                    (List.range (L - (h + 2))).map (fun i => .tape (c.tape (h + 2 + i))) := by
                rw [hL1, hL2, List.range_succ_eq_map]
                simp only [hh', List.map_cons, Nat.add_zero, List.map_map, Function.comp_def,
                  List.cons.injEq, true_and]
                congr 1
                funext i
                rw [show h + 1 + i.succ = h + 2 + i by omega]
              rw [hright] at hrem
              simp only [List.cons_append, List.append_assoc] at hrem
              have hcons := List.cons.inj hrem
              have ha_eq : a = c.tape c.head := MPCPSym.tape.inj hcons.1
              have hrem' : r₃.flatMap Prod.fst =
                  ((List.range (L - (h + 2))).map fun i => MPCPSym.tape (c.tape (h + 2 + i))) ++
                    [.delim] ++ ([.wall] ++ r₁.flatMap Prod.snd) := by
                simpa [List.append_assoc] using hcons.2
              subst a
              obtain ⟨r₄, hr₃_eq, hr₄⟩ := consume_tapes_delim M
                ((List.range (L - (h + 2))).map fun i => c.tape (h + 2 + i)) r₃
                (fun p hp => by
                  apply hmem p
                  rw [List.mem_cons]; right
                  rw [hr₁_eq]; simp [hp])
                ([.wall] ++ r₁.flatMap Prod.snd)
                (by simpa [List.map_map, Function.comp_def] using hrem')
              let c'' : M.Cfg := ⟨q',
                match d with | .stay => c.head | .right => c.head + 1 | .left => c.head - 1,
                Function.update c.tape c.head a'⟩
              have hstepCfg : M.stepCfg c = some c'' := by
                simp only [OneSidedTM.stepCfg, h0, decide_false, hs, c'']
                cases d <;> rfl
              have hl_snd : ((List.range h).map fun i =>
                  (([MPCPSym.tape (c.tape i)], [MPCPSym.tape (c.tape i)]) :
                    List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ))).flatMap Prod.snd =
                  (List.range h).map (fun i => MPCPSym.tape (c.tape i)) := by
                simpa [List.map_map, Function.comp_def] using
                  map_copy_snd (Q := M.State) ((List.range h).map fun i => c.tape i)
              have hr_snd : ((List.range (L - (h + 2))).map fun i =>
                  (([MPCPSym.tape (c.tape (h + 2 + i))], [MPCPSym.tape (c.tape (h + 2 + i))]) :
                    List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ))).flatMap Prod.snd =
                  (List.range (L - (h + 2))).map (fun i => MPCPSym.tape (c.tape (h + 2 + i))) := by
                simpa [List.map_map, Function.comp_def] using
                  map_copy_snd (Q := M.State) ((List.range (L - (h + 2))).map fun i => c.tape (h + 2 + i))
              have hfull_snd : [.wall] ++ r₁.flatMap Prod.snd =
                  cfgStr M c'' L ++ r₄.flatMap Prod.snd := by
                rw [hr₁_eq, List.flatMap_append, List.map_map, Function.comp_def, hl_snd,
                  List.flatMap_cons, hr₃_eq, List.flatMap_append, List.flatMap_append,
                  List.flatMap_singleton, List.map_map, Function.comp_def, hr_snd, h2]
                have hl_upd : (List.range h).map (fun i =>
                    (MPCPSym.tape (c''.tape i) : MPCPSym M.State M.Γ)) =
                    (List.range h).map (fun i => .tape (c.tape i)) := by
                  apply List.map_congr_left
                  intro i hi
                  rw [List.mem_range] at hi
                  simp only [c'']
                  rw [Function.update_of_ne (by omega)]
                have hr_upd : (List.range (L - (h + 2))).map (fun i =>
                    (MPCPSym.tape (c''.tape (h + 2 + i)) : MPCPSym M.State M.Γ)) =
                    (List.range (L - (h + 2))).map (fun i => .tape (c.tape (h + 2 + i))) := by
                  apply List.map_congr_left
                  intro i hi
                  rw [List.mem_range] at hi
                  simp only [c'']
                  rw [Function.update_of_ne (by omega)]
                have hc_h : c''.tape h = c.tape h := by
                  simp only [c'']
                  rw [Function.update_of_ne (by omega)]
                cases d with
                | stay =>
                  have hL1' : (List.range (L - c.head)).map (fun i =>
                      (MPCPSym.tape (c''.tape (c.head + i)) : MPCPSym M.State M.Γ)) =
                      .tape a' :: (List.range (L - (h + 2))).map (fun i => .tape (c''.tape (h + 2 + i))) := by
                    rw [hL1, hL2, List.range_succ_eq_map]
                    simp only [List.map_cons, Nat.add_zero, c'', Function.update_self,
                      List.map_map, Function.comp_def, List.cons.injEq, true_and]
                    congr 1
                    funext i
                    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                    congr 2
                    omega
                  simp only [cfgStr, c'']
                  dsimp [c''] at hl_upd hc_h hL1' hr_upd
                  rw [hh', List.range_succ, List.map_append, List.map_singleton, ← hh',
                    hl_upd, hc_h, hL1', ← hr_upd]
                  simp only [List.append_assoc, List.cons_append, List.nil_append]
                | right =>
                  have hl' : (List.range (c.head + 1)).map (fun i =>
                      (MPCPSym.tape (c''.tape i) : MPCPSym M.State M.Γ)) =
                      (List.range h).map (fun i => .tape (c''.tape i)) ++
                        [.tape (c''.tape h), .tape a'] := by
                    rw [hh', List.range_succ, List.range_succ, List.map_append, List.map_append,
                      List.map_singleton, List.map_singleton, ← hh', hc_h]
                    simp [c'', Function.update_self, List.append_assoc]
                  simp only [cfgStr, c'']
                  dsimp [c''] at hl' hl_upd hc_h hr_upd
                  rw [hl', hh', show h + 1 + 1 = h + 2 by rfl, ← hh', hc_h, hl_upd, hr_upd]
                  simp only [List.append_assoc, List.cons_append, List.nil_append]
                | left =>
                  have hr' : (List.range (L - (c.head - 1))).map (fun i =>
                      (MPCPSym.tape (c''.tape (c.head - 1 + i)) : MPCPSym M.State M.Γ)) =
                      [.tape (c''.tape h), .tape a'] ++
                        (List.range (L - (h + 2))).map (fun i => .tape (c''.tape (h + 2 + i))) := by
                    rw [hh', Nat.add_sub_cancel]
                    have he1 : L - h = m + 2 := by omega
                    rw [he1, hL2, List.range_succ_eq_map, List.range_succ_eq_map]
                    simp only [List.map_cons, Nat.add_zero, List.map_map, Function.comp_def,
                      c'', hh', Function.update_self,
                      List.cons_append, List.cons.injEq, true_and]
                    congr 1
                    funext i
                    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
                    congr 2
                    omega
                  simp only [cfgStr, c'']
                  dsimp [c''] at hl_upd hr' hc_h hr_upd
                  rw [hr', hh', Nat.add_sub_cancel, ← hh', hl_upd, hc_h, hr_upd]
                  simp only [List.append_assoc, List.cons_append, List.nil_append]
              rw [hfull_snd] at hr₄
              have hlen₄ : r₄.length ≤ n := by
                have : r₄.length < (([.wall], [.wall]) :: r₁).length := by
                  rw [List.length_cons, hr₁_eq, List.length_append, List.length_cons, hr₃_eq]
                  simp
                  omega
                omega
              have hle' : c''.head ≤ L := by cases d <;> simp [c''] <;> omega
              have hblank' : ∀ i ≥ L, c''.tape i = M.blank := by
                intro i hi
                simp only [c'']
                rw [Function.update_of_ne (by omega)]
                exact hblank i hi
              obtain ⟨t, cf, hrun, hst⟩ := ih c'' L hL hle' hblank' r₄
                (fun p hp => by
                  apply hmem p
                  rw [List.mem_cons]; right
                  rw [hr₁_eq]; simp [hr₃_eq, hp])
                hlen₄ hr₄
              exact ⟨t + 1, cf, by rw [OneSidedTM.runSteps, hstepCfg, Option.bind_some, hrun], hst⟩
            · rw [h1] at hr₂
              simp only [List.cons_append, List.cons.injEq, MPCPSym.tape.injEq,
                MPCPSym.state.injEq] at hr₂
              rcases hr₂ with ⟨rfl, rfl, hdel_eq⟩
              have hceq : c.head = L := by
                by_contra hne
                have hlt : c.head < L := lt_of_le_of_ne hle hne
                obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show c.head + 1 ≤ L by omega)
                have hL1 : L - c.head = m + 1 := by omega
                rw [hL1, List.range_succ_eq_map] at hdel_eq
                simp at hdel_eq
              have hdel_tail : r₃.flatMap Prod.fst = [.wall] ++ r₁.flatMap Prod.snd := by
                simpa [hceq, List.append_assoc] using hdel_eq
              have hblank_c : c.tape c.head = M.blank := hblank c.head (by omega)
              let c' : M.Cfg := ⟨q',
                match d with | .stay => c.head | .right => c.head + 1 | .left => c.head - 1,
                Function.update c.tape c.head a'⟩
              have hstepCfg : M.stepCfg c = some c' := by
                simp only [OneSidedTM.stepCfg, h0, decide_false, hblank_c, hs, c']
                cases d <;> rfl
              have hl_snd : ((List.range h).map fun i =>
                  (([MPCPSym.tape (c.tape i)], [MPCPSym.tape (c.tape i)]) :
                    List (MPCPSym M.State M.Γ) × List (MPCPSym M.State M.Γ))).flatMap Prod.snd =
                  (List.range h).map (fun i => MPCPSym.tape (c.tape i)) := by
                simpa [List.map_map, Function.comp_def] using
                  map_copy_snd (Q := M.State) ((List.range h).map fun i => c.tape i)
              have hfull_snd : [.wall] ++ r₁.flatMap Prod.snd =
                  cfgStr M c' (L + 1) ++ r₃.flatMap Prod.snd := by
                rw [hr₁_eq, List.flatMap_append, List.map_map, Function.comp_def, hl_snd,
                  List.flatMap_cons, h2]
                have hl_upd : (List.range h).map (fun i =>
                    (MPCPSym.tape (c'.tape i) : MPCPSym M.State M.Γ)) =
                    (List.range h).map (fun i => .tape (c.tape i)) := by
                  apply List.map_congr_left
                  intro i hi
                  rw [List.mem_range] at hi
                  simp only [c']
                  rw [Function.update_of_ne (by omega)]
                have hc_h : c'.tape h = c.tape h := by
                  simp only [c']
                  rw [Function.update_of_ne (by omega)]
                have hL_eq : L = h + 1 := by omega
                cases d with
                | stay =>
                  simp only [cfgStr, c', hL_eq, hh', Nat.add_sub_cancel_left, List.range_one,
                    List.map_singleton, Nat.add_zero, Function.update_self]
                  dsimp [c'] at hl_upd hc_h
                  rw [List.range_succ, List.map_append, List.map_singleton, ← hh', hl_upd, hc_h]
                  simp only [List.append_assoc, List.cons_append, List.nil_append]
                | right =>
                  simp only [cfgStr, c', hL_eq, hh', Nat.sub_self, List.range_zero, List.map_nil,
                    List.append_nil]
                  dsimp [c'] at hl_upd hc_h
                  rw [List.range_succ, List.range_succ, List.map_append, List.map_append,
                    List.map_singleton, List.map_singleton, ← hh', hl_upd, hc_h, hh',
                    Function.update_self]
                  simp only [List.append_assoc, List.cons_append, List.nil_append]
                | left =>
                  have hdiff2 : L + 1 - h = 2 := by omega
                  have hsub1 : c'.head = h := by simp [c', hh']
                  have hpair2 : (List.range 2).map (fun i =>
                      (MPCPSym.tape (c'.tape (h + i)) : MPCPSym M.State M.Γ)) =
                      [.tape (c'.tape h), .tape a'] := by
                    rw [List.range_succ, List.range_one, List.map_append, List.map_singleton]
                    simp [c', hh', Function.update_self]
                  simp only [cfgStr, hsub1, hdiff2]
                  rw [hl_upd, hpair2, hc_h]
                  dsimp [c']
                  simp only [List.append_assoc, List.cons_append, List.nil_append]
              rw [hfull_snd] at hdel_tail
              have hlen₃ : r₃.length ≤ n := by
                have : r₃.length < (([.wall], [.wall]) :: r₁).length := by
                  rw [List.length_cons, hr₁_eq, List.length_append, List.length_cons]
                  simp
                  omega
                omega
              have hle' : c'.head ≤ L + 1 := by cases d <;> simp [c'] <;> omega
              have hblank' : ∀ i ≥ L + 1, c'.tape i = M.blank := by
                intro i hi
                simp only [c']
                rw [Function.update_of_ne (by omega)]
                exact hblank i (by omega)
              obtain ⟨t, cf, hrun, hst⟩ := ih c' (L + 1) (by omega) hle' hblank' r₃
                (fun p hp => by
                  apply hmem p
                  rw [List.mem_cons]; right
                  rw [hr₁_eq]; simp [hp])
                hlen₃ hdel_tail
              exact ⟨t + 1, cf, by rw [OneSidedTM.runSteps, hstepCfg, Option.bind_some, hrun], hst⟩
            · simp at hr₂
              exact (hacc hr₂.2.1.symm).elim
            · simp at hr₂
            · simp at hr₂
            · simp at hr₂

private lemma mpcp_sound (M : OneSidedTM Bool) (w : List Bool)
    (hmp : HasMPCPSolution (tmToMPCP M w)) : M.Accepts w := by
  rcases hmp with ⟨rest, hmem, heq⟩
  rw [cfgStr_init] at heq
  simp only [tmToMPCP] at heq
  have heq' : rest.flatMap Prod.fst = cfgStr M (M.initCfg w) (w.length + 1) ++ rest.flatMap Prod.snd := by
    simpa [List.append_assoc] using heq
  obtain ⟨t, cf, hrun, hst⟩ := mpcp_sound_aux M rest.length (M.initCfg w) (w.length + 1)
    (by omega) (by simp [OneSidedTM.initCfg])
    (fun i hi => by simp [OneSidedTM.initCfg, OneSidedTM.initTape]; intro h; omega)
    rest hmem le_rfl heq'
  exact ⟨t, cf, hrun, hst⟩

end TMToMPCP

theorem haltingCode_manyOne_hasBinaryPCPSolution :
    HaltingCode ≤₀ HasBinaryPCPSolution := by
  obtain ⟨M, hM⟩ := haltingCode_oneSidedTM
  let Sym₀ := MPCPSym M.State M.Γ
  let Sym₁ := PCPSym Sym₀
  let e : Sym₁ ≃ Fin (Fintype.card Sym₁) := Fintype.equivFin Sym₁
  let encStartTop : List Bool := encodeSymList e (leftStar [.delim])
  let encStartPrefix : List Bool :=
    encodeSymList e [.star, .char .delim, .star, .char .wall, .star, .char (.state M.start), .star]
  let encTrue : List Bool := encodeSymList e [.char (.tape (M.embed true)), .star]
  let encStartSuffix : List Bool := encodeSymList e [.char (.tape M.blank), .star, .char .delim, .star]
  let constRestPCP : List (List Sym₁ × List Sym₁) :=
    ([.star, .endSym], [.endSym]) :: (tmRestTiles M).map (fun p => (leftStar p.1, rightStar p.2))
  let constRestBin : BinaryPCPInstance :=
    constRestPCP.map (fun p => (encodeSymList e p.1, encodeSymList e p.2))
  let repFlat : ℕ → List Bool :=
    Nat.rec ([] : List Bool) (fun _ acc => encTrue ++ acc)
  let red : ℕ → BinaryPCPInstance := fun n =>
    (encStartTop, encStartPrefix ++ repFlat n ++ encStartSuffix) :: constRestBin
  have hrepFlat_eq : ∀ n : ℕ, repFlat n = (List.replicate n encTrue).flatten := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [repFlat, List.replicate_succ, List.flatten_cons, ← ih]
  have hred_eq : ∀ n : ℕ,
      red n = (mpcpToPCP (tmToMPCP M (List.replicate n true))).map
        (fun p => (encodeSymList e p.1, encodeSymList e p.2)) := by
    intro n
    simp only [red, mpcpToPCP, tmToMPCP, List.map_cons, constRestBin, constRestPCP]
    congr 1
    congr 1
    have hbot : (PCPSym.star : Sym₁) :: rightStar
        ([(MPCPSym.delim : Sym₀), .wall, .state M.start] ++
          (List.replicate n true).map (fun b => (MPCPSym.tape (M.embed b) : Sym₀)) ++
          [.tape M.blank, .delim]) =
        [(PCPSym.star : Sym₁), .char .delim, .star, .char .wall, .star, .char (.state M.start), .star] ++
          (List.replicate n [(PCPSym.char (.tape (M.embed true)) : Sym₁), .star]).flatten ++
          [.char (.tape M.blank), .star, .char .delim, .star] := by
      rw [rightStar_append, rightStar_append]
      have hrep : rightStar ((List.replicate n true).map (fun b => (MPCPSym.tape (M.embed b) : Sym₀))) =
          (List.replicate n [(PCPSym.char (.tape (M.embed true)) : Sym₁), .star]).flatten := by
        induction n with
        | zero => rfl
        | succ n ih =>
          simp only [List.replicate_succ, List.map_cons, rightStar, List.flatten_cons, ih]
          rfl
      rw [hrep]
      simp [rightStar]
    have hrepEnc : ∀ k : ℕ, (List.replicate k encTrue).flatten =
        encodeSymList e (List.replicate k [(PCPSym.char (.tape (M.embed true)) : Sym₁), .star]).flatten := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [List.replicate_succ, List.flatten_cons, encodeSymList_append, ← ih]
        rfl
    rw [hbot, encodeSymList_append, encodeSymList_append, hrepFlat_eq n]
    congr 1
    congr 1
    exact hrepEnc n
  have hred_comp : Computable red := by
    have hflat : Primrec repFlat :=
      Primrec.nat_rec₁ ([] : List Bool)
        (Primrec.list_append.comp (Primrec.const encTrue) Primrec.snd).to₂
    have hbot : Primrec (fun n : ℕ => encStartPrefix ++ repFlat n ++ encStartSuffix) :=
      (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const encStartPrefix) hflat)
        (Primrec.const encStartSuffix))
    exact (Primrec.list_cons.comp (Primrec.pair (Primrec.const encStartTop) hbot)
      (Primrec.const constRestBin)).to_comp
  refine ⟨red, hred_comp, fun n => ?_⟩
  rw [← hM n, hred_eq n, ← hasPCPSolution_map_encode e, ← mpcp_iff_pcp]
  exact ⟨mpcp_complete M (List.replicate n true), mpcp_sound M (List.replicate n true)⟩

theorem not_computablePred_hasBinaryPCPSolution :
    ¬ ComputablePred HasBinaryPCPSolution :=
  fun hcomp => not_computablePred_haltingCode
    (ComputablePred.computable_of_manyOneReducible haltingCode_manyOne_hasBinaryPCPSolution hcomp)

end BinaryPCP


end DecidingAbstractFreeness
