module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

/-!
# Binary tries for kernel-verified word polynomials and prefix-closure checks

This module implements simple binary tries over `Fin 2` (`0 = a`, `1 = b`) for:
1. `BinTrie ℤ`: noncommutative polynomials in `{a, b}*`, with exact kernel-decidable
   equality, support extraction, and multiplication by sparse polynomials.
2. `BinTrie Bool`: finite binary word sets, with fast kernel-decidable prefix/suffix
   closure verification for the Sardinas–Patterson unique-decipherability criterion.
-/

namespace CommutativePrefixPowers

inductive BinTrie (β : Type*) where
  | leaf : BinTrie β
  | node : β → BinTrie β → BinTrie β → BinTrie β
  deriving DecidableEq, Repr

namespace BinTrie

/-! ### `ℤ`-valued binary tries (noncommutative binary polynomials) -/

def getZ : BinTrie ℤ → List (Fin 2) → ℤ
  | .leaf, _ => 0
  | .node v _ _, [] => v
  | .node _ l r, c :: cs => if c = 0 then l.getZ cs else r.getZ cs

def addZ : BinTrie ℤ → BinTrie ℤ → BinTrie ℤ
  | .leaf, t => t
  | t, .leaf => t
  | .node v₁ l₁ r₁, .node v₂ l₂ r₂ => .node (v₁ + v₂) (addZ l₁ l₂) (addZ r₁ r₂)

def negZ : BinTrie ℤ → BinTrie ℤ
  | .leaf => .leaf
  | .node v l r => .node (-v) (negZ l) (negZ r)

def subZ (t₁ t₂ : BinTrie ℤ) : BinTrie ℤ :=
  addZ t₁ (negZ t₂)

def scaleZ (k : ℤ) : BinTrie ℤ → BinTrie ℤ
  | .leaf => .leaf
  | .node v l r => .node (k * v) (scaleZ k l) (scaleZ k r)

def shiftZ : List (Fin 2) → BinTrie ℤ → BinTrie ℤ
  | [], t => t
  | c :: cs, t => if c = 0 then .node 0 (shiftZ cs t) .leaf else .node 0 .leaf (shiftZ cs t)

def singleZ (w : List (Fin 2)) (k : ℤ) : BinTrie ℤ :=
  shiftZ w (.node k .leaf .leaf)

def ofSparse (l : List (List (Fin 2) × ℤ)) : BinTrie ℤ :=
  l.foldl (fun acc p => addZ acc (singleZ p.1 p.2)) .leaf

def mulSparse (l : List (List (Fin 2) × ℤ)) (t : BinTrie ℤ) : BinTrie ℤ :=
  l.foldl (fun acc p => addZ acc (shiftZ p.1 (scaleZ p.2 t))) .leaf

def allZ (p : ℤ → Bool) : BinTrie ℤ → Bool
  | .leaf => true
  | .node v l r => p v && allZ p l && allZ p r

def dotZ : BinTrie ℤ → BinTrie ℤ → ℤ
  | .leaf, _ => 0
  | _, .leaf => 0
  | .node v₁ l₁ r₁, .node v₂ l₂ r₂ => v₁ * v₂ + dotZ l₁ l₂ + dotZ r₁ r₂

def supportList : BinTrie ℤ → List (List (Fin 2))
  | .leaf => []
  | .node v l r =>
    (if v ≠ 0 then [[]] else []) ++
      (supportList l).map (List.cons 0) ++
      (supportList r).map (List.cons 1)

theorem getZ_addZ (t₁ t₂ : BinTrie ℤ) (w : List (Fin 2)) :
    (addZ t₁ t₂).getZ w = t₁.getZ w + t₂.getZ w := by
  induction t₁ generalizing t₂ w with
  | leaf => simp [addZ, getZ]
  | node v₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf => simp [addZ, getZ]
    | node v₂ l₂ r₂ =>
      cases w with
      | nil => simp [addZ, getZ]
      | cons c cs =>
        by_cases hc : c = 0
        · simp [addZ, getZ, hc, ihl]
        · simp [addZ, getZ, hc, ihr]

theorem getZ_negZ (t : BinTrie ℤ) (w : List (Fin 2)) :
    (negZ t).getZ w = -t.getZ w := by
  induction t generalizing w with
  | leaf => simp [negZ, getZ]
  | node v l r ihl ihr =>
    cases w with
    | nil => simp [negZ, getZ]
    | cons c cs =>
      by_cases hc : c = 0
      · simp [negZ, getZ, hc, ihl]
      · simp [negZ, getZ, hc, ihr]

theorem getZ_subZ (t₁ t₂ : BinTrie ℤ) (w : List (Fin 2)) :
    (subZ t₁ t₂).getZ w = t₁.getZ w - t₂.getZ w := by
  rw [subZ, getZ_addZ, getZ_negZ, sub_eq_add_neg]

theorem getZ_scaleZ (k : ℤ) (t : BinTrie ℤ) (w : List (Fin 2)) :
    (scaleZ k t).getZ w = k * t.getZ w := by
  induction t generalizing w with
  | leaf => simp [scaleZ, getZ]
  | node v l r ihl ihr =>
    cases w with
    | nil => simp [scaleZ, getZ]
    | cons c cs =>
      by_cases hc : c = 0
      · simp [scaleZ, getZ, hc, ihl]
      · simp [scaleZ, getZ, hc, ihr]

theorem getZ_shiftZ (u : List (Fin 2)) (t : BinTrie ℤ) (w : List (Fin 2)) :
    (shiftZ u t).getZ w = if u <+: w then t.getZ (w.drop u.length) else 0 := by
  induction u generalizing w with
  | nil => simp [shiftZ]
  | cons a us ih =>
    cases w with
    | nil =>
      by_cases ha : a = 0 <;> simp [shiftZ, getZ, ha]
    | cons c cs =>
      have hfin : ∀ x : Fin 2, x ≠ 0 ↔ x = 1 := by decide
      by_cases ha : a = 0
      · subst ha
        by_cases hc : c = 0
        · subst hc
          simp [shiftZ, getZ, ih]
        · simp [shiftZ, getZ, hc, Ne.symm hc]
      · have ha1 : a = 1 := (hfin a).mp ha
        subst ha1
        by_cases hc : c = 0
        · subst hc
          simp [shiftZ, getZ]
        · have hc1 : c = 1 := (hfin c).mp hc
          subst hc1
          simp [shiftZ, getZ, ih]

theorem getZ_singleZ (u : List (Fin 2)) (k : ℤ) (w : List (Fin 2)) :
    (singleZ u k).getZ w = if u = w then k else 0 := by
  rw [singleZ, getZ_shiftZ]
  by_cases h : u = w
  · subst h
    simp [getZ]
  · by_cases hp : u <+: w
    · obtain ⟨s, rfl⟩ := hp
      have hs : s ≠ [] := fun h0 => h (by simp [h0])
      cases s with
      | nil => exact absurd rfl hs
      | cons c cs =>
        by_cases hc : c = 0 <;> simp [getZ, h, hc]
    · simp [hp, h]

theorem getZ_ofSparse_aux (acc : BinTrie ℤ) (l : List (List (Fin 2) × ℤ)) (w : List (Fin 2)) :
    (l.foldl (fun a p => addZ a (singleZ p.1 p.2)) acc).getZ w =
      acc.getZ w + (l.map fun p => if p.1 = w then p.2 else 0).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, getZ_addZ, getZ_singleZ]
    ring

theorem getZ_ofSparse (l : List (List (Fin 2) × ℤ)) (w : List (Fin 2)) :
    (ofSparse l).getZ w = (l.map fun p => if p.1 = w then p.2 else 0).sum := by
  simpa [ofSparse, getZ] using getZ_ofSparse_aux .leaf l w

theorem getZ_mulSparse_aux (acc : BinTrie ℤ) (l : List (List (Fin 2) × ℤ))
    (t : BinTrie ℤ) (w : List (Fin 2)) :
    (l.foldl (fun a p => addZ a (shiftZ p.1 (scaleZ p.2 t))) acc).getZ w =
      acc.getZ w +
        (l.map fun p => if p.1 <+: w then p.2 * t.getZ (w.drop p.1.length) else 0).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, getZ_addZ, getZ_shiftZ,
      getZ_scaleZ]
    ring

theorem getZ_mulSparse (l : List (List (Fin 2) × ℤ)) (t : BinTrie ℤ) (w : List (Fin 2)) :
    (mulSparse l t).getZ w =
      (l.map fun p => if p.1 <+: w then p.2 * t.getZ (w.drop p.1.length) else 0).sum := by
  simpa [mulSparse, getZ] using getZ_mulSparse_aux .leaf l t w

theorem allZ_spec {p : ℤ → Bool} (hp0 : p 0 = true) {t : BinTrie ℤ}
    (ht : allZ p t = true) (w : List (Fin 2)) : p (t.getZ w) = true := by
  induction t generalizing w with
  | leaf => simpa [getZ] using hp0
  | node v l r ihl ihr =>
    simp only [allZ, Bool.and_eq_true] at ht
    cases w with
    | nil => exact ht.1.1
    | cons c cs =>
      by_cases hc : c = 0
      · simpa [getZ, hc] using ihl ht.1.2 cs
      · simpa [getZ, hc] using ihr ht.2 cs

theorem eq_getZ_of_subZ_allZ_zero {t₁ t₂ : BinTrie ℤ}
    (h : allZ (fun k => decide (k = 0)) (subZ t₁ t₂) = true) :
    ∀ w : List (Fin 2), t₁.getZ w = t₂.getZ w := by
  intro w
  have hz := allZ_spec (p := fun k => decide (k = 0)) rfl h w
  rw [getZ_subZ, decide_eq_true_eq] at hz
  omega

theorem mem_supportList_iff (t : BinTrie ℤ) (w : List (Fin 2)) :
    w ∈ supportList t ↔ t.getZ w ≠ 0 := by
  induction t generalizing w with
  | leaf => simp [supportList, getZ]
  | node v l r ihl ihr =>
    cases w with
    | nil =>
      simp only [supportList, List.mem_append, List.mem_map, getZ]
      constructor
      · rintro ((h | ⟨u, _, hu⟩) | ⟨u, _, hu⟩)
        · split_ifs at h with hv
          · exact hv
          · simp at h
        · exact absurd hu (by simp)
        · exact absurd hu (by simp)
      · intro hv
        left; left
        simp [hv]
    | cons c cs =>
      have hfin : ∀ x : Fin 2, x ≠ 0 ↔ x = 1 := by decide
      simp only [supportList, List.mem_append, List.mem_map, getZ]
      by_cases hc : c = 0
      · subst hc
        simp only [ite_true]
        rw [← ihl cs]
        constructor
        · rintro ((h | ⟨u, hu, heq⟩) | ⟨u, _, heq⟩)
          · split_ifs at h <;> simp at h
          · cases heq; exact hu
          · cases heq
        · intro hcs
          left; right; exact ⟨cs, hcs, rfl⟩
      · have hc1 : c = 1 := (hfin c).mp hc
        subst hc1
        simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false]
        rw [← ihr cs]
        constructor
        · rintro ((h | ⟨u, _, heq⟩) | ⟨u, hu, heq⟩)
          · split_ifs at h <;> simp at h
          · cases heq
          · cases heq; exact hu
        · intro hcs
          right; exact ⟨cs, hcs, rfl⟩

theorem nodup_supportList (t : BinTrie ℤ) : (supportList t).Nodup := by
  induction t with
  | leaf => simp [supportList]
  | node v l r ihl ihr =>
    simp only [supportList]
    have h0 : (if v ≠ 0 then ([[]] : List (List (Fin 2))) else []).Nodup := by
      split_ifs <;> simp
    have h1 : ((supportList l).map (List.cons 0)).Nodup :=
      ihl.map (fun _ _ h => List.cons.inj h |>.2)
    have h2 : ((supportList r).map (List.cons 1)).Nodup :=
      ihr.map (fun _ _ h => List.cons.inj h |>.2)
    apply List.Nodup.append
    · apply List.Nodup.append h0 h1
      intro x hx hy
      rcases List.mem_map.mp hy with ⟨u, _, hu⟩
      split_ifs at hx with hv
      · simp only [List.mem_singleton] at hx
        subst hx; simp at hu
      · simp at hx
    · exact h2
    · intro x hx hy
      rcases List.mem_map.mp hy with ⟨u, _, hu⟩
      rcases List.mem_append.mp hx with hx | hx
      · split_ifs at hx with hv
        · simp only [List.mem_singleton] at hx
          subst hx; simp at hu
        · simp at hx
      · rcases List.mem_map.mp hx with ⟨w, _, hw⟩
        rw [← hw] at hu; simp at hu

def countNonZero : BinTrie ℤ → ℕ
  | .leaf => 0
  | .node v l r => (if v ≠ 0 then 1 else 0) + countNonZero l + countNonZero r

theorem length_supportList (t : BinTrie ℤ) : t.supportList.length = t.countNonZero := by
  induction t with
  | leaf => rfl
  | node v l r ihl ihr =>
    simp only [supportList, countNonZero, List.length_append, List.length_map, ihl, ihr]
    split_ifs <;> simp

/-! ### `Bool`-valued binary tries (Sardinas–Patterson remainder checks) -/

def getB : BinTrie Bool → List (Fin 2) → Bool
  | .leaf, _ => false
  | .node v _ _, [] => v
  | .node _ l r, c :: cs => if c = 0 then l.getB cs else r.getB cs

def insertB : List (Fin 2) → BinTrie Bool → BinTrie Bool
  | [], .leaf => .node true .leaf .leaf
  | [], .node _ l r => .node true l r
  | c :: cs, .leaf =>
    if c = 0 then .node false (insertB cs .leaf) .leaf
    else .node false .leaf (insertB cs .leaf)
  | c :: cs, .node v l r =>
    if c = 0 then .node v (insertB cs l) r
    else .node v l (insertB cs r)

def ofWordsB (ws : List (List (Fin 2))) : BinTrie Bool :=
  ws.foldl (fun acc w => insertB w acc) .leaf

def subTrieB : BinTrie Bool → List (Fin 2) → BinTrie Bool
  | t, [] => t
  | .leaf, _ :: _ => .leaf
  | .node _ l r, c :: cs => if c = 0 then subTrieB l cs else subTrieB r cs

def clearRootB : BinTrie Bool → BinTrie Bool
  | .leaf => .leaf
  | .node _ l r => .node false l r

def isSubsetOfB : BinTrie Bool → BinTrie Bool → Bool
  | .leaf, _ => true
  | .node v l r, .leaf => !v && isSubsetOfB l .leaf && isSubsetOfB r .leaf
  | .node v₁ l₁ r₁, .node v₂ l₂ r₂ =>
    (!v₁ || v₂) && isSubsetOfB l₁ l₂ && isSubsetOfB r₁ r₂

def prefixesDropInB : BinTrie Bool → BinTrie Bool → List (Fin 2) → Bool
  | .leaf, _, _ => true
  | .node v _ _, tR, [] => !v || tR.getB []
  | .node v l r, tR, c :: cs =>
    (!v || tR.getB (c :: cs)) &&
      (if c = 0 then prefixesDropInB l tR cs else prefixesDropInB r tR cs)

theorem getB_insertB (u : List (Fin 2)) (t : BinTrie Bool) (w : List (Fin 2)) :
    (insertB u t).getB w = (decide (u = w) || t.getB w) := by
  induction u generalizing t w with
  | nil =>
    cases t <;> cases w <;> simp [insertB, getB]
  | cons a us ih =>
    have hfin : ∀ x : Fin 2, x ≠ 0 ↔ x = 1 := by decide
    cases t with
    | leaf =>
      cases w with
      | nil => by_cases ha : a = 0 <;> simp [insertB, getB, ha]
      | cons c cs =>
        by_cases ha : a = 0
        · subst ha
          by_cases hc : c = 0
          · subst hc; simp [insertB, getB, ih]
          · simp [insertB, getB, hc, Ne.symm hc]
        · have ha1 : a = 1 := (hfin a).mp ha
          subst ha1
          by_cases hc : c = 0
          · subst hc; simp [insertB, getB]
          · have hc1 : c = 1 := (hfin c).mp hc
            subst hc1; simp [insertB, getB, ih]
    | node v l r =>
      cases w with
      | nil => by_cases ha : a = 0 <;> simp [insertB, getB, ha]
      | cons c cs =>
        by_cases ha : a = 0
        · subst ha
          by_cases hc : c = 0
          · subst hc; simp [insertB, getB, ih]
          · simp [insertB, getB, hc, Ne.symm hc]
        · have ha1 : a = 1 := (hfin a).mp ha
          subst ha1
          by_cases hc : c = 0
          · subst hc; simp [insertB, getB]
          · have hc1 : c = 1 := (hfin c).mp hc
            subst hc1; simp [insertB, getB, ih]

theorem getB_ofWordsB_aux (acc : BinTrie Bool) (ws : List (List (Fin 2))) (w : List (Fin 2)) :
    (ws.foldl (fun t u => insertB u t) acc).getB w = (decide (w ∈ ws) || acc.getB w) := by
  induction ws generalizing acc with
  | nil => simp
  | cons u us ih =>
    simp only [List.foldl_cons, ih, getB_insertB, List.mem_cons]
    by_cases h1 : w = u
    · subst h1; simp
    · have h1' : u ≠ w := Ne.symm h1
      simp [h1, h1']

theorem getB_ofWordsB (ws : List (List (Fin 2))) (w : List (Fin 2)) :
    (ofWordsB ws).getB w = decide (w ∈ ws) := by
  simpa [ofWordsB, getB] using getB_ofWordsB_aux .leaf ws w

theorem getB_subTrieB (t : BinTrie Bool) (u s : List (Fin 2)) :
    (subTrieB t u).getB s = t.getB (u ++ s) := by
  induction u generalizing t with
  | nil => simp [subTrieB]
  | cons c cs ih =>
    cases t with
    | leaf => simp [subTrieB, getB]
    | node v l r =>
      by_cases hc : c = 0
      · simp [subTrieB, getB, hc, ih]
      · simp [subTrieB, getB, hc, ih]

theorem getB_clearRootB (t : BinTrie Bool) (s : List (Fin 2)) :
    (clearRootB t).getB s = if s = [] then false else t.getB s := by
  cases t with
  | leaf => cases s <;> simp [clearRootB, getB]
  | node v l r => cases s <;> simp [clearRootB, getB]

theorem isSubsetOfB_spec {t₁ t₂ : BinTrie Bool}
    (h : isSubsetOfB t₁ t₂ = true) (w : List (Fin 2)) :
    t₁.getB w = true → t₂.getB w = true := by
  induction t₁ generalizing t₂ w with
  | leaf => simp [getB]
  | node v₁ l₁ r₁ ihl ihr =>
    cases t₂ with
    | leaf =>
      simp only [isSubsetOfB, Bool.and_eq_true, Bool.not_eq_true'] at h
      cases w with
      | nil => simp [getB, h.1.1]
      | cons c cs =>
        by_cases hc : c = 0
        · simpa [getB, hc] using ihl h.1.2 cs
        · simpa [getB, hc] using ihr h.2 cs
    | node v₂ l₂ r₂ =>
      simp only [isSubsetOfB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      cases w with
      | nil =>
        intro hv₁
        simp only [getB] at hv₁ ⊢
        rcases h.1.1 with hfalse | htrue
        · exact absurd hv₁ (by simp [hfalse])
        · exact htrue
      | cons c cs =>
        by_cases hc : c = 0
        · simpa [getB, hc] using ihl h.1.2 cs
        · simpa [getB, hc] using ihr h.2 cs

theorem prefixesDropInB_spec {tE tR : BinTrie Bool} {r : List (Fin 2)}
    (h : prefixesDropInB tE tR r = true) :
    ∀ u s : List (Fin 2), u ++ s = r → tE.getB u = true → tR.getB s = true := by
  induction r generalizing tE with
  | nil =>
    intro u s hus hu
    have hu0 : u = [] := (List.append_eq_nil_iff.mp hus).1
    have hs0 : s = [] := (List.append_eq_nil_iff.mp hus).2
    subst hu0; subst hs0
    cases tE with
    | leaf => simp [getB] at hu
    | node v l r =>
      simp only [prefixesDropInB, Bool.or_eq_true, Bool.not_eq_true'] at h
      simp only [getB] at hu
      rcases h with hfalse | htrue
      · exact absurd hu (by simp [hfalse])
      · exact htrue
  | cons c cs ih =>
    intro u s hus hu
    cases tE with
    | leaf => simp [getB] at hu
    | node v l r =>
      simp only [prefixesDropInB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      cases u with
      | nil =>
        simp only [List.nil_append] at hus
        subst hus
        simp only [getB] at hu
        rcases h.1 with hfalse | htrue
        · exact absurd hu (by simp [hfalse])
        · exact htrue
      | cons a us =>
        simp only [List.cons_append, List.cons.injEq] at hus
        rcases hus with ⟨rfl, rfl⟩
        by_cases hc : a = 0
        · simp only [hc, ite_true] at h
          simp only [getB, hc, ite_true] at hu
          exact ih h.2 us s rfl hu
        · simp only [hc, ite_false] at h
          simp only [getB, hc, ite_false] at hu
          exact ih h.2 us s rfl hu

end BinTrie

end CommutativePrefixPowers
