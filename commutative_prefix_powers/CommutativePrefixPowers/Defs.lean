module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

set_option autoImplicit false

/-!
# Core definitions for commutatively prefix powers of finite codes

These definitions match `Challenge.lean` verbatim so that `Solution.lean` proves
definitionally identical types without importing `Challenge.lean`.
-/

namespace CommutativePrefixPowers

/-- A set `X` of words over an alphabet `α` is a *code* if every element of `X` is nonempty
and every word in `X*` has a unique factorization into elements of `X`. -/
def IsCode {α : Type*} (X : Set (List α)) : Prop :=
  (∀ w ∈ X, w ≠ []) ∧
    ∀ l₁ l₂ : List (List α),
      (∀ w ∈ l₁, w ∈ X) → (∀ w ∈ l₂, w ∈ X) → l₁.flatten = l₂.flatten → l₁ = l₂

/-- A set `X` of words over `α` is a *prefix code* if every element is nonempty and no element
is a proper prefix of another. -/
def IsPrefixCode {α : Type*} (X : Set (List α)) : Prop :=
  (∀ w ∈ X, w ≠ []) ∧ ∀ u ∈ X, ∀ v ∈ X, u <+: v → u = v

/-- Two sets of words over `α` are *commutatively equivalent* if there is a bijection between
them preserving the number of occurrences of each letter. -/
def IsCommutativelyEquiv {α : Type*} [DecidableEq α] (X Y : Set (List α)) : Prop :=
  ∃ e : X ≃ Y, ∀ (w : X) (c : α), (e w : List α).count c = (w : List α).count c

/-- A set of words is *commutatively prefix* if it is commutatively equivalent to a prefix
code. -/
def IsCommutativelyPrefix {α : Type*} [DecidableEq α] (X : Set (List α)) : Prop :=
  ∃ Y : Set (List α), IsPrefixCode Y ∧ IsCommutativelyEquiv X Y

/-- The `r`-th power `X^r` of a set of words `X`: the set of products of exactly `r` words
of `X`. -/
def codePow {α : Type*} (X : Set (List α)) (r : ℕ) : Set (List α) :=
  {w | ∃ l : List (List α), l.length = r ∧ (∀ u ∈ l, u ∈ X) ∧ l.flatten = w}

/-- The `r`-th power of a finite set of words as a `Finset`, computed by iterated concatenation. -/
def codePowFinset {α : Type*} [DecidableEq α] (X : Finset (List α)) : ℕ → Finset (List α)
  | 0 => {[]}
  | r + 1 => (X ×ˢ codePowFinset X r).image fun p => p.1 ++ p.2

/-- A code `X` is *complete* if every word over `α` occurs as a factor of some product of
codewords in `X`. -/
def IsCompleteCode {α : Type*} (X : Set (List α)) : Prop :=
  IsCode X ∧
    ∀ w : List α, ∃ (p s : List α) (l : List (List α)),
      (∀ u ∈ l, u ∈ X) ∧ l.flatten = p ++ w ++ s

/-- A code `X` is *maximal* if no strictly larger set of words over `α` is a code. -/
def IsMaximalCode {α : Type*} (X : Set (List α)) : Prop :=
  IsCode X ∧ ∀ Y : Set (List α), IsCode Y → X ⊆ Y → Y = X

/-- The coefficient of the monomial with letter-count vector `v : α → ℕ` in the formal series
`(1 - W) / (1 - ∑_{a ∈ α} a)`: the number of all words with counts `v` minus the sum, over all
`w ∈ W` with letter counts pointwise at most `v`, of the number of continuations of `w` with
counts `v`. -/
def treeExcess {α : Type*} [Fintype α] [DecidableEq α]
    (W : Finset (List α)) (v : α → ℕ) : ℤ :=
  (Nat.multinomial Finset.univ v : ℤ) -
    ∑ w ∈ W.filter (fun w => ∀ c : α, w.count c ≤ v c),
      (Nat.multinomial Finset.univ (fun c => v c - w.count c) : ℤ)

/-! ### Basic properties of codes, powers, and commutative equivalence -/

theorem codePowFinset_coe {α : Type*} [DecidableEq α] (X : Finset (List α)) (r : ℕ) :
    (codePowFinset X r : Set (List α)) = codePow (X : Set (List α)) r := by
  induction r with
  | zero =>
    ext w
    simp [codePowFinset, codePow]
  | succ r ih =>
    ext w
    simp only [codePowFinset, Finset.coe_image, Finset.coe_product, Set.mem_image,
      Set.mem_prod, Finset.mem_coe, ih, codePow, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨u, v, ⟨hu, ⟨l, hl_len, hl_mem, rfl⟩⟩, rfl⟩
      refine ⟨u :: l, by simp [hl_len], ?_, rfl⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hu
      · exact hl_mem x hx
    · rintro ⟨l, hl_len, hl_mem, rfl⟩
      cases l with
      | nil => simp at hl_len
      | cons u t =>
        refine ⟨u, t.flatten, ⟨hl_mem u (by simp), ⟨t, by simpa using hl_len, ?_, rfl⟩⟩, rfl⟩
        intro x hx
        exact hl_mem x (by simp [hx])

theorem IsPrefixCode.isCode {α : Type*} {X : Set (List α)} (hX : IsPrefixCode X) :
    IsCode X := by
  refine ⟨hX.1, ?_⟩
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ hl₂ hflat
    cases l₂ with
    | nil => rfl
    | cons u t =>
      simp only [List.flatten_nil, List.flatten_cons, List.nil_eq, List.append_eq_nil_iff] at hflat
      exact absurd hflat.1 (hX.1 u (hl₂ u (by simp)))
  | cons u₁ t₁ ih =>
    intro l₂ hl₁ hl₂ hflat
    cases l₂ with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil, List.append_eq_nil_iff] at hflat
      exact absurd hflat.1 (hX.1 u₁ (hl₁ u₁ (by simp)))
    | cons u₂ t₂ =>
      simp only [List.flatten_cons] at hflat
      have hu₁ : u₁ ∈ X := hl₁ u₁ (by simp)
      have hu₂ : u₂ ∈ X := hl₂ u₂ (by simp)
      have heq : u₁ = u₂ := by
        rcases List.append_eq_append_iff.mp hflat with ⟨s, rfl, _⟩ | ⟨s, rfl, _⟩
        · exact hX.2 u₁ hu₁ (u₁ ++ s) hu₂ ⟨s, rfl⟩
        · exact (hX.2 u₂ hu₂ (u₂ ++ s) hu₁ ⟨s, rfl⟩).symm
      subst heq
      have htail : t₁.flatten = t₂.flatten := List.append_cancel_left hflat
      congr 1
      exact ih t₂ (fun w hw => hl₁ w (by simp [hw])) (fun w hw => hl₂ w (by simp [hw])) htail

theorem IsPrefixCode.mono {α : Type*} {X Y : Set (List α)}
    (hY : IsPrefixCode Y) (hXY : X ⊆ Y) : IsPrefixCode X :=
  ⟨fun w hw => hY.1 w (hXY hw), fun u hu v hv huv => hY.2 u (hXY hu) v (hXY hv) huv⟩

theorem IsPrefixCode.codePow {α : Type*} {Y : Set (List α)} (hY : IsPrefixCode Y)
    {r : ℕ} (hr : 1 ≤ r) : IsPrefixCode (CommutativePrefixPowers.codePow Y r) := by
  constructor
  · rintro w ⟨l, hl_len, hl_mem, rfl⟩
    cases l with
    | nil => simp at hl_len; omega
    | cons u t =>
      simp only [List.flatten_cons, ne_eq, List.append_eq_nil_iff, not_and]
      intro hu
      exact absurd hu (hY.1 u (hl_mem u (by simp)))
  · rintro u ⟨l₁, hl₁_len, hl₁_mem, rfl⟩ v ⟨l₂, hl₂_len, hl₂_mem, rfl⟩ hpref
    have hEq : l₁ = l₂ := by
      have hgen : ∀ (n : ℕ) (a b : List (List α)),
          a.length = n → b.length = n →
          (∀ x ∈ a, x ∈ Y) → (∀ x ∈ b, x ∈ Y) →
          a.flatten <+: b.flatten → a = b := by
        intro n
        induction n with
        | zero =>
          intro a b ha hb _ _ _
          rw [List.length_eq_zero_iff.mp ha, List.length_eq_zero_iff.mp hb]
        | succ n ih =>
          intro a b ha hb hma hmb hp
          cases a with
          | nil => simp at ha
          | cons x₁ t₁ =>
            cases b with
            | nil => simp at hb
            | cons x₂ t₂ =>
              simp only [List.flatten_cons] at hp
              obtain ⟨s, hs⟩ := hp
              rw [List.append_assoc] at hs
              have hx₁ : x₁ ∈ Y := hma x₁ (by simp)
              have hx₂ : x₂ ∈ Y := hmb x₂ (by simp)
              have hxeq : x₁ = x₂ := by
                rcases List.append_eq_append_iff.mp hs with ⟨k, rfl, _⟩ | ⟨k, rfl, _⟩
                · exact hY.2 x₁ hx₁ (x₁ ++ k) hx₂ ⟨k, rfl⟩
                · exact (hY.2 x₂ hx₂ (x₂ ++ k) hx₁ ⟨k, rfl⟩).symm
              subst hxeq
              have hts : t₁.flatten ++ s = t₂.flatten := List.append_cancel_left hs
              congr 1
              exact ih t₁ t₂ (by simpa using ha) (by simpa using hb)
                (fun w hw => hma w (by simp [hw])) (fun w hw => hmb w (by simp [hw])) ⟨s, hts⟩
      exact hgen r l₁ l₂ hl₁_len hl₂_len hl₁_mem hl₂_mem hpref
    rw [hEq]

theorem codePow_mono {α : Type*} {X Z : Set (List α)} (hXZ : X ⊆ Z) (r : ℕ) :
    codePow X r ⊆ codePow Z r := by
  rintro w ⟨l, hl_len, hl_mem, rfl⟩
  exact ⟨l, hl_len, fun u hu => hXZ (hl_mem u hu), rfl⟩

theorem IsCommutativelyPrefix.mono {α : Type*} [DecidableEq α]
    {W₁ W₂ : Set (List α)} (hsub : W₁ ⊆ W₂) (h₂ : IsCommutativelyPrefix W₂) :
    IsCommutativelyPrefix W₁ := by
  obtain ⟨Y, hYpref, e, he⟩ := h₂
  let Y₁ : Set (List α) := {y | ∃ w : W₁, (e ⟨w.1, hsub w.2⟩ : List α) = y}
  refine ⟨Y₁, hYpref.mono ?_, ?_⟩
  · rintro y ⟨w, rfl⟩
    exact (e ⟨w.1, hsub w.2⟩).2
  · refine ⟨Equiv.ofBijective
      (fun w : W₁ => ⟨(e ⟨w.1, hsub w.2⟩ : List α), ⟨w, rfl⟩⟩) ⟨?_, ?_⟩, ?_⟩
    · intro w₁ w₂ h
      have hval : (e ⟨w₁.1, hsub w₁.2⟩ : List α) = (e ⟨w₂.1, hsub w₂.2⟩ : List α) :=
        Subtype.mk.inj h
      have h'' : (⟨w₁.1, hsub w₁.2⟩ : W₂) = ⟨w₂.1, hsub w₂.2⟩ := e.injective (Subtype.ext hval)
      exact Subtype.ext (Subtype.mk.inj h'')
    · rintro ⟨y, ⟨w, rfl⟩⟩
      exact ⟨w, rfl⟩
    · intro w c
      exact he ⟨w.1, hsub w.2⟩ c

theorem list_count_flatten {α : Type*} [DecidableEq α] (l : List (List α)) (c : α) :
    l.flatten.count c = (l.map fun w => w.count c).sum := by
  induction l with
  | nil => simp
  | cons u t ih => simp [List.count_append, ih]

theorem IsCommutativelyPrefix.codePow {α : Type*} [DecidableEq α]
    {X : Set (List α)} (hX : IsCode X) (hcp : IsCommutativelyPrefix X)
    {r : ℕ} (hr : 1 ≤ r) :
    IsCommutativelyPrefix (CommutativePrefixPowers.codePow X r) := by
  obtain ⟨Y, hYpref, e, he⟩ := hcp
  have hYcode : IsCode Y := hYpref.isCode
  refine ⟨CommutativePrefixPowers.codePow Y r, hYpref.codePow hr, ?_⟩
  let toTupleX : CommutativePrefixPowers.codePow X r ≃ (Fin r → X) :=
    Equiv.ofBijective
      (fun w => fun i =>
        ⟨(Classical.choose w.2).get (i.cast (Classical.choose_spec w.2).1.symm),
          (Classical.choose_spec w.2).2.1 _ (List.get_mem _ _)⟩)
      ⟨by
        intro w₁ w₂ h
        have h1 := Classical.choose_spec w₁.2
        have h2 := Classical.choose_spec w₂.2
        have hl : Classical.choose w₁.2 = Classical.choose w₂.2 := by
          apply List.ext_get (h1.1.trans h2.1.symm)
          intro n hn₁ hn₂
          have hi := congrFun h ⟨n, h1.1 ▸ hn₁⟩
          exact congrArg Subtype.val hi
        exact Subtype.ext (h1.2.2.symm.trans ((congrArg List.flatten hl).trans h2.2.2)),
      by
        intro f
        let l : List (List α) := List.ofFn fun i => (f i : List α)
        have hmem : l.flatten ∈ CommutativePrefixPowers.codePow X r :=
          ⟨l, by simp [l], fun u hu => by
            rcases List.mem_ofFn.mp hu with ⟨i, rfl⟩
            exact (f i).2, rfl⟩
        refine ⟨⟨l.flatten, hmem⟩, ?_⟩
        funext i
        have hspec := Classical.choose_spec hmem
        have hl : Classical.choose hmem = l :=
          hX.2 _ l hspec.2.1
            (fun u hu => by rcases List.mem_ofFn.mp hu with ⟨j, rfl⟩; exact (f j).2)
            hspec.2.2
        apply Subtype.ext
        change (Classical.choose hmem).get _ = (f i : List α)
        simp [hl, l]⟩
  let toTupleY : CommutativePrefixPowers.codePow Y r ≃ (Fin r → Y) :=
    Equiv.ofBijective
      (fun w => fun i =>
        ⟨(Classical.choose w.2).get (i.cast (Classical.choose_spec w.2).1.symm),
          (Classical.choose_spec w.2).2.1 _ (List.get_mem _ _)⟩)
      ⟨by
        intro w₁ w₂ h
        have h1 := Classical.choose_spec w₁.2
        have h2 := Classical.choose_spec w₂.2
        have hl : Classical.choose w₁.2 = Classical.choose w₂.2 := by
          apply List.ext_get (h1.1.trans h2.1.symm)
          intro n hn₁ hn₂
          have hi := congrFun h ⟨n, h1.1 ▸ hn₁⟩
          exact congrArg Subtype.val hi
        exact Subtype.ext (h1.2.2.symm.trans ((congrArg List.flatten hl).trans h2.2.2)),
      by
        intro f
        let l : List (List α) := List.ofFn fun i => (f i : List α)
        have hmem : l.flatten ∈ CommutativePrefixPowers.codePow Y r :=
          ⟨l, by simp [l], fun u hu => by
            rcases List.mem_ofFn.mp hu with ⟨i, rfl⟩
            exact (f i).2, rfl⟩
        refine ⟨⟨l.flatten, hmem⟩, ?_⟩
        funext i
        have hspec := Classical.choose_spec hmem
        have hl : Classical.choose hmem = l :=
          hYcode.2 _ l hspec.2.1
            (fun u hu => by rcases List.mem_ofFn.mp hu with ⟨j, rfl⟩; exact (f j).2)
            hspec.2.2
        apply Subtype.ext
        change (Classical.choose hmem).get _ = (f i : List α)
        simp [hl, l]⟩
  let mapTuple : (Fin r → X) ≃ (Fin r → Y) := Equiv.arrowCongr (Equiv.refl (Fin r)) e
  let bij : CommutativePrefixPowers.codePow X r ≃ CommutativePrefixPowers.codePow Y r :=
    (toTupleX.trans mapTuple).trans toTupleY.symm
  refine ⟨bij, fun w c => ?_⟩
  have hcount : ∀ {Z : Set (List α)} (hZ : IsCode Z)
      (toT : CommutativePrefixPowers.codePow Z r ≃ (Fin r → Z))
      (hspecT : ∀ z i, (toT z i : List α) =
        (Classical.choose z.2).get (i.cast (Classical.choose_spec z.2).1.symm))
      (z : CommutativePrefixPowers.codePow Z r),
      (z : List α).count c = ∑ i : Fin r, (toT z i : List α).count c := by
    intro Z _ toT hspecT z
    have hsp := Classical.choose_spec z.2
    have hfl : (z : List α) = (Classical.choose z.2).flatten := hsp.2.2.symm
    rw [hfl, list_count_flatten]
    have hlist : (Classical.choose z.2).map (fun u => u.count c) =
        List.ofFn (fun i : Fin r => (toT z i : List α).count c) := by
      apply List.ext_get (by simp [hsp.1])
      intro n hn₁ hn₂
      simp [hspecT z ⟨n, by simpa using hn₂⟩]
    rw [hlist, List.sum_ofFn]
  have h1 := hcount hX toTupleX (fun _ _ => rfl) w
  have h2 := hcount hYcode toTupleY (fun _ _ => rfl) (bij w)
  rw [h2, h1]
  apply Finset.sum_congr rfl
  intro i _
  have hbi : toTupleY (bij w) i = e (toTupleX w i) := by
    simp [bij, mapTuple]
  rw [hbi]
  exact he (toTupleX w i) c

end CommutativePrefixPowers
