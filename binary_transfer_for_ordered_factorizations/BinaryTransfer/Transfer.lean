module

public import BinaryTransfer.Stability
public import BinaryTransfer.Foundation.Binary

@[expose] public section

/-!
# General Binary Transfer for Ordered Factorizations (Section 3, Theorem 1)

This module formalizes **Theorem 1** (*Binary transfer*):
Given any finite alphabet `Σ`, a distinguished letter `x : Σ`, and an ordered factorization
`Σ* = M₀ ⋯ Mₙ₋₁` (`n ≥ 1`) in which every nonempty word in `Mₙ₋₁` begins with `x`, there exist:
- an ordered factorization `{a, b}* = N₀ ⋯ Nₙ₋₁` over the binary alphabet `AB = {a, b}`,
- an injective monoid morphism `e : List Σ → List AB`
such that for every `i : Fin n`:
- `e ⁻¹' (N i) = M i`,
- `IsFreeSubmonoid (N i) ↔ IsFreeSubmonoid (M i)`,
- `Language.IsRegular (N i) ↔ Language.IsRegular (M i)`.

The construction sets `d = Fintype.card Σ - 1`, bijects `{s : Σ // s ≠ x}` with `Fin d`,
maps `a^r b` with `r < d` to the corresponding letter of `Σ \ {x}` and `a^r b` with `r ≥ d` to `x`,
sets `N i = K i = D* ∩ π⁻¹(M i)` for `i < n - 1` and `N (n - 1) = K (n - 1) · a*`, and works
uniformly for all finite alphabets including `d = 0` (`|Σ| = 1`, unary `Σ`).
-/

set_option autoImplicit false

namespace BinaryTransfer

open BinaryTransfer.Foundation
open BinaryTransfer.Foundation.AB
open Computability

section BinaryAlphabetHelpers

/-- The unary submonoid `a* = {[a]}* ⊆ {a, b}*`. -/
abbrev aStar : Set (List AB) :=
  WordMonoid ({[AB.a]} : Set (List AB))

/-- Every letter in a word of `aStar` equals `AB.a`. -/
theorem mem_aStar_forall_eq_a {q : List AB} (hq : q ∈ aStar) :
    ∀ c ∈ q, c = AB.a := by
  obtain ⟨m, hm⟩ := mem_wordMonoid_singleton_iff.mp hq
  rw [hm]
  clear hq hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [wordPower_succ]
    intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with rfl | hc
    · rfl
    · exact ih c hc

theorem aStar_isWordSubmonoid : IsWordSubmonoid aStar :=
  isWordSubmonoid_wordMonoid _

theorem aStar_isRegular : Language.IsRegular aStar :=
  isRegular_wordMonoid (isRegular_singleton [AB.a])

end BinaryAlphabetHelpers

section CodingSetup

/-- Number of non-`x` letters in `A`: `d = |A| - 1`. Note `d = 0` when `A` is unary. -/
def otherCount (A : Type*) [Fintype A] : ℕ :=
  Fintype.card A - 1

variable {A : Type*} [Fintype A] (x : A)

/-- Noncomputable bijection `{s : A // s ≠ x} ≃ Fin (otherCount A)`.
Handled via `Classical.decEq` so no `[DecidableEq A]` assumption is required. -/
noncomputable def otherEquiv : {s : A // s ≠ x} ≃ Fin (otherCount A) := by
  classical
  refine Fintype.equivFinOfCardEq ?_
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rfl

/-- Type assignment on `ℕ`: exponents `r < d` map bijectively to `A \ {x}` via `otherEquiv`,
and all exponents `r ≥ d` map to `x`. Works cleanly even when `d = 0`. -/
noncomputable def typeOfRunGen (r : ℕ) : A :=
  if h : r < otherCount A then ((otherEquiv x).symm ⟨r, h⟩).1 else x

/-- Tail-recursive parser on `List AB` computing `π(w)` by counting consecutive `a`'s before each
`b` (trailing `a`'s after the last `b` are ignored, so `piGen` is a monoid morphism on `D*`). -/
noncomputable def piGenAux : ℕ → List AB → List A
  | _, [] => []
  | r, AB.a :: w => piGenAux (r + 1) w
  | r, AB.b :: w => typeOfRunGen x r :: piGenAux 0 w

/-- Generalized type morphism `π : D* → A*` (total on `List AB`, multiplicative on `D*`). -/
noncomputable def piGen (w : List AB) : List A :=
  piGenAux x 0 w

/-- Representative letter map `A → D`: `x ↦ a^d b`, and `s ≠ x ↦ a^(otherEquiv ⟨s, h⟩) b`. -/
noncomputable def repLetterGen (s : A) : List AB := by
  classical
  exact if h : s = x then dBlock (otherCount A) else dBlock ((otherEquiv x ⟨s, h⟩).val)

/-- Section morphism `e : A* → D* ⊆ {a, b}*`. -/
noncomputable def eGen (w : List A) : List AB :=
  w.flatMap (repLetterGen x)

@[simp]
theorem typeOfRunGen_of_ge {r : ℕ} (hr : otherCount A ≤ r) :
    typeOfRunGen x r = x := by
  simp [typeOfRunGen, Nat.not_lt.mpr hr]

theorem typeOfRunGen_lt_ne {r : ℕ} (hr : r < otherCount A) :
    typeOfRunGen x r ≠ x := by
  simp [typeOfRunGen, hr]
  exact ((otherEquiv x).symm ⟨r, hr⟩).2

private lemma piGenAux_dBlock_append (r j : ℕ) (v : List AB) :
    piGenAux x r (dBlock j ++ v) = typeOfRunGen x (r + j) :: piGenAux x 0 v := by
  induction j generalizing r with
  | zero => simp [dBlock, piGenAux]
  | succ j ih =>
    simp only [dBlock, List.replicate_succ, List.cons_append]
    rw [piGenAux]
    simpa [dBlock, Nat.add_assoc, Nat.add_comm 1 j] using ih (r + 1)

theorem typeOfRunGen_repLetter (s : A) :
    piGen x (repLetterGen x s) = [s] := by
  classical
  dsimp [repLetterGen]
  split_ifs with hs
  · have h : piGen x (dBlock (otherCount A)) = [typeOfRunGen x (otherCount A)] := by
      simpa [piGen, piGenAux] using piGenAux_dBlock_append x 0 (otherCount A) []
    rw [h, typeOfRunGen_of_ge x (le_refl _), hs]
  · have h : piGen x (dBlock (otherEquiv x ⟨s, hs⟩).val) =
        [typeOfRunGen x (otherEquiv x ⟨s, hs⟩).val] := by
      simpa [piGen, piGenAux] using piGenAux_dBlock_append x 0 (otherEquiv x ⟨s, hs⟩).val []
    rw [h]
    have hlt : (otherEquiv x ⟨s, hs⟩).val < otherCount A := (otherEquiv x ⟨s, hs⟩).isLt
    simp only [typeOfRunGen, hlt, ↓reduceDIte, Fin.eta]
    rw [Equiv.symm_apply_apply]

@[simp]
theorem piGen_nil : piGen x [] = [] := rfl

theorem piGen_dBlock (j : ℕ) : piGen x (dBlock j) = [typeOfRunGen x j] := by
  simpa [piGen, piGenAux] using piGenAux_dBlock_append x 0 j []

theorem piGen_append_of_mem_DStar {u v : List AB} (hu : u ∈ DStar) :
    piGen x (u ++ v) = piGen x u ++ piGen x v := by
  obtain ⟨ws, hws, rfl⟩ := hu
  induction ws with
  | nil => simp [piGen, piGenAux]
  | cons w ws ih =>
    obtain ⟨j, rfl⟩ := hws w (by simp)
    simp only [List.flatten_cons, List.append_assoc]
    have ih1 := ih (fun z hz => hws z (by simp [hz]))
    rw [piGen, piGenAux_dBlock_append, Nat.zero_add]
    have h1 : piGen x (dBlock j ++ ws.flatten) = typeOfRunGen x j :: piGen x ws.flatten := by
      simpa [piGen] using piGenAux_dBlock_append x 0 j ws.flatten
    change typeOfRunGen x j :: piGen x (ws.flatten ++ v) =
      piGen x (dBlock j ++ ws.flatten) ++ piGen x v
    rw [h1, ih1, List.cons_append]

theorem piGen_dBlock_append (j : ℕ) (v : List AB) :
    piGen x (dBlock j ++ v) = typeOfRunGen x j :: piGen x v := by
  rw [piGen_append_of_mem_DStar x (mem_wordMonoid_of_mem ⟨j, rfl⟩), piGen_dBlock]
  rfl

theorem piGen_eq_nil_iff_of_mem_DStar {w : List AB} (hw : w ∈ DStar) :
    piGen x w = [] ↔ w = [] := by
  constructor
  · intro hpi
    obtain ⟨ws, hws, rfl⟩ := hw
    cases ws with
    | nil => rfl
    | cons u us =>
      obtain ⟨j, rfl⟩ := hws u (by simp)
      rw [List.flatten_cons, piGen_dBlock_append] at hpi
      simp at hpi
  · rintro rfl; rfl

@[simp]
theorem eGen_nil : eGen x [] = [] := rfl

@[simp]
theorem eGen_cons (s : A) (w : List A) :
    eGen x (s :: w) = repLetterGen x s ++ eGen x w := by
  simp [eGen]

theorem eGen_append (u v : List A) :
    eGen x (u ++ v) = eGen x u ++ eGen x v := by
  simp [eGen]

theorem repLetterGen_mem_DCode (s : A) : repLetterGen x s ∈ DCode := by
  classical
  dsimp [repLetterGen]
  split_ifs <;> exact ⟨_, rfl⟩

theorem eGen_mem_DStar (w : List A) : eGen x w ∈ DStar := by
  refine ⟨w.map (repLetterGen x), ?_, by simp [eGen, List.flatMap_def]⟩
  intro z hz
  rcases List.mem_map.mp hz with ⟨s, _, rfl⟩
  exact repLetterGen_mem_DCode x s

theorem piGen_eGen (w : List A) : piGen x (eGen x w) = w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [eGen_cons, piGen_append_of_mem_DStar x (mem_wordMonoid_of_mem (repLetterGen_mem_DCode x s)),
      typeOfRunGen_repLetter, ih]
    rfl

theorem eGen_injective : Function.Injective (eGen x) := by
  intro u v h
  have := congrArg (piGen x) h
  simpa [piGen_eGen] using this

/-- Increasing the initial `a`-run of a `D*`-word whose first `A`-type is `x` preserves `piGen`:
if `v ∈ D*`, `v ≠ []`, and `(piGen x v)` starts with `x`, then `a^j ++ v ∈ D*` and
`piGen x (a^j ++ v) = piGen x v`. -/
theorem prepend_a_preserves_piGen_of_head_x {v : List AB} (hv : v ∈ DStar) (hne : v ≠ [])
    (hx : ∃ t : List A, piGen x v = x :: t) (j : ℕ) :
    List.replicate j AB.a ++ v ∈ DStar ∧ piGen x (List.replicate j AB.a ++ v) = piGen x v := by
  obtain ⟨ws, hws, rfl⟩ := hv
  cases ws with
  | nil => exact absurd rfl hne
  | cons u us =>
    obtain ⟨k, rfl⟩ := hws u (by simp)
    rw [List.flatten_cons] at hx ⊢
    have hhead : typeOfRunGen x k = x := by
      rw [piGen_dBlock_append] at hx
      rcases hx with ⟨t, ht⟩
      exact (List.cons.inj ht).1
    have hge : otherCount A ≤ k := by
      by_contra hlt
      have hk : k < otherCount A := Nat.lt_of_not_ge hlt
      exact typeOfRunGen_lt_ne x hk hhead
    have heq_block : List.replicate j AB.a ++ (dBlock k ++ us.flatten) =
        dBlock (j + k) ++ us.flatten := by
      rw [dBlock, dBlock, ← List.append_assoc, ← List.append_assoc, ← List.replicate_add]
    rw [heq_block]
    refine ⟨DStar_isWordSubmonoid.append_mem (mem_wordMonoid_of_mem ⟨j + k, rfl⟩)
      ⟨us, fun z hz => hws z (by simp [hz]), rfl⟩, ?_⟩
    rw [piGen_dBlock_append, piGen_dBlock_append,
      typeOfRunGen_of_ge x (by omega : otherCount A ≤ j + k), hhead]

end CodingSetup

section TransferConstruction

variable {A : Type*} [Fintype A] (x : A)

/-- Preimage of a language `S ⊆ A*` inside `D*` under `piGen`. -/
def transferK (S : Set (List A)) : Set (List AB) :=
  {w | w ∈ DStar ∧ piGen x w ∈ S}

/-- Merged last factor `H = K_{last} · a*`. -/
def transferH (S : Set (List A)) : Set (List AB) :=
  langMul (transferK x S) aStar

/-- Binary transfer family `N` for `n + 1` factors (`Fin (n + 1)`): `N i = K i` for `i ≠ Fin.last n`,
and `N (Fin.last n) = K (Fin.last n) · a*`. -/
noncomputable def transferFactors {n : ℕ} (M : Fin (n + 1) → Set (List A)) :
    Fin (n + 1) → Set (List AB) :=
  fun i => if i = Fin.last n then transferH x (M i) else transferK x (M i)

theorem transferK_isWordSubmonoid {S : Set (List A)} (hS : IsWordSubmonoid S) :
    IsWordSubmonoid (transferK x S) := by
  refine ⟨⟨DStar_isWordSubmonoid.nil_mem, by simpa [piGen_nil] using hS.nil_mem⟩, ?_⟩
  rintro u v ⟨huD, huS⟩ ⟨hvD, hvS⟩
  refine ⟨DStar_isWordSubmonoid.append_mem huD hvD, ?_⟩
  rw [piGen_append_of_mem_DStar x huD]
  exact hS.append_mem huS hvS

/-- `H = K_{last} · a*` is a submonoid whenever `S` is a submonoid whose nonempty words all
begin with `x`: `(u a^j)(v a^k) = u (a^j v) a^k ∈ H`. -/
private lemma wordPower_a_eq_replicate (j : ℕ) :
    wordPower [AB.a] j = List.replicate j AB.a := by
  induction j with
  | zero => simp
  | succ j ih => rw [wordPower_succ, ih, List.replicate_succ]; rfl

theorem transferH_isWordSubmonoid {S : Set (List A)} (hS : IsWordSubmonoid S)
    (hx_init : ∀ w ∈ S, w ≠ [] → ∃ t : List A, w = x :: t) :
    IsWordSubmonoid (transferH x S) := by
  refine ⟨⟨[], (transferK_isWordSubmonoid x hS).nil_mem, [], aStar_isWordSubmonoid.nil_mem, rfl⟩, ?_⟩
  rintro _ _ ⟨u₁, hu₁, a₁, ha₁, rfl⟩ ⟨u₂, hu₂, a₂, ha₂, rfl⟩
  obtain ⟨j₁, hj₁⟩ := mem_wordMonoid_singleton_iff.mp ha₁
  obtain ⟨j₂, hj₂⟩ := mem_wordMonoid_singleton_iff.mp ha₂
  rw [hj₁, wordPower_a_eq_replicate]
  by_cases hu₂_nil : u₂ = []
  · subst hu₂_nil
    rw [hj₂, wordPower_a_eq_replicate]
    refine ⟨u₁, hu₁, List.replicate (j₁ + j₂) AB.a,
      mem_wordMonoid_singleton_iff.mpr ⟨j₁ + j₂, (wordPower_a_eq_replicate (j₁ + j₂)).symm⟩, ?_⟩
    change u₁ ++ List.replicate (j₁ + j₂) AB.a = (u₁ ++ List.replicate j₁ AB.a) ++ ([] ++ List.replicate j₂ AB.a)
    rw [List.nil_append, List.replicate_add, List.append_assoc]
  · have hpi_ne : piGen x u₂ ≠ [] := (piGen_eq_nil_iff_of_mem_DStar x hu₂.1).not.mpr hu₂_nil
    have hhead := hx_init (piGen x u₂) hu₂.2 hpi_ne
    obtain ⟨hD', hpi'⟩ := prepend_a_preserves_piGen_of_head_x x hu₂.1 hu₂_nil hhead j₁
    have hu_mem : u₁ ++ (List.replicate j₁ AB.a ++ u₂) ∈ transferK x S :=
      (transferK_isWordSubmonoid x hS).append_mem hu₁ ⟨hD', by rw [hpi']; exact hu₂.2⟩
    refine ⟨u₁ ++ (List.replicate j₁ AB.a ++ u₂), hu_mem, a₂, ha₂, ?_⟩
    change (u₁ ++ (List.replicate j₁ AB.a ++ u₂)) ++ a₂ =
      (u₁ ++ List.replicate j₁ AB.a) ++ (u₂ ++ a₂)
    simp only [List.append_assoc]

theorem preimage_eGen_transferK (S : Set (List A)) :
    eGen x ⁻¹' transferK x S = S := by
  ext w
  simp [transferK, eGen_mem_DStar, piGen_eGen]

theorem preimage_eGen_transferH (S : Set (List A)) :
    eGen x ⁻¹' transferH x S = S := by
  ext w
  constructor
  · rintro ⟨u, huK, a, ha, heq⟩
    have hsplit : (u, a) = (eGen x w, []) :=
      (exists_unique_split_DStar_aStar (eGen x w)).unique
        ⟨huK.1, ha, heq⟩ ⟨eGen_mem_DStar x w, aStar_isWordSubmonoid.nil_mem, List.append_nil (eGen x w)⟩
    have hu_eq : u = eGen x w := congrArg Prod.fst hsplit
    rw [← piGen_eGen x w, ← hu_eq]
    exact huK.2
  · intro hw
    refine ⟨eGen x w, ⟨eGen_mem_DStar x w, by rwa [piGen_eGen]⟩, [],
      aStar_isWordSubmonoid.nil_mem, List.append_nil (eGen x w)⟩

theorem preimage_eGen_transferFactors {n : ℕ} (M : Fin (n + 1) → Set (List A)) (i : Fin (n + 1)) :
    eGen x ⁻¹' transferFactors x M i = M i := by
  dsimp [transferFactors]
  split_ifs
  · exact preimage_eGen_transferH x (M i)
  · exact preimage_eGen_transferK x (M i)

private lemma piGen_of_DBlocks (ds : List (List AB)) (hds : ∀ d ∈ ds, d ∈ DCode) :
    (piGen x ds.flatten).length = ds.length := by
  induction ds with
  | nil => simp [piGen_nil]
  | cons d ds ih =>
    obtain ⟨j, rfl⟩ := hds d (by simp)
    rw [List.flatten_cons, piGen_dBlock_append, List.length_cons, List.length_cons,
      ih (fun z hz => hds z (by simp [hz]))]

private lemma exists_DBlocks_of_piGen_split {ds : List (List AB)} (hds : ∀ d ∈ ds, d ∈ DCode)
    {u v : List A} (hpi : piGen x ds.flatten = u ++ v) :
    ∃ ds₁ ds₂, ds = ds₁ ++ ds₂ ∧ piGen x ds₁.flatten = u ∧ piGen x ds₂.flatten = v := by
  induction ds generalizing u with
  | nil =>
    simp only [List.flatten_nil, piGen_nil] at hpi
    have hu : u = [] := (List.append_eq_nil_iff.mp hpi.symm).1
    have hv : v = [] := (List.append_eq_nil_iff.mp hpi.symm).2
    subst hu hv
    exact ⟨[], [], rfl, rfl, rfl⟩
  | cons d ds ih =>
    obtain ⟨j, rfl⟩ := hds d (by simp)
    rw [List.flatten_cons, piGen_dBlock_append] at hpi
    cases u with
    | nil =>
      simp only [List.nil_append] at hpi
      exact ⟨[], dBlock j :: ds, rfl, rfl, by rw [List.flatten_cons, piGen_dBlock_append, hpi]⟩
    | cons c u' =>
      simp only [List.cons_append, List.cons.injEq] at hpi
      rcases hpi with ⟨rfl, hrest⟩
      obtain ⟨ds₁, ds₂, rfl, h1, h2⟩ := ih (fun z hz => hds z (by simp [hz])) hrest
      exact ⟨dBlock j :: ds₁, ds₂, rfl, by rw [List.flatten_cons, piGen_dBlock_append, h1], h2⟩

private lemma exists_DBlocks_of_piGen_ofFn_split :
    ∀ (k : ℕ) (ds : List (List AB)), (∀ d ∈ ds, d ∈ DCode) →
    ∀ (s : Fin k → List A), piGen x ds.flatten = (List.ofFn s).flatten →
    ∃ ds' : Fin k → List (List AB),
      (∀ i : Fin k, ∀ d ∈ ds' i, d ∈ DCode) ∧
      (∀ i : Fin k, piGen x (ds' i).flatten = s i) ∧
      (List.ofFn ds').flatten = ds := by
  intro k
  induction k with
  | zero =>
    intro ds hds s hpi
    simp only [List.ofFn_zero, List.flatten_nil] at hpi
    have hflat_nil : ds.flatten = [] := (piGen_eq_nil_iff_of_mem_DStar x ⟨ds, hds, rfl⟩).mp hpi
    have hds_nil : ds = [] := by
      cases ds with
      | nil => rfl
      | cons d ds' =>
        obtain ⟨j, rfl⟩ := hds d (by simp)
        rw [List.flatten_cons] at hflat_nil
        exact absurd (List.append_eq_nil_iff.mp hflat_nil).1 (dBlock_ne_nil j)
    subst hds_nil
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, rfl⟩
  | succ k ih =>
    intro ds hds s hpi
    rw [List.ofFn_succ, List.flatten_cons] at hpi
    obtain ⟨ds₀, dsRest, rfl, hpi₀, hpiRest⟩ := exists_DBlocks_of_piGen_split x hds hpi
    have hds₀ : ∀ d ∈ ds₀, d ∈ DCode := fun d hd => hds d (by simp [hd])
    have hdsRest : ∀ d ∈ dsRest, d ∈ DCode := fun d hd => hds d (by simp [hd])
    obtain ⟨ds', hds', hpi', hflat'⟩ := ih dsRest hdsRest (Fin.tail s) hpiRest
    refine ⟨Fin.cons (α := fun _ => List (List AB)) ds₀ ds', ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases hds₀ (fun j => hds' j) i
    · intro i
      refine Fin.cases hpi₀ (fun j => hpi' j) i
    · rw [List.ofFn_succ, List.flatten_cons, Fin.cons_zero]
      have htail : (List.ofFn fun j : Fin k => Fin.cons (α := fun _ => List (List AB)) ds₀ ds' j.succ) =
          List.ofFn ds' := by
        simp [Fin.cons_succ]
      rw [htail, hflat']

private lemma piGen_ofFn_flatten_eq (k : ℕ) (t : Fin k → List AB)
    (ht : ∀ i : Fin k, t i ∈ DStar) :
    piGen x (List.ofFn t).flatten = (List.ofFn (fun i => piGen x (t i))).flatten := by
  induction k with
  | zero => simp [piGen_nil]
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, piGen_append_of_mem_DStar x (ht 0),
      List.ofFn_succ, List.flatten_cons]
    congr 1
    exact ih (fun j => t j.succ) (fun j => ht j.succ)

private lemma ofFn_flatten_eq_of_lengths {k : ℕ} (ws₁ ws₂ : Fin k → List (List AB))
    (hlen : ∀ i : Fin k, (ws₁ i).length = (ws₂ i).length)
    (heq : (List.ofFn ws₁).flatten = (List.ofFn ws₂).flatten) :
    ws₁ = ws₂ := by
  induction k with
  | zero => funext i; exact Fin.elim0 i
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.ofFn_succ, List.flatten_cons] at heq
    obtain ⟨hhead, htail⟩ := List.append_inj heq (hlen 0)
    have hrest : (fun j : Fin k => ws₁ j.succ) = (fun j : Fin k => ws₂ j.succ) :=
      ih (fun j => ws₁ j.succ) (fun j => ws₂ j.succ) (fun j => hlen j.succ) htail
    funext i
    refine Fin.cases hhead (fun j => congrFun hrest j) i

private lemma flatten_ofFn_flatten {k : ℕ} (ds : Fin k → List (List AB)) :
    (List.ofFn (fun i => (ds i).flatten)).flatten = ((List.ofFn ds).flatten).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.ofFn_succ, List.flatten_cons,
      List.flatten_append, ih (fun j => ds j.succ)]

/-- Every word in `D*` has a unique ordered factorization into `transferK x (M i)` (`i : Fin (n + 1)`). -/
theorem exists_unique_DStar_transferK {n : ℕ} {M : Fin (n + 1) → Set (List A)}
    (hM : OrderedFactorization M) (w : List AB) (hw : w ∈ DStar) :
    ∃! t : Fin (n + 1) → List AB,
      (∀ i : Fin (n + 1), t i ∈ transferK x (M i)) ∧ (List.ofFn t).flatten = w := by
  rcases hw with ⟨ds, hds, rfl⟩
  obtain ⟨s, ⟨hsM, hsflat⟩, hsuniq⟩ := hM.exists_unique (piGen x ds.flatten)
  obtain ⟨ds', hds', hpi', hds'_flat⟩ :=
    exists_DBlocks_of_piGen_ofFn_split x (n + 1) ds hds s hsflat.symm
  let t : Fin (n + 1) → List AB := fun i => (ds' i).flatten
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · intro i
    refine ⟨⟨ds' i, hds' i, rfl⟩, ?_⟩
    rw [hpi' i]
    exact hsM i
  · change (List.ofFn (fun i => (ds' i).flatten)).flatten = ds.flatten
    rw [flatten_ofFn_flatten, hds'_flat]
  · intro t' ⟨ht'K, ht'flat⟩
    let s' : Fin (n + 1) → List A := fun i => piGen x (t' i)
    have hs'M : ∀ i : Fin (n + 1), s' i ∈ M i := fun i => (ht'K i).2
    have hs'flat : (List.ofFn s').flatten = piGen x ds.flatten := by
      rw [← piGen_ofFn_flatten_eq x (n + 1) t' (fun i => (ht'K i).1), ht'flat]
    have hs'eq : s' = s := hsuniq s' ⟨hs'M, hs'flat⟩
    have hex_ws : ∀ i : Fin (n + 1), ∃ ws : List (List AB),
        (∀ d ∈ ws, d ∈ DCode) ∧ ws.flatten = t' i :=
      fun i => (ht'K i).1
    choose ws' hws' hws'_flat using hex_ws
    have hws'_all : ∀ d ∈ (List.ofFn ws').flatten, d ∈ DCode := by
      intro d hd
      rw [List.mem_flatten] at hd
      rcases hd with ⟨l, hl, hdl⟩
      rw [List.mem_ofFn] at hl
      rcases hl with ⟨i, rfl⟩
      exact hws' i d hdl
    have hds'_all : ∀ d ∈ (List.ofFn ds').flatten, d ∈ DCode := by
      rw [hds'_flat]
      exact hds
    have hflat_ws' : ((List.ofFn ws').flatten).flatten = ((List.ofFn ds').flatten).flatten := by
      rw [← flatten_ofFn_flatten, ← flatten_ofFn_flatten]
      have ht'_eq : (fun i => (ws' i).flatten) = t' := funext hws'_flat
      rw [ht'_eq, ht'flat, flatten_ofFn_flatten, hds'_flat]
    have hws_flatten_eq : (List.ofFn ws').flatten = (List.ofFn ds').flatten :=
      DCode_isCode.unique hws'_all hds'_all hflat_ws'
    have hlen : ∀ i : Fin (n + 1), (ws' i).length = (ds' i).length := by
      intro i
      rw [← piGen_of_DBlocks x (ws' i) (hws' i), ← piGen_of_DBlocks x (ds' i) (hds' i),
        hws'_flat i, hpi' i]
      exact congrArg List.length (congrFun hs'eq i)
    have hws_eq_ds : ws' = ds' := ofFn_flatten_eq_of_lengths ws' ds' hlen hws_flatten_eq
    funext i
    rw [← hws'_flat i, hws_eq_ds]

private lemma ofFn_snoc_flatten {n : ℕ} (t : Fin (n + 1) → List AB) (q : List AB) :
    (List.ofFn (Fin.snoc (Fin.init t) (t (Fin.last n) ++ q))).flatten =
      (List.ofFn t).flatten ++ q := by
  have hsnoc : ∀ {k : ℕ} (f : Fin (k + 1) → List AB),
      (List.ofFn f).flatten = (List.ofFn (Fin.init f)).flatten ++ f (Fin.last k) := by
    intro k f
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
    rfl
  rw [hsnoc, Fin.init_snoc, Fin.snoc_last, hsnoc t, List.append_assoc]

/-- `{a, b}* = N₀ ⋯ Nₙ₋₁ H` is an ordered factorization. -/
theorem orderedFactorization_transfer {n : ℕ} {M : Fin (n + 1) → Set (List A)}
    (hM : OrderedFactorization M)
    (hx_init : ∀ w ∈ M (Fin.last n), w ≠ [] → ∃ t : List A, w = x :: t) :
    OrderedFactorization (transferFactors x M) := by
  refine ⟨fun i => ?_, fun w => ?_⟩
  · dsimp [transferFactors]
    split_ifs with hi
    · exact transferH_isWordSubmonoid x (hM.isWordSubmonoid i) (hi ▸ hx_init)
    · exact transferK_isWordSubmonoid x (hM.isWordSubmonoid i)
  · obtain ⟨⟨p, q⟩, ⟨hpD, hqA, hpq⟩, hpq_uniq⟩ := exists_unique_split_DStar_aStar w
    obtain ⟨tD, ⟨htDK, htDflat⟩, htD_uniq⟩ := exists_unique_DStar_transferK x hM p hpD
    let t : Fin (n + 1) → List AB := Fin.snoc (Fin.init tD) (tD (Fin.last n) ++ q)
    have ht_mem : ∀ i : Fin (n + 1), t i ∈ transferFactors x M i := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · dsimp [transferFactors, t]
        rw [ite_eq_left rfl, Fin.snoc_last]
        exact ⟨tD (Fin.last n), htDK (Fin.last n), q, hqA, rfl⟩
      · dsimp [transferFactors, t]
        rw [ite_eq_right (Fin.castSucc_lt_last j).ne, Fin.snoc_castSucc]
        exact htDK j.castSucc
    have ht_flat : (List.ofFn t).flatten = w := by
      dsimp [t]
      rw [ofFn_snoc_flatten, htDflat, hpq]
    refine ⟨t, ⟨ht_mem, ht_flat⟩, ?_⟩
    rintro s ⟨hs_mem, hs_flat⟩
    have hs_init_K : ∀ j : Fin n, s j.castSucc ∈ transferK x (M j.castSucc) := by
      intro j
      have hj := hs_mem j.castSucc
      dsimp [transferFactors] at hj
      rwa [ite_eq_right (Fin.castSucc_lt_last j).ne] at hj
    have hs_last_H : s (Fin.last n) ∈ transferH x (M (Fin.last n)) := by
      have hlast := hs_mem (Fin.last n)
      dsimp [transferFactors] at hlast
      rwa [ite_eq_left rfl] at hlast
    rcases hs_last_H with ⟨u, huK, v, hvA, huv⟩
    let sD : Fin (n + 1) → List AB := Fin.snoc (Fin.init s) u
    have hsD_K : ∀ i : Fin (n + 1), sD i ∈ transferK x (M i) := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · dsimp [sD]
        rw [Fin.snoc_last]
        exact huK
      · dsimp [sD]
        rw [Fin.snoc_castSucc]
        exact hs_init_K j
    have hsD_DStar : (List.ofFn sD).flatten ∈ DStar :=
      DStar_isWordSubmonoid.flatten_mem (fun z hz => by
        rw [List.mem_ofFn] at hz
        rcases hz with ⟨i, rfl⟩
        exact (hsD_K i).1)
    have hsplit_eq : ((List.ofFn sD).flatten, v) = (p, q) := by
      apply hpq_uniq
      refine ⟨hsD_DStar, hvA, ?_⟩
      have hsnoc_s : Fin.snoc (Fin.init s) (u ++ v) = s := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]; exact huv
        · rw [Fin.snoc_castSucc]; rfl
      have hsnoc_split : (List.ofFn (Fin.snoc (Fin.init s) (u ++ v))).flatten =
          (List.ofFn sD).flatten ++ v := by
        have h1 : ∀ {k : ℕ} (f : Fin (k + 1) → List AB),
            (List.ofFn f).flatten = (List.ofFn (Fin.init f)).flatten ++ f (Fin.last k) := by
          intro k f
          rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
          rfl
        rw [h1 (Fin.snoc (Fin.init s) (u ++ v)), Fin.init_snoc, Fin.snoc_last,
          h1 sD]
        simp only [sD, Fin.init_snoc, Fin.snoc_last, List.append_assoc]
      rw [← hsnoc_split, hsnoc_s, hs_flat]
    have hp_eq : (List.ofFn sD).flatten = p := congrArg Prod.fst hsplit_eq
    have hv_eq : v = q := congrArg Prod.snd hsplit_eq
    have hsD_eq : sD = tD := htD_uniq sD ⟨hsD_K, hp_eq⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hu_eq : u = tD (Fin.last n) := by
        simpa [sD] using congrFun hsD_eq (Fin.last n)
      dsimp [t]
      rw [Fin.snoc_last, ← huv, hu_eq, hv_eq]
    · have hj_eq : s j.castSucc = tD j.castSucc := by
        simpa [sD, Fin.init_def] using congrFun hsD_eq j.castSucc
      dsimp [t]
      rw [Fin.snoc_castSucc, hj_eq]
      rfl

/-- Freeness equivalence for unmerged factors `K_i = D* ∩ π⁻¹(M_i)`. -/
theorem isFreeSubmonoid_transferK_iff {S : Set (List A)} (hS : IsWordSubmonoid S) :
    IsFreeSubmonoid (transferK x S) ↔ IsFreeSubmonoid S := by
  rw [isFreeSubmonoid_iff_stable (transferK_isWordSubmonoid x hS), isFreeSubmonoid_iff_stable hS]
  constructor
  · exact isStable_pullback (eGen x) (eGen_append x) (preimage_eGen_transferK x S)
  · intro hstab p u q hp hpu huq hq
    by_cases hu_nil : u = []
    · subst hu_nil
      exact (transferK_isWordSubmonoid x hS).nil_mem
    · have huD : u ∈ DStar := by
        rcases (mem_DStar_iff_nil_or_suffix_b (p ++ u)).mp hpu.1 with hnil | ⟨r, hr⟩
        · exact absurd (List.append_eq_nil_iff.mp hnil).2 hu_nil
        · rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hu_nil) with ⟨c, r', hr'⟩
          have hu_eq : u = r'.reverse ++ [c] := by
            have := congrArg List.reverse hr'
            simpa using this
          have hc : c = AB.b := by
            have heq : (p ++ r'.reverse) ++ [c] = r ++ [AB.b] := by
              rw [List.append_assoc, ← hu_eq, hr]
            have hrev := congrArg List.reverse heq
            simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.cons_append, List.cons.injEq] at hrev
            exact hrev.1
          subst hc
          exact (mem_DStar_iff_nil_or_suffix_b u).mpr (Or.inr ⟨r'.reverse, hu_eq.symm⟩)
      refine ⟨huD, ?_⟩
      apply hstab (piGen x p) (piGen x u) (piGen x q) hp.2
      · rw [← piGen_append_of_mem_DStar x hp.1]
        exact hpu.2
      · rw [← piGen_append_of_mem_DStar x huD]
        exact huq.2
      · exact hq.2

/-- Freeness equivalence for the merged last factor `H = K_{last} · a*`. -/
theorem isFreeSubmonoid_transferH_iff {S : Set (List A)} (hS : IsWordSubmonoid S)
    (hx_init : ∀ w ∈ S, w ≠ [] → ∃ t : List A, w = x :: t) :
    IsFreeSubmonoid (transferH x S) ↔ IsFreeSubmonoid S := by
  rw [isFreeSubmonoid_iff_stable (transferH_isWordSubmonoid x hS hx_init),
    isFreeSubmonoid_iff_stable hS]
  constructor
  · exact isStable_pullback (eGen x) (eGen_append x) (preimage_eGen_transferH x S)
  · intro hstab p u q hp hpu huq hq
    obtain ⟨⟨uD, uA⟩, ⟨huD_D, huA_A, hu_eq⟩, _⟩ := exists_unique_split_DStar_aStar u
    by_cases huD_nil : uD = []
    · subst huD_nil
      rw [List.nil_append] at hu_eq
      rw [← hu_eq]
      exact ⟨[], (transferK_isWordSubmonoid x hS).nil_mem, uA, huA_A, List.nil_append uA⟩
    · rcases hp with ⟨pD, hpD, pA, hpA, hp_eq⟩
      rcases hpu with ⟨puD, hpuD, puA, hpuA, hpu_eq⟩
      rcases huq with ⟨uqD, huqD, uqA, huqA, huq_eq⟩
      rcases hq with ⟨qD, hqD, qA, hqA, hq_eq⟩
      obtain ⟨j_pA, hj_pA⟩ := mem_wordMonoid_singleton_iff.mp hpA
      obtain ⟨j_uA, hj_uA⟩ := mem_wordMonoid_singleton_iff.mp huA_A
      have huA_rep : uA = List.replicate j_uA AB.a := by
        simpa [wordPower_a_eq_replicate] using hj_uA
      have hp_rep : pD ++ List.replicate j_pA AB.a = p := by
        simpa [hj_pA, wordPower_a_eq_replicate] using hp_eq
      have hu_rep : uD ++ List.replicate j_uA AB.a = u := by
        simpa [huA_rep] using hu_eq
      have huD_mem_K : uD ∈ transferK x S := by
        by_cases hqD_nil : qD = []
        · subst hqD_nil
          have hqA_eq : qA = q := by simpa using hq_eq
          have hqA' : q ∈ aStar := hqA_eq ▸ hqA
          have huA_q_mem : uA ++ q ∈ aStar := aStar_isWordSubmonoid.append_mem huA_A hqA'
          have hsplit_uq : (uD, uA ++ q) = (uqD, uqA) :=
            (exists_unique_split_DStar_aStar (u ++ q)).unique
              ⟨huD_D, huA_q_mem, by simpa [List.append_assoc] using congrArg (· ++ q) hu_eq⟩
              ⟨huqD.1, huqA, huq_eq⟩
          have huD_eq : uD = uqD := congrArg Prod.fst hsplit_uq
          rw [huD_eq]
          exact huqD
        · have hpi_qD_ne : piGen x qD ≠ [] :=
            (piGen_eq_nil_iff_of_mem_DStar x hqD.1).not.mpr hqD_nil
          obtain ⟨hD_uAqD, hpi_uAqD⟩ := prepend_a_preserves_piGen_of_head_x x hqD.1 hqD_nil
            (hx_init (piGen x qD) hqD.2 hpi_qD_ne) j_uA
          have h_u_q_D : uD ++ (List.replicate j_uA AB.a ++ qD) ∈ DStar :=
            DStar_isWordSubmonoid.append_mem huD_D hD_uAqD
          have hsplit_uq : (uD ++ (List.replicate j_uA AB.a ++ qD), qA) = (uqD, uqA) :=
            (exists_unique_split_DStar_aStar (u ++ q)).unique
              ⟨h_u_q_D, hqA, by
                rw [← hu_rep, ← hq_eq]
                simp [List.append_assoc]⟩
              ⟨huqD.1, huqA, huq_eq⟩
          have huqD_eq : uD ++ (List.replicate j_uA AB.a ++ qD) = uqD :=
            congrArg Prod.fst hsplit_uq
          have h_uq_S : piGen x uD ++ piGen x qD ∈ S := by
            rw [← hpi_uAqD, ← piGen_append_of_mem_DStar x huD_D, huqD_eq]
            exact huqD.2
          have hpi_uD_ne : piGen x uD ≠ [] :=
            (piGen_eq_nil_iff_of_mem_DStar x huD_D).not.mpr huD_nil
          have hx_uD : ∃ t : List A, piGen x uD = x :: t := by
            have h_ne_app : piGen x uD ++ piGen x qD ≠ [] := by
              intro hnil
              exact hpi_uD_ne (List.append_eq_nil_iff.mp hnil).1
            obtain ⟨t, ht⟩ := hx_init (piGen x uD ++ piGen x qD) h_uq_S h_ne_app
            rcases List.exists_cons_of_ne_nil hpi_uD_ne with ⟨c, cs, hcs⟩
            rw [hcs, List.cons_append, List.cons.injEq] at ht
            exact ⟨cs, by rw [hcs, ht.1]⟩
          obtain ⟨hD_pAuD, hpi_pAuD⟩ := prepend_a_preserves_piGen_of_head_x x huD_D huD_nil hx_uD j_pA
          have h_p_u_D : pD ++ (List.replicate j_pA AB.a ++ uD) ∈ DStar :=
            DStar_isWordSubmonoid.append_mem hpD.1 hD_pAuD
          have hsplit_pu : (pD ++ (List.replicate j_pA AB.a ++ uD), uA) = (puD, puA) :=
            (exists_unique_split_DStar_aStar (p ++ u)).unique
              ⟨h_p_u_D, huA_A, by
                rw [← hp_rep, ← hu_eq]
                simp [List.append_assoc]⟩
              ⟨hpuD.1, hpuA, hpu_eq⟩
          have hpuD_eq : pD ++ (List.replicate j_pA AB.a ++ uD) = puD :=
            congrArg Prod.fst hsplit_pu
          have h_pu_S : piGen x pD ++ piGen x uD ∈ S := by
            rw [← hpi_pAuD, ← piGen_append_of_mem_DStar x hpD.1, hpuD_eq]
            exact hpuD.2
          exact ⟨huD_D, hstab (piGen x pD) (piGen x uD) (piGen x qD) hpD.2 h_pu_S h_uq_S hqD.2⟩
      exact ⟨uD, huD_mem_K, uA, huA_A, hu_eq⟩

/-- `eGen x` lifts indecomposables of `S` to indecomposables of `transferK x S`. -/
theorem indecomposable_eGen_transferK {S : Set (List A)} {w : List A}
    (hw : Indecomposable S w) :
    Indecomposable (transferK x S) (eGen x w) := by
  refine ⟨⟨eGen_mem_DStar x w, by simpa [piGen_eGen] using hw.mem⟩, ?_, ?_⟩
  · intro hnil
    have := congrArg (piGen x) hnil
    simp [piGen_eGen] at this
    exact hw.ne_nil this
  · rintro u v ⟨huD, huS⟩ ⟨hvD, hvS⟩ hne_u hne_v heq
    have hpi : piGen x u ++ piGen x v = w := by
      rw [← piGen_append_of_mem_DStar x huD, heq, piGen_eGen]
    have hpi_u : piGen x u ≠ [] := (piGen_eq_nil_iff_of_mem_DStar x huD).not.mpr hne_u
    have hpi_v : piGen x v ≠ [] := (piGen_eq_nil_iff_of_mem_DStar x hvD).not.mpr hne_v
    exact hw.no_split huS hvS hpi_u hpi_v hpi

/-- Infinite indecomposables in `S` yield non-finite-generation of `transferK x S`. -/
theorem not_isFinitelyGenerated_transferK {S : Set (List A)} (hS : IsWordSubmonoid S)
    (hinf : ({w | Indecomposable S w}).Infinite) :
    ¬ IsFinitelyGenerated (transferK x S) := by
  apply not_isFinitelyGenerated_of_infinite_indecomposables (transferK_isWordSubmonoid x hS)
  have himg : (eGen x '' {w | Indecomposable S w}).Infinite :=
    hinf.image (fun _ _ _ _ h => eGen_injective x h)
  refine himg.mono ?_
  rintro _ ⟨w, hw, rfl⟩
  exact indecomposable_eGen_transferK x hw

section TransferDFA

/-- Generalized product DFA recognizing `transferK x S`:
state `(s, r, atBoundary)` tracks the `M`-state `s : σ`, the current `a`-run capped at `d = otherCount A`
as `r : Fin (otherCount A + 1)`, and a separate `atBoundary : Bool` bit recording whether the input
so far is empty or ended with `b` (which works uniformly even when `otherCount A = 0`). -/
noncomputable def dfaTransferK {σ : Type} (M : DFA A σ) :
    DFA AB (σ × Fin (otherCount A + 1) × Bool) where
  step := fun (s, r, _) c => match c with
    | AB.a => (s, ⟨min (r.val + 1) (otherCount A), by omega⟩, false)
    | AB.b => (M.step s (typeOfRunGen x r.val), ⟨0, Nat.succ_pos _⟩, true)
  start := (M.start, ⟨0, Nat.succ_pos _⟩, true)
  accept := {p | p.2.2 = true ∧ p.1 ∈ M.accept}

private lemma typeOfRunGen_min (r : ℕ) :
    typeOfRunGen x (min r (otherCount A)) = typeOfRunGen x r := by
  by_cases hr : r < otherCount A
  · simp [Nat.min_eq_left hr.le]
  · have hge : otherCount A ≤ r := Nat.le_of_not_lt hr
    rw [Nat.min_eq_right hge, typeOfRunGen_of_ge x (le_refl _), typeOfRunGen_of_ge x hge]

private lemma dfaTransferK_evalFrom_spec {σ : Type} (M : DFA A σ) (s : σ) (r : ℕ) (b : Bool)
    (w : List AB) :
    ((dfaTransferK x M).evalFrom (s, ⟨min r (otherCount A), by omega⟩, b) w).1 =
      M.evalFrom s (piGenAux x r w) ∧
    (((dfaTransferK x M).evalFrom (s, ⟨min r (otherCount A), by omega⟩, b) w).2.2 = true ↔
      (w = [] ∧ b = true) ∨ [AB.b] <:+ w) := by
  induction w generalizing s r b with
  | nil =>
    rw [DFA.evalFrom_nil]
    refine ⟨rfl, ?_⟩
    simp
  | cons c cs ih =>
    rw [DFA.evalFrom_cons]
    cases c with
    | a =>
      have hmin_eq : min (min r (otherCount A) + 1) (otherCount A) = min (r + 1) (otherCount A) := by
        omega
      have hstep : (dfaTransferK x M).step (s, ⟨min r (otherCount A), by omega⟩, b) AB.a =
          (s, ⟨min (r + 1) (otherCount A), by omega⟩, false) := by
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · exact Fin.ext hmin_eq
          · rfl
      rw [hstep]
      have hih := ih s (r + 1) false
      refine ⟨?_, ?_⟩
      · simpa [piGenAux] using hih.1
      · rw [hih.2]
        constructor
        · rintro (⟨_, hfalse⟩ | ⟨p, hp⟩)
          · simp at hfalse
          · right
            exact ⟨AB.a :: p, by simpa using congrArg (AB.a :: ·) hp⟩
        · rintro (⟨hcons, _⟩ | ⟨p, hp⟩)
          · simp at hcons
          · right
            cases p with
            | nil => simp at hp
            | cons d p' =>
              simp only [List.cons_append, List.cons.injEq] at hp
              exact ⟨p', hp.2⟩
    | b =>
      have hstep : (dfaTransferK x M).step (s, ⟨min r (otherCount A), by omega⟩, b) AB.b =
          (M.step s (typeOfRunGen x r), ⟨min 0 (otherCount A), by omega⟩, true) := by
        apply Prod.ext
        · simpa [dfaTransferK] using congrArg (M.step s) (typeOfRunGen_min x r)
        · apply Prod.ext
          · exact Fin.ext (by change (0 : ℕ) = min 0 (otherCount A); simp)
          · rfl
      rw [hstep]
      have hih := ih (M.step s (typeOfRunGen x r)) 0 true
      refine ⟨?_, ?_⟩
      · simpa [piGenAux, DFA.evalFrom_cons] using hih.1
      · rw [hih.2]
        constructor
        · rintro (⟨hcs, _⟩ | ⟨p, hp⟩)
          · subst hcs
            exact Or.inr ⟨[], rfl⟩
          · exact Or.inr ⟨AB.b :: p, by simpa using congrArg (AB.b :: ·) hp⟩
        · rintro (⟨hcons, _⟩ | ⟨p, hp⟩)
          · simp at hcons
          · cases p with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at hp
              exact Or.inl ⟨hp.2.symm, rfl⟩
            | cons d p' =>
              simp only [List.cons_append, List.cons.injEq] at hp
              exact Or.inr ⟨p', hp.2⟩

theorem dfaTransferK_accepts {σ : Type} (M : DFA A σ) {S : Set (List A)} (hM : M.accepts = S) :
    (dfaTransferK x M).accepts = transferK x S := by
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  have hspec := dfaTransferK_evalFrom_spec x M M.start 0 true w
  have hzero : (dfaTransferK x M).start = (M.start, ⟨min 0 (otherCount A), by omega⟩, true) := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact Fin.ext (by change (0 : ℕ) = min 0 (otherCount A); simp)
      · rfl
  change ((dfaTransferK x M).evalFrom (dfaTransferK x M).start w).2.2 = true ∧
      ((dfaTransferK x M).evalFrom (dfaTransferK x M).start w).1 ∈ M.accept ↔
    w ∈ DStar ∧ piGen x w ∈ S
  rw [hzero, hspec.1, hspec.2]
  have hS : M.evalFrom M.start (piGen x w) ∈ M.accept ↔ piGen x w ∈ S := by
    rw [← hM]
    exact (DFA.mem_accepts M).symm
  have hD : (w = [] ∧ true = true) ∨ [AB.b] <:+ w ↔ w ∈ DStar := by
    rw [mem_DStar_iff_nil_or_suffix_b w]
    simp
  rw [show piGenAux x 0 w = piGen x w from rfl, hS, hD, and_comm]

end TransferDFA

/-- Regularity equivalence for unmerged factors `K_i = D* ∩ π⁻¹(M_i)`. -/
theorem isRegular_transferK_iff {S : Set (List A)} :
    Language.IsRegular (transferK x S) ↔ Language.IsRegular S := by
  constructor
  · intro hreg
    have he : eGen x = extendHom (repLetterGen x) := rfl
    rw [← preimage_eGen_transferK x S, he]
    exact isRegular_preimage_hom (repLetterGen x) hreg
  · rintro ⟨σ, _, M, hM⟩
    exact ⟨σ × Fin (otherCount A + 1) × Bool, inferInstance, dfaTransferK x M,
      dfaTransferK_accepts x M hM⟩

/-- Regularity equivalence for the merged last factor `H = K_{last} · a*`. -/
theorem isRegular_transferH_iff {S : Set (List A)} :
    Language.IsRegular (transferH x S) ↔ Language.IsRegular S := by
  constructor
  · intro hreg
    have he : eGen x = extendHom (repLetterGen x) := rfl
    rw [← preimage_eGen_transferH x S, he]
    exact isRegular_preimage_hom (repLetterGen x) hreg
  · intro hreg
    exact isRegular_langMul ((isRegular_transferK_iff x).mpr hreg) aStar_isRegular

end TransferConstruction

section MainTheorem

/-- `Fin (m + 1)` version of Theorem 1 avoiding `Fin` index casts; used directly to prove
`theorem_1_binary_transfer`. -/
theorem theorem_1_binary_transfer_succ {A : Type*} [Fintype A] (x : A)
    {m : ℕ} {M : Fin (m + 1) → Set (List A)} (hM : OrderedFactorization M)
    (hx_init : ∀ w ∈ M (Fin.last m), w ≠ [] → ∃ t : List A, w = x :: t) :
    ∃ (N : Fin (m + 1) → Set (List AB)) (e : List A → List AB),
      e [] = [] ∧
      (∀ u v, e (u ++ v) = e u ++ e v) ∧
      Function.Injective e ∧
      OrderedFactorization N ∧
      (∀ i : Fin (m + 1), e ⁻¹' (N i) = M i) ∧
      (∀ i : Fin (m + 1), IsFreeSubmonoid (N i) ↔ IsFreeSubmonoid (M i)) ∧
      (∀ i : Fin (m + 1), Language.IsRegular (N i) ↔ Language.IsRegular (M i)) := by
  refine ⟨transferFactors x M, eGen x, eGen_nil x, eGen_append x, eGen_injective x,
    orderedFactorization_transfer x hM hx_init,
    preimage_eGen_transferFactors x M, ?_, ?_⟩
  · intro i
    dsimp [transferFactors]
    split_ifs with hi
    · subst hi
      exact isFreeSubmonoid_transferH_iff x (hM.isWordSubmonoid (Fin.last m)) hx_init
    · exact isFreeSubmonoid_transferK_iff x (hM.isWordSubmonoid i)
  · intro i
    dsimp [transferFactors]
    split_ifs
    · exact isRegular_transferH_iff x
    · exact isRegular_transferK_iff x

/-- **Theorem 1 (Binary transfer, Section 3)**:
Let `A` be a finite alphabet containing `x : A`, and let `A* = M₀ ⋯ Mₙ₋₁` be an ordered
factorization with `n ≥ 1` such that every nonempty word in `M (n - 1)` begins with `x`.
Then there exist an ordered factorization `{a, b}* = N₀ ⋯ Nₙ₋₁` and an injective monoid
morphism `e : List A → List AB` such that for every `i : Fin n`:
- `e ⁻¹' (N i) = M i`,
- `IsFreeSubmonoid (N i) ↔ IsFreeSubmonoid (M i)`,
- `Language.IsRegular (N i) ↔ Language.IsRegular (M i)`. -/
theorem theorem_1_binary_transfer {A : Type*} [Fintype A] (x : A)
    {n : ℕ} (hn : 1 ≤ n) {M : Fin n → Set (List A)} (hM : OrderedFactorization M)
    (hx_init : ∀ w ∈ M ⟨n - 1, by omega⟩, w ≠ [] → ∃ t : List A, w = x :: t) :
    ∃ (N : Fin n → Set (List AB)) (e : List A → List AB),
      e [] = [] ∧
      (∀ u v, e (u ++ v) = e u ++ e v) ∧
      Function.Injective e ∧
      OrderedFactorization N ∧
      (∀ i : Fin n, e ⁻¹' (N i) = M i) ∧
      (∀ i : Fin n, IsFreeSubmonoid (N i) ↔ IsFreeSubmonoid (M i)) ∧
      (∀ i : Fin n, Language.IsRegular (N i) ↔ Language.IsRegular (M i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact theorem_1_binary_transfer_succ x hM (by simpa [Fin.last] using hx_init)

end MainTheorem

end BinaryTransfer
