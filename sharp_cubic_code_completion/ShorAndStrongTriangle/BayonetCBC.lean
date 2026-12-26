module

public import Mathlib.Tactic
public import ShorAndStrongTriangle.BayonetWitnesses
public import ReutenauerFactorization.Corollaries
public import BoundedCodeFactors.Mass
public import BinaryNonfreeFactorization.Defs

/-!
# Complete Bayonet Codes and Lemma 1 (`l:necessary`)

This module bridges `Bayonet.IsCBC` from `ShorAndStrongTriangle.BayonetWitnesses` with the
code/maximal-code framework of `BinaryNonfreeFactorization` and `BoundedCodeFactors`, and
formalizes **Lemma 1 (`l:necessary`)** of *Finite noncompletion of Shor's code and sharp
triangle violations for complete bayonet codes*:
- Reversal preserves `IsCode` (`isCode_reverse`) and `IsMaximalCode` (`isMaximalCode_reverse`).
- Equivalence between `Bayonet.LiteralUD (Bayonet.dictionary n T)` and `IsCode` on the
  dictionary set (`literalUD_iff_isCode_dictionary`), plus `Bayonet.IsCBC` structural projections
  (`isCBC_length`, `isCBC_nodup`, `isCBC_normalized`, `isCBC_no_return`).
- Triangle count `cbcTriangleCount` and transpose `cbcTranspose` preserving `Bayonet.IsCBC`
  (`isCBC_transpose`).
- `lemma_1_necessary` and `bayonet_count_le_cbc_shortLiteral`: every finite maximal code `C`
  over a finite alphabet `A` containing distinct letters `a ≠ b` contains a unique pure power
  `a^n` (`n > 0`), and its bayonet words `{a^i b a^j ∈ C}` have cardinality `n`, distinct
  residue pairs `(i % n, j % n)`, and form an `n`-CBC.
-/

set_option autoImplicit false

@[expose] public section

namespace ShorAndStrongTriangle

open BinaryNonfreeFactorization BoundedCodeFactors ReutenauerFactorization

section CodeReversal

theorem isCode_reverse {A : Type*} {C : Set (List A)} (hC : IsCode C) :
    IsCode (List.reverse '' C) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using hC.ne_nil hx
  · intro ws₁ ws₂ h₁ h₂ hflat
    have hex : ∀ ws : List (List A), (∀ z ∈ ws, z ∈ List.reverse '' C) →
        ∃ ws' : List (List A), (∀ x ∈ ws', x ∈ C) ∧ ws'.map List.reverse = ws := by
      intro ws hws
      induction ws with
      | nil => exact ⟨[], by simp, rfl⟩
      | cons z zs ih =>
        obtain ⟨x, hx, rfl⟩ := hws z (by simp)
        obtain ⟨zs', hzs', hmap⟩ := ih (fun w hw => hws w (by simp [hw]))
        refine ⟨x :: zs', fun w hw => ?_, by simp [hmap]⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hx
        · exact hzs' w hw
    obtain ⟨ws₁', h₁', rfl⟩ := hex ws₁ h₁
    obtain ⟨ws₂', h₂', rfl⟩ := hex ws₂ h₂
    have hlist : ws₁'.reverse = ws₂'.reverse := by
      have h1 : (ws₁'.reverse).flatten = (ws₂'.reverse).flatten := by
        simpa [List.reverse_flatten] using congrArg List.reverse hflat
      exact hC.unique
        (fun x hx => h₁' x (List.mem_reverse.mp hx))
        (fun y hy => h₂' y (List.mem_reverse.mp hy))
        h1
    have hws_eq : ws₁' = ws₂' := List.reverse_injective hlist
    rw [hws_eq]

theorem isMaximalCode_reverse {A : Type*} {C : Set (List A)} (hC : IsMaximalCode C) :
    IsMaximalCode (List.reverse '' C) := by
  refine ⟨isCode_reverse hC.isCode, ?_⟩
  intro C' hC' hsub
  have hrev_code : IsCode (List.reverse '' C') := isCode_reverse hC'
  have hC_sub : C ⊆ List.reverse '' C' := by
    intro x hx
    exact ⟨x.reverse, hsub ⟨x, hx, rfl⟩, List.reverse_reverse x⟩
  have heq : List.reverse '' C' = C := hC.2 (List.reverse '' C') hrev_code hC_sub
  ext w
  constructor
  · intro hw
    have hw_rev : w.reverse ∈ List.reverse '' C' := ⟨w, hw, rfl⟩
    rw [heq] at hw_rev
    exact ⟨w.reverse, hw_rev, List.reverse_reverse w⟩
  · rintro ⟨x, hx, rfl⟩
    exact hsub ⟨x, hx, rfl⟩

end CodeReversal

section CBCBridges

theorem set_ofList_dictionary (n : ℕ) (T : List Bayonet.Cell) :
    ({x | x ∈ Bayonet.dictionary n T} : Set Bayonet.Word) =
      {Bayonet.run n} ∪
        (fun p : Bayonet.Cell => Bayonet.run p.1 ++ true :: Bayonet.run p.2) '' {p | p ∈ T} := by
  ext w
  simp [Bayonet.dictionary, Bayonet.mixedWords, Bayonet.renderToken]

theorem dictionary_ne_nil {n : ℕ} (hn : 0 < n) (T : List Bayonet.Cell) :
    ∀ w ∈ Bayonet.dictionary n T, w ≠ [] := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hmw
  · intro hnil
    have hlen := congrArg List.length hnil
    simp [Bayonet.renderToken, Bayonet.run] at hlen
    omega
  · rcases List.mem_map.mp hmw with ⟨⟨i, j⟩, _, rfl⟩
    intro hnil
    have hlen := congrArg List.length hnil
    simp [Bayonet.renderToken, Bayonet.run] at hlen

theorem literalUD_iff_isCode_dictionary {n : ℕ} (hn : 0 < n) (T : List Bayonet.Cell) :
    Bayonet.LiteralUD (Bayonet.dictionary n T) ↔
      IsCode ({x | x ∈ Bayonet.dictionary n T} : Set Bayonet.Word) := by
  constructor
  · intro hud
    exact ⟨dictionary_ne_nil hn T, fun ws₁ ws₂ h₁ h₂ hflat => hud ws₁ ws₂ h₁ h₂ hflat⟩
  · intro hcode xs ys hx hy hflat
    exact hcode.unique hx hy hflat

theorem literalUD_iff_isCode_union {n : ℕ} (hn : 0 < n) (T : List Bayonet.Cell) :
    Bayonet.LiteralUD (Bayonet.dictionary n T) ↔
      IsCode ({Bayonet.run n} ∪
        (fun p : Bayonet.Cell => Bayonet.run p.1 ++ true :: Bayonet.run p.2) '' {p | p ∈ T}) := by
  rw [literalUD_iff_isCode_dictionary hn T, set_ofList_dictionary]

theorem isCBC_pos {n : ℕ} {T : List Bayonet.Cell} (h : Bayonet.IsCBC n T) : 0 < n :=
  h.1

theorem isCBC_normalized {n : ℕ} {T : List Bayonet.Cell} (h : Bayonet.IsCBC n T) :
    ∀ p ∈ T, p.1 < n ∧ p.2 < n :=
  h.2.1

theorem isCBC_nodup {n : ℕ} {T : List Bayonet.Cell} (h : Bayonet.IsCBC n T) : T.Nodup :=
  List.Nodup.of_map _ h.2.2.1

theorem isCBC_length {n : ℕ} {T : List Bayonet.Cell} (h : Bayonet.IsCBC n T) : T.length = n := by
  have hlen := h.2.2.2.1
  simpa [Bayonet.mixedWords] using hlen

theorem isCBC_literalUD {n : ℕ} {T : List Bayonet.Cell} (h : Bayonet.IsCBC n T) :
    Bayonet.LiteralUD (Bayonet.dictionary n T) :=
  h.2.2.2.2

theorem isCBC_isCode {n : ℕ} {T : List Bayonet.Cell} (h : Bayonet.IsCBC n T) :
    IsCode ({x | x ∈ Bayonet.dictionary n T} : Set Bayonet.Word) :=
  (literalUD_iff_isCode_dictionary (isCBC_pos h) T).mp (isCBC_literalUD h)

private theorem renderToken_injective (n : ℕ) :
    Function.Injective (Bayonet.renderToken n) := by
  intro t₁ t₂ h
  cases t₁ with
  | unary =>
    cases t₂ with
    | unary => rfl
    | mixed q => exact False.elim (Bayonet.first_b_ne_run h.symm)
  | mixed p =>
    cases t₂ with
    | unary => exact False.elim (Bayonet.first_b_ne_run h)
    | mixed q => exact congrArg Bayonet.Token.mixed (Bayonet.mixed_word_injective n h)

private theorem phase_eq_exists_nat_padding {n : ℕ} (_hn : 0 < n) {l r a b : ℕ}
    (h : Bayonet.phase n r l = Bayonet.phase n a b) :
    ∃ k m : ℕ, l + k * n + a = r + m * n + b := by
  have hsub : ((r : ℤ) - l - (a - b)) % (n : ℤ) = 0 :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
  obtain ⟨z, hz⟩ := Int.dvd_of_emod_eq_zero hsub
  have hz_comm : (r : ℤ) - l - (a - b) = z * (n : ℤ) := by rw [hz, mul_comm]
  by_cases hz0 : 0 ≤ z
  · refine ⟨z.toNat, 0, ?_⟩
    have hz' : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
    have hcast : ((l + z.toNat * n + a : ℕ) : ℤ) = ((r + 0 * n + b : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, hz']
      linarith
    exact Int.ofNat.inj hcast
  · refine ⟨0, (-z).toNat, ?_⟩
    have hz' : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
    have hcast : ((l + 0 * n + a : ℕ) : ℤ) = ((r + (-z).toNat * n + b : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, hz']
      linarith
    exact Int.ofNat.inj hcast

private def tokenCells : List Bayonet.Token → List Bayonet.Cell :=
  List.filterMap (fun | .unary => none | .mixed p => some p)

private theorem tokenCells_replicate_unary (k : ℕ) (xs : List Bayonet.Token) :
    tokenCells (List.replicate k Bayonet.Token.unary ++ xs) = tokenCells xs := by
  induction k with
  | zero => rfl
  | succ k _ => simp [List.replicate_succ, tokenCells]

private theorem path_to_collision_aux {n : ℕ} {T : List Bayonet.Cell}
    (hn : 0 < n) (normalized : ∀ p ∈ T, p.1 < n ∧ p.2 < n)
    {x y : ℤ} (hpath : Bayonet.Path n T x y) :
    y = 0 →
    ∀ l r : ℕ, l < n → r < n → Bayonet.phase n r l = x →
      ∃ xs ys : List Bayonet.Token,
        Bayonet.Valid T xs ∧ Bayonet.Valid T ys ∧ xs ≠ ys ∧
        Bayonet.run l ++ Bayonet.render n xs = Bayonet.run r ++ Bayonet.render n ys := by
  induction hpath with
  | single e =>
    intro hy l r hl hr hphase
    cases e with
    | @cells p q hp hq hne =>
      have hq2 : q.2 = p.2 := by
        apply Bayonet.phase_zero_eq (normalized q hq).2 (normalized p hp).2
        exact hy
      obtain ⟨k, m, hpad⟩ := phase_eq_exists_nat_padding hn hphase
      refine ⟨List.replicate k .unary ++ [.mixed p],
        List.replicate m .unary ++ [.mixed q], ?_, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with h1 | h1
        · simp at h1
        · simp only [List.mem_singleton, Bayonet.Token.mixed.injEq] at h1
          subst h1
          exact hp
      · intro c hc
        rcases List.mem_append.mp hc with h1 | h1
        · simp at h1
        · simp only [List.mem_singleton, Bayonet.Token.mixed.injEq] at h1
          subst h1
          exact hq
      · intro heq
        have hcells := congrArg tokenCells heq
        rw [tokenCells_replicate_unary, tokenCells_replicate_unary] at hcells
        simp [tokenCells] at hcells
        exact hne hcells
      · rw [Bayonet.render_first, Bayonet.render_first, hpad, hq2]
  | cons e hrest ih =>
    intro hy l r hl hr hphase
    cases e with
    | @cells p q hp hq hne =>
      obtain ⟨xs', ys', hxs', hys', _, hrest_eq⟩ :=
        ih hy p.2 q.2 (normalized p hp).2 (normalized q hq).2 rfl
      obtain ⟨k, m, hpad⟩ := phase_eq_exists_nat_padding hn hphase
      refine ⟨List.replicate k .unary ++ .mixed p :: xs',
        List.replicate m .unary ++ .mixed q :: ys', ?_, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with h1 | h1
        · simp at h1
        · rcases List.mem_cons.mp h1 with h1 | h1
          · cases h1
            exact hp
          · exact hxs' c h1
      · intro c hc
        rcases List.mem_append.mp hc with h1 | h1
        · simp at h1
        · rcases List.mem_cons.mp h1 with h1 | h1
          · cases h1
            exact hq
          · exact hys' c h1
      · intro heq
        have hcells := congrArg tokenCells heq
        rw [tokenCells_replicate_unary, tokenCells_replicate_unary] at hcells
        simp only [tokenCells, List.filterMap_cons] at hcells
        injection hcells with h_head
        exact hne h_head
      · rw [Bayonet.render_first, Bayonet.render_first, hpad, hrest_eq]

private theorem path_to_collision {n : ℕ} {T : List Bayonet.Cell}
    (hn : 0 < n) (normalized : ∀ p ∈ T, p.1 < n ∧ p.2 < n)
    {x : ℤ} (hpath : Bayonet.Path n T x 0) :
    ∀ l r : ℕ, l < n → r < n → Bayonet.phase n r l = x →
      ∃ xs ys : List Bayonet.Token,
        Bayonet.Valid T xs ∧ Bayonet.Valid T ys ∧ xs ≠ ys ∧
        Bayonet.run l ++ Bayonet.render n xs = Bayonet.run r ++ Bayonet.render n ys :=
  path_to_collision_aux hn normalized hpath rfl

theorem no_return_of_literalUD {n : ℕ} {T : List Bayonet.Cell}
    (hn : 0 < n) (normalized : ∀ p ∈ T, p.1 < n ∧ p.2 < n)
    (hud : Bayonet.LiteralUD (Bayonet.dictionary n T)) :
    ¬ Bayonet.Path n T 0 0 := by
  intro hpath
  obtain ⟨xs, ys, hxs, hys, hne, hrender⟩ :=
    path_to_collision hn normalized hpath 0 0 hn hn (Bayonet.phase_self n 0)
  have hxs_dict : ∀ w ∈ xs.map (Bayonet.renderToken n), w ∈ Bayonet.dictionary n T := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩
    cases t with
    | unary => exact List.mem_cons_self
    | mixed p =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hxs p ht, rfl⟩)
  have hys_dict : ∀ w ∈ ys.map (Bayonet.renderToken n), w ∈ Bayonet.dictionary n T := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩
    cases t with
    | unary => exact List.mem_cons_self
    | mixed p =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hys p ht, rfl⟩)
  have hflat : (xs.map (Bayonet.renderToken n)).flatten =
      (ys.map (Bayonet.renderToken n)).flatten := by
    rw [← Bayonet.render_eq_flatten, ← Bayonet.render_eq_flatten]
    simpa [Bayonet.run] using hrender
  have hmap_eq := hud _ _ hxs_dict hys_dict hflat
  exact hne (List.map_injective_iff.mpr (renderToken_injective n) hmap_eq)

theorem isCBC_no_return {n : ℕ} {T : List Bayonet.Cell} (h : Bayonet.IsCBC n T) :
    ¬ Bayonet.Path n T 0 0 :=
  no_return_of_literalUD (isCBC_pos h) (isCBC_normalized h) (isCBC_literalUD h)

def cbcTriangleCount (n : ℕ) (T : List Bayonet.Cell) (k : ℕ) : ℕ :=
  (Bayonet.shortLiteral n T k).length

theorem cbcTriangleCount_eq_filter_length (n : ℕ) (T : List Bayonet.Cell) (k : ℕ) (hk : k < n) :
    cbcTriangleCount n T k = (T.filter (fun p => p.1 + p.2 + 1 ≤ k)).length := by
  rw [cbcTriangleCount, Bayonet.short_literal_eq n T k hk, List.length_map]

theorem filter_length_le_cbcTriangleCount (n : ℕ) (T : List Bayonet.Cell) (k : ℕ) :
    (T.filter (fun p => p.1 + p.2 + 1 ≤ k)).length ≤ cbcTriangleCount n T k := by
  rw [cbcTriangleCount, Bayonet.shortLiteral, Bayonet.dictionary]
  have hmixed : ((Bayonet.mixedWords n T).filter (fun w => decide (w.length ≤ k))).length =
      (T.filter (fun p => decide (p.1 + p.2 + 1 ≤ k))).length := by
    rw [Bayonet.mixedWords, List.filter_map, List.length_map]
    congr 1
    refine List.filter_congr fun p _ => ?_
    simp [Bayonet.mixed_word_length]
  rw [← hmixed, List.filter_cons]
  split <;> simp

def cbcTranspose (T : List Bayonet.Cell) : List Bayonet.Cell :=
  T.map Prod.swap

theorem isCBC_transpose {n : ℕ} {T : List Bayonet.Cell} (h : Bayonet.IsCBC n T) :
    Bayonet.IsCBC n (cbcTranspose T) := by
  have hn : 0 < n := isCBC_pos h
  have hnorm : ∀ p ∈ cbcTranspose T, p.1 < n ∧ p.2 < n := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact ⟨(isCBC_normalized h q hq).2, (isCBC_normalized h q hq).1⟩
  have hT_nodup : (cbcTranspose T).Nodup :=
    (isCBC_nodup h).map Prod.swap_injective
  have hmw_nodup : (Bayonet.mixedWords n (cbcTranspose T)).Nodup :=
    Bayonet.mixed_words_nodup n (cbcTranspose T) hT_nodup
  have hmw_len : (Bayonet.mixedWords n (cbcTranspose T)).length = n := by
    simpa [Bayonet.mixedWords, cbcTranspose] using isCBC_length h
  have hset_eq :
      ({x | x ∈ Bayonet.dictionary n (cbcTranspose T)} : Set Bayonet.Word) =
        List.reverse '' ({x | x ∈ Bayonet.dictionary n T} : Set Bayonet.Word) := by
    ext w
    rw [set_ofList_dictionary, set_ofList_dictionary]
    constructor
    · rintro (rfl | ⟨p, hp, rfl⟩)
      · exact ⟨Bayonet.run n, Or.inl rfl, by simp [Bayonet.run]⟩
      · simp only [Set.mem_ofPred_eq, cbcTranspose, List.mem_map] at hp
        rcases hp with ⟨q, hq, rfl⟩
        refine ⟨Bayonet.run q.1 ++ true :: Bayonet.run q.2, Or.inr ⟨q, hq, rfl⟩, ?_⟩
        simp [Bayonet.run, List.reverse_append, List.append_assoc]
    · rintro ⟨v, hv, rfl⟩
      rcases hv with rfl | ⟨q, hq, rfl⟩
      · left
        simp [Bayonet.run]
      · right
        refine ⟨q.swap, ?_, ?_⟩
        · simp only [Set.mem_ofPred_eq, cbcTranspose, List.mem_map]
          exact ⟨q, hq, rfl⟩
        · simp [Bayonet.run, List.reverse_append, List.append_assoc]
  have hud : Bayonet.LiteralUD (Bayonet.dictionary n (cbcTranspose T)) := by
    rw [literalUD_iff_isCode_dictionary hn (cbcTranspose T), hset_eq]
    exact isCode_reverse (isCBC_isCode h)
  exact ⟨hn, hnorm, hmw_nodup, hmw_len, hud⟩

end CBCBridges

section BayonetWordsAndRuns

/-- Bayonet word `a^i b a^j` over any alphabet `A`. -/
def bayonetWord {A : Type*} (a b : A) (i j : ℕ) : List A :=
  List.replicate i a ++ [b] ++ List.replicate j a

@[simp]
theorem length_bayonetWord {A : Type*} (a b : A) (i j : ℕ) :
    (bayonetWord a b i j).length = i + 1 + j := by
  simp [bayonetWord, List.length_append, List.length_replicate]
  omega

theorem bayonetWord_injective {A : Type*} {a b : A} (hab : a ≠ b) :
    Function.Injective (fun ij : ℕ × ℕ => bayonetWord a b ij.1 ij.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  have hi : ∀ i₁ i₂ j₁ j₂ : ℕ,
      bayonetWord a b i₁ j₁ = bayonetWord a b i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁
    induction i₁ with
    | zero =>
      intro i₂ j₁ j₂ h
      cases i₂ with
      | zero =>
        simp only [bayonetWord, List.replicate_zero, List.nil_append, List.cons_append,
          List.cons.injEq, true_and] at h
        exact ⟨rfl, by simpa using congrArg List.length h⟩
      | succ i₂ =>
        simp only [bayonetWord, List.replicate_zero, List.nil_append, List.replicate_succ,
          List.cons_append, List.cons.injEq] at h
        exact False.elim (hab.symm h.1)
    | succ i₁ ih =>
      intro i₂ j₁ j₂ h
      cases i₂ with
      | zero =>
        simp only [bayonetWord, List.replicate_zero, List.nil_append, List.replicate_succ,
          List.cons_append, List.cons.injEq] at h
        exact False.elim (hab h.1)
      | succ i₂ =>
        simp only [bayonetWord, List.replicate_succ, List.cons_append, List.cons.injEq,
          true_and] at h
        obtain ⟨hi_eq, hj_eq⟩ := ih i₂ j₁ j₂ h
        exact ⟨congrArg Nat.succ hi_eq, hj_eq⟩
  obtain ⟨rfl, rfl⟩ := hi i₁ i₂ j₁ j₂ heq
  rfl

theorem mem_bayonetWord {A : Type*} {a b : A} (i j : ℕ) :
    b ∈ bayonetWord a b i j := by
  simp [bayonetWord]

theorem not_mem_replicate_of_ne {A : Type*} {a b : A} (hab : a ≠ b) (m : ℕ) :
    b ∉ List.replicate m a := by
  intro h
  exact hab.symm (List.mem_replicate.mp h).2

private def gapRuns (n : ℕ) (acc : ℕ) : List Bayonet.Token → List ℕ
  | [] => [acc]
  | .unary :: xs => gapRuns n (acc + n) xs
  | .mixed p :: xs => (acc + p.1) :: gapRuns n p.2 xs

private theorem gapRuns_ne_nil (n acc : ℕ) (xs : List Bayonet.Token) :
    gapRuns n acc xs ≠ [] := by
  cases xs with
  | nil => simp [gapRuns]
  | cons x xs => cases x <;> simp [gapRuns, gapRuns_ne_nil]

private def renderRuns : List ℕ → Bayonet.Word
  | [] => []
  | [x] => Bayonet.run x
  | x :: y :: rest => Bayonet.run x ++ true :: renderRuns (y :: rest)

private theorem renderRuns_cons_ne_nil (x : ℕ) {rs : List ℕ} (hrs : rs ≠ []) :
    renderRuns (x :: rs) = Bayonet.run x ++ true :: renderRuns rs := by
  cases rs with
  | nil => contradiction
  | cons y rest => rfl

private theorem render_eq_renderRuns_gapRuns (n acc : ℕ) (xs : List Bayonet.Token) :
    Bayonet.run acc ++ Bayonet.render n xs = renderRuns (gapRuns n acc xs) := by
  induction xs generalizing acc with
  | nil => simp [Bayonet.render, gapRuns, renderRuns]
  | cons x xs ih =>
    cases x with
    | unary =>
      simp only [Bayonet.render, Bayonet.renderToken, gapRuns]
      rw [← List.append_assoc, ← Bayonet.run_add, ih]
    | mixed p =>
      simp only [Bayonet.render, Bayonet.renderToken, gapRuns]
      rw [renderRuns_cons_ne_nil _ (gapRuns_ne_nil n p.2 xs), ← ih]
      rw [← List.append_assoc, ← List.append_assoc, ← Bayonet.run_add,
        List.append_assoc, List.cons_append]

private theorem renderRuns_injective {rs₁ rs₂ : List ℕ} (h₁ : rs₁ ≠ []) (h₂ : rs₂ ≠ [])
    (h : renderRuns rs₁ = renderRuns rs₂) : rs₁ = rs₂ := by
  induction rs₁ generalizing rs₂ with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases rs₂ with
      | nil => contradiction
      | cons y ys =>
        cases ys with
        | nil =>
          simp only [renderRuns] at h
          have hlen := congrArg List.length h
          simp [Bayonet.run] at hlen
          rw [hlen]
        | cons z zs =>
          simp only [renderRuns] at h
          exact False.elim (Bayonet.first_b_ne_run h.symm)
    | cons x' xs' =>
      cases rs₂ with
      | nil => contradiction
      | cons y ys =>
        cases ys with
        | nil =>
          simp only [renderRuns] at h
          exact False.elim (Bayonet.first_b_ne_run h)
        | cons y' ys' =>
          simp only [renderRuns] at h
          obtain ⟨hxy, htail⟩ := Bayonet.first_b_eq h
          rw [hxy, ih (by simp) (by simp) htail]

private theorem gapRuns_eq_of_render_eq {n : ℕ} {xs ys : List Bayonet.Token}
    (h : Bayonet.render n xs = Bayonet.render n ys) :
    gapRuns n 0 xs = gapRuns n 0 ys := by
  apply renderRuns_injective (gapRuns_ne_nil n 0 xs) (gapRuns_ne_nil n 0 ys)
  rw [← render_eq_renderRuns_gapRuns, ← render_eq_renderRuns_gapRuns]
  simpa [Bayonet.run] using h

private theorem gapRuns_replicate_unary (n acc k : ℕ) (xs : List Bayonet.Token) :
    gapRuns n acc (List.replicate k .unary ++ xs) = gapRuns n (acc + k * n) xs := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, gapRuns, ih]
    congr 1
    ring

private theorem gapRuns_add (n acc : ℕ) (xs : List Bayonet.Token) :
    gapRuns n acc xs =
      match gapRuns n 0 xs with
      | [] => []
      | r :: rs => (acc + r) :: rs := by
  induction xs generalizing acc with
  | nil => simp [gapRuns]
  | cons x xs ih =>
    cases x with
    | unary =>
      simp only [gapRuns]
      have h1 := ih (acc + n)
      have h2 := ih n
      rw [Nat.zero_add]
      rw [h1, h2]
      cases gapRuns n 0 xs with
      | nil => rfl
      | cons r rs => simp [Nat.add_assoc]
    | mixed p => simp [gapRuns]

private theorem gapRuns_length_eq (n acc : ℕ) (xs : List Bayonet.Token) :
    (gapRuns n acc xs).length = (tokenCells xs).length + 1 := by
  induction xs generalizing acc with
  | nil => simp [gapRuns, tokenCells]
  | cons x xs ih =>
    cases x with
    | unary => simp [gapRuns, tokenCells, ih]
    | mixed p => simp [gapRuns, tokenCells, ih]

private theorem gapRuns_mod_residues (n : ℕ) (T : List Bayonet.Cell)
    (_hnorm : ∀ p ∈ T, p.1 < n ∧ p.2 < n) :
    ∀ (xs : List Bayonet.Token) (acc : ℕ), Bayonet.Valid T xs →
      (hnonempty : tokenCells xs ≠ []) →
      let cells := tokenCells xs
      let runs := gapRuns n acc xs
      (runs[0]'(List.length_pos_iff.mpr (gapRuns_ne_nil n acc xs))) % n =
        (acc + (cells[0]'(List.length_pos_iff.mpr hnonempty)).1) % n ∧
      (∀ k (hk : k + 1 < (tokenCells xs).length),
        (runs[k + 1]'(by change k + 1 < (gapRuns n acc xs).length; rw [gapRuns_length_eq]; omega)) % n =
          ((cells[k]'(by change k < (tokenCells xs).length; omega)).2 + (cells[k + 1]'(hk)).1) % n) ∧
      (runs[cells.length]'(by change (tokenCells xs).length < (gapRuns n acc xs).length; rw [gapRuns_length_eq]; omega)) % n =
        (cells[cells.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hnonempty) Nat.zero_lt_one)).2 % n := by
  intro xs
  induction xs with
  | nil =>
    intro acc _ hne
    exact False.elim (hne rfl)
  | cons x xs ih =>
    intro acc hval hne
    cases x with
    | unary =>
      have hval' : Bayonet.Valid T xs := fun p hp => hval p (List.mem_cons_of_mem _ hp)
      have hne' : tokenCells xs ≠ [] := by simpa [tokenCells] using hne
      have hlen_xs : 0 < (tokenCells xs).length := List.length_pos_iff.mpr hne'
      have hlen_gr : 0 < (gapRuns n (acc + n) xs).length :=
        List.length_pos_iff.mpr (gapRuns_ne_nil n (acc + n) xs)
      obtain ⟨h0, hmid, hlast⟩ := ih (acc + n) hval' hne'
      refine ⟨?_, ?_, ?_⟩
      · have hmod : (acc + n + ((tokenCells xs)[0]'hlen_xs).1) % n =
            (acc + ((tokenCells xs)[0]'hlen_xs).1) % n := by
          rw [Nat.add_right_comm]
          exact Nat.add_mod_right _ _
        have h0' : ((gapRuns n (acc + n) xs)[0]'hlen_gr) % n =
            (acc + ((tokenCells xs)[0]'hlen_xs).1) % n := h0.trans hmod
        simpa [gapRuns, tokenCells] using h0'
      · simpa [gapRuns, tokenCells] using hmid
      · simpa [gapRuns, tokenCells] using hlast
    | mixed p =>
      have hval' : Bayonet.Valid T xs := fun q hq => hval q (List.mem_cons_of_mem _ hq)
      by_cases hxs : tokenCells xs = []
      · have hxs_un : ∃ k, xs = List.replicate k .unary := by
          rcases Bayonet.split_tokens xs with ⟨k, hk⟩ | ⟨k, q, xs', hk⟩
          · exact ⟨k, hk⟩
          · exfalso
            rw [hk, tokenCells_replicate_unary] at hxs
            simp [tokenCells] at hxs
        rcases hxs_un with ⟨k, rfl⟩
        have htc : tokenCells (List.replicate k Bayonet.Token.unary) = [] := by
          rw [← List.append_nil (List.replicate k Bayonet.Token.unary)]
          exact tokenCells_replicate_unary k []
        have hlen0 : (tokenCells (List.replicate k Bayonet.Token.unary)).length = 0 := by
          rw [htc]; rfl
        refine ⟨by simp [gapRuns, tokenCells], ?_, ?_⟩
        · intro r hr
          simp only [tokenCells, List.filterMap_cons, List.length_cons] at hr
          have hr' : r + 1 < (tokenCells (List.replicate k Bayonet.Token.unary)).length + 1 := hr
          omega
        · have hgr : gapRuns n p.2 (List.replicate k Bayonet.Token.unary) = [p.2 + k * n] := by
            rw [← List.append_nil (List.replicate k Bayonet.Token.unary),
              gapRuns_replicate_unary]
            rfl
          simp [gapRuns, tokenCells, hgr]
      · obtain ⟨h0, hmid, hlast⟩ := ih p.2 hval' hxs
        refine ⟨by simp [gapRuns, tokenCells], ?_, ?_⟩
        · intro k hk
          cases k with
          | zero =>
            simpa [gapRuns, tokenCells] using h0
          | succ k =>
            have hk' : k + 1 < (tokenCells xs).length := by
              simpa [tokenCells] using hk
            simpa [gapRuns, tokenCells] using hmid k hk'
        · have hlen_pos : 0 < (tokenCells xs).length := List.length_pos_iff.mpr hxs
          have hget : (p :: tokenCells xs)[(tokenCells xs).length]'(by simp) =
              (tokenCells xs)[(tokenCells xs).length - 1]'(Nat.sub_lt hlen_pos Nat.zero_lt_one) := by
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hlen_pos.ne'
            simp [hm]
          have hlast'' : (gapRuns n p.2 xs)[(tokenCells xs).length]'(by
                rw [gapRuns_length_eq]; exact Nat.lt_succ_self _) % n =
              ((p :: tokenCells xs)[(tokenCells xs).length]'(by simp)).2 % n := by
            rw [hget]
            exact hlast
          simpa [gapRuns, tokenCells] using hlast''

private theorem eq_of_tokenMixed_eq_gapRuns_eq {n : ℕ} (hn : 0 < n) :
    ∀ (xs ys : List Bayonet.Token) (acc : ℕ),
      tokenCells xs = tokenCells ys →
      gapRuns n acc xs = gapRuns n acc ys →
      xs = ys := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | _ N ih =>
    intro ys acc hcells hruns
    have htc_rep : ∀ j : ℕ, tokenCells (List.replicate j Bayonet.Token.unary) = [] := fun j => by
      rw [← List.append_nil (List.replicate j Bayonet.Token.unary)]
      exact tokenCells_replicate_unary j []
    rcases Bayonet.split_tokens xs with ⟨k, rfl⟩ | ⟨k, p, xs', rfl⟩
    · rcases Bayonet.split_tokens ys with ⟨m, rfl⟩ | ⟨m, q, ys', rfl⟩
      · rw [← List.append_nil (List.replicate k Bayonet.Token.unary),
          ← List.append_nil (List.replicate m Bayonet.Token.unary),
          gapRuns_replicate_unary, gapRuns_replicate_unary] at hruns
        simp only [gapRuns, List.cons.injEq, and_true] at hruns
        have hkm : k = m := Nat.mul_right_cancel hn (Nat.add_left_cancel hruns)
        rw [hkm]
      · rw [htc_rep k, tokenCells_replicate_unary] at hcells
        simp [tokenCells] at hcells
    · rcases Bayonet.split_tokens ys with ⟨m, rfl⟩ | ⟨m, q, ys', rfl⟩
      · rw [tokenCells_replicate_unary, htc_rep m] at hcells
        simp [tokenCells] at hcells
      · rw [tokenCells_replicate_unary, tokenCells_replicate_unary] at hcells
        simp only [tokenCells, List.filterMap_cons, List.cons.injEq] at hcells
        obtain ⟨rfl, hcells'⟩ := hcells
        rw [gapRuns_replicate_unary, gapRuns_replicate_unary] at hruns
        simp only [gapRuns, List.cons.injEq] at hruns
        obtain ⟨hhead, htail⟩ := hruns
        have hkm : k = m := Nat.mul_right_cancel hn (Nat.add_left_cancel (Nat.add_right_cancel hhead))
        have hxs_len : xs'.length < N := by
          rw [← hlen]
          simp [List.length_append, List.length_replicate]
          omega
        have hrest := ih xs'.length hxs_len xs' rfl ys' p.2 hcells' htail
        rw [hkm, hrest]

end BayonetWordsAndRuns

section Lemma1Necessary

private def gapChain {A : Type*} (a b : A) (n L : ℕ) : ℕ → List (ℕ × ℕ) → List A
  | prevJ, [] => List.replicate (L * n + prevJ % n) a
  | prevJ, q :: qs => List.replicate (L * n + (prevJ + q.1) % n) a ++ [b] ++ gapChain a b n L q.2 qs

private def paddedChain {A : Type*} (a b : A) (n L : ℕ) : List (ℕ × ℕ) → List A
  | [] => []
  | p :: ps => List.replicate (L * n + p.1 % n) a ++ [b] ++ gapChain a b n L p.2 ps

private def gapWords {A : Type*} (a b : A) (n L : ℕ) : ℕ → List (ℕ × ℕ) → List (List A)
  | prevJ, [] => List.replicate (L - prevJ / n) (List.replicate n a)
  | prevJ, q :: qs =>
      List.replicate (L - (prevJ + q.1) / n) (List.replicate n a) ++
        [bayonetWord a b q.1 q.2] ++ gapWords a b n L q.2 qs

private def paddedWords {A : Type*} (a b : A) (n L : ℕ) : List (ℕ × ℕ) → List (List A)
  | [] => []
  | p :: ps =>
      List.replicate (L - p.1 / n) (List.replicate n a) ++
        [bayonetWord a b p.1 p.2] ++ gapWords a b n L p.2 ps

private theorem flatten_replicate_a {A : Type*} (k n : ℕ) (a : A) :
    (List.replicate k (List.replicate n a)).flatten = List.replicate (k * n) a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, add_comm, List.replicate_add]

private theorem add_sub_div_mul {n L x : ℕ} (_hn : 0 < n) (hx : x < L * n) :
    x + (L - x / n) * n = L * n + x % n := by
  have hdiv : x / n < L := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hdm : (x / n) * n + x % n = x := by
    rw [mul_comm]
    exact Nat.div_add_mod x n
  have hsub : (L - x / n) * n = L * n - (x / n) * n := Nat.sub_mul L (x / n) n
  have hle : (x / n) * n ≤ L * n := Nat.mul_le_mul_right n hdiv.le
  omega

private theorem replicate_gapWords_flatten {A : Type*} (a b : A) {n L M : ℕ}
    (hn : 0 < n) (hML : 2 * M ≤ L * n) :
    ∀ (qs : List (ℕ × ℕ)) (prevJ : ℕ), prevJ < M → (∀ q ∈ qs, q.1 < M ∧ q.2 < M) →
      List.replicate prevJ a ++ (gapWords a b n L prevJ qs).flatten = gapChain a b n L prevJ qs := by
  intro qs
  induction qs with
  | nil =>
    intro prevJ hpJ _
    simp only [gapWords, gapChain, flatten_replicate_a, ← List.replicate_add]
    rw [add_sub_div_mul hn (lt_of_lt_of_le hpJ (by omega))]
  | cons q qs ih =>
    intro prevJ hpJ hqs
    have hq1 : q.1 < M := (hqs q List.mem_cons_self).1
    have hq2 : q.2 < M := (hqs q List.mem_cons_self).2
    have hqs' : ∀ r ∈ qs, r.1 < M ∧ r.2 < M := fun r hr => hqs r (List.mem_cons_of_mem _ hr)
    have hlt : prevJ + q.1 < L * n := by omega
    simp only [gapWords, gapChain, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, flatten_replicate_a, bayonetWord]
    calc
      List.replicate prevJ a ++
          (List.replicate ((L - (prevJ + q.1) / n) * n) a ++
            (List.replicate q.1 a ++ [b] ++ List.replicate q.2 a) ++
            (gapWords a b n L q.2 qs).flatten)
          = (List.replicate prevJ a ++ List.replicate ((L - (prevJ + q.1) / n) * n) a ++
              List.replicate q.1 a) ++ [b] ++
              (List.replicate q.2 a ++ (gapWords a b n L q.2 qs).flatten) := by
        simp only [List.append_assoc]
      _ = List.replicate (prevJ + q.1 + (L - (prevJ + q.1) / n) * n) a ++ [b] ++
            gapChain a b n L q.2 qs := by
        rw [ih q.2 hq2 hqs']
        simp only [← List.replicate_add]
        congr 3
        omega
      _ = List.replicate (L * n + (prevJ + q.1) % n) a ++ [b] ++ gapChain a b n L q.2 qs := by
        rw [add_sub_div_mul hn hlt]

private theorem paddedWords_flatten {A : Type*} (a b : A) {n L M : ℕ}
    (hn : 0 < n) (hML : 2 * M ≤ L * n)
    (ps : List (ℕ × ℕ)) (hps : ∀ p ∈ ps, p.1 < M ∧ p.2 < M) :
    (paddedWords a b n L ps).flatten = paddedChain a b n L ps := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    have hp1 : p.1 < M := (hps p List.mem_cons_self).1
    have hp2 : p.2 < M := (hps p List.mem_cons_self).2
    have hps' : ∀ q ∈ ps, q.1 < M ∧ q.2 < M := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    simp only [paddedWords, paddedChain, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, flatten_replicate_a, bayonetWord]
    calc
      List.replicate ((L - p.1 / n) * n) a ++
          (List.replicate p.1 a ++ [b] ++ List.replicate p.2 a) ++
          (gapWords a b n L p.2 ps).flatten
          = (List.replicate ((L - p.1 / n) * n) a ++ List.replicate p.1 a) ++ [b] ++
              (List.replicate p.2 a ++ (gapWords a b n L p.2 ps).flatten) := by
        simp only [List.append_assoc]
      _ = List.replicate (p.1 + (L - p.1 / n) * n) a ++ [b] ++ gapChain a b n L p.2 ps := by
        rw [replicate_gapWords_flatten a b hn hML ps p.2 hp2 hps', ← List.replicate_add,
          Nat.add_comm p.1]
      _ = List.replicate (L * n + p.1 % n) a ++ [b] ++ gapChain a b n L p.2 ps := by
        rw [add_sub_div_mul hn (lt_of_lt_of_le hp1 (by omega))]

private theorem gapChain_eq_of_residues {A : Type*} (a b : A) (n L : ℕ) :
    ∀ (u v : List (ℕ × ℕ)) (prevJ₁ prevJ₂ : ℕ) (hlen : u.length = v.length),
      (u = [] → prevJ₁ % n = prevJ₂ % n) →
      (∀ hne : 0 < u.length, (prevJ₁ + (u[0]'hne).1) % n = (prevJ₂ + (v[0]'(by omega)).1) % n) →
      (∀ k (hk : k + 1 < u.length),
        ((u[k]'(by omega)).2 + (u[k + 1]'hk).1) % n =
          ((v[k]'(by omega)).2 + (v[k + 1]'(by omega)).1) % n) →
      (∀ hne : 0 < u.length,
        (u[u.length - 1]'(by omega)).2 % n = (v[v.length - 1]'(by omega)).2 % n) →
      gapChain a b n L prevJ₁ u = gapChain a b n L prevJ₂ v := by
  intro u
  induction u with
  | nil =>
    intro v prevJ₁ prevJ₂ hlen hnil _ _ _
    cases v with
    | nil =>
      simp only [gapChain, hnil rfl]
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    intro v prevJ₁ prevJ₂ hlen _ hhead hmid hlast
    cases v with
    | nil => simp at hlen
    | cons q qs =>
      have hlen' : ps.length = qs.length := by simpa using hlen
      have h0 : (prevJ₁ + p.1) % n = (prevJ₂ + q.1) % n := hhead (by simp)
      simp only [gapChain, h0]
      congr 1
      apply ih qs p.2 q.2 hlen'
      · intro hps
        have hqs : qs = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen', hps]; rfl)
        have hL := hlast (by simp)
        simpa [hps, hqs] using hL
      · intro hps
        have hM := hmid 0 (by simpa using hps)
        simpa using hM
      · intro k hk
        exact hmid (k + 1) (by simpa using hk)
      · intro hps
        have hL := hlast (by simp)
        have hlen_pos' : 0 < qs.length := by omega
        have hp_eq : (p :: ps)[ps.length]'(by simp) = ps[ps.length - 1]'(by omega) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hps.ne'
          simp [hm]
        have hq_eq : (q :: qs)[qs.length]'(by simp) = qs[qs.length - 1]'(by omega) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hlen_pos'.ne'
          simp [hm]
        simpa [hp_eq, hq_eq] using hL

private theorem paddedChain_eq_of_residues {A : Type*} (a b : A) (n L : ℕ)
    {u v : List (ℕ × ℕ)} (hlen : u.length = v.length)
    (hfirst : ∀ hne : 0 < u.length, (u[0]'hne).1 % n = (v[0]'(by omega)).1 % n)
    (hmid : ∀ k (hk : k + 1 < u.length),
      ((u[k]'(by omega)).2 + (u[k + 1]'hk).1) % n =
        ((v[k]'(by omega)).2 + (v[k + 1]'(by omega)).1) % n)
    (hlast : ∀ hne : 0 < u.length,
      (u[u.length - 1]'(by omega)).2 % n = (v[v.length - 1]'(by omega)).2 % n) :
    paddedChain a b n L u = paddedChain a b n L v := by
  cases u with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons p ps =>
    cases v with
    | nil => simp at hlen
    | cons q qs =>
      have hlen' : ps.length = qs.length := by simpa using hlen
      have hf : p.1 % n = q.1 % n := hfirst (by simp)
      simp only [paddedChain, hf]
      congr 1
      apply gapChain_eq_of_residues a b n L ps qs p.2 q.2 hlen'
      · intro hps
        have hqs : qs = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen', hps]; rfl)
        simpa [hps, hqs] using hlast (by simp)
      · intro hps
        have hM := hmid 0 (by simpa using hps)
        simpa using hM
      · intro k hk
        exact hmid (k + 1) (by simpa using hk)
      · intro hps
        have hL := hlast (by simp)
        have hlen_pos' : 0 < qs.length := by omega
        have hp_eq : (p :: ps)[ps.length]'(by simp) = ps[ps.length - 1]'(by omega) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hps.ne'
          simp [hm]
        have hq_eq : (q :: qs)[qs.length]'(by simp) = qs[qs.length - 1]'(by omega) := by
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hlen_pos'.ne'
          simp [hm]
        simpa [hp_eq, hq_eq] using hL

private theorem gapWords_mem {A : Type*} (a b : A) (n L : ℕ)
    {C : Set (List A)} (hpow : List.replicate n a ∈ C) :
    ∀ (qs : List (ℕ × ℕ)) (prevJ : ℕ), (∀ q ∈ qs, bayonetWord a b q.1 q.2 ∈ C) →
      ∀ w ∈ gapWords a b n L prevJ qs, w ∈ C := by
  intro qs
  induction qs with
  | nil =>
    intro prevJ _ w hw
    simp only [gapWords, List.mem_replicate] at hw
    rw [hw.2]
    exact hpow
  | cons q qs ih =>
    intro prevJ hqs w hw
    simp only [gapWords, List.mem_append, List.mem_singleton] at hw
    rcases hw with (hw | rfl) | hw
    · simp only [List.mem_replicate] at hw
      rw [hw.2]
      exact hpow
    · exact hqs q List.mem_cons_self
    · exact ih q.2 (fun r hr => hqs r (List.mem_cons_of_mem _ hr)) w hw

private theorem paddedWords_mem {A : Type*} (a b : A) (n L : ℕ)
    {C : Set (List A)} (hpow : List.replicate n a ∈ C)
    (ps : List (ℕ × ℕ)) (hps : ∀ p ∈ ps, bayonetWord a b p.1 p.2 ∈ C) :
    ∀ w ∈ paddedWords a b n L ps, w ∈ C := by
  cases ps with
  | nil => simp [paddedWords]
  | cons p ps =>
    intro w hw
    simp only [paddedWords, List.mem_append, List.mem_singleton] at hw
    rcases hw with (hw | rfl) | hw
    · simp only [List.mem_replicate] at hw
      rw [hw.2]
      exact hpow
    · exact hps p List.mem_cons_self
    · exact gapWords_mem a b n L hpow ps p.2 (fun q hq => hps q (List.mem_cons_of_mem _ hq)) w hw

private theorem filter_b_gapWords {A : Type*} [DecidableEq A] {a b : A} (hab : a ≠ b)
    (n L : ℕ) (qs : List (ℕ × ℕ)) (prevJ : ℕ) :
    (gapWords a b n L prevJ qs).filter (fun w => decide (b ∈ w)) =
      qs.map (fun q => bayonetWord a b q.1 q.2) := by
  induction qs generalizing prevJ with
  | nil =>
    simp [gapWords, not_mem_replicate_of_ne hab]
  | cons q qs ih =>
    simp only [gapWords, List.filter_append, List.filter_cons, List.filter_nil,
      List.filter_replicate, not_mem_replicate_of_ne hab, decide_false, Bool.false_eq_true,
      ↓reduceIte, List.nil_append, mem_bayonetWord, decide_true, List.map_cons, ih q.2]
    rfl

private theorem filter_b_paddedWords {A : Type*} [DecidableEq A] {a b : A} (hab : a ≠ b)
    (n L : ℕ) (ps : List (ℕ × ℕ)) :
    (paddedWords a b n L ps).filter (fun w => decide (b ∈ w)) =
      ps.map (fun p => bayonetWord a b p.1 p.2) := by
  cases ps with
  | nil => simp [paddedWords]
  | cons p ps =>
    simp only [paddedWords, List.filter_append, List.filter_cons, List.filter_nil,
      List.filter_replicate, not_mem_replicate_of_ne hab, decide_false, Bool.false_eq_true,
      ↓reduceIte, List.nil_append, mem_bayonetWord, decide_true, List.map_cons,
      filter_b_gapWords hab]
    rfl

private theorem bayonet_tuple_eq_of_residue_eq {A : Type*} [DecidableEq A]
    {C : Set (List A)} (hC : IsCode C) {a b : A} (hab : a ≠ b)
    {n M : ℕ} (hn : 0 < n) (hpow : List.replicate n a ∈ C)
    {u v : List (ℕ × ℕ)} (hlen : u.length = v.length)
    (huC : ∀ p ∈ u, bayonetWord a b p.1 p.2 ∈ C)
    (hvC : ∀ q ∈ v, bayonetWord a b q.1 q.2 ∈ C)
    (huM : ∀ p ∈ u, p.1 < M ∧ p.2 < M)
    (hvM : ∀ q ∈ v, q.1 < M ∧ q.2 < M)
    (hfirst : ∀ hne : 0 < u.length, (u[0]'hne).1 % n = (v[0]'(by omega)).1 % n)
    (hmid : ∀ k (hk : k + 1 < u.length),
      ((u[k]'(by omega)).2 + (u[k + 1]'hk).1) % n =
        ((v[k]'(by omega)).2 + (v[k + 1]'(by omega)).1) % n)
    (hlast : ∀ hne : 0 < u.length,
      (u[u.length - 1]'(by omega)).2 % n = (v[v.length - 1]'(by omega)).2 % n) :
    u = v := by
  let L := 2 * M
  have hML : 2 * M ≤ L * n := Nat.le_mul_of_pos_right L hn
  have hflat : (paddedWords a b n L u).flatten = (paddedWords a b n L v).flatten := by
    rw [paddedWords_flatten a b hn hML u huM, paddedWords_flatten a b hn hML v hvM]
    exact paddedChain_eq_of_residues a b n L hlen hfirst hmid hlast
  have hws_eq := hC.unique
    (paddedWords_mem a b n L hpow u huC)
    (paddedWords_mem a b n L hpow v hvC)
    hflat
  have hfilt := congrArg (List.filter (fun w => decide (b ∈ w))) hws_eq
  rw [filter_b_paddedWords hab, filter_b_paddedWords hab] at hfilt
  exact List.map_injective_iff.mpr (bayonetWord_injective hab) hfilt

private theorem list_flatten_split_at {α : Type*} (ws : List (List α))
    (hne : ∀ c ∈ ws, c ≠ []) :
    ∀ {pos : ℕ}, pos < ws.flatten.length →
      ∃ ws₁ c ws₂, ws = ws₁ ++ [c] ++ ws₂ ∧
        ws₁.flatten.length ≤ pos ∧ pos < ws₁.flatten.length + c.length := by
  induction ws with
  | nil =>
    intro pos hpos
    simp at hpos
  | cons c cs ih =>
    intro pos hpos
    by_cases hpc : pos < c.length
    · exact ⟨[], c, cs, rfl, Nat.zero_le pos, by simpa using hpc⟩
    · have hpos' : pos - c.length < cs.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at hpos
        omega
      obtain ⟨ws₁, c', ws₂, hcs, h1, h2⟩ :=
        ih (fun z hz => hne z (List.mem_cons_of_mem _ hz)) hpos'
      refine ⟨c :: ws₁, c', ws₂, by rw [hcs]; rfl, ?_, ?_⟩
      · simp only [List.flatten_cons, List.length_append]; omega
      · simp only [List.flatten_cons, List.length_append]; omega

private theorem split_at_corridor_b {A : Type*} {a b : A} (_hab : a ≠ b) {M : ℕ}
    (ws : List (List A)) (hne : ∀ c ∈ ws, c ≠ [] ∧ c.length < M)
    {L R : ℕ} (hL : M ≤ L) (hR : M ≤ R) (pre post : List A)
    (hflat : ws.flatten = pre ++ List.replicate L a ++ [b] ++ List.replicate R a ++ post) :
    ∃ ws₁ ws₂ : List (List A), ∃ i j : ℕ, i < M ∧ j < M ∧
      ws = ws₁ ++ [bayonetWord a b i j] ++ ws₂ ∧
      ws₁.flatten = pre ++ List.replicate (L - i) a ∧
      ws₂.flatten = List.replicate (R - j) a ++ post := by
  let pos := pre.length + L
  have hpos : pos < ws.flatten.length := by
    rw [hflat]
    simp [pos, List.length_append, List.length_replicate]
  obtain ⟨ws₁, c, ws₂, hws, hle, hlt⟩ :=
    list_flatten_split_at ws (fun z hz => (hne z hz).1) hpos
  have hc_mem : c ∈ ws := by rw [hws]; simp
  have hcM : c.length < M := (hne c hc_mem).2
  set i := pos - ws₁.flatten.length
  set j := c.length - 1 - i
  have hi_lt : i < c.length := by omega
  have hiM : i < M := lt_of_lt_of_le hi_lt hcM.le
  have hjM : j < M := by omega
  have hc_len : c.length = i + 1 + j := by omega
  have hws₁_len : ws₁.flatten.length = pre.length + (L - i) := by omega
  have hW : ws₁.flatten ++ c ++ ws₂.flatten =
      pre ++ List.replicate L a ++ [b] ++ List.replicate R a ++ post := by
    simpa [hws, List.flatten_append, List.append_assoc] using hflat
  have hrepL : List.replicate L a = List.replicate (L - i) a ++ List.replicate i a := by
    rw [← List.replicate_add, Nat.sub_add_cancel (le_trans hiM.le hL)]
  have hrepR : List.replicate R a = List.replicate j a ++ List.replicate (R - j) a := by
    rw [← List.replicate_add, Nat.add_sub_of_le (le_trans hjM.le hR)]
  have hW' : ws₁.flatten ++ c ++ ws₂.flatten =
      (pre ++ List.replicate (L - i) a) ++
        (List.replicate i a ++ [b] ++ List.replicate j a) ++
        (List.replicate (R - j) a ++ post) := by
    rw [hW, hrepL, hrepR]
    simp only [List.append_assoc]
  have h1 : ws₁.flatten = pre ++ List.replicate (L - i) a ∧
      c ++ ws₂.flatten = (List.replicate i a ++ [b] ++ List.replicate j a) ++
        (List.replicate (R - j) a ++ post) := by
    refine List.append_inj (by simpa [List.append_assoc] using hW') ?_
    simp [hws₁_len, List.length_append, List.length_replicate]
  have h2 : c = bayonetWord a b i j ∧ ws₂.flatten = List.replicate (R - j) a ++ post := by
    refine List.append_inj h1.2 ?_
    simp [bayonetWord, List.length_append, List.length_replicate, hc_len]
    omega
  refine ⟨ws₁, ws₂, i, j, hiM, hjM, ?_, h1.1, h2.2⟩
  rw [hws, h2.1]

private theorem pure_power_list_eq {A : Type*} {C : Set (List A)} (hC : IsCode C)
    {a : A} {n : ℕ} (huniq : ∀ m : ℕ, 1 ≤ m → List.replicate m a ∈ C → m = n)
    {ws : List (List A)} (hws : ∀ c ∈ ws, c ∈ C) {K : ℕ}
    (hflat : ws.flatten = List.replicate K a) :
    n ∣ K := by
  have hlen_eq : ∀ c ∈ ws, c.length = n := by
    intro c hc
    have hrep : c = List.replicate c.length a := by
      refine List.eq_replicate_iff.mpr ⟨rfl, fun x hx => ?_⟩
      have hxflat : x ∈ ws.flatten := List.mem_flatten.mpr ⟨c, hc, hx⟩
      rw [hflat] at hxflat
      exact (List.mem_replicate.mp hxflat).2
    have hpos : 1 ≤ c.length := List.length_pos_iff.mpr (hC.ne_nil (hws c hc))
    exact huniq c.length hpos (by rw [← hrep]; exact hws c hc)
  have hK : K = (ws.map List.length).sum := by
    have := congrArg List.length hflat
    simpa [List.length_flatten, List.length_replicate] using this.symm
  have hsum_aux : ∀ xs : List (List A), (∀ c ∈ xs, c.length = n) →
      (xs.map List.length).sum = xs.length * n := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rw [hxs c List.mem_cons_self, ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz)),
        Nat.add_comm]
  exact ⟨ws.length, by rw [hK, hsum_aux ws hlen_eq, Nat.mul_comm]⟩

private def corridorTail {A : Type*} (M : ℕ) (a b : A) : List ℕ → List A
  | [] => List.replicate (2 * M) a
  | x :: xs => List.replicate (2 * M + x) a ++ [b] ++ corridorTail M a b xs

private def corridorWord {A : Type*} (M : ℕ) (a b : A) (gs : List ℕ) : List A :=
  List.replicate (2 * M) a ++ [b] ++ corridorTail M a b gs

private theorem extract_bayonets_from_corridor {A : Type*} {C : Set (List A)} (hC : IsCode C)
    {a b : A} (hab : a ≠ b) {n M : ℕ}
    (huniq : ∀ m : ℕ, 1 ≤ m → List.replicate m a ∈ C → m = n)
    (hM : ∀ c ∈ C, c.length < M) :
    ∀ (gs : List ℕ) (L : ℕ) (ws : List (List A)) (post : List A),
      M ≤ L → (∀ c ∈ ws, c ∈ C) →
      ws.flatten = List.replicate L a ++ [b] ++ corridorTail M a b gs ++ post →
      ∃ tup : List (ℕ × ℕ), ∃ hlen : tup.length = gs.length + 1,
        (∀ p ∈ tup, bayonetWord a b p.1 p.2 ∈ C) ∧
        ((tup[0]'(by omega)).1 % n = L % n) ∧
        (∀ k (hk : k + 1 < tup.length),
          ((tup[k]'(by omega)).2 + (tup[k + 1]'hk).1) % n = (2 * M + gs[k]'(by omega)) % n) := by
  intro gs
  induction gs with
  | nil =>
    intro L ws post hL hws hflat
    have hne : ∀ c ∈ ws, c ≠ [] ∧ c.length < M := fun c hc => ⟨hC.ne_nil (hws c hc), hM c (hws c hc)⟩
    have hflat' : ws.flatten = [] ++ List.replicate L a ++ [b] ++ List.replicate (2 * M) a ++ post := by
      simpa [corridorTail, List.append_assoc] using hflat
    obtain ⟨ws₁, _, i, j, _, _, hws_eq, h1, _⟩ :=
      split_at_corridor_b hab ws hne hL (by omega : M ≤ 2 * M) [] post hflat'
    have hmem : bayonetWord a b i j ∈ C := hws _ (by rw [hws_eq]; simp)
    have hws₁C : ∀ c ∈ ws₁, c ∈ C := fun c hc => hws c (by rw [hws_eq]; simp [hc])
    have hdvd : n ∣ L - i := pure_power_list_eq hC huniq hws₁C (by simpa using h1)
    have himod : i % n = L % n := by
      rcases hdvd with ⟨q, hq⟩
      have hiL : i ≤ L := by omega
      have hL_eq : L = i + n * q := by omega
      rw [hL_eq]
      simp [Nat.add_mul_mod_self_left]
    refine ⟨[(i, j)], by simp, ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      rw [hp]
      exact hmem
    · exact himod
    · intro k hk
      simp at hk
  | cons g gs' ih =>
    intro L ws post hL hws hflat
    have hne : ∀ c ∈ ws, c ≠ [] ∧ c.length < M := fun c hc => ⟨hC.ne_nil (hws c hc), hM c (hws c hc)⟩
    have hflat' : ws.flatten =
        [] ++ List.replicate L a ++ [b] ++ List.replicate (2 * M + g) a ++
          ([b] ++ corridorTail M a b gs' ++ post) := by
      simpa [corridorTail, List.append_assoc] using hflat
    obtain ⟨ws₁, ws₂, i, j, _, hjM, hws_eq, h1, h2⟩ :=
      split_at_corridor_b hab ws hne hL (by omega : M ≤ 2 * M + g) []
        ([b] ++ corridorTail M a b gs' ++ post) hflat'
    have hmem : bayonetWord a b i j ∈ C := hws _ (by rw [hws_eq]; simp)
    have hws₁C : ∀ c ∈ ws₁, c ∈ C := fun c hc => hws c (by rw [hws_eq]; simp [hc])
    have hws₂C : ∀ c ∈ ws₂, c ∈ C := fun c hc => hws c (by rw [hws_eq]; simp [hc])
    have hdvd : n ∣ L - i := pure_power_list_eq hC huniq hws₁C (by simpa using h1)
    have himod : i % n = L % n := by
      rcases hdvd with ⟨q, hq⟩
      have hiL : i ≤ L := by omega
      have hL_eq : L = i + n * q := by omega
      rw [hL_eq]
      simp [Nat.add_mul_mod_self_left]
    have hflat₂ : ws₂.flatten =
        List.replicate (2 * M + g - j) a ++ [b] ++ corridorTail M a b gs' ++ post := by
      simpa [List.append_assoc] using h2
    obtain ⟨tup', hlen', htupC', hhead', hmid'⟩ :=
      ih (2 * M + g - j) ws₂ post (by omega) hws₂C hflat₂
    refine ⟨(i, j) :: tup', by simp [hlen'], ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hmem
      · exact htupC' p hp
    · exact himod
    · intro k hk
      cases k with
      | zero =>
        have hsum : j + (tup'[0]'(by omega)).1 ≡ 2 * M + g [MOD n] := by
          have : (2 * M + g) = j + (2 * M + g - j) := by omega
          conv_rhs => rw [this]
          exact Nat.ModEq.add_left j (show (tup'[0]'(by omega)).1 ≡ 2 * M + g - j [MOD n] from hhead')
        simpa [Nat.ModEq] using hsum
      | succ k =>
        exact hmid' k (by simpa using hk)

private theorem pow_succ_ge_lin_mul (a t : ℕ) :
    (a + t + 1) * a ^ t ≤ (a + 1) ^ (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      (a + (t + 1) + 1) * a ^ (t + 1)
          = ((a + t + 2) * a) * a ^ t := by ring
      _ ≤ ((a + 1) * (a + t + 1)) * a ^ t := by
          apply Nat.mul_le_mul_right
          nlinarith
      _ = (a + 1) * ((a + t + 1) * a ^ t) := by ring
      _ ≤ (a + 1) * (a + 1) ^ (t + 1) := Nat.mul_le_mul_left (a + 1) ih
      _ = (a + 1) ^ (t + 2) := (pow_succ' (a + 1) (t + 1)).symm

private theorem nat_pow_squeeze {n s : ℕ} (hn : 0 < n)
    (hupper : ∀ t : ℕ, 1 ≤ t → s ^ t ≤ n ^ (t + 1))
    (hlower : ∀ t : ℕ, 1 ≤ t → n ^ (t - 1) ≤ s ^ t) :
    s = n := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hs0 : s = 0
    · have := hlower 1 (le_refl 1)
      simp [hs0] at this
    · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
      set t := n * s
      have h1 : n ^ t ≤ s ^ (t + 1) := hlower (t + 1) (by omega)
      have h2 : n ^ (t + 1) ≤ n * s ^ (t + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left n h1
      have h3 : (s + 1) ^ (t + 1) ≤ n ^ (t + 1) := Nat.pow_le_pow_left hlt (t + 1)
      have h4 : (s + t + 1) * s ^ t ≤ (s + 1) ^ (t + 1) := pow_succ_ge_lin_mul s t
      have h5 : (s + t + 1) * s ^ t ≤ t * s ^ t := by
        calc
          (s + t + 1) * s ^ t ≤ (s + 1) ^ (t + 1) := h4
          _ ≤ n ^ (t + 1) := h3
          _ ≤ n * s ^ (t + 1) := h2
          _ = t * s ^ t := by simp only [t, pow_succ']; ring
      have hpow_pos : 0 < s ^ t := pow_pos hs_pos t
      have hle : s + t + 1 ≤ t := Nat.le_of_mul_le_mul_right h5 hpow_pos
      omega
  · set t := n * n
    have h1 : s ^ (t + 1) ≤ n ^ (t + 2) := hupper (t + 1) (by omega)
    have h2 : (n + 1) ^ (t + 1) ≤ s ^ (t + 1) := Nat.pow_le_pow_left hgt (t + 1)
    have h3 : (n + t + 1) * n ^ t ≤ (n + 1) ^ (t + 1) := pow_succ_ge_lin_mul n t
    have h4 : (n + t + 1) * n ^ t ≤ t * n ^ t := by
      calc
        (n + t + 1) * n ^ t ≤ (n + 1) ^ (t + 1) := h3
        _ ≤ s ^ (t + 1) := h2
        _ ≤ n ^ (t + 2) := h1
        _ = t * n ^ t := by simp only [t, pow_succ']; ring
    have hpow_pos : 0 < n ^ t := pow_pos hn t
    have hle : n + t + 1 ≤ t := Nat.le_of_mul_le_mul_right h4 hpow_pos
    omega

/-- **Lemma 1 (`l:necessary`)**: Every finite maximal code `C` over a finite alphabet `A`
containing two distinct letters `a ≠ b` contains a unique pure power `a^n` (`n > 0`),
and its bayonet words `{a^i b a^j ∈ C}` have exact cardinality `n`, distinct residue
pairs `(i % n, j % n)`, and their residue table `T` is a complete bayonet code (`Bayonet.IsCBC n T`). -/
theorem lemma_1_necessary
    {A : Type*} [Fintype A] {C : Set (List A)} (hC : IsMaximalCode C) (hCfin : C.Finite)
    {a b : A} (hab : a ≠ b) :
    ∃ n : ℕ, 0 < n ∧
      List.replicate n a ∈ C ∧
      (∀ m : ℕ, 1 ≤ m → List.replicate m a ∈ C → m = n) ∧
      ∃ T : List Bayonet.Cell,
        Bayonet.IsCBC n T ∧
        (∀ i j : ℕ, bayonetWord a b i j ∈ C → (i % n, j % n) ∈ T) ∧
        (∀ p ∈ T, ∃! ij : ℕ × ℕ, bayonetWord a b ij.1 ij.2 ∈ C ∧ ij.1 % n = p.1 ∧ ij.2 % n = p.2) := by
  classical
  have : Nonempty A := ⟨a⟩
  obtain ⟨n, ⟨hn_pos, hn_mem⟩, hn_uniq⟩ := exists_unique_pure_power hC hCfin a
  have hn : 0 < n := hn_pos
  have hn_uniq' : ∀ m : ℕ, 1 ≤ m → List.replicate m a ∈ C → m = n :=
    fun m hm1 hm2 => hn_uniq m ⟨hm1, hm2⟩
  let M : ℕ := hCfin.toFinset.sup List.length + 1
  have hM : ∀ c ∈ C, c.length < M := by
    intro c hc
    have hmem : c ∈ hCfin.toFinset := hCfin.mem_toFinset.mpr hc
    have hle : c.length ≤ hCfin.toFinset.sup List.length := Finset.le_sup (f := List.length) hmem
    omega
  let S : Finset (ℕ × ℕ) :=
    (Finset.range M ×ˢ Finset.range M).filter (fun ij => bayonetWord a b ij.1 ij.2 ∈ hCfin.toFinset)
  have hS_iff : ∀ ij : ℕ × ℕ, ij ∈ S ↔ bayonetWord a b ij.1 ij.2 ∈ C := by
    intro ij
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Set.Finite.mem_toFinset]
    constructor
    · exact fun h => h.2
    · intro hmem
      have hlen := hM _ hmem
      simp only [length_bayonetWord] at hlen
      exact ⟨⟨by omega, by omega⟩, hmem⟩
  have hS_M : ∀ ij ∈ S, ij.1 < M ∧ ij.2 < M := by
    intro ij hij
    have hlen := hM _ ((hS_iff ij).mp hij)
    simp only [length_bayonetWord] at hlen
    exact ⟨by omega, by omega⟩
  have hres_inj_list : ∀ {u v : List (ℕ × ℕ)} (hlen : u.length = v.length),
      (∀ p ∈ u, p ∈ S) → (∀ q ∈ v, q ∈ S) →
      (∀ hne : 0 < u.length, (u[0]'hne).1 % n = (v[0]'(by omega)).1 % n) →
      (∀ k (hk : k + 1 < u.length),
        ((u[k]'(by omega)).2 + (u[k + 1]'hk).1) % n =
          ((v[k]'(by omega)).2 + (v[k + 1]'(by omega)).1) % n) →
      (∀ hne : 0 < u.length,
        (u[u.length - 1]'(by omega)).2 % n = (v[v.length - 1]'(by omega)).2 % n) →
      u = v := by
    intro u v hlen huS hvS hfirst hmid hlast
    exact bayonet_tuple_eq_of_residue_eq hC.isCode hab hn hn_mem hlen
      (fun p hp => (hS_iff p).mp (huS p hp))
      (fun q hq => (hS_iff q).mp (hvS q hq))
      (fun p hp => hS_M p (huS p hp))
      (fun q hq => hS_M q (hvS q hq))
      hfirst hmid hlast
  have hres_inj_pair : ∀ {p q : ℕ × ℕ}, p ∈ S → q ∈ S →
      p.1 % n = q.1 % n → p.2 % n = q.2 % n → p = q := by
    intro p q hp hq h1 h2
    have heq := hres_inj_list (u := [p]) (v := [q]) rfl
      (by simpa using hp) (by simpa using hq)
      (fun _ => h1) (fun k hk => by simp at hk) (fun _ => h2)
    simpa using heq
  have hupper : ∀ t : ℕ, 1 ≤ t → S.card ^ t ≤ n ^ (t + 1) := by
    intro t ht
    let f : (Fin t → S) → (Fin (t + 1) → Fin n) := fun u k =>
      if hk0 : k.1 = 0 then ⟨(u ⟨0, ht⟩).1.1 % n, Nat.mod_lt _ hn⟩
      else if hkt : k.1 = t then ⟨(u ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩).1.2 % n, Nat.mod_lt _ hn⟩
      else ⟨((u ⟨k.1 - 1, by omega⟩).1.2 + (u ⟨k.1, by omega⟩).1.1) % n, Nat.mod_lt _ hn⟩
    have hf_inj : Function.Injective f := by
      intro u v huv
      let lu : List (ℕ × ℕ) := List.ofFn (fun k => (u k).1)
      let lv : List (ℕ × ℕ) := List.ofFn (fun k => (v k).1)
      have hlu_len : lu.length = t := List.length_ofFn
      have hlv_len : lv.length = t := List.length_ofFn
      have hlu_lv : lu = lv := by
        apply hres_inj_list (by rw [hlu_len, hlv_len])
        · intro p hp
          rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩
          exact (u k).2
        · intro q hq
          rcases List.mem_ofFn.mp hq with ⟨k, rfl⟩
          exact (v k).2
        · intro _
          have hk := congrArg Fin.val (congrFun huv ⟨0, Nat.zero_lt_succ t⟩)
          simpa [f, lu, lv] using hk
        · intro k hk
          have hk_lt : k + 1 < t := by simpa [hlu_len] using hk
          have hk_eq := congrArg Fin.val (congrFun huv ⟨k + 1, by omega⟩)
          have hne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
          have hnet : k + 1 ≠ t := by omega
          simpa [f, lu, lv, hne0, hnet] using hk_eq
        · intro _
          have hk_eq := congrArg Fin.val (congrFun huv ⟨t, Nat.lt_succ_self t⟩)
          have hne0 : t ≠ 0 := by omega
          simpa [f, lu, lv, hne0, hlu_len, hlv_len] using hk_eq
      funext k
      have hk_eq := congrArg (fun l : List (ℕ × ℕ) => l[k.1]?) hlu_lv
      simp only [lu, lv, List.getElem?_ofFn, k.isLt, ↓reduceDIte, Option.some.injEq] at hk_eq
      exact Subtype.ext hk_eq
    have hcard := Fintype.card_le_of_injective f hf_inj
    simpa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using hcard
  have hlower : ∀ t : ℕ, 1 ≤ t → n ^ (t - 1) ≤ S.card ^ t := by
    intro t ht
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    let decodeGap : (Fin (m + 1) → S) → (Fin m → Fin n) := fun tup k =>
      ⟨((tup k.castSucc).1.2 + (tup k.succ).1.1 + (n - (2 * M) % n)) % n, Nat.mod_lt _ hn⟩
    have hsurj : Function.Surjective decodeGap := by
      intro g
      have hextract : ∃ tup : List (ℕ × ℕ), ∃ hlen : tup.length = m + 1,
          (∀ p ∈ tup, p ∈ S) ∧
          (∀ k (hk : k + 1 < tup.length),
            ((tup[k]'(by omega)).2 + (tup[k + 1]'hk).1) % n =
              (2 * M + (g ⟨k, by omega⟩).1) % n) := by
        by_cases hm : m = 0
        · subst hm
          let gs : List ℕ := List.ofFn (fun k => (g k).1)
          let w := corridorWord M a b gs
          obtain ⟨wM, hwM, pre, post, hfac⟩ := IsMaximalCode.factor_complete hC w
          obtain ⟨ws, hwsC, hwsflat⟩ := hwM
          have hne : ∀ c ∈ ws, c ≠ [] ∧ c.length < M :=
            fun c hc => ⟨hC.isCode.ne_nil (hwsC c hc), hM c (hwsC c hc)⟩
          have hws_eq_pre : ws.flatten = pre ++ corridorWord M a b gs ++ post := by
            rw [hwsflat, ← hfac, List.append_assoc]
          have hgs_nil : gs = [] := by simp [gs]
          have hflat0 : ws.flatten =
              pre ++ List.replicate (2 * M) a ++ [b] ++ List.replicate (2 * M) a ++ post := by
            simpa [corridorWord, corridorTail, hgs_nil, List.append_assoc] using hws_eq_pre
          obtain ⟨ws₁, ws₂, i, j, _, _, hws_split, _, _⟩ :=
            split_at_corridor_b hab ws hne (by omega : M ≤ 2 * M) (by omega : M ≤ 2 * M) pre post hflat0
          have hmem : bayonetWord a b i j ∈ C := hwsC _ (by rw [hws_split]; simp)
          refine ⟨[(i, j)], by simp, ?_, ?_⟩
          · intro p hp
            simp only [List.mem_singleton] at hp
            rw [hp]
            exact (hS_iff (i, j)).mpr hmem
          · intro k hk
            simp at hk
        · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          let gs : List ℕ := List.ofFn (fun k => (g k).1)
          let w := corridorWord M a b gs
          obtain ⟨wM, hwM, pre, post, hfac⟩ := IsMaximalCode.factor_complete hC w
          obtain ⟨ws, hwsC, hwsflat⟩ := hwM
          have hne : ∀ c ∈ ws, c ≠ [] ∧ c.length < M :=
            fun c hc => ⟨hC.isCode.ne_nil (hwsC c hc), hM c (hwsC c hc)⟩
          have hws_eq_pre : ws.flatten = pre ++ corridorWord M a b gs ++ post := by
            rw [hwsflat, ← hfac, List.append_assoc]
          let g0 := (g ⟨0, by omega⟩).1
          let gs' := List.ofFn (fun k : Fin m' => (g k.succ).1)
          have hgs_eq : gs = g0 :: gs' := by
            simp [gs, g0, gs', List.ofFn_succ]
          have hflat1 : ws.flatten =
              pre ++ List.replicate (2 * M) a ++ [b] ++ List.replicate (2 * M + g0) a ++
                ([b] ++ corridorTail M a b gs' ++ post) := by
            have := hws_eq_pre
            rw [show corridorWord M a b gs =
                List.replicate (2 * M) a ++ [b] ++ List.replicate (2 * M + g0) a ++
                  ([b] ++ corridorTail M a b gs') by
              simp [corridorWord, corridorTail, hgs_eq, List.append_assoc]] at this
            simpa [List.append_assoc] using this
          obtain ⟨ws₁, ws₂, i₀, j₀, _, hj₀M, hws_split, _, h2⟩ :=
            split_at_corridor_b hab ws hne (by omega : M ≤ 2 * M) (by omega : M ≤ 2 * M + g0) pre
              ([b] ++ corridorTail M a b gs' ++ post) hflat1
          have hmem0 : bayonetWord a b i₀ j₀ ∈ C := hwsC _ (by rw [hws_split]; simp)
          have hws₂C : ∀ c ∈ ws₂, c ∈ C := fun c hc => hwsC c (by rw [hws_split]; simp [hc])
          have hflat₂ : ws₂.flatten =
              List.replicate (2 * M + g0 - j₀) a ++ [b] ++ corridorTail M a b gs' ++ post := by
            simpa [List.append_assoc] using h2
          obtain ⟨tup', hlen', htupC', hhead', hmid'⟩ :=
            extract_bayonets_from_corridor hC.isCode hab hn_uniq' hM gs' (2 * M + g0 - j₀) ws₂ post
              (by omega) hws₂C hflat₂
          have hgs'_len : gs'.length = m' := List.length_ofFn
          refine ⟨(i₀, j₀) :: tup', by simp [hlen', hgs'_len], ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact (hS_iff (i₀, j₀)).mpr hmem0
            · exact (hS_iff p).mpr (htupC' p hp)
          · intro k hk
            cases k with
            | zero =>
              have hsum : j₀ + (tup'[0]'(by omega)).1 ≡ 2 * M + g0 [MOD n] := by
                have : (2 * M + g0) = j₀ + (2 * M + g0 - j₀) := by omega
                conv_rhs => rw [this]
                exact Nat.ModEq.add_left j₀
                  (show (tup'[0]'(by omega)).1 ≡ 2 * M + g0 - j₀ [MOD n] from hhead')
              simpa [Nat.ModEq, g0] using hsum
            | succ k =>
              have hk' : k + 1 < tup'.length := by simpa using hk
              have hmk := hmid' k hk'
              have hgs_k : gs'[k]'(by omega) = (g ⟨k + 1, by omega⟩).1 := by
                simp [gs']
              simpa [hgs_k] using hmk
      obtain ⟨tup, hlen, htupS, htup_mod⟩ := hextract
      let f : Fin (m + 1) → S := fun k =>
        ⟨tup[k.1]'(by omega), htupS _ (List.getElem_mem (by omega))⟩
      refine ⟨f, ?_⟩
      ext k
      have hk_mod := htup_mod k.1 (by omega)
      have hk_fin : (⟨k.1, by omega⟩ : Fin m) = k := Fin.ext rfl
      rw [hk_fin] at hk_mod
      have hmod2M : (2 * M + (g k).1 + (n - (2 * M) % n)) % n = (g k).1 := by
        have hlt : (2 * M) % n < n := Nat.mod_lt _ hn
        have h2M : 2 * M = (2 * M / n) * n + (2 * M) % n := by
          rw [mul_comm (2 * M / n) n]
          exact (Nat.div_add_mod (2 * M) n).symm
        calc
          (2 * M + (g k).1 + (n - (2 * M) % n)) % n
              = (((2 * M / n) * n + ((2 * M) % n + (n - (2 * M) % n))) + (g k).1) % n := by
            congr 1; omega
          _ = (((2 * M / n + 1) * n) + (g k).1) % n := by
            congr 1; rw [Nat.add_sub_cancel' hlt.le]; ring
          _ = (g k).1 % n := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right]
          _ = (g k).1 := Nat.mod_eq_of_lt (g k).2
      calc
        ((f k.castSucc).1.2 + (f k.succ).1.1 + (n - (2 * M) % n)) % n
            = (((tup[k.1].2 + tup[k.1 + 1].1) % n) + (n - (2 * M) % n)) % n := by
          simp [f, Nat.add_mod]
        _ = (((2 * M + (g k).1) % n) + (n - (2 * M) % n)) % n := by rw [hk_mod]
        _ = (2 * M + (g k).1 + (n - (2 * M) % n)) % n := by simp [Nat.add_mod]
        _ = (g k).1 := hmod2M
    have hcard := Fintype.card_le_of_surjective decodeGap hsurj
    simpa [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using hcard
  have hs_eq : S.card = n := nat_pow_squeeze hn hupper hlower
  let T : List Bayonet.Cell := S.toList.map (fun p => (p.1 % n, p.2 % n))
  have hT_norm : ∀ p ∈ T, p.1 < n ∧ p.2 < n := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨ij, _, rfl⟩
    exact ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn⟩
  have hT_nodup : T.Nodup := by
    refine S.nodup_toList.map_on ?_
    intro p hp q hq heq
    have hpS : p ∈ S := S.mem_toList.mp hp
    have hqS : q ∈ S := S.mem_toList.mp hq
    exact hres_inj_pair hpS hqS (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  have hmw_nodup : (Bayonet.mixedWords n T).Nodup := Bayonet.mixed_words_nodup n T hT_nodup
  have hmw_len : (Bayonet.mixedWords n T).length = n := by
    simp [Bayonet.mixedWords, T, Finset.length_toList, hs_eq]
  have hT_iff : ∀ p : Bayonet.Cell, p ∈ T ↔ ∃ ij ∈ S, (ij.1 % n, ij.2 % n) = p := by
    intro p
    simp [T]
  let lift : Bayonet.Cell → ℕ × ℕ := fun p =>
    if h : ∃ ij ∈ S, (ij.1 % n, ij.2 % n) = p then Classical.choose h else (0, 0)
  have hlift_spec : ∀ p ∈ T, lift p ∈ S ∧ ((lift p).1 % n, (lift p).2 % n) = p := by
    intro p hp
    have hex : ∃ ij ∈ S, (ij.1 % n, ij.2 % n) = p := (hT_iff p).mp hp
    dsimp only [lift]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  have hhud : Bayonet.LiteralUD (Bayonet.dictionary n T) := by
    intro xs ys hxs hys hflat
    obtain ⟨ts, hts, rfl⟩ := Bayonet.parse_as_tokens n T xs hxs
    obtain ⟨us, hus, rfl⟩ := Bayonet.parse_as_tokens n T ys hys
    rw [← Bayonet.render_eq_flatten, ← Bayonet.render_eq_flatten] at hflat
    have hruns : gapRuns n 0 ts = gapRuns n 0 us := gapRuns_eq_of_render_eq hflat
    let ps := tokenCells ts
    let qs := tokenCells us
    have hlen_pq : ps.length = qs.length := by
      have h1 := congrArg List.length hruns
      rw [gapRuns_length_eq, gapRuns_length_eq] at h1
      change ps.length + 1 = qs.length + 1 at h1
      omega
    have hcells_eq : ps = qs := by
      by_cases hps0 : ps = []
      · have hqs0 : qs = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen_pq, hps0]; rfl)
        rw [hps0, hqs0]
      · have hqs0 : qs ≠ [] := fun h => hps0 (List.eq_nil_of_length_eq_zero (by rw [hlen_pq, h]; rfl))
        have hpsT : ∀ p ∈ ps, p ∈ T := by
          intro p hp
          have : Bayonet.Token.mixed p ∈ ts := by
            rcases List.mem_filterMap.mp hp with ⟨t, ht, hpt⟩
            cases t with
            | unary => simp at hpt
            | mixed c =>
              simp only [Option.some.injEq] at hpt
              rwa [← hpt]
          exact hts p this
        have hqsT : ∀ q ∈ qs, q ∈ T := by
          intro q hq
          have : Bayonet.Token.mixed q ∈ us := by
            rcases List.mem_filterMap.mp hq with ⟨t, ht, hqt⟩
            cases t with
            | unary => simp at hqt
            | mixed c =>
              simp only [Option.some.injEq] at hqt
              rwa [← hqt]
          exact hus q this
        obtain ⟨hp0, hpmid, hplast⟩ := gapRuns_mod_residues n T hT_norm ts 0 hts hps0
        obtain ⟨hq0, hqmid, hqlast⟩ := gapRuns_mod_residues n T hT_norm us 0 hus hqs0
        let u := ps.map lift
        let v := qs.map lift
        have hu_len : u.length = ps.length := List.length_map _
        have hv_len : v.length = qs.length := List.length_map _
        have huv_len : u.length = v.length := by rw [hu_len, hv_len, hlen_pq]
        have hu_mod : ∀ k (hk : k < ps.length),
            (u[k]'(by rw [hu_len]; exact hk)).1 % n = ps[k].1 ∧
            (u[k]'(by rw [hu_len]; exact hk)).2 % n = ps[k].2 := by
          intro k hk
          have hkT : ps[k] ∈ T := hpsT _ (List.getElem_mem hk)
          have hsp := (hlift_spec _ hkT).2
          simpa [u] using Prod.ext_iff.mp hsp
        have hv_mod : ∀ k (hk : k < qs.length),
            (v[k]'(by rw [hv_len]; exact hk)).1 % n = qs[k].1 ∧
            (v[k]'(by rw [hv_len]; exact hk)).2 % n = qs[k].2 := by
          intro k hk
          have hkT : qs[k] ∈ T := hqsT _ (List.getElem_mem hk)
          have hsp := (hlift_spec _ hkT).2
          simpa [v] using Prod.ext_iff.mp hsp
        have huv : u = v := by
          apply hres_inj_list huv_len
          · intro x hx
            rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
            exact (hlift_spec p (hpsT p hp)).1
          · intro y hy
            rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
            exact (hlift_spec q (hqsT q hq)).1
          · intro _
            have hps_pos : 0 < ps.length := List.length_pos_iff.mpr hps0
            have hqs_pos : 0 < qs.length := List.length_pos_iff.mpr hqs0
            have hr0 : (gapRuns n 0 ts)[0]'(List.length_pos_iff.mpr (gapRuns_ne_nil n 0 ts)) =
                (gapRuns n 0 us)[0]'(List.length_pos_iff.mpr (gapRuns_ne_nil n 0 us)) := by
              simp_rw [hruns]
            have h1 := (hu_mod 0 hps_pos).1
            have h2 := (hv_mod 0 hqs_pos).1
            have hps_lt : ps[0].1 < n := (hT_norm _ (hpsT _ (List.getElem_mem hps_pos))).1
            have hqs_lt : qs[0].1 < n := (hT_norm _ (hqsT _ (List.getElem_mem hqs_pos))).1
            rw [h1, h2]
            have h0eq : ps[0].1 % n = qs[0].1 % n := by
              simpa [Nat.zero_add] using hp0.symm.trans ((congrArg (· % n) hr0).trans hq0)
            simpa [Nat.mod_eq_of_lt hps_lt, Nat.mod_eq_of_lt hqs_lt] using h0eq
          · intro k hk
            have hk_ps : k + 1 < ps.length := by rw [← hu_len]; exact hk
            have hk_qs : k + 1 < qs.length := by rw [← hlen_pq]; exact hk_ps
            have hrk : (gapRuns n 0 ts)[k + 1]'(by
                  rw [gapRuns_length_eq]; exact Nat.lt_succ_of_lt hk_ps) =
                (gapRuns n 0 us)[k + 1]'(by
                  rw [gapRuns_length_eq]; exact Nat.lt_succ_of_lt hk_qs) := by
              simp_rw [hruns]
            have hmk := (hpmid k hk_ps).symm.trans ((congrArg (· % n) hrk).trans (hqmid k hk_qs))
            have hu1 := (hu_mod k (by omega)).2
            have hu2 := (hu_mod (k + 1) hk_ps).1
            have hv1 := (hv_mod k (by omega)).2
            have hv2 := (hv_mod (k + 1) hk_qs).1
            have hL : (u[k].2 + u[k + 1].1) % n = (ps[k].2 + ps[k + 1].1) % n := by
              rw [Nat.add_mod, hu1, hu2]
            have hR : (v[k].2 + v[k + 1].1) % n = (qs[k].2 + qs[k + 1].1) % n := by
              rw [Nat.add_mod, hv1, hv2]
            exact hL.trans (hmk.trans hR.symm)
          · intro _
            have hps_pos : 0 < ps.length := List.length_pos_iff.mpr hps0
            have hqs_pos : 0 < qs.length := List.length_pos_iff.mpr hqs0
            have hr_ts : ps.length < (gapRuns n 0 ts).length := by
              rw [gapRuns_length_eq]; exact Nat.lt_succ_self _
            have hr_us : qs.length < (gapRuns n 0 us).length := by
              rw [gapRuns_length_eq]; exact Nat.lt_succ_self _
            have hrl : (gapRuns n 0 ts)[ps.length]'hr_ts = (gapRuns n 0 us)[qs.length]'hr_us := by
              simp_rw [hruns, hlen_pq]
            have hleq := hplast.symm.trans ((congrArg (· % n) hrl).trans hqlast)
            have huL := (hu_mod (ps.length - 1) (Nat.sub_lt hps_pos Nat.zero_lt_one)).2
            have hvL := (hv_mod (qs.length - 1) (Nat.sub_lt hqs_pos Nat.zero_lt_one)).2
            have hps_lt : ps[ps.length - 1].2 < n :=
              (hT_norm _ (hpsT _ (List.getElem_mem (Nat.sub_lt hps_pos Nat.zero_lt_one)))).2
            have hqs_lt : qs[qs.length - 1].2 < n :=
              (hT_norm _ (hqsT _ (List.getElem_mem (Nat.sub_lt hqs_pos Nat.zero_lt_one)))).2
            have huL' : (u[u.length - 1]'(by rw [hu_len]; exact Nat.sub_lt hps_pos Nat.zero_lt_one)).2 % n =
                (ps[ps.length - 1]'(Nat.sub_lt hps_pos Nat.zero_lt_one)).2 := by
              simpa [hu_len] using huL
            have hvL' : (v[v.length - 1]'(by rw [hv_len]; exact Nat.sub_lt hqs_pos Nat.zero_lt_one)).2 % n =
                (qs[qs.length - 1]'(Nat.sub_lt hqs_pos Nat.zero_lt_one)).2 := by
              simpa [hv_len] using hvL
            rw [huL', hvL', ← Nat.mod_eq_of_lt hps_lt, ← Nat.mod_eq_of_lt hqs_lt]
            exact hleq
        have hmap_uv : u.map (fun p : ℕ × ℕ => (p.1 % n, p.2 % n)) =
            v.map (fun p : ℕ × ℕ => (p.1 % n, p.2 % n)) := congrArg _ huv
        have hmap_ps : u.map (fun p : ℕ × ℕ => (p.1 % n, p.2 % n)) = ps := by
          simp only [u, List.map_map]
          conv_rhs => rw [← List.map_id ps]
          exact List.map_congr_left fun p hp => (hlift_spec p (hpsT p hp)).2
        have hmap_qs : v.map (fun p : ℕ × ℕ => (p.1 % n, p.2 % n)) = qs := by
          simp only [v, List.map_map]
          conv_rhs => rw [← List.map_id qs]
          exact List.map_congr_left fun q hq => (hlift_spec q (hqsT q hq)).2
        rw [← hmap_ps, ← hmap_qs, hmap_uv]
    have hts_us : ts = us := eq_of_tokenMixed_eq_gapRuns_eq hn ts us 0 hcells_eq hruns
    rw [hts_us]
  refine ⟨n, hn, hn_mem, hn_uniq', T, ⟨hn, hT_norm, hmw_nodup, hmw_len, hhud⟩, ?_, ?_⟩
  · intro i j hij
    exact (hT_iff (i % n, j % n)).mpr ⟨(i, j), (hS_iff (i, j)).mpr hij, rfl⟩
  · intro p hp
    obtain ⟨ij, hijS, hij_mod⟩ := (hT_iff p).mp hp
    refine ⟨ij, ⟨(hS_iff ij).mp hijS, congrArg Prod.fst hij_mod, congrArg Prod.snd hij_mod⟩, ?_⟩
    rintro ij' ⟨hij'C, h1, h2⟩
    have hij'S : ij' ∈ S := (hS_iff ij').mpr hij'C
    exact hres_inj_pair hij'S hijS (h1.trans (congrArg Prod.fst hij_mod).symm)
      (h2.trans (congrArg Prod.snd hij_mod).symm)

open Classical in
theorem bayonet_count_le_cbc_shortLiteral
    {A : Type*} [Fintype A] [DecidableEq A] {C : Set (List A)} (hCfin : C.Finite)
    {a b : A} (hab : a ≠ b) {n : ℕ} {T : List Bayonet.Cell}
    (hT_nodup : T.Nodup)
    (hmap : ∀ i j : ℕ, bayonetWord a b i j ∈ C → (i % n, j % n) ∈ T)
    (huniq : ∀ p ∈ T, ∃! ij : ℕ × ℕ, bayonetWord a b ij.1 ij.2 ∈ C ∧ ij.1 % n = p.1 ∧ ij.2 % n = p.2)
    (k : ℕ) :
    (hCfin.toFinset.filter (fun w => ∃ i j : ℕ, w = bayonetWord a b i j ∧ i + j + 1 ≤ k)).card ≤
      (Bayonet.shortLiteral n T k).length := by
  let W := hCfin.toFinset.filter (fun w => ∃ i j : ℕ, w = bayonetWord a b i j ∧ i + j + 1 ≤ k)
  let Tfilt := T.toFinset.filter (fun p => p.1 + p.2 + 1 ≤ k)
  let φ : List A → Bayonet.Cell := fun w =>
    if h : ∃ i j : ℕ, w = bayonetWord a b i j then
      let i := Classical.choose h
      let j := Classical.choose (Classical.choose_spec h)
      (i % n, j % n)
    else (0, 0)
  have hφ_eq : ∀ i₀ j₀ : ℕ, φ (bayonetWord a b i₀ j₀) = (i₀ % n, j₀ % n) := by
    intro i₀ j₀
    have hex : ∃ i j : ℕ, bayonetWord a b i₀ j₀ = bayonetWord a b i j := ⟨i₀, j₀, rfl⟩
    dsimp only [φ]
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    have heq : (i₀, j₀) = (Classical.choose hex, Classical.choose (Classical.choose_spec hex)) :=
      bayonetWord_injective hab hspec
    exact Prod.ext
      (congrArg (· % n) (Prod.ext_iff.mp heq).1.symm)
      (congrArg (· % n) (Prod.ext_iff.mp heq).2.symm)
  have hcard1 : W.card ≤ Tfilt.card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro w hw
      dsimp only [W] at hw
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at hw
      obtain ⟨hwC, i₀, j₀, rfl, hlen⟩ := hw
      have hmemT : (i₀ % n, j₀ % n) ∈ T := hmap i₀ j₀ hwC
      have hle : i₀ % n + j₀ % n + 1 ≤ k := by
        have h1 : i₀ % n ≤ i₀ := Nat.mod_le i₀ n
        have h2 : j₀ % n ≤ j₀ := Nat.mod_le j₀ n
        omega
      rw [hφ_eq]
      simp only [Tfilt, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset]
      exact ⟨hmemT, hle⟩
    · intro w₁ hw₁ w₂ hw₂ hφ
      dsimp only [W] at hw₁ hw₂
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at hw₁ hw₂
      obtain ⟨hw₁C, i₁, j₁, rfl, _⟩ := hw₁
      obtain ⟨hw₂C, i₂, j₂, rfl, _⟩ := hw₂
      rw [hφ_eq, hφ_eq] at hφ
      have hp : (i₁ % n, j₁ % n) ∈ T := hmap i₁ j₁ hw₁C
      have hij : (i₁, j₁) = (i₂, j₂) := by
        have hu := huniq (i₁ % n, j₁ % n) hp
        exact hu.unique ⟨hw₁C, rfl, rfl⟩
          ⟨hw₂C, (Prod.ext_iff.mp hφ).1.symm, (Prod.ext_iff.mp hφ).2.symm⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hij
      rfl
  have hcard2 : Tfilt.card = (T.filter (fun p => p.1 + p.2 + 1 ≤ k)).length := by
    have hnodup_filt : (T.filter (fun p => p.1 + p.2 + 1 ≤ k)).Nodup :=
      hT_nodup.filter _
    rw [← List.toFinset_card_of_nodup hnodup_filt]
    congr 1
    ext p
    simp [Tfilt]
  calc
    W.card ≤ Tfilt.card := hcard1
    _ = (T.filter (fun p => p.1 + p.2 + 1 ≤ k)).length := hcard2
    _ ≤ cbcTriangleCount n T k := filter_length_le_cbcTriangleCount n T k
    _ = (Bayonet.shortLiteral n T k).length := rfl

end Lemma1Necessary

end ShorAndStrongTriangle
