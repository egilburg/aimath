module

public import BifixTransformations.Basics
public import BifixTransformations.SingleMove

@[expose] public section

set_option autoImplicit false

/-!
# Concrete examples and counterexamples

Formalizes all concrete examples and counterexamples from *Generating bifix codes in
recurrent languages*:
* §1 ("Why the star matters"): Fibonacci factor language, `B = {aa, ab, ba}`, `w = a`,
  single modified move yielding `{a, bab, baab}`, while the unstarred move omits `baab`;
* §5 ("Overlapping cuts in a periodic example"): `(0001)^ℤ`,
  `X = {00, 010001, 100010}`, `w = 00`, marks at offsets 2 and 3 inside `010001`,
  predecessor `B = {0100, 000, 001, 100010}`, `M_{00}(B) = X`, and `01001 ∉ F`;
* §6.3 ("Two failures of the printed proposition"):
  1. `F = {0,1}^*`, `B = {00,01,10,11}`, `w = 0` yielding the infinite code
     `{0, 11} ∪ {1 0^m 1 : m ≥ 1}`;
  2. `F = Fac((001)^ℤ)`, `B = {001, 0100, 10}`, `w = 0` yielding the finite maximal
     bifix code `{0, 1001}` whose degree drops from `3` to `2`.
-/

namespace BifixTransformations

/-! ### Periodic factor languages -/

lemma replicate_flatten_append {A : Type*} (p : List A) (m n : ℕ) :
    (List.replicate (m + n) p).flatten =
      (List.replicate m p).flatten ++ (List.replicate n p).flatten := by
  rw [List.replicate_add, List.flatten_append]

lemma replicate_flatten_length {A : Type*} (p : List A) (k : ℕ) :
    (List.replicate k p).flatten.length = k * p.length := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

lemma replicate_flatten_prefix {A : Type*} (p : List A) {m n : ℕ} (h : m ≤ n) :
    (List.replicate m p).flatten <+: (List.replicate n p).flatten := by
  refine ⟨(List.replicate (n - m) p).flatten, ?_⟩
  rw [← replicate_flatten_append, Nat.add_sub_of_le h]

lemma isRecurrentFactorial_periodicLang {A : Type*} {p : List A} (_hp : p ≠ []) :
    IsRecurrentFactorial (periodicLang p) := by
  refine ⟨⟨[], 0, by simp⟩, ?_, ?_⟩
  · rintro u v ⟨k, hk⟩ huv
    exact ⟨k, huv.trans hk⟩
  · rintro u v ⟨k₁, s₁, t₁, h₁⟩ ⟨k₂, s₂, t₂, h₂⟩
    refine ⟨t₁ ++ s₂, k₁ + k₂, s₁, t₂, ?_⟩
    rw [replicate_flatten_append, ← h₁, ← h₂]
    simp [List.append_assoc]

lemma hasLetter_periodicLang {A : Type*} {p : List A} (hp : p ≠ []) :
    HasLetter (periodicLang p) := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a rest => exact ⟨a, 1, [], rest, by simp⟩

lemma replicate_flatten_getElem {A : Type*} (p : List A) (hp : 0 < p.length)
    (k i : ℕ) (hi : i < (List.replicate k p).flatten.length) :
    (List.replicate k p).flatten[i]'hi = p[i % p.length]'(Nat.mod_lt i hp) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    have hsucc : (List.replicate (k + 1) p).flatten = p ++ (List.replicate k p).flatten := by
      simp [List.replicate_succ]
    simp only [hsucc] at hi ⊢
    by_cases hlt : i < p.length
    · rw [List.getElem_append_left hlt]
      congr 1; exact (Nat.mod_eq_of_lt hlt).symm
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      rw [ih (i - p.length) (by rw [List.length_append] at hi; omega)]
      congr 1
      have : i = (i - p.length) + p.length := by omega
      conv_rhs => rw [this, Nat.add_mod_right]

lemma mem_periodicLang_iff_bounded {A : Type*} {p u : List A} (hp : p ≠ []) :
    u ∈ periodicLang p ↔ u <:+: (List.replicate (u.length + 1) p).flatten := by
  have hppos : 0 < p.length := List.length_pos_iff.mpr hp
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨i, j, hij, hj, hslice⟩ := isInfix_iff_exists_slice.mp hk
    have hlen : j - i = u.length := by
      have := congrArg List.length hslice; rw [slice_length _ hj] at this; exact this
    let r := i % p.length
    have hbound : r + u.length ≤ (List.replicate (u.length + 1) p).flatten.length := by
      rw [replicate_flatten_length]
      have hrm : r < p.length := Nat.mod_lt i hppos
      exact Nat.le_of_lt (calc r + u.length < p.length + u.length := Nat.add_lt_add_right hrm _
        _ ≤ p.length + u.length * p.length := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hppos) _
        _ = (u.length + 1) * p.length := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm])
    refine isInfix_iff_exists_slice.mpr ⟨r, r + u.length, Nat.le_add_right _ _, hbound, ?_⟩
    conv_rhs => rw [← hslice]
    apply List.ext_getElem
    · rw [slice_length _ hbound, slice_length _ hj]
      have : (slice (List.replicate k p).flatten i j).length = j - i := slice_length _ hj
      omega
    · intro idx h1 h2
      rw [slice_getElem _ h1, slice_getElem _ h2,
        replicate_flatten_getElem p hppos _ _ _,
        replicate_flatten_getElem p hppos _ _ _]
      congr 1
      show (i % p.length + idx) % p.length = (i + idx) % p.length
      rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_refl _), ← Nat.add_mod]
  · intro h; exact ⟨u.length + 1, h⟩

lemma periodic_word_has_len_in {A : Type*} {p : List A} (hp : p ≠ []) (n : ℕ) :
    ∀ u ∈ periodicLang p, u.length = n →
      ∃ r : ℕ, r < p.length ∧
        u = slice (List.replicate (n + 1) p).flatten r (r + n) := by
  intro u hu hun
  have hppos : 0 < p.length := List.length_pos_iff.mpr hp
  have hinf := (mem_periodicLang_iff_bounded hp).mp hu
  obtain ⟨i, j, hij, hj, hslice⟩ := isInfix_iff_exists_slice.mp hinf
  have hlen : j - i = n := by
    have := congrArg List.length hslice; rw [slice_length _ hj] at this; omega
  let r := i % p.length
  have hr : r < p.length := Nat.mod_lt i hppos
  have hbound : r + n ≤ (List.replicate (n + 1) p).flatten.length := by
    rw [replicate_flatten_length]
    exact le_trans (Nat.add_le_add_right (Nat.le_of_lt hr) _)
      (by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hppos) _)
  refine ⟨r, hr, ?_⟩
  rw [← hslice]
  apply List.ext_getElem
  · rw [slice_length _ hj, slice_length _ hbound]; omega
  · intro idx h1 h2
    rw [slice_getElem _ h1, slice_getElem _ h2,
      replicate_flatten_getElem p hppos _ _ _,
      replicate_flatten_getElem p hppos _ _ _]
    congr 1
    show (i + idx) % p.length = (i % p.length + idx) % p.length
    rw [Nat.mod_add_mod]

/-! ### Fibonacci word and factor language (§1) -/

lemma fibWord_succ_succ (n : ℕ) :
    fibWord (n + 2) = fibWord (n + 1) ++ fibWord n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fibWord (n + 2)).flatMap fibMorph =
      (fibWord (n + 1)).flatMap fibMorph ++ (fibWord n).flatMap fibMorph
    rw [ih, List.flatMap_append]

lemma fibWord_prefix_succ (n : ℕ) : fibWord n <+: fibWord (n + 1) := by
  induction n with
  | zero => exact ⟨[1], rfl⟩
  | succ n ih =>
    rw [fibWord_succ_succ]
    exact ⟨fibWord n, rfl⟩

lemma fibWord_prefix_of_le {m n : ℕ} (h : m ≤ n) : fibWord m <+: fibWord n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (fibWord_prefix_succ _)

lemma fibWord_length_pos (n : ℕ) : 0 < (fibWord n).length := by
  have h1 := (fibWord_prefix_of_le (Nat.zero_le n)).length_le
  have h0 : (fibWord 0).length = 1 := rfl
  omega

lemma fibWord_length_ge (n : ℕ) : n + 1 ≤ (fibWord n).length := by
  induction n with
  | zero => simp [fibWord]
  | succ n ih =>
    cases n with
    | zero => simp [fibWord, fibMorph]
    | succ m =>
      rw [fibWord_succ_succ, List.length_append]
      have h1 := ih
      have h2 := fibWord_length_pos m
      omega

lemma fibWord_isInfix_of_le {m n : ℕ} (h : m ≤ n) : fibWord m <:+: fibWord n :=
  (fibWord_prefix_of_le h).isInfix

lemma isRecurrentFactorial_fibLang : IsRecurrentFactorial fibLang := by
  refine ⟨⟨[], 0, by simp⟩, ?_, ?_⟩
  · rintro u v ⟨n, hn⟩ huv
    exact ⟨n, huv.trans hn⟩
  · rintro u v ⟨m, hm⟩ ⟨n, hn⟩
    let k := max m n
    have huk : u <:+: fibWord k := hm.trans (fibWord_isInfix_of_le (le_max_left m n))
    have hvk : v <:+: fibWord k := hn.trans (fibWord_isInfix_of_le (le_max_right m n))
    obtain ⟨s₁, t₁, h₁⟩ := huk
    obtain ⟨s₂, t₂, h₂⟩ := hvk
    obtain ⟨r, hr⟩ := fibWord_prefix_succ k
    have hbig : fibWord (k + 2) = fibWord k ++ r ++ fibWord k := by
      rw [fibWord_succ_succ, ← hr, List.append_assoc]
    refine ⟨t₁ ++ r ++ s₂, k + 2, s₁, t₂, ?_⟩
    calc s₁ ++ (u ++ (t₁ ++ r ++ s₂) ++ v) ++ t₂
        = (s₁ ++ u ++ t₁) ++ r ++ (s₂ ++ v ++ t₂) := by simp [List.append_assoc]
      _ = fibWord k ++ r ++ fibWord k := by rw [h₁, h₂]
      _ = fibWord (k + 2) := hbig.symm

lemma hasLetter_fibLang : HasLetter fibLang :=
  ⟨0, 0, List.infix_refl [0]⟩

lemma fibMorph_no_11_general :
    ∀ w : List (Fin 2), ¬ ([1, 1] <:+: w.flatMap fibMorph) := by
  intro w
  induction w with
  | nil => simp [List.IsInfix]
  | cons a rest ih =>
    rintro ⟨p, s, hps⟩
    cases a with
    | mk v hv =>
      match v, hv with
      | 0, _ =>
        change p ++ [1, 1] ++ s = [0, 1] ++ rest.flatMap fibMorph at hps
        cases p with
        | nil => simp at hps
        | cons x xs =>
          cases xs with
          | nil =>
            simp at hps
            obtain ⟨_, hrest'⟩ := hps
            cases rest with
            | nil => simp at hrest'
            | cons b bs =>
              rcases b with ⟨v₂, hv₂⟩
              match v₂, hv₂ with
              | 0, _ => simp [fibMorph] at hrest'
              | 1, _ => simp [fibMorph] at hrest'
          | cons y ys =>
            simp at hps
            exact ih ⟨ys, s, by rw [← hps.2.2]; simp [List.append_assoc]⟩
      | 1, _ =>
        change p ++ [1, 1] ++ s = [0] ++ rest.flatMap fibMorph at hps
        cases p with
        | nil => simp at hps
        | cons x xs =>
          simp at hps
          exact ih ⟨xs, s, by rw [← hps.2]; simp [List.append_assoc]⟩

lemma fibLang_no_11 : [1, 1] ∉ fibLang := by
  rintro ⟨n, hn⟩
  cases n with
  | zero =>
    obtain ⟨p, s, hps⟩ := hn
    have := congrArg List.length hps
    simp [fibWord] at this; omega
  | succ n =>
    exact fibMorph_no_11_general (fibWord n) hn

lemma fibMorph_no_000_of_no_11 :
    ∀ w : List (Fin 2), ¬ ([1, 1] <:+: w) → ¬ ([0, 0, 0] <:+: w.flatMap fibMorph) := by
  intro w hno11
  induction w with
  | nil => simp [List.IsInfix]
  | cons a rest ih =>
    rintro ⟨p, s, hps⟩
    have hno11' : ¬ ([1, 1] <:+: rest) := fun h => hno11 (h.trans ⟨[a], [], by simp⟩)
    cases a with
    | mk v hv =>
      match v, hv with
      | 0, _ =>
        change p ++ [0, 0, 0] ++ s = [0, 1] ++ rest.flatMap fibMorph at hps
        cases p with
        | nil => simp at hps
        | cons x xs =>
          cases xs with
          | nil => simp at hps
          | cons y ys =>
            simp at hps
            exact ih hno11' ⟨ys, s, by rw [← hps.2.2]; simp [List.append_assoc]⟩
      | 1, _ =>
        change p ++ [0, 0, 0] ++ s = [0] ++ rest.flatMap fibMorph at hps
        cases p with
        | nil =>
          simp at hps
          cases rest with
          | nil => simp at hps
          | cons b bs =>
            rcases b with ⟨v₂, hv₂⟩
            match v₂, hv₂ with
            | 0, _ => simp [fibMorph] at hps
            | 1, _ => exact hno11 ⟨[], bs, by simp⟩
        | cons x xs =>
          simp at hps
          exact ih hno11' ⟨xs, s, by rw [← hps.2]; simp [List.append_assoc]⟩

lemma fibLang_no_000 : [0, 0, 0] ∉ fibLang := by
  rintro ⟨n, hn⟩
  cases n with
  | zero =>
    obtain ⟨p, s, hps⟩ := hn
    have := congrArg List.length hps
    simp [fibWord] at this; omega
  | succ n =>
    exact fibMorph_no_000_of_no_11 (fibWord n) (fun h => fibLang_no_11 ⟨n, h⟩) hn

lemma fibLang_len2_mem (u : List (Fin 2)) (hu : u ∈ fibLang) (hlen : u.length = 2) :
    u = [0, 0] ∨ u = [0, 1] ∨ u = [1, 0] := by
  match u, hlen with
  | [a, b], _ =>
    match a, b with
    | 0, 0 => exact Or.inl rfl
    | 0, 1 => exact Or.inr (Or.inl rfl)
    | 1, 0 => exact Or.inr (Or.inr rfl)
    | 1, 1 => exact absurd hu fibLang_no_11

lemma fibLang_mem_00 : [0, 0] ∈ fibLang := ⟨3, [0, 1], [1], by decide⟩
lemma fibLang_mem_01 : [0, 1] ∈ fibLang := ⟨1, [], [], by decide⟩
lemma fibLang_mem_10 : [1, 0] ∈ fibLang := ⟨2, [0], [], by decide⟩
lemma fibLang_mem_101 : [1, 0, 1] ∈ fibLang := ⟨4, [0, 1, 0, 0], [0], by decide⟩
lemma fibLang_mem_1001 : [1, 0, 0, 1] ∈ fibLang := ⟨3, [0], [], by decide⟩

/-! ### Helper to compute `parseCount` on finite binary codes -/

lemma parseCount_eq_card_filter {A : Type*} [DecidableEq A] (L : List (List A))
    (hX : IsPrefixCode {x | x ∈ L}) (v : List A) :
    parseCount {x | x ∈ L} v =
      ((Finset.range (v.length + 1)).filter
        (fun k => L.all (fun x => !isSuffixB x (v.take k)))).card := by
  rw [parseCount_eq_prefixNoCodeSuffix hX v]
  have heq : prefixNoCodeSuffix {x | x ∈ L} v =
      (((Finset.range (v.length + 1)).filter
        (fun k => L.all (fun x => !isSuffixB x (v.take k))) : Finset ℕ) : Set ℕ) := by
    ext k
    simp only [prefixNoCodeSuffix, isSuffixB, Set.mem_ofPred_eq, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_range, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    constructor
    · rintro ⟨hk, h⟩; exact ⟨by omega, h⟩
    · rintro ⟨hk, h⟩; exact ⟨by omega, h⟩
  rw [heq, Set.ncard_coe_finset]

lemma parseCount_eq_parseCountC {A : Type*} [DecidableEq A] (L : List (List A))
    (hX : IsPrefixCode {x | x ∈ L}) (v : List A) :
    parseCount {x | x ∈ L} v = parseCountC L v := by
  rw [parseCount_eq_card_filter L hX v, parseCountC]
  have hnodup : (List.range (v.length + 1)).Nodup := List.nodup_range
  have hnd : ((List.range (v.length + 1)).filter
      (fun k => L.all (fun x => !isSuffixB x (v.take k)))).Nodup := hnodup.filter _
  have heq : ((List.range (v.length + 1)).filter
      (fun k => L.all (fun x => !isSuffixB x (v.take k)))).toFinset =
      (Finset.range (v.length + 1)).filter
        (fun k => L.all (fun x => !isSuffixB x (v.take k))) := by
    ext k; simp
  rw [← heq, List.toFinset_card_of_nodup hnd]

/-! ### Example 1: Fibonacci (§1, "Why the star matters") -/

theorem fib_example_proved :
    let B : Set (List (Fin 2)) := {[0, 0], [0, 1], [1, 0]}
    let T : Set (List (Fin 2)) := {[0], [1, 0, 1], [1, 0, 0, 1]}
    let w : List (Fin 2) := [0]
    IsRecurrentFactorial fibLang ∧
    B.Finite ∧ IsMaximalBifixIn fibLang B ∧ HasDegree fibLang B 2 ∧
    IsProperInternal B w ∧
    leftQ1 B w = {[1]} ∧ rightQ1 B w = {[1]} ∧ rightQ0 B w = {[0]} ∧
    modifiedMove fibLang B w = T ∧
    unstarredMove fibLang B w = {[0], [1, 0, 1]} ∧
    T.Finite ∧ IsMaximalBifixIn fibLang T ∧ HasDegree fibLang T 2 ∧
    (∀ (B' : Set (List (Fin 2))) (w' : List (Fin 2)),
      B'.Finite → IsMaximalBifixIn fibLang B' → HasDegree fibLang B' 2 →
      IsProperInternal B' w' → leftQ0 B' w' = ∅ →
      modifiedMove fibLang B' w' ≠ T) ∧
    (∀ ws : List (List (Fin 2)), ¬ ValidZeroG0Chain fibLang 2 ws B T) := by
  intro B T w
  have hF := isRecurrentFactorial_fibLang
  have hBfin : B.Finite := (Set.finite_singleton _).insert _ |>.insert _
  have hBsub : B ⊆ fibLang := by
    rintro x (rfl | rfl | rfl)
    · exact fibLang_mem_00
    · exact fibLang_mem_01
    · exact fibLang_mem_10
  have hB_bifix : IsBifixCode B := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro x (rfl | rfl | rfl) <;> decide
    · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) h <;> first | rfl | (exfalso; revert h; decide)
    · rintro x (rfl | rfl | rfl) <;> decide
    · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) h <;> first | rfl | (exfalso; revert h; decide)
  have hBcov : HasCoverageAt fibLang B 2 := by
    intro v hvF hvL
    rcases fibLang_len2_mem v hvF hvL with rfl | rfl | rfl
    · exact ⟨⟨[0, 0], by simp [B], List.prefix_refl _⟩, ⟨[0, 0], by simp [B], List.suffix_refl _⟩⟩
    · exact ⟨⟨[0, 1], by simp [B], List.prefix_refl _⟩, ⟨[0, 1], by simp [B], List.suffix_refl _⟩⟩
    · exact ⟨⟨[1, 0], by simp [B], List.prefix_refl _⟩, ⟨[1, 0], by simp [B], List.suffix_refl _⟩⟩
  have hBmax : IsMaximalBifixIn fibLang B := maximal_of_hasCoverage hF ⟨hBsub, hB_bifix⟩ hBcov
  have hBdeg : HasDegree fibLang B 2 := by
    constructor
    · intro v hvF
      exact parseCount_le_of_prefix_coverage hF hB_bifix (fun u hu hL => (hBcov u hu hL).1) hvF
    · refine ⟨[0, 0], fibLang_mem_00, ?_⟩
      have heqB : B = {x | x ∈ ([[0, 0], [0, 1], [1, 0]] : List (List (Fin 2)))} := by
        ext x; simp [B]
      rw [heqB, parseCount_eq_parseCountC _ (by rw [← heqB]; exact hB_bifix.1)]
      decide
  have hw : IsProperInternal B w :=
    ⟨by decide, ⟨[0, 1], by simp [B], by decide, by decide⟩,
      ⟨[1, 0], by simp [B], by decide, by decide⟩⟩
  have hG : leftQ B w = {[0], [1]} := by
    ext g
    simp only [leftQ, B, w, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | h)
      · left; cases g with | nil => simp at h | cons a r => cases r with | nil => simpa using h | cons _ _ => simp at h
      · exfalso; cases g with | nil => simp at h | cons a r => cases r with | nil => simp at h | cons _ _ => simp at h
      · right; cases g with | nil => simp at h | cons a r => cases r with | nil => simpa using h | cons _ _ => simp at h
    · rintro (rfl | rfl) <;> simp
  have hD : rightQ B w = {[0], [1]} := by
    ext u
    simp only [rightQ, B, w, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | h)
      · left; simpa using h
      · right; simpa using h
      · exfalso; simp at h
    · rintro (rfl | rfl) <;> simp
  have hG0 : leftQ0 B w = {[0]} := by
    ext g
    simp only [leftQ0, Set.mem_ofPred_eq, hD, Set.mem_insert_iff, Set.mem_singleton_iff, w]
    constructor
    · rintro ⟨_, rfl | rfl, heq⟩
      · cases g with | nil => simp at heq | cons a r => cases r with | nil => simpa using heq | cons _ _ => simp at heq
      · exfalso; cases g with | nil => simp at heq | cons a r => cases r with | nil => simp at heq | cons _ _ => simp at heq
    · rintro rfl; exact ⟨[0], Or.inl rfl, rfl⟩
  have hD0 : rightQ0 B w = {[0]} := by
    ext u
    simp only [rightQ0, Set.mem_ofPred_eq, hG, Set.mem_insert_iff, Set.mem_singleton_iff, w]
    constructor
    · rintro ⟨_, rfl | rfl, heq⟩
      · simpa using heq
      · exfalso; simp at heq
    · rintro rfl; exact ⟨[0], Or.inl rfl, rfl⟩
  have hG1 : leftQ1 B w = {[1]} := by
    ext g; simp only [leftQ1, Set.mem_sdiff, hG, hG0, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · exact absurd rfl h
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, by decide⟩
  have hD1 : rightQ1 B w = {[1]} := by
    ext u; simp only [rightQ1, Set.mem_sdiff, hD, hD0, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · exact absurd rfl h
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, by decide⟩
  have hstar_0 : ∀ m : List (Fin 2), m ∈ kleeneStar {[0]} ↔ ∃ k : ℕ, m = List.replicate k 0 := by
    intro m; constructor
    · rintro ⟨L, hL, rfl⟩
      induction L with
      | nil => exact ⟨0, rfl⟩
      | cons x xs ih =>
        have hx : x = [0] := hL x (by simp)
        obtain ⟨k, hk⟩ := ih (fun y hy => hL y (by simp [hy]))
        exact ⟨k + 1, by rw [List.flatten_cons, hx, hk, List.replicate_succ]; simp⟩
    · rintro ⟨k, rfl⟩
      exact ⟨List.replicate k [0], fun y hy => List.eq_of_mem_replicate hy, by
        induction k with
        | zero => rfl
        | succ k ih => simp [List.replicate_succ, ih]⟩
  have hadd : addedWords fibLang B w = {[1, 0, 1], [1, 0, 0, 1]} := by
    ext v
    simp only [addedWords, hG1, hD0, hD1, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, w]
    constructor
    · rintro ⟨hvF, _, rfl, m, hm, _, rfl, rfl⟩
      obtain ⟨k, rfl⟩ := (hstar_0 m).mp hm
      match k with
      | 0 => left; rfl
      | 1 => right; rfl
      | k + 2 =>
        exfalso; apply fibLang_no_000
        have hsub : ([0, 0, 0] : List (Fin 2)) <:+: [1] ++ [0] ++ List.replicate (k + 2) 0 ++ [1] :=
          ⟨[1], List.replicate k 0 ++ [1], by simp [List.replicate_succ]⟩
        exact hF.2.1 hvF hsub
    · rintro (rfl | rfl)
      · exact ⟨fibLang_mem_101, [1], rfl, [], kleeneStar_nil _, [1], rfl, rfl⟩
      · exact ⟨fibLang_mem_1001, [1], rfl, [0], (hstar_0 [0]).mpr ⟨1, rfl⟩, [1], rfl, rfl⟩
  have hrem : removedWords B w = B := by
    ext v
    simp only [removedWords, hG, hD, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, B, w]
    constructor
    · rintro (⟨_, rfl | rfl, rfl⟩ | ⟨_, rfl | rfl, rfl⟩) <;> simp
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨[0], Or.inl rfl, rfl⟩
      · exact Or.inr ⟨[1], Or.inr rfl, rfl⟩
      · exact Or.inl ⟨[1], Or.inr rfl, rfl⟩
  have hmove : modifiedMove fibLang B w = T := by
    ext v
    simp only [modifiedMove, hadd, hrem, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_insert_iff, T, B, w]
    constructor
    · rintro ⟨(hB | rfl) | hT, hnB⟩
      · exact absurd hB hnB
      · exact Or.inl rfl
      · exact Or.inr hT
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl (Or.inr rfl), by decide⟩
      · exact ⟨Or.inr (Or.inl rfl), by decide⟩
      · exact ⟨Or.inr (Or.inr rfl), by decide⟩
  have hunstar : unstarredMove fibLang B w = {[0], [1, 0, 1]} := by
    ext v
    simp only [unstarredMove, hG1, hD1, hrem, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff, B, w]
    constructor
    · rintro ⟨(hB | rfl) | ⟨_, _, rfl, _, rfl, rfl⟩, hnB⟩
      · exact absurd hB hnB
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (Or.inr rfl), by decide⟩
      · exact ⟨Or.inr ⟨fibLang_mem_101, [1], rfl, [1], rfl, rfl⟩, by decide⟩
  have hTfin : T.Finite := (Set.finite_singleton _).insert _ |>.insert _
  have hTsub : T ⊆ fibLang := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨0, List.infix_refl [0]⟩
    · exact fibLang_mem_101
    · exact fibLang_mem_1001
  have hT_bifix : IsBifixCode T := by rw [← hmove]; exact isBifixCode_modifiedMove hB_bifix hw
  -- Coverage of T at length 4 (every length-4 word of fibLang has a T-prefix and T-suffix!)
  have hTcov : HasCoverageAt fibLang T 4 := by
    intro v hvF hvL
    have hno11 : ¬ ([1, 1] <:+: v) := fun h => fibLang_no_11 (hF.2.1 hvF h)
    have hno000 : ¬ ([0, 0, 0] <:+: v) := fun h => fibLang_no_000 (hF.2.1 hvF h)
    match v, hvL with
    | [a, b, c, d], _ =>
      match a, b, c, d with
      | a, b, c, d =>
        have ha : a = 0 ∨ a = 1 := by omega
        have hb : b = 0 ∨ b = 1 := by omega
        have hc : c = 0 ∨ c = 1 := by omega
        have hd : d = 0 ∨ d = 1 := by omega
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
        (try exact absurd (by decide) hno11) <;>
        (try exact absurd (by decide) hno000) <;>
        (refine ⟨?_, ?_⟩
         · first
           | exact ⟨[0], by simp [T], by decide⟩
           | exact ⟨[1, 0, 1], by simp [T], by decide⟩
           | exact ⟨[1, 0, 0, 1], by simp [T], by decide⟩
         · first
           | exact ⟨[0], by simp [T], by decide⟩
           | exact ⟨[1, 0, 1], by simp [T], by decide⟩
           | exact ⟨[1, 0, 0, 1], by simp [T], by decide⟩)
  have hTmax : IsMaximalBifixIn fibLang T := maximal_of_hasCoverage hF ⟨hTsub, hT_bifix⟩ hTcov
  have hTdeg : HasDegree fibLang T 2 := by
    have hBT_le : ∀ v ∈ fibLang, parseCount T v ≤ 2 := by
      intro v hvF
      have heqB : B = {x | x ∈ ([[0, 0], [0, 1], [1, 0]] : List (List (Fin 2)))} := by
        ext x; simp [B]
      -- Direct from coverage + checking all length ≤ 4 words, or parseCount ≤ parseCount B ≤ 2!
      have : parseCount T v ≤ parseCount B v := by
        have hpc := parseCount_modifiedMove_add_flankless hF.2.1 hB_bifix hw hvF
        rw [hmove] at hpc
        omega
      exact le_trans this (hBdeg.1 v hvF)
    refine ⟨hBT_le, [1, 0, 0, 1], fibLang_mem_1001, ?_⟩
    have heqT : T = {x | x ∈ ([[0], [1, 0, 1], [1, 0, 0, 1]] : List (List (Fin 2)))} := by
      ext x; simp [T]
    rw [heqT, parseCount_eq_parseCountC _ (by rw [← heqT]; exact hT_bifix.1)]
    decide
  have hno_single : ∀ (B' : Set (List (Fin 2))) (w' : List (Fin 2)),
      B'.Finite → IsMaximalBifixIn fibLang B' → HasDegree fibLang B' 2 →
      IsProperInternal B' w' → leftQ0 B' w' = ∅ →
      modifiedMove fibLang B' w' ≠ T := by
    intro B' w' hB'fin hB'max hB'deg hw' hG0 heq
    have hlet_fib : HasLetter fibLang := ⟨0, ⟨0, List.infix_refl [0]⟩⟩
    have hB'bi : IsBifixCode B' := hB'max.1.2
    have hcont : ∀ x ∈ B', ∃ y ∈ T, x <:+: y := by
      have h := containment_of_validMove hF hlet_fib hB'fin hB'max hB'deg hw'
        (by rw [heq]; exact ⟨hTfin, hTmax, hTdeg⟩)
      simpa only [heq] using h
    have hw'_in_T : w' ∈ T := by
      rw [← heq]
      refine ⟨Or.inl (Or.inr rfl), ?_⟩
      rintro (⟨g, hg, hgw⟩ | ⟨u, hu, hwu⟩)
      · have hgp := List.length_pos_iff.mpr (leftQ_ne_nil hB'bi hw' hg)
        have hlen := congrArg List.length hgw; simp only [List.length_append] at hlen; omega
      · have hup := List.length_pos_iff.mpr (rightQ_ne_nil hB'bi hw' hu)
        have hlen := congrArg List.length hwu; simp only [List.length_append] at hlen; omega
    have hw'_eq : w' = [0] := by
      rcases hw'_in_T with rfl | rfl | rfl
      · rfl
      · exfalso
        obtain ⟨u, huB', hwu, hne⟩ := hw'.2.1
        obtain ⟨y, hyT, hinf⟩ := hcont u huB'
        have hlt : 3 < u.length := by
          obtain ⟨s, hs⟩ := hwu
          have hsne : s ≠ [] := by intro h; subst h; simp at hs; exact hne hs
          have hsp := List.length_pos_iff.mpr hsne
          have hlen := congrArg List.length hs; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
        have hle := hinf.length_le
        rcases hyT with rfl | rfl | rfl
        · simp at hle; omega
        · simp at hle; omega
        · obtain ⟨p, s, hps⟩ := hinf
          have hlen := congrArg List.length hps; simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hp0; subst hs0; simp at hps; subst hps
          obtain ⟨r, hr⟩ := hwu; simp at hr
      · exfalso
        obtain ⟨u, huB', hwu, hne⟩ := hw'.2.1
        obtain ⟨y, hyT, hinf⟩ := hcont u huB'
        have hlt : 4 < u.length := by
          obtain ⟨s, hs⟩ := hwu
          have hsne : s ≠ [] := by intro h; subst h; simp at hs; exact hne hs
          have hsp := List.length_pos_iff.mpr hsne
          have hlen := congrArg List.length hs; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
        have hle := hinf.length_le
        rcases hyT with rfl | rfl | rfl <;> (simp at hle; omega)
    subst hw'_eq
    have hD0_emp : rightQ0 B' [0] = ∅ := by
      ext u; simp only [rightQ0, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨g, hg, hgm⟩
      have : g ∈ leftQ0 B' [0] := ⟨u, by change [0] ++ u ∈ B'; rw [hgm]; exact hg, hgm.symm⟩
      rw [hG0] at this; exact this
    have hstar_emp : ∀ m : List (Fin 2), m ∈ kleeneStar (rightQ0 B' [0]) ↔ m = [] := by
      intro m; rw [hD0_emp]; constructor
      · rintro ⟨L, hL, rfl⟩
        cases L with
        | nil => rfl
        | cons x xs => exact absurd (hL x (by simp)) (by simp)
      · rintro rfl; exact kleeneStar_nil _
    have h00_not : ([0, 0] : List (Fin 2)) ∉ B' := by
      intro h00
      have : ([0] : List (Fin 2)) ∈ leftQ0 B' [0] := ⟨[0], h00, rfl⟩
      rw [hG0] at this; exact this
    have hfac_slice : ∀ {y u : List (Fin 2)}, u <:+: y →
        ∃ i j, i ≤ j ∧ j ≤ y.length ∧ u = slice y i j := by
      rintro y u ⟨p, s, rfl⟩
      exact ⟨p.length, p.length + u.length, Nat.le_add_right _ _,
        by simp [List.length_append], (slice_of_append p u s).symm⟩
    have hG_sub : ∀ g ∈ leftQ B' [0], g = [1] ∨ g = [1, 0] := by
      intro g hg
      have hgne : g ≠ [] := leftQ_ne_nil hB'bi hw' hg
      obtain ⟨y, hyT, hinf⟩ := hcont (g ++ [0]) hg
      obtain ⟨i, j, hij, hjy, heq_sl⟩ := hfac_slice hinf
      have hlen_g : 1 ≤ g.length := List.length_pos_iff.mpr hgne
      have hlen_sl : j - i = g.length + 1 := by
        have := congrArg List.length heq_sl; rw [slice_length _ hjy] at this; simp at this; omega
      have hmem_sl : slice y i j = [0, 0] ∨ slice y i j = [1, 0] ∨ slice y i j = [1, 0, 0] := by
        rcases hyT with rfl | rfl | rfl
        · simp at hjy; omega
        · have : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) := by
            simp only [List.length_cons, List.length_nil] at hjy; omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl (by decide))
          · exfalso
            have := congrArg List.getLast? heq_sl
            simp [show slice ([1, 0, 1] : List (Fin 2)) 0 3 = [1, 0, 1] by decide] at this
          · exfalso
            have := congrArg List.getLast? heq_sl
            simp [show slice ([1, 0, 1] : List (Fin 2)) 1 3 = [0, 1] by decide] at this
        · have hcases : i = 0 ∧ j = 2 ∨ i = 0 ∧ j = 3 ∨ i = 0 ∧ j = 4 ∨
              i = 1 ∧ j = 3 ∨ i = 1 ∧ j = 4 ∨ i = 2 ∧ j = 4 := by
            simp only [List.length_cons, List.length_nil] at hjy; omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl (by decide))
          · exact Or.inr (Or.inr (by decide))
          · exfalso; have := congrArg List.getLast? heq_sl
            simp [show slice ([1, 0, 0, 1] : List (Fin 2)) 0 4 = [1, 0, 0, 1] by decide] at this
          · exact Or.inl (by decide)
          · exfalso; have := congrArg List.getLast? heq_sl
            simp [show slice ([1, 0, 0, 1] : List (Fin 2)) 1 4 = [0, 0, 1] by decide] at this
          · exfalso; have := congrArg List.getLast? heq_sl
            simp [show slice ([1, 0, 0, 1] : List (Fin 2)) 2 4 = [0, 1] by decide] at this
      rcases hmem_sl with h | h | h
      · rw [h] at heq_sl; exact absurd (heq_sl ▸ hg) h00_not
      · rw [h] at heq_sl; exact Or.inl (List.append_cancel_right heq_sl)
      · rw [h] at heq_sl; exact Or.inr (List.append_cancel_right heq_sl)
    have hD_sub : ∀ u ∈ rightQ B' [0], u = [1] ∨ u = [0, 1] := by
      intro u hu
      have hune : u ≠ [] := rightQ_ne_nil hB'bi hw' hu
      obtain ⟨y, hyT, hinf⟩ := hcont ([0] ++ u) hu
      obtain ⟨i, j, hij, hjy, heq_sl⟩ := hfac_slice hinf
      have hlen_u : 1 ≤ u.length := List.length_pos_iff.mpr hune
      have hlen_sl : j - i = u.length + 1 := by
        have := congrArg List.length heq_sl; rw [slice_length _ hjy] at this; simp at this; omega
      have hmem_sl : slice y i j = [0, 0] ∨ slice y i j = [0, 1] ∨ slice y i j = [0, 0, 1] := by
        rcases hyT with rfl | rfl | rfl
        · simp at hjy; omega
        · have : (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) := by
            simp only [List.length_cons, List.length_nil] at hjy; omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exfalso; have := congrArg List.head? heq_sl
            simp [show slice ([1, 0, 1] : List (Fin 2)) 0 2 = [1, 0] by decide] at this
          · exfalso; have := congrArg List.head? heq_sl
            simp [show slice ([1, 0, 1] : List (Fin 2)) 0 3 = [1, 0, 1] by decide] at this
          · exact Or.inr (Or.inl (by decide))
        · have hcases : i = 0 ∧ j = 2 ∨ i = 0 ∧ j = 3 ∨ i = 0 ∧ j = 4 ∨
              i = 1 ∧ j = 3 ∨ i = 1 ∧ j = 4 ∨ i = 2 ∧ j = 4 := by
            simp only [List.length_cons, List.length_nil] at hjy; omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exfalso; have := congrArg List.head? heq_sl
            simp [show slice ([1, 0, 0, 1] : List (Fin 2)) 0 2 = [1, 0] by decide] at this
          · exfalso; have := congrArg List.head? heq_sl
            simp [show slice ([1, 0, 0, 1] : List (Fin 2)) 0 3 = [1, 0, 0] by decide] at this
          · exfalso; have := congrArg List.head? heq_sl
            simp [show slice ([1, 0, 0, 1] : List (Fin 2)) 0 4 = [1, 0, 0, 1] by decide] at this
          · exact Or.inl (by decide)
          · exact Or.inr (Or.inr (by decide))
          · exact Or.inr (Or.inl (by decide))
      rcases hmem_sl with h | h | h
      · rw [h] at heq_sl; exact absurd (heq_sl ▸ hu) h00_not
      · rw [h] at heq_sl; exact Or.inl (List.append_cancel_left heq_sl)
      · rw [h] at heq_sl; exact Or.inr (List.append_cancel_left heq_sl)
    have hadd_eq : ∀ v, v ∈ addedWords fibLang B' [0] →
        ∃ g ∈ leftQ B' [0], ∃ u ∈ rightQ B' [0], v = g ++ [0] ++ u := by
      rintro v ⟨_, g, hg1, m, hm, u, hu1, rfl⟩
      rw [(hstar_emp m).mp hm]
      exact ⟨g, hg1.1, u, hu1.1, by simp⟩
    have h101_in : ([1, 0, 1] : List (Fin 2)) ∈ modifiedMove fibLang B' [0] := by
      rw [heq]; exact Or.inr (Or.inl rfl)
    have h1001_in : ([1, 0, 0, 1] : List (Fin 2)) ∈ modifiedMove fibLang B' [0] := by
      rw [heq]; exact Or.inr (Or.inr rfl)
    by_cases h01 : ([1] : List (Fin 2)) ∈ rightQ B' [0]
    · -- Case A: [0, 1] ∈ B'
      have h101_notB : ([1, 0, 1] : List (Fin 2)) ∉ B' := fun h => by
        have := hB'bi.2.2 [0, 1] h01 [1, 0, 1] h ⟨[1], rfl⟩; cases this
      have h101_add : ([1, 0, 1] : List (Fin 2)) ∈ addedWords fibLang B' [0] := by
        rcases h101_in.1 with (hB | hw0) | ha
        · exact absurd hB h101_notB
        · cases hw0
        · exact ha
      obtain ⟨g, hg, u, hu, h101_eq⟩ := hadd_eq _ h101_add
      have hg_eq : g = [1] := by
        rcases hG_sub g hg with rfl | rfl <;> rcases hD_sub u hu with rfl | rfl <;>
          first | rfl | (exfalso; revert h101_eq; decide)
      have h1G : ([1] : List (Fin 2)) ∈ leftQ B' [0] := hg_eq ▸ hg
      have h01_notD : ([0, 1] : List (Fin 2)) ∉ rightQ B' [0] := fun h => by
        have := hB'bi.2.2 [0, 1] h01 [0, 0, 1] h ⟨[0], rfl⟩; cases this
      have h10_notG : ([1, 0] : List (Fin 2)) ∉ leftQ B' [0] := fun h => by
        have := hB'bi.1.2 [1, 0] h1G [1, 0, 0] h ⟨[0], rfl⟩; cases this
      have h1001_notB : ([1, 0, 0, 1] : List (Fin 2)) ∉ B' := fun h => by
        have := hB'bi.1.2 [1, 0] h1G [1, 0, 0, 1] h ⟨[0, 1], rfl⟩; cases this
      rcases h1001_in.1 with (hB | hw0) | ha
      · exact h1001_notB hB
      · cases hw0
      · obtain ⟨g', hg', u', hu', heq'⟩ := hadd_eq _ ha
        have hg'_eq : g' = [1] := (hG_sub g' hg').resolve_right (fun h => h10_notG (h ▸ hg'))
        have hu'_eq : u' = [1] := (hD_sub u' hu').resolve_right (fun h => h01_notD (h ▸ hu'))
        rw [hg'_eq, hu'_eq] at heq'; revert heq'; decide
    · -- Case B: [0, 1] ∉ B', so [0, 0, 1] ∈ B'
      have h101_notAdd : ([1, 0, 1] : List (Fin 2)) ∉ addedWords fibLang B' [0] := fun ha => by
        obtain ⟨g', hg', u', hu', heq'⟩ := hadd_eq _ ha
        have hu'_eq : u' = [0, 1] := (hD_sub u' hu').resolve_left (fun h => h01 (h ▸ hu'))
        rw [hu'_eq] at heq'
        rcases hG_sub g' hg' with rfl | rfl <;> revert heq' <;> decide
      have h101_B : ([1, 0, 1] : List (Fin 2)) ∈ B' := by
        rcases h101_in.1 with (hB | hw0) | ha
        · exact hB
        · cases hw0
        · exact absurd ha h101_notAdd
      have h1_notG : ([1] : List (Fin 2)) ∉ leftQ B' [0] := fun h => by
        have := hB'bi.1.2 [1, 0] h [1, 0, 1] h101_B ⟨[1], rfl⟩; cases this
      obtain ⟨vL, hvLB, h0vL, _⟩ := hw'.2.2
      obtain ⟨g₀, rfl⟩ := h0vL
      have hg₀_eq : g₀ = [1, 0] := (hG_sub g₀ hvLB).resolve_left (fun h => h1_notG (h ▸ hvLB))
      have h10G : ([1, 0] : List (Fin 2)) ∈ leftQ B' [0] := hg₀_eq ▸ hvLB
      have h1001_notB : ([1, 0, 0, 1] : List (Fin 2)) ∉ B' := fun h => by
        have := hB'bi.1.2 [1, 0, 0] h10G [1, 0, 0, 1] h ⟨[1], rfl⟩; cases this
      rcases h1001_in.1 with (hB | hw0) | ha
      · exact h1001_notB hB
      · cases hw0
      · obtain ⟨g', hg', u', hu', heq'⟩ := hadd_eq _ ha
        have hg'_eq : g' = [1, 0] := (hG_sub g' hg').resolve_left (fun h => h1_notG (h ▸ hg'))
        have hu'_eq : u' = [0, 1] := (hD_sub u' hu').resolve_left (fun h => h01 (h ▸ hu'))
        rw [hg'_eq, hu'_eq] at heq'; revert heq'; decide
  have hno_chain : ∀ ws : List (List (Fin 2)), ¬ ValidZeroG0Chain fibLang 2 ws B T := by
    have hlast : ∀ {ws : List (List (Fin 2))} {B₀ Z : Set (List (Fin 2))},
        ValidZeroG0Chain fibLang 2 ws B₀ Z → B₀ ≠ Z →
        ∃ (B' : Set (List (Fin 2))) (w' : List (Fin 2)),
          B'.Finite ∧ IsMaximalBifixIn fibLang B' ∧ HasDegree fibLang B' 2 ∧
          IsProperInternal B' w' ∧ leftQ0 B' w' = ∅ ∧ modifiedMove fibLang B' w' = Z := by
      intro ws B₀ Z hc
      induction hc with
      | nil _ _ _ => intro hne; exact absurd rfl hne
      | @cons w₀ ws₀ B₁ Y₁ Z₁ hfin hmax hdeg hw₀ hG0 hY hrest ih =>
        intro _
        by_cases hYZ : Y₁ = Z₁
        · subst hYZ; exact ⟨B₁, w₀, hfin, hmax, hdeg, hw₀, hG0, hY.symm⟩
        · exact ih hYZ
    have hBT_ne : B ≠ T := by
      intro heq
      have h0T : ([0] : List (Fin 2)) ∈ T := Or.inl rfl
      rw [← heq] at h0T
      rcases h0T with h | h | h <;> cases h
    intro ws hc
    obtain ⟨B', w', h1, h2, h3, h4, h5, h6⟩ := hlast hc hBT_ne
    exact hno_single B' w' h1 h2 h3 h4 h5 h6
  exact ⟨hF, hBfin, hBmax, hBdeg, hw, hG1, hD1, hD0, hmove, hunstar, hTfin, hTmax, hTdeg,
    hno_single, hno_chain⟩

/-! ### Counterexample 1 (§6.3): infinite output in `F = {0, 1}*` -/

theorem counterexample_1_proved :
    let F : Set (List (Fin 2)) := Set.univ
    let B : Set (List (Fin 2)) := {[0, 0], [0, 1], [1, 0], [1, 1]}
    let w : List (Fin 2) := [0]
    let Y : Set (List (Fin 2)) := {[0], [1, 1]} ∪ {v | ∃ m : ℕ, 1 ≤ m ∧ v = 1 :: List.replicate m 0 ++ [1]}
    IsRecurrentFactorial F ∧
    B.Finite ∧ IsMaximalBifixIn F B ∧ HasDegree F B 2 ∧
    IsProperInternal B w ∧
    rightQ0 B w = {[0]} ∧
    modifiedMove F B w = Y ∧
    ¬ Y.Finite := by
  intro F B w Y
  have hF : IsRecurrentFactorial F :=
    ⟨⟨[], trivial⟩, fun _ _ _ _ => trivial, fun _ _ _ _ => ⟨[], trivial⟩⟩
  have hBfin : B.Finite := ((Set.finite_singleton _).insert _).insert _ |>.insert _
  have hB_bifix : IsBifixCode B := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro x (rfl | rfl | rfl | rfl) <;> decide
    · rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) h <;> first | rfl | (exfalso; revert h; decide)
    · rintro x (rfl | rfl | rfl | rfl) <;> decide
    · rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) h <;> first | rfl | (exfalso; revert h; decide)
  have hBcov : HasCoverageAt F B 2 := by
    intro v _ hvL
    match v, hvL with
    | [a, b], _ =>
      have ha : a = 0 ∨ a = 1 := by omega
      have hb : b = 0 ∨ b = 1 := by omega
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        exact ⟨⟨_, by simp [B], List.prefix_refl _⟩, ⟨_, by simp [B], List.suffix_refl _⟩⟩
  have hBmax : IsMaximalBifixIn F B := maximal_of_hasCoverage hF ⟨fun _ _ => trivial, hB_bifix⟩ hBcov
  have hBdeg : HasDegree F B 2 := by
    refine ⟨fun v hv => parseCount_le_of_prefix_coverage hF hB_bifix (fun u hu hL => (hBcov u hu hL).1) hv,
      [0, 0], trivial, ?_⟩
    have heqB : B = {x | x ∈ ([[0, 0], [0, 1], [1, 0], [1, 1]] : List (List (Fin 2)))} := by
      ext x; simp [B]
    rw [heqB, parseCount_eq_parseCountC _ (by rw [← heqB]; exact hB_bifix.1)]
    decide
  have hw : IsProperInternal B w :=
    ⟨by decide, ⟨[0, 1], by simp [B], by decide, by decide⟩,
      ⟨[1, 0], by simp [B], by decide, by decide⟩⟩
  have hG : leftQ B w = {[0], [1]} := by
    ext g; simp only [leftQ, B, w, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | h | h)
      · left; cases g with | nil => simp at h | cons a r => cases r with | nil => simpa using h | cons _ _ => simp at h
      · exfalso; cases g with | nil => simp at h | cons a r => cases r with | nil => simp at h | cons _ _ => simp at h
      · right; cases g with | nil => simp at h | cons a r => cases r with | nil => simpa using h | cons _ _ => simp at h
      · exfalso; cases g with | nil => simp at h | cons a r => cases r with | nil => simp at h | cons _ _ => simp at h
    · rintro (rfl | rfl) <;> simp
  have hD : rightQ B w = {[0], [1]} := by
    ext u; simp only [rightQ, B, w, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | h | h)
      · left; simpa using h
      · right; simpa using h
      · exfalso; simp at h
      · exfalso; simp at h
    · rintro (rfl | rfl) <;> simp
  have hG0 : leftQ0 B w = {[0]} := by
    ext g; simp only [leftQ0, Set.mem_ofPred_eq, hD, Set.mem_insert_iff, Set.mem_singleton_iff, w]
    constructor
    · rintro ⟨_, rfl | rfl, heq⟩
      · cases g with | nil => simp at heq | cons a r => cases r with | nil => simpa using heq | cons _ _ => simp at heq
      · exfalso; cases g with | nil => simp at heq | cons a r => cases r with | nil => simp at heq | cons _ _ => simp at heq
    · rintro rfl; exact ⟨[0], Or.inl rfl, rfl⟩
  have hD0 : rightQ0 B w = {[0]} := by
    ext u; simp only [rightQ0, Set.mem_ofPred_eq, hG, Set.mem_insert_iff, Set.mem_singleton_iff, w]
    constructor
    · rintro ⟨_, rfl | rfl, heq⟩
      · simpa using heq
      · exfalso; simp at heq
    · rintro rfl; exact ⟨[0], Or.inl rfl, rfl⟩
  have hG1 : leftQ1 B w = {[1]} := by
    ext g; simp only [leftQ1, Set.mem_sdiff, hG, hG0, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h⟩; exact absurd rfl h; rfl
    · rintro rfl; exact ⟨Or.inr rfl, by decide⟩
  have hD1 : rightQ1 B w = {[1]} := by
    ext u; simp only [rightQ1, Set.mem_sdiff, hD, hD0, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h⟩; exact absurd rfl h; rfl
    · rintro rfl; exact ⟨Or.inr rfl, by decide⟩
  have hstar_0 : ∀ m : List (Fin 2), m ∈ kleeneStar {[0]} ↔ ∃ k : ℕ, m = List.replicate k 0 := by
    intro m; constructor
    · rintro ⟨L, hL, rfl⟩
      induction L with
      | nil => exact ⟨0, rfl⟩
      | cons x xs ih =>
        have hx : x = [0] := hL x (by simp)
        obtain ⟨k, hk⟩ := ih (fun y hy => hL y (by simp [hy]))
        exact ⟨k + 1, by rw [List.flatten_cons, hx, hk, List.replicate_succ]; simp⟩
    · rintro ⟨k, rfl⟩
      exact ⟨List.replicate k [0], fun y hy => List.eq_of_mem_replicate hy, by
        induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]⟩
  have hmove : modifiedMove F B w = Y := by
    ext v
    simp only [modifiedMove, addedWords, removedWords, hG, hD, hG1, hD0, hD1, F, B, w, Y,
      Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨(hB | rfl) | ⟨_, g, hg, m, hm, u, hu, hveq⟩, hnr⟩
      · rcases hB with rfl | rfl | rfl | rfl
        · exact absurd (Or.inl ⟨[0], Or.inl rfl, rfl⟩) hnr
        · exact absurd (Or.inr ⟨[1], Or.inr rfl, rfl⟩) hnr
        · exact absurd (Or.inl ⟨[1], Or.inr rfl, rfl⟩) hnr
        · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl rfl)
      · rw [hg, hu] at hveq; subst hveq
        obtain ⟨k, rfl⟩ := (hstar_0 m).mp hm
        exact Or.inr ⟨k + 1, Nat.succ_pos k, by simp [List.replicate_succ]⟩
    · rintro ((rfl | rfl) | ⟨m, hm, rfl⟩)
      · exact ⟨Or.inl (Or.inr rfl), by rintro (⟨_, rfl | rfl, h⟩ | ⟨_, rfl | rfl, h⟩) <;> revert h <;> decide⟩
      · exact ⟨Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))),
          by rintro (⟨_, rfl | rfl, h⟩ | ⟨_, rfl | rfl, h⟩) <;> revert h <;> decide⟩
      · refine ⟨Or.inr ⟨trivial, [1], rfl, List.replicate (m - 1) 0, (hstar_0 _).mpr ⟨m - 1, rfl⟩, [1], rfl, ?_⟩, ?_⟩
        · cases m with | zero => omega | succ k => simp [List.replicate_succ]
        · rintro (⟨g, rfl | rfl, h⟩ | ⟨u, rfl | rfl, h⟩)
          · cases m with | zero => omega | succ k => simp [List.replicate_succ] at h
          · cases m with
            | zero => omega
            | succ k =>
              have h2 : (([1] : List (Fin 2)) ++ [0]).getLast? = some 0 := rfl
              have h3 : ((1 : Fin 2) :: List.replicate (k + 1) 0 ++ [1]).getLast? = some 1 := by
                rw [List.getLast?_append_of_ne_nil _ (by decide)]; rfl
              have := congrArg List.getLast? h
              rw [h3, h2] at this; cases this
          · cases m with | zero => omega | succ k => simp [List.replicate_succ] at h
          · cases m with | zero => omega | succ k => have := congrArg List.head? h; simp [List.replicate_succ] at this
  have hinf : ¬ Y.Finite := by
    intro hYfin
    let f : ℕ → List (Fin 2) := fun m => 1 :: List.replicate (m + 1) 0 ++ [1]
    have hfinj : Function.Injective f := by
      intro m₁ m₂ heq
      have := congrArg List.length heq
      simp [f] at this; exact this
    have hfmem : Set.range f ⊆ Y := by
      rintro _ ⟨m, rfl⟩
      exact Or.inr ⟨m + 1, Nat.succ_pos m, rfl⟩
    exact Set.infinite_range_of_injective hfinj (hYfin.subset hfmem)
  exact ⟨hF, hBfin, hBmax, hBdeg, hw, hD0, hmove, hinf⟩

/-! ### Helper for periodic language coverage and degree -/

lemma periodic_word_exists_in_range {A : Type*} {p : List A} (hp : p ≠ []) (n : ℕ)
    (u : List A) (hu : u ∈ periodicLang p) (hlen : u.length = n) :
    u ∈ (List.range p.length).map (fun r => slice (List.replicate (n + 1) p).flatten r (r + n)) := by
  obtain ⟨r, hr, rfl⟩ := periodic_word_has_len_in hp n u hu hlen
  exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩

lemma periodic_hasCoverage_of_list {A : Type*} [DecidableEq A] {p : List A} (hp : p ≠ [])
    (X : List (List A)) (L : ℕ)
    (hcheck : ((List.range p.length).map
      (fun r => slice (List.replicate (L + 1) p).flatten r (r + L))).all
      (fun v => X.any (fun x => decide (x <+: v)) && X.any (fun x => decide (x <:+ v))) = true) :
    HasCoverageAt (periodicLang p) {x | x ∈ X} L := by
  intro v hvF hvL
  have hmem := periodic_word_exists_in_range hp L v hvF hvL
  have hv := List.all_eq_true.mp hcheck v hmem
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hv
  exact hv

/-! ### Example 2: Overlapping cuts in a periodic example (§5) -/

theorem periodic_overlapping_cuts_proved :
    let p : List (Fin 2) := [0, 0, 0, 1]
    let F := periodicLang p
    let X : Set (List (Fin 2)) := {[0, 0], [0, 1, 0, 0, 0, 1], [1, 0, 0, 0, 1, 0]}
    let w : List (Fin 2) := [0, 0]
    let B : Set (List (Fin 2)) := {[0, 1, 0, 0], [0, 0, 0], [0, 0, 1], [1, 0, 0, 0, 1, 0]}
    IsRecurrentFactorial F ∧
    X.Finite ∧ IsMaximalBifixIn F X ∧ HasDegree F X 4 ∧
    IsLongestInternal X w ∧
    isInternalOffset [0, 1, 0, 0, 0, 1] w 2 ∧
    isInternalOffset [0, 1, 0, 0, 0, 1] w 3 ∧
    parseCount X [0, 1, 0, 0] = 4 ∧
    parseCount X [0, 1, 0, 0, 0] = 4 ∧
    (∀ i, isInternalOffset [1, 0, 0, 0, 1, 0] w i →
      parseCount X (List.take (i + w.length) [1, 0, 0, 0, 1, 0]) ≠ 4) ∧
    predecessorSet X 4 w = B ∧
    B.Finite ∧ IsMaximalBifixIn F B ∧ HasDegree F B 4 ∧
    IsProperInternal B w ∧
    modifiedMove F B w = X ∧
    [0, 1, 0, 0, 1] ∉ F := by
  intro p F X w B
  have hp : p ≠ [] := by decide
  have hF := isRecurrentFactorial_periodicLang hp
  let XL : List (List (Fin 2)) := [[0, 0], [0, 1, 0, 0, 0, 1], [1, 0, 0, 0, 1, 0]]
  let BL : List (List (Fin 2)) := [[0, 1, 0, 0], [0, 0, 0], [0, 0, 1], [1, 0, 0, 0, 1, 0]]
  have hXeq : X = {x | x ∈ XL} := by ext x; simp [X, XL]
  have hBeq : B = {x | x ∈ BL} := by ext x; simp [B, BL]
  have hXfin : X.Finite := ((Set.finite_singleton _).insert _).insert _
  have hBfin : B.Finite := (((Set.finite_singleton _).insert _).insert _).insert _
  have hXsub : X ⊆ F := by
    rintro x (rfl | rfl | rfl) <;>
      exact (mem_periodicLang_iff_bounded hp).mpr (by decide)
  have hBsub : B ⊆ F := by
    rintro x (rfl | rfl | rfl | rfl) <;>
      exact (mem_periodicLang_iff_bounded hp).mpr (by decide)
  have hX_bifix : IsBifixCode X := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro x (rfl | rfl | rfl) <;> decide
    · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) h <;> first | rfl | (exfalso; revert h; decide)
    · rintro x (rfl | rfl | rfl) <;> decide
    · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) h <;> first | rfl | (exfalso; revert h; decide)
  have hB_bifix : IsBifixCode B := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro x (rfl | rfl | rfl | rfl) <;> decide
    · rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) h <;> first | rfl | (exfalso; revert h; decide)
    · rintro x (rfl | rfl | rfl | rfl) <;> decide
    · rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) h <;> first | rfl | (exfalso; revert h; decide)
  have hXcov : HasCoverageAt F X 6 := by
    rw [hXeq]; exact periodic_hasCoverage_of_list hp XL 6 (by decide)
  have hBcov : HasCoverageAt F B 6 := by
    rw [hBeq]; exact periodic_hasCoverage_of_list hp BL 6 (by decide)
  have hXmax : IsMaximalBifixIn F X := maximal_of_hasCoverage hF ⟨hXsub, hX_bifix⟩ hXcov
  have hBmax : IsMaximalBifixIn F B := maximal_of_hasCoverage hF ⟨hBsub, hB_bifix⟩ hBcov
  have hX_pc : ∀ v, parseCount X v = parseCountC XL v := fun v => by
    rw [hXeq]; exact parseCount_eq_parseCountC XL (by rw [← hXeq]; exact hX_bifix.1) v
  have hB_pc : ∀ v, parseCount B v = parseCountC BL v := fun v => by
    rw [hBeq]; exact parseCount_eq_parseCountC BL (by rw [← hBeq]; exact hB_bifix.1) v
  have h4 : ∀ z : ℤ, (z % 4).toNat < p.length := fun z => by
    have := Int.emod_nonneg z (by omega : (4 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < 4)
    simp [p]; omega
  have hXdeg : HasDegree F X 4 := by
    have hα : IsBiInfFor F (fun z => p[(z % 4).toNat]'(h4 z)) := by
      intro v; constructor
      · intro hvF
        obtain ⟨r, hr, hrv⟩ := periodic_word_has_len_in hp v.length v hvF rfl
        refine ⟨r, ?_⟩
        rw [hrv]
        apply List.ext_getElem
        · rw [biSlice_length, slice_length _ (by
          rw [replicate_flatten_length]
          exact le_trans (Nat.add_le_add_right (Nat.le_of_lt hr) _)
            (by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by decide : 0 < p.length)) _))]; omega
        · intro i h1 h2
          rw [biSlice_getElem _ h1, slice_getElem _ h2,
            replicate_flatten_getElem p (by decide) _ _ _]
          congr 1
      · rintro ⟨n, hn⟩
        rw [← hn]
        refine ⟨v.length + 1, ?_⟩
        have hlen : (biSlice (fun z => p[(z % 4).toNat]'(h4 z)) n
            (n + (biSlice (fun z => p[(z % 4).toNat]'(h4 z)) n (n + v.length)).length)).length =
            v.length := by rw [biSlice_length]; simp [biSlice_length]
        let r := (n % 4).toNat
        have hrb : r + v.length ≤ (List.replicate (v.length + 1) p).flatten.length := by
          rw [replicate_flatten_length]; simp [p, r]; omega
        have hinf : biSlice (fun z => p[(z % 4).toNat]'(h4 z)) n (n + v.length) =
            slice (List.replicate (v.length + 1) p).flatten r (r + v.length) := by
          apply List.ext_getElem
          · rw [biSlice_length, slice_length _ hrb]; omega
          · intro i h1 h2
            rw [biSlice_getElem _ h1, slice_getElem _ h2,
              replicate_flatten_getElem p (by decide) _ _ _]
            congr 1; show ((n + ↑i) % 4).toNat = (r + i) % p.length; change ((n + ↑i) % 4).toNat = (r + i) % 4; omega
        rw [hinf]
        exact slice_isInfix _ (Nat.le_add_right _ _) hrb
    let α : ℤ → Fin 2 := fun z => p[(z % 4).toNat]'(h4 z)
    have hXL : ∀ x ∈ X, x.length ≤ 6 := by rintro x (rfl | rfl | rfl) <;> decide
    have hc := cellCoverage_eq_degree hX_bifix hα hXL hXcov
    have hpc6 : parseCount X (biSlice α 0 6) = 4 := by
      have : biSlice α 0 6 = [0, 0, 0, 1, 0, 0] := by simp [biSlice, α, p]
      rw [this, hX_pc]; decide
    have h0 := enclCount_add_parseCount_eq_cell hX_bifix hα hXL hXcov (by omega : (0 : ℤ) ≤ 6)
    have hz := enclCount_eq_zero_of_long (α := α) hXL (by omega : (6 : ℤ) ≤ 6 - 0)
    have hce := cellSet_ncard_eq hX_bifix hα hXL hXcov 6 0
    have hcell4 : (cellSet X α 0).ncard = 4 := by
      dsimp only [α] at hce h0 hz hpc6 ⊢; omega
    rwa [hcell4] at hc
  have hBdeg : HasDegree F B 4 := by
    let α : ℤ → Fin 2 := fun z => p[(z % 4).toNat]'(h4 z)
    have hα : IsBiInfFor F α := by
      intro v; constructor
      · intro hvF
        obtain ⟨r, hr, hrv⟩ := periodic_word_has_len_in hp v.length v hvF rfl
        refine ⟨r, ?_⟩
        rw [hrv]
        apply List.ext_getElem
        · rw [biSlice_length, slice_length _ (by
          rw [replicate_flatten_length]
          exact le_trans (Nat.add_le_add_right (Nat.le_of_lt hr) _)
            (by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by decide : 0 < p.length)) _))]; omega
        · intro i h1 h2
          rw [biSlice_getElem _ h1, slice_getElem _ h2,
            replicate_flatten_getElem p (by decide) _ _ _]
          congr 1
      · rintro ⟨n, hn⟩
        rw [← hn]
        let r := (n % 4).toNat
        have hrb : r + v.length ≤ (List.replicate (v.length + 1) p).flatten.length := by
          rw [replicate_flatten_length]; simp [p, r]; omega
        have hinf : biSlice α n (n + v.length) =
            slice (List.replicate (v.length + 1) p).flatten r (r + v.length) := by
          apply List.ext_getElem
          · rw [biSlice_length, slice_length _ hrb]; omega
          · intro i h1 h2
            rw [biSlice_getElem _ h1, slice_getElem _ h2,
              replicate_flatten_getElem p (by decide) _ _ _]
            dsimp only [α]; congr 1; change ((n + ↑i) % 4).toNat = (r + i) % 4; omega
        rw [hinf]
        exact ⟨v.length + 1, slice_isInfix _ (Nat.le_add_right _ _) hrb⟩
    have hBL : ∀ x ∈ B, x.length ≤ 6 := by rintro x (rfl | rfl | rfl | rfl) <;> decide
    have hc := cellCoverage_eq_degree hB_bifix hα hBL hBcov
    have hpc6 : parseCount B (biSlice α 0 6) = 4 := by
      have : biSlice α 0 6 = [0, 0, 0, 1, 0, 0] := by simp [biSlice, α, p]
      rw [this, hB_pc]; decide
    have h0 := enclCount_add_parseCount_eq_cell hB_bifix hα hBL hBcov (by omega : (0 : ℤ) ≤ 6)
    have hz := enclCount_eq_zero_of_long (α := α) hBL (by omega : (6 : ℤ) ≤ 6 - 0)
    have hce := cellSet_ncard_eq hB_bifix hα hBL hBcov 6 0
    have hcell4 : (cellSet B α 0).ncard = 4 := by omega
    rwa [hcell4] at hc
  have hlong_w : IsLongestInternal X w := by
    refine ⟨⟨by simp [X, w], [0, 1, 0, 0, 0, 1], by simp [X], [0, 1], [0, 1], by decide, by decide, by decide⟩, ?_⟩
    rintro u ⟨huX, x, hxX, hu_strict⟩
    rcases huX with rfl | rfl | rfl
    · exact le_rfl
    · exfalso; rcases hxX with rfl | rfl | rfl <;>
        (obtain ⟨s₁, s₂, h1, h2, h3⟩ := hu_strict; have := congrArg List.length h3;
         have := List.length_pos_iff.mpr h1; have := List.length_pos_iff.mpr h2; simp at *; omega)
    · exfalso; rcases hxX with rfl | rfl | rfl <;>
        (obtain ⟨s₁, s₂, h1, h2, h3⟩ := hu_strict; have := congrArg List.length h3;
         have := List.length_pos_iff.mpr h1; have := List.length_pos_iff.mpr h2; simp at *; omega)
  have hoff2 : isInternalOffset [0, 1, 0, 0, 0, 1] w 2 := ⟨by decide, by decide, by decide⟩
  have hoff3 : isInternalOffset [0, 1, 0, 0, 0, 1] w 3 := ⟨by decide, by decide, by decide⟩
  have hpc4a : parseCount X [0, 1, 0, 0] = 4 := by rw [hX_pc]; decide
  have hpc4b : parseCount X [0, 1, 0, 0, 0] = 4 := by rw [hX_pc]; decide
  have hno_mark : ∀ i, isInternalOffset [1, 0, 0, 0, 1, 0] w i →
      parseCount X (List.take (i + w.length) [1, 0, 0, 0, 1, 0]) ≠ 4 := by
    intro i ⟨h1, h2, h3⟩
    have : i = 1 ∨ i = 2 ∨ i = 3 := by simp [w] at h2; omega
    rcases this with rfl | rfl | rfl
    · rw [hX_pc]; decide
    · rw [hX_pc]; decide
    · exfalso; revert h3; decide
  have hpred : predecessorSet X 4 w = B := by
    ext q
    constructor
    · rintro ⟨x, hxX, hxne, s, e, hse, hex, rfl, hmid, hs, he, hno⟩
      rcases hxX with rfl | rfl | rfl
      · exact absurd rfl hxne
      · have hs_c : s = 0 ∨ s = 2 ∨ s = 3 := by
          rcases hs with hs0 | ⟨⟨h1, h2, h3⟩, _⟩
          · exact Or.inl hs0
          · have : s = 1 ∨ s = 2 ∨ s = 3 := by simp only [w, List.length_cons, List.length_nil] at h2; omega
            rcases this with rfl | rfl | rfl
            · exfalso; revert h3; decide
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
        have he_c : e = 4 ∨ e = 5 ∨ e = 6 := by
          rcases he with he6 | ⟨hwle, ⟨h1, h2, h3⟩, _⟩
          · exact Or.inr (Or.inr he6)
          · have : e - 2 = 1 ∨ e - 2 = 2 ∨ e - 2 = 3 := by simp only [w, List.length_cons, List.length_nil] at h1 h2 hwle; omega
            rcases this with h | h | h
            · have he' : e = 3 := by omega
              subst he'; exfalso; revert h3; decide
            · have he' : e = 4 := by omega
              subst he'; exact Or.inl rfl
            · have he' : e = 5 := by omega
              subst he'; exact Or.inr (Or.inl rfl)
        rcases hs_c with rfl | rfl | rfl <;> rcases he_c with rfl | rfl | rfl
        · exact Or.inl rfl
        · exfalso; exact hno 2 (by decide) (by decide) hoff2 (by rw [hX_pc]; decide)
        · exfalso; exact hno 2 (by decide) (by decide) hoff2 (by rw [hX_pc]; decide)
        · exfalso; revert hmid; decide
        · exact Or.inr (Or.inl rfl)
        · exfalso; exact hno 3 (by decide) (by decide) hoff3 (by rw [hX_pc]; decide)
        · exfalso; revert hmid; decide
        · exfalso; revert hmid; decide
        · exact Or.inr (Or.inr (Or.inl rfl))
      · have hs0 : s = 0 := by
          rcases hs with h | ⟨ho, hpc⟩
          · exact h
          · exact absurd hpc (hno_mark s ho)
        have he6 : e = 6 := by
          rcases he with h | ⟨hwle, ho, hpc⟩
          · exact h
          · rw [← Nat.sub_add_cancel hwle] at hpc
            exact absurd hpc (hno_mark (e - w.length) ho)
        subst hs0; subst he6
        exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨[0, 1, 0, 0, 0, 1], by simp [X], by decide, 0, 4, by decide, by decide, rfl,
          Or.inl rfl, Or.inl rfl, Or.inr ⟨by decide, hoff2, by rw [hX_pc]; decide⟩, ?_⟩
        intro i h1 h2 ⟨_, _, h3⟩
        have : i = 1 := by simp [w] at h2; omega
        subst this; revert h3; decide
      · refine ⟨[0, 1, 0, 0, 0, 1], by simp [X], by decide, 2, 5, by decide, by decide, rfl,
          Or.inr (Or.inr (by decide)),
          Or.inr ⟨hoff2, by rw [hX_pc]; decide⟩,
          Or.inr ⟨by decide, hoff3, by rw [hX_pc]; decide⟩, ?_⟩
        intro i h1 h2; simp [w] at h2; omega
      · refine ⟨[0, 1, 0, 0, 0, 1], by simp [X], by decide, 3, 6, by decide, by decide, rfl,
          Or.inr (Or.inl rfl),
          Or.inr ⟨hoff3, by rw [hX_pc]; decide⟩, Or.inl rfl, ?_⟩
        intro i h1 h2; simp [w] at h2; omega
      · refine ⟨[1, 0, 0, 0, 1, 0], by simp [X], by decide, 0, 6, by decide, by decide, rfl,
          Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_⟩
        intro i _ _ ho; exact hno_mark i ho
  have hproper : IsProperInternal B w :=
    ⟨by decide, ⟨[0, 0, 1], by simp [B], by decide, by decide⟩,
      ⟨[0, 1, 0, 0], by simp [B], by decide, by decide⟩⟩
  have hG : leftQ B w = {[0, 1], [0]} := by
    ext g; simp only [leftQ, B, w, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | h | h)
      · left; exact List.append_cancel_right h
      · right; exact List.append_cancel_right h
      · exfalso; have := congrArg List.getLast? h; rw [List.getLast?_append_of_ne_nil _ (by decide)] at this; simp at this
      · exfalso; have := congrArg (fun l => l.reverse[1]?) h; simp [List.reverse_append] at this
    · rintro (rfl | rfl) <;> simp
  have hD : rightQ B w = {[0], [1]} := by
    ext u; simp only [rightQ, B, w, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | h | h)
      · exfalso; have := congrArg (fun l => l[1]?) h; simp at this
      · left; exact List.append_cancel_left h
      · right; exact List.append_cancel_left h
      · exfalso; have := congrArg List.head? h; simp at this
    · rintro (rfl | rfl) <;> simp
  have hG0 : leftQ0 B w = {[0]} := by
    ext g; simp only [leftQ0, Set.mem_ofPred_eq, hD, Set.mem_insert_iff, Set.mem_singleton_iff, w]
    constructor
    · rintro ⟨_, rfl | rfl, heq⟩
      · exact List.append_cancel_right heq
      · exfalso; have := congrArg List.getLast? heq; rw [List.getLast?_append_of_ne_nil _ (by decide)] at this; simp at this
    · rintro rfl; exact ⟨[0], Or.inl rfl, rfl⟩
  have hD0 : rightQ0 B w = {[0]} := by
    ext u; simp only [rightQ0, Set.mem_ofPred_eq, hG, Set.mem_insert_iff, Set.mem_singleton_iff, w]
    constructor
    · rintro ⟨_, rfl | rfl, heq⟩
      · exfalso; have := congrArg (fun l => l[1]?) heq; simp at this
      · exact List.append_cancel_left heq
    · rintro rfl; exact ⟨[0], Or.inr rfl, rfl⟩
  have hG1 : leftQ1 B w = {[0, 1]} := by
    ext g; simp only [leftQ1, Set.mem_sdiff, hG, hG0, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h⟩; rfl; exact absurd rfl h
    · rintro rfl; exact ⟨Or.inl rfl, by decide⟩
  have hD1 : rightQ1 B w = {[1]} := by
    ext u; simp only [rightQ1, Set.mem_sdiff, hD, hD0, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h⟩; exact absurd rfl h; rfl
    · rintro rfl; exact ⟨Or.inr rfl, by decide⟩
  have hstar_0 : ∀ m : List (Fin 2), m ∈ kleeneStar {[0]} ↔ ∃ k : ℕ, m = List.replicate k 0 := by
    intro m; constructor
    · rintro ⟨L, hL, rfl⟩
      induction L with
      | nil => exact ⟨0, rfl⟩
      | cons x xs ih =>
        have hx : x = [0] := hL x (by simp)
        obtain ⟨k, hk⟩ := ih (fun y hy => hL y (by simp [hy]))
        exact ⟨k + 1, by rw [List.flatten_cons, hx, hk, List.replicate_succ]; simp⟩
    · rintro ⟨k, rfl⟩
      exact ⟨List.replicate k [0], fun y hy => List.eq_of_mem_replicate hy, by
        induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]⟩
  have hadd : addedWords F B w = {[0, 1, 0, 0, 0, 1]} := by
    ext v
    simp only [addedWords, hG1, hD0, hD1, Set.mem_ofPred_eq, Set.mem_singleton_iff, w]
    constructor
    · rintro ⟨hvF, _, rfl, m, hm, _, rfl, rfl⟩
      obtain ⟨k, rfl⟩ := (hstar_0 m).mp hm
      match k with
      | 0 =>
        exfalso
        have : [0, 1, 0, 0, 1] ∉ F := by rw [mem_periodicLang_iff_bounded hp]; decide
        exact this hvF
      | 1 => rfl
      | k + 2 =>
        exfalso
        have h0000 : ([0, 0, 0, 0] : List (Fin 2)) <:+: [0, 1] ++ [0, 0] ++ List.replicate (k + 2) 0 ++ [1] :=
          ⟨[0, 1], List.replicate k 0 ++ [1], by simp [List.replicate_succ]⟩
        have hbad : [0, 0, 0, 0] ∈ F := hF.2.1 hvF h0000
        have : [0, 0, 0, 0] ∉ F := by rw [mem_periodicLang_iff_bounded hp]; decide
        exact this hbad
    · rintro rfl
      exact ⟨(mem_periodicLang_iff_bounded hp).mpr (by decide), [0, 1], rfl,
        [0], (hstar_0 [0]).mpr ⟨1, rfl⟩, [1], rfl, rfl⟩
  have hrem : removedWords B w = {[0, 1, 0, 0], [0, 0, 0], [0, 0, 1]} := by
    ext v
    simp only [removedWords, hG, hD, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, w]
    constructor
    · rintro (⟨_, rfl | rfl, rfl⟩ | ⟨_, rfl | rfl, rfl⟩) <;> simp
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨[0, 1], Or.inl rfl, rfl⟩
      · exact Or.inl ⟨[0], Or.inr rfl, rfl⟩
      · exact Or.inr ⟨[1], Or.inr rfl, rfl⟩
  have hmove : modifiedMove F B w = X := by
    ext v
    simp only [modifiedMove, hadd, hrem, Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, B, X, w]
    constructor
    · rintro ⟨(hB | rfl) | rfl, hnr⟩
      · rcases hB with rfl | rfl | rfl | rfl
        · exact absurd (Or.inl rfl) hnr
        · exact absurd (Or.inr (Or.inl rfl)) hnr
        · exact absurd (Or.inr (Or.inr rfl)) hnr
        · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl (Or.inr rfl), by decide⟩
      · exact ⟨Or.inr rfl, by decide⟩
      · exact ⟨Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl)))), by decide⟩
  have hbad : [0, 1, 0, 0, 1] ∉ F := by rw [mem_periodicLang_iff_bounded hp]; decide
  exact ⟨hF, hXfin, hXmax, hXdeg, hlong_w, hoff2, hoff3, hpc4a, hpc4b, hno_mark,
    hpred, hBfin, hBmax, hBdeg, hproper, hmove, hbad⟩

/-! ### Counterexample 2 (§6.3): finite output losing degree in `Fac((aab)^ℤ)` -/

theorem counterexample_2_proved :
    let p : List (Fin 2) := [0, 0, 1]
    let F := periodicLang p
    let B : Set (List (Fin 2)) := {[0, 0, 1], [0, 1, 0, 0], [1, 0]}
    let w : List (Fin 2) := [0]
    let Y : Set (List (Fin 2)) := {[0], [1, 0, 0, 1]}
    IsRecurrentFactorial F ∧
    UniformlyRecurrent F ∧
    (∀ u ∈ F, ∀ v ∈ F, u.length + 2 ≤ v.length → u <:+: v) ∧
    B.Finite ∧ IsMaximalBifixIn F B ∧ HasDegree F B 3 ∧
    IsProperInternal B w ∧
    leftQ0 B w = {[0, 1, 0]} ∧
    leftQ1 B w = {[1]} ∧ rightQ1 B w = {[0, 1]} ∧ rightQ0 B w = {[1, 0, 0]} ∧
    (leftQ1 B w).Nonempty ∧ (rightQ1 B w).Nonempty ∧
    facOf (kleeneStar (leftQ0 B w)) = F ∧
    ¬ (wD0StarIn F B w).Finite ∧
    modifiedMove F B w = Y ∧
    Y.Finite ∧ IsMaximalBifixIn F Y ∧ HasDegree F Y 2 ∧
    (2 : ℕ) < 3 := by
  intro p F B w Y
  have hp : p ≠ [] := by decide
  have hF := isRecurrentFactorial_periodicLang hp
  have hUR_exact : ∀ u ∈ F, ∀ v ∈ F, u.length + 2 ≤ v.length → u <:+: v := by
    intro u hu v hv hlen
    obtain ⟨ru, hru, hru_eq⟩ := periodic_word_has_len_in hp u.length u hu rfl
    obtain ⟨rv, hrv, hrv_eq⟩ := periodic_word_has_len_in hp v.length v hv rfl
    let off := (ru + 3 - rv) % 3
    have hoff_lt : off < 3 := Nat.mod_lt _ (by omega)
    have hbound : off + u.length ≤ v.length := by omega
    have hp3 : p.length = 3 := rfl
    have hrb : rv + v.length ≤ (List.replicate (v.length + 1) p).flatten.length := by
      rw [replicate_flatten_length, hp3]; omega
    have hub : ru + u.length ≤ (List.replicate (u.length + 1) p).flatten.length := by
      rw [replicate_flatten_length, hp3]; omega
    rw [hru_eq, hrv_eq]
    have hlen_v : (slice (List.replicate (v.length + 1) p).flatten rv (rv + v.length)).length = v.length := by
      rw [slice_length _ hrb]; omega
    have hlen_u : (slice (List.replicate (u.length + 1) p).flatten ru (ru + u.length)).length = u.length := by
      rw [slice_length _ hub]; omega
    refine isInfix_iff_exists_slice.mpr ⟨off, off + u.length, Nat.le_add_right _ _,
      by rw [hlen_v]; exact hbound, ?_⟩
    rw [slice_slice _ (by omega)]
    apply List.ext_getElem
    · rw [slice_length _ (by omega), hlen_u]; omega
    · intro i h1 h2
      rw [slice_getElem _ h1, slice_getElem _ h2,
        replicate_flatten_getElem p (by decide) _ _ _,
        replicate_flatten_getElem p (by decide) _ _ _]
      congr 1; simp [p, off]; omega
  have hUR : UniformlyRecurrent F := fun u hu => ⟨u.length + 2, fun v hv hlen => hUR_exact u hu v hv hlen⟩
  let BL : List (List (Fin 2)) := [[0, 0, 1], [0, 1, 0, 0], [1, 0]]
  let YL : List (List (Fin 2)) := [[0], [1, 0, 0, 1]]
  have hBeq : B = {x | x ∈ BL} := by ext x; simp [B, BL]
  have hYeq : Y = {x | x ∈ YL} := by ext x; simp [Y, YL]
  have hBfin : B.Finite := ((Set.finite_singleton _).insert _).insert _
  have hYfin : Y.Finite := (Set.finite_singleton _).insert _
  have hBsub : B ⊆ F := by
    rintro x (rfl | rfl | rfl) <;> exact (mem_periodicLang_iff_bounded hp).mpr (by decide)
  have hYsub : Y ⊆ F := by
    rintro x (rfl | rfl) <;> exact (mem_periodicLang_iff_bounded hp).mpr (by decide)
  have hB_bifix : IsBifixCode B := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro x (rfl | rfl | rfl) <;> decide
    · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) h <;> first | rfl | (exfalso; revert h; decide)
    · rintro x (rfl | rfl | rfl) <;> decide
    · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) h <;> first | rfl | (exfalso; revert h; decide)
  have hY_bifix : IsBifixCode Y := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro x (rfl | rfl) <;> decide
    · rintro x (rfl | rfl) y (rfl | rfl) h <;> first | rfl | (exfalso; revert h; decide)
    · rintro x (rfl | rfl) <;> decide
    · rintro x (rfl | rfl) y (rfl | rfl) h <;> first | rfl | (exfalso; revert h; decide)
  have hBcov : HasCoverageAt F B 4 := by
    rw [hBeq]; exact periodic_hasCoverage_of_list hp BL 4 (by decide)
  have hYcov : HasCoverageAt F Y 4 := by
    rw [hYeq]; exact periodic_hasCoverage_of_list hp YL 4 (by decide)
  have hBmax : IsMaximalBifixIn F B := maximal_of_hasCoverage hF ⟨hBsub, hB_bifix⟩ hBcov
  have hYmax : IsMaximalBifixIn F Y := maximal_of_hasCoverage hF ⟨hYsub, hY_bifix⟩ hYcov
  have hB_pc : ∀ v, parseCount B v = parseCountC BL v := fun v => by
    rw [hBeq]; exact parseCount_eq_parseCountC BL (by rw [← hBeq]; exact hB_bifix.1) v
  have hY_pc : ∀ v, parseCount Y v = parseCountC YL v := fun v => by
    rw [hYeq]; exact parseCount_eq_parseCountC YL (by rw [← hYeq]; exact hY_bifix.1) v
  have h3 : ∀ z : ℤ, (z % 3).toNat < p.length := fun z => by
    have := Int.emod_nonneg z (by omega : (3 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < 3)
    simp [p]; omega
  let α : ℤ → Fin 2 := fun z => p[(z % 3).toNat]'(h3 z)
  have hα : IsBiInfFor F α := by
    intro v; constructor
    · intro hvF
      obtain ⟨r, hr, hrv⟩ := periodic_word_has_len_in hp v.length v hvF rfl
      refine ⟨r, ?_⟩
      rw [hrv]
      apply List.ext_getElem
      · rw [biSlice_length, slice_length _ (by
          rw [replicate_flatten_length]
          exact le_trans (Nat.add_le_add_right (Nat.le_of_lt hr) _)
            (by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by decide : 0 < p.length)) _))]; omega
      · intro i h1 h2
        rw [biSlice_getElem _ h1, slice_getElem _ h2,
          replicate_flatten_getElem p (by decide) _ _ _]
        congr 1
    · rintro ⟨n, hn⟩
      rw [← hn]
      let r := (n % 3).toNat
      have hrb : r + v.length ≤ (List.replicate (v.length + 1) p).flatten.length := by
        rw [replicate_flatten_length]; simp [p, r]; omega
      have hinf : biSlice α n (n + v.length) =
          slice (List.replicate (v.length + 1) p).flatten r (r + v.length) := by
        apply List.ext_getElem
        · rw [biSlice_length, slice_length _ hrb]; omega
        · intro i h1 h2
          rw [biSlice_getElem _ h1, slice_getElem _ h2,
            replicate_flatten_getElem p (by decide) _ _ _]
          dsimp only [α]; congr 1; change ((n + ↑i) % 3).toNat = (r + i) % 3; omega
      rw [hinf]
      exact ⟨v.length + 1, slice_isInfix _ (Nat.le_add_right _ _) hrb⟩
  have hBdeg : HasDegree F B 3 := by
    have hBL : ∀ x ∈ B, x.length ≤ 4 := by rintro x (rfl | rfl | rfl) <;> decide
    have hc := cellCoverage_eq_degree hB_bifix hα hBL hBcov
    have hpc4 : parseCount B (biSlice α 0 4) = 3 := by
      have : biSlice α 0 4 = [0, 0, 1, 0] := by simp [biSlice, α, p]
      rw [this, hB_pc]; decide
    have h0 := enclCount_add_parseCount_eq_cell hB_bifix hα hBL hBcov (by omega : (0 : ℤ) ≤ 4)
    have hz := enclCount_eq_zero_of_long (α := α) hBL (by omega : (4 : ℤ) ≤ 4 - 0)
    have hce := cellSet_ncard_eq hB_bifix hα hBL hBcov 4 0
    have hcell3 : (cellSet B α 0).ncard = 3 := by omega
    rwa [hcell3] at hc
  have hYdeg : HasDegree F Y 2 := by
    have hYL : ∀ x ∈ Y, x.length ≤ 4 := by rintro x (rfl | rfl) <;> decide
    have hc := cellCoverage_eq_degree hY_bifix hα hYL hYcov
    have hpc4 : parseCount Y (biSlice α 0 4) = 2 := by
      have : biSlice α 0 4 = [0, 0, 1, 0] := by simp [biSlice, α, p]
      rw [this, hY_pc]; decide
    have h0 := enclCount_add_parseCount_eq_cell hY_bifix hα hYL hYcov (by omega : (0 : ℤ) ≤ 4)
    have hz := enclCount_eq_zero_of_long (α := α) hYL (by omega : (4 : ℤ) ≤ 4 - 0)
    have hce := cellSet_ncard_eq hY_bifix hα hYL hYcov 4 0
    have hcell2 : (cellSet Y α 0).ncard = 2 := by omega
    rwa [hcell2] at hc
  have hw : IsProperInternal B w :=
    ⟨by decide, ⟨[0, 0, 1], by simp [B], by decide, by decide⟩,
      ⟨[1, 0], by simp [B], by decide, by decide⟩⟩
  have hG : leftQ B w = {[0, 1, 0], [1]} := by
    ext g; simp only [leftQ, B, w, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | h)
      · exfalso; have := congrArg List.getLast? h; rw [List.getLast?_append_of_ne_nil _ (by decide)] at this; simp at this
      · left; exact List.append_cancel_right h
      · right; exact List.append_cancel_right h
    · rintro (rfl | rfl) <;> simp
  have hD : rightQ B w = {[0, 1], [1, 0, 0]} := by
    ext u; simp only [rightQ, B, w, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | h)
      · left; exact List.append_cancel_left h
      · right; exact List.append_cancel_left h
      · exfalso; have := congrArg List.head? h; simp at this
    · rintro (rfl | rfl) <;> simp
  have hG0 : leftQ0 B w = {[0, 1, 0]} := by
    ext g; simp only [leftQ0, Set.mem_ofPred_eq, hD, Set.mem_insert_iff, Set.mem_singleton_iff, w]
    constructor
    · rintro ⟨_, rfl | rfl, heq⟩
      · exfalso; have := congrArg List.getLast? heq; rw [List.getLast?_append_of_ne_nil _ (by decide)] at this; simp at this
      · exact List.append_cancel_right heq
    · rintro rfl; exact ⟨[1, 0, 0], Or.inr rfl, rfl⟩
  have hD0 : rightQ0 B w = {[1, 0, 0]} := by
    ext u; simp only [rightQ0, Set.mem_ofPred_eq, hG, Set.mem_insert_iff, Set.mem_singleton_iff, w]
    constructor
    · rintro ⟨_, rfl | rfl, heq⟩
      · exact List.append_cancel_left heq
      · exfalso; have := congrArg List.head? heq; simp at this
    · rintro rfl; exact ⟨[0, 1, 0], Or.inl rfl, rfl⟩
  have hG1 : leftQ1 B w = {[1]} := by
    ext g; simp only [leftQ1, Set.mem_sdiff, hG, hG0, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h⟩; exact absurd rfl h; rfl
    · rintro rfl; exact ⟨Or.inr rfl, by decide⟩
  have hD1 : rightQ1 B w = {[0, 1]} := by
    ext u; simp only [rightQ1, Set.mem_sdiff, hD, hD0, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h⟩; rfl; exact absurd rfl h
    · rintro rfl; exact ⟨Or.inl rfl, by decide⟩
  have hstar_010 : ∀ m : List (Fin 2), m ∈ kleeneStar {[0, 1, 0]} ↔
      ∃ k : ℕ, m = (List.replicate k [0, 1, 0]).flatten := by
    intro m; constructor
    · rintro ⟨L, hL, rfl⟩
      induction L with
      | nil => exact ⟨0, rfl⟩
      | cons x xs ih =>
        have hx : x = [0, 1, 0] := hL x (by simp)
        obtain ⟨k, hk⟩ := ih (fun y hy => hL y (by simp [hy]))
        exact ⟨k + 1, by rw [List.flatten_cons, hx, hk, List.replicate_succ]; simp⟩
    · rintro ⟨k, rfl⟩
      exact ⟨List.replicate k [0, 1, 0], fun y hy => List.eq_of_mem_replicate hy, rfl⟩
  have hfac_G0 : facOf (kleeneStar (leftQ0 B w)) = F := by
    rw [hG0]
    ext u
    constructor
    · rintro ⟨v, hv, huv⟩
      obtain ⟨k, rfl⟩ := (hstar_010 v).mp hv
      have hshift : (List.replicate k ([0, 1, 0] : List (Fin 2))).flatten <:+: (List.replicate (k + 1) ([0, 0, 1] : List (Fin 2))).flatten := by
        refine ⟨[0], [0, 1], ?_⟩
        have hgo : ∀ m, ([0] : List (Fin 2)) ++ (List.replicate m [0, 1, 0]).flatten ++ [0, 1] =
            (List.replicate (m + 1) [0, 0, 1]).flatten := by
          intro m; induction m with
          | zero => rfl
          | succ m ih =>
            calc ([0] : List (Fin 2)) ++ (List.replicate (m + 1) [0, 1, 0]).flatten ++ [0, 1]
                = [0, 0, 1] ++ ([0] ++ (List.replicate m [0, 1, 0]).flatten ++ [0, 1]) := by
                  rw [List.replicate_succ, List.flatten_cons]; simp
              _ = [0, 0, 1] ++ (List.replicate (m + 1) [0, 0, 1]).flatten := by rw [ih]
              _ = (List.replicate (m + 1 + 1) [0, 0, 1]).flatten := by
                  conv_rhs => rw [List.replicate_succ, List.flatten_cons]
        exact hgo k
      exact ⟨k + 1, huv.trans hshift⟩
    · rintro ⟨k, hk⟩
      have hshift : (List.replicate k ([0, 0, 1] : List (Fin 2))).flatten <:+: (List.replicate (k + 1) ([0, 1, 0] : List (Fin 2))).flatten := by
        refine ⟨[0, 1], [0], ?_⟩
        have hgo : ∀ m, ([0, 1] : List (Fin 2)) ++ (List.replicate m [0, 0, 1]).flatten ++ [0] =
            (List.replicate (m + 1) [0, 1, 0]).flatten := by
          intro m; induction m with
          | zero => rfl
          | succ m ih =>
            calc ([0, 1] : List (Fin 2)) ++ (List.replicate (m + 1) [0, 0, 1]).flatten ++ [0]
                = [0, 1, 0] ++ ([0, 1] ++ (List.replicate m [0, 0, 1]).flatten ++ [0]) := by
                  rw [List.replicate_succ, List.flatten_cons]; simp
              _ = [0, 1, 0] ++ (List.replicate (m + 1) [0, 1, 0]).flatten := by rw [ih]
              _ = (List.replicate (m + 1 + 1) [0, 1, 0]).flatten := by
                  conv_rhs => rw [List.replicate_succ, List.flatten_cons]
        exact hgo k
      exact ⟨(List.replicate (k + 1) [0, 1, 0]).flatten, (hstar_010 _).mpr ⟨k + 1, rfl⟩,
        hk.trans hshift⟩
  have hstar_100 : ∀ m : List (Fin 2), m ∈ kleeneStar {[1, 0, 0]} ↔
      ∃ k : ℕ, m = (List.replicate k [1, 0, 0]).flatten := by
    intro m; constructor
    · rintro ⟨L, hL, rfl⟩
      induction L with
      | nil => exact ⟨0, rfl⟩
      | cons x xs ih =>
        have hx : x = [1, 0, 0] := hL x (by simp)
        obtain ⟨k, hk⟩ := ih (fun y hy => hL y (by simp [hy]))
        exact ⟨k + 1, by rw [List.flatten_cons, hx, hk, List.replicate_succ]; simp⟩
    · rintro ⟨k, rfl⟩
      exact ⟨List.replicate k [1, 0, 0], fun y hy => List.eq_of_mem_replicate hy, rfl⟩
  have hinf_star : ¬ (wD0StarIn F B w).Finite := by
    intro hfin
    let f : ℕ → List (Fin 2) := fun k => [0] ++ (List.replicate k [1, 0, 0]).flatten
    have hfinj : Function.Injective f := by
      intro k₁ k₂ heq
      have := congrArg List.length heq
      simp [f] at this; exact this
    have hsub : Set.range f ⊆ wD0StarIn F B w := by
      rintro _ ⟨k, rfl⟩
      refine ⟨⟨k + 1, [0], [1], ?_⟩, (List.replicate k [1, 0, 0]).flatten,
        by rw [hD0]; exact (hstar_100 _).mpr ⟨k, rfl⟩, rfl⟩
      clear hfin hfinj
      dsimp only [f, p]
      induction k with
      | zero => simp [List.replicate]
      | succ k ih =>
        calc ([0] : List (Fin 2)) ++ ([0] ++ (List.replicate (k + 1) [1, 0, 0]).flatten) ++ [1]
            = [0, 0, 1] ++ ([0] ++ ([0] ++ (List.replicate k [1, 0, 0]).flatten) ++ [1]) := by
              rw [List.replicate_succ, List.flatten_cons]; simp
          _ = [0, 0, 1] ++ (List.replicate (k + 1) [0, 0, 1]).flatten := by rw [ih]
          _ = (List.replicate (k + 1 + 1) [0, 0, 1]).flatten := by
              conv_rhs => rw [List.replicate_succ, List.flatten_cons]
    exact Set.infinite_range_of_injective hfinj (hfin.subset hsub)
  have hadd : addedWords F B w = {[1, 0, 0, 1]} := by
    ext v
    simp only [addedWords, hG1, hD0, hD1, Set.mem_ofPred_eq, Set.mem_singleton_iff, w]
    constructor
    · rintro ⟨hvF, _, rfl, m, hm, _, rfl, rfl⟩
      obtain ⟨k, rfl⟩ := (hstar_100 m).mp hm
      cases k with
      | zero => rfl
      | succ m =>
        exfalso
        have hbad : ([1, 0, 1] : List (Fin 2)) <:+: [1] ++ [0] ++ (List.replicate (m + 1) [1, 0, 0]).flatten ++ [0, 1] :=
          ⟨[], (List.replicate m [1, 0, 0]).flatten |> fun r => [0, 0] ++ r ++ [0, 1], by
            rw [List.replicate_succ, List.flatten_cons]; simp⟩
        have hnot : [1, 0, 1] ∉ F := by rw [mem_periodicLang_iff_bounded hp]; decide
        exact hnot (hF.2.1 hvF hbad)
    · rintro rfl
      exact ⟨(mem_periodicLang_iff_bounded hp).mpr (by decide), [1], rfl,
        [], kleeneStar_nil _, [0, 1], rfl, rfl⟩
  have hrem : removedWords B w = B := by
    ext v
    simp only [removedWords, hG, hD, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, B, w]
    constructor
    · rintro (⟨_, rfl | rfl, rfl⟩ | ⟨_, rfl | rfl, rfl⟩) <;> simp
    · rintro (rfl | rfl | rfl)
      · exact Or.inr ⟨[0, 1], Or.inl rfl, rfl⟩
      · exact Or.inl ⟨[0, 1, 0], Or.inl rfl, rfl⟩
      · exact Or.inl ⟨[1], Or.inr rfl, rfl⟩
  have hmove : modifiedMove F B w = Y := by
    ext v
    simp only [modifiedMove, hadd, hrem, Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, B, Y, w]
    constructor
    · rintro ⟨(hB | rfl) | rfl, hnr⟩
      · exact absurd hB hnr
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl (Or.inr rfl), by decide⟩
      · exact ⟨Or.inr rfl, by decide⟩
  have hG1ne : (leftQ1 B w).Nonempty := ⟨[1], by simp [hG1]⟩
  have hD1ne : (rightQ1 B w).Nonempty := ⟨[0, 1], by simp [hD1]⟩
  exact ⟨hF, hUR, hUR_exact, hBfin, hBmax, hBdeg, hw, hG0, hG1, hD1, hD0,
    hG1ne, hD1ne, hfac_G0, hinf_star, hmove, hYfin, hYmax, hYdeg, by decide⟩

end BifixTransformations
