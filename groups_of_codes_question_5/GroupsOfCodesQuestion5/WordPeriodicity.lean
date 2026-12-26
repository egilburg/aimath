module

public import GroupsOfCodesQuestion5.AutomatonBasics
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

/-!
# Word Periodicity, Equal-Length Loops, and Earliest Least Rotation

Formalizes Section 2.1 of the report:
- Commuting words share a common root; all roots of a nonempty word are powers of one
  shortest root (via the periods of its cyclic repetition).
- Non-cyclic `φ⁻¹(H_e)` yields distinct equal-length words `u, v` inducing `e` of length
  `L > M`.
- Ordering the letters used into digits `1, ..., b - 2` so `u > v` lexicographically,
  the earliest least rotation `p` of `U = u^3 v` satisfies `2L ≤ p < 4L` and admits no
  equal adjacent blocks of length `0 < h ≤ L` meeting at `p`.
-/

namespace GroupsOfCodesQuestion5

/-! ### Commuting words and primitive roots -/

theorem comm_exists_common_root {α : Type*} :
    ∀ (n : ℕ) (x y : List α), x.length + y.length = n → x ++ y = y ++ x →
      ∃ r : List α, (∃ a : ℕ, x = wordPow r a) ∧ (∃ b : ℕ, y = wordPow r b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hlen hcomm
    cases x with
    | nil => exact ⟨y, ⟨0, rfl⟩, ⟨1, (wordPow_one y).symm⟩⟩
    | cons a xs =>
      cases y with
      | nil => exact ⟨a :: xs, ⟨1, (wordPow_one _).symm⟩, ⟨0, rfl⟩⟩
      | cons b ys =>
        by_cases hle : (a :: xs).length ≤ (b :: ys).length
        · rcases List.append_eq_append_iff.mp hcomm with ⟨z, hz1, hz2⟩ | ⟨z, hz1, _⟩
          · -- b :: ys = (a :: xs) ++ z
            have hcomm' : (a :: xs) ++ z = z ++ (a :: xs) := by
              rw [hz1, List.append_assoc] at hcomm
              exact List.append_cancel_left hcomm
            have hz_len : (a :: xs).length + z.length < n := by
              have := congrArg List.length hz1
              rw [List.length_append] at this
              simp at this hlen ⊢
              omega
            rcases ih _ hz_len (a :: xs) z rfl hcomm' with ⟨r, ⟨p, hp⟩, ⟨q, hq⟩⟩
            refine ⟨r, ⟨p, hp⟩, ⟨p + q, ?_⟩⟩
            rw [hz1, hp, hq, wordPow_add]
          · -- a :: xs = (b :: ys) ++ z; with hle, z = [] so a :: xs = b :: ys
            have hz0 : z = [] := by
              have := congrArg List.length hz1
              rw [List.length_append] at this
              exact List.eq_nil_of_length_eq_zero (by omega)
            rw [hz0, List.append_nil] at hz1
            exact ⟨b :: ys, ⟨1, by rw [hz1, wordPow_one]⟩, ⟨1, (wordPow_one _).symm⟩⟩
        · have hlt : (b :: ys).length < (a :: xs).length := Nat.lt_of_not_le hle
          rcases List.append_eq_append_iff.mp hcomm.symm with ⟨z, hz1, _⟩ | ⟨z, hz1, _⟩
          · -- a :: xs = (b :: ys) ++ z
            have hcomm' : (b :: ys) ++ z = z ++ (b :: ys) := by
              rw [hz1, List.append_assoc] at hcomm
              exact (List.append_cancel_left hcomm.symm)
            have hz_len : (b :: ys).length + z.length < n := by
              have := congrArg List.length hz1
              rw [List.length_append] at this
              simp at this hlen ⊢
              omega
            rcases ih _ hz_len (b :: ys) z rfl hcomm' with ⟨r, ⟨p, hp⟩, ⟨q, hq⟩⟩
            refine ⟨r, ⟨p + q, ?_⟩, ⟨p, hp⟩⟩
            rw [hz1, hp, hq, wordPow_add]
          · have := congrArg List.length hz1
            rw [List.length_append] at this
            omega

/-- Indexing into a repetition `wordPow r k` is periodic modulo `r.length`. -/
theorem wordPow_getElem?_eq_mod {α : Type*} {r : List α} (_hr : r ≠ []) :
    ∀ (k i : ℕ), i < (wordPow r k).length → (wordPow r k)[i]? = r[i % r.length]? := by
  intro k
  induction k with
  | zero => intro i hi; simp [wordPow] at hi
  | succ k ih =>
    intro i hi
    rw [wordPow_succ]
    by_cases hilt : i < r.length
    · rw [List.getElem?_append_left hilt, Nat.mod_eq_of_lt hilt]
    · have hge : r.length ≤ i := Nat.le_of_not_lt hilt
      rw [List.getElem?_append_right hge]
      rw [wordPow_succ, List.length_append] at hi
      rw [ih (i - r.length) (by omega)]
      congr 1
      have : i = (i - r.length) + r.length := (Nat.sub_add_cancel hge).symm
      conv_rhs => rw [this]
      rw [Nat.add_mod_right]

/-- Every nonempty word `w` has a shortest root `t` such that every root of `w` is a power of `t`. -/
theorem exists_primitive_root {α : Type*} {w : List α} (hw : w ≠ []) :
    ∃ t : List α, t ≠ [] ∧
      ∀ r : List α, (∃ k : ℕ, w = wordPow r k) → ∃ m : ℕ, r = wordPow t m := by
  classical
  let f : ℕ → Option α := fun i => w[i % w.length]?
  let IsPer : ℕ → Prop := fun d => 0 < d ∧ ∀ i : ℕ, f (i + d) = f i
  have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw
  have hper_w : IsPer w.length := ⟨hwpos, fun i => by simp [f]⟩
  let p₀ := Nat.find (⟨w.length, hper_w⟩ : ∃ d, IsPer d)
  have hp₀ : IsPer p₀ := Nat.find_spec (⟨w.length, hper_w⟩ : ∃ d, IsPer d)
  have hp₀_min : ∀ d, IsPer d → p₀ ≤ d := fun d hd => Nat.find_min' _ hd
  have hper_mul : ∀ d q, IsPer d → ∀ i, f (i + q * d) = f i := by
    intro d q hd
    induction q with
    | zero => intro i; simp
    | succ q ih =>
      intro i
      have : i + (q + 1) * d = (i + q * d) + d := by ring
      rw [this, hd.2, ih]
  have hp₀_dvd : ∀ d, IsPer d → p₀ ∣ d := by
    intro d hd
    by_contra hndvd
    let rem := d % p₀
    have hrem_pos : 0 < rem := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
    have hrem_lt : rem < p₀ := Nat.mod_lt d hp₀.1
    have hrem_per : IsPer rem := by
      refine ⟨hrem_pos, fun i => ?_⟩
      have h1 : i + d = (i + rem) + (d / p₀) * p₀ := by
        have := Nat.div_add_mod d p₀
        have : p₀ * (d / p₀) = (d / p₀) * p₀ := Nat.mul_comm _ _
        omega
      have h2 := hper_mul p₀ (d / p₀) hp₀ (i + rem)
      rw [← h1, hd.2] at h2
      exact h2.symm
    exact Nat.not_lt_of_ge (hp₀_min rem hrem_per) hrem_lt
  let t := w.take p₀
  have hp₀_le : p₀ ≤ w.length := hp₀_min w.length hper_w
  have ht_len : t.length = p₀ := List.length_take_of_le hp₀_le
  have ht_ne : t ≠ [] := by
    intro h0
    have := congrArg List.length h0
    rw [ht_len] at this
    exact Nat.ne_of_gt hp₀.1 this
  refine ⟨t, ht_ne, ?_⟩
  intro r ⟨k, hwk⟩
  by_cases hr : r = []
  · subst hr
    rw [wordPow_nil] at hwk
    exact (hw hwk).elim
  have hk_pos : 0 < k := by
    cases k with
    | zero => simp [wordPow] at hwk; exact (hw hwk).elim
    | succ _ => omega
  have hrpos : 0 < r.length := List.length_pos_of_ne_nil hr
  have hr_dvd_w : r.length ∣ w.length := by
    rw [hwk, wordPow_length]
    exact dvd_mul_left r.length k
  have hr_per : IsPer r.length := by
    refine ⟨hrpos, fun i => ?_⟩
    simp only [f]
    have hrk_pos : 0 < (wordPow r k).length := by rw [← hwk]; exact hwpos
    have h1' : (i + r.length) % (wordPow r k).length < (wordPow r k).length := Nat.mod_lt _ hrk_pos
    have h2' : i % (wordPow r k).length < (wordPow r k).length := Nat.mod_lt _ hrk_pos
    have hr_dvd' : r.length ∣ (wordPow r k).length := by rw [← hwk]; exact hr_dvd_w
    conv_lhs => rw [hwk]
    conv_rhs => rw [hwk]
    rw [wordPow_getElem?_eq_mod hr k _ h1', wordPow_getElem?_eq_mod hr k _ h2']
    rw [Nat.mod_mod_of_dvd _ hr_dvd', Nat.mod_mod_of_dvd _ hr_dvd', Nat.add_mod_right]
  rcases hp₀_dvd r.length hr_per with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  apply List.ext_getElem?
  intro i
  by_cases hi : i < r.length
  · have hi_pow : i < (wordPow t m).length := by
      rw [wordPow_length, ht_len, Nat.mul_comm]; omega
    rw [wordPow_getElem?_eq_mod ht_ne m i hi_pow, ht_len]
    have hlt_w : i < w.length := by
      rw [hwk, wordPow_length]
      have : 1 * r.length ≤ k * r.length := Nat.mul_le_mul_right _ hk_pos
      omega
    have hr_pre : r[i]? = w[i]? := by
      rw [hwk]
      rw [wordPow_getElem?_eq_mod hr k i (hwk ▸ hlt_w), Nat.mod_eq_of_lt hi]
    rw [hr_pre]
    have hmod_lt : i % p₀ < p₀ := Nat.mod_lt i hp₀.1
    have htake_get : t[i % p₀]? = w[i % p₀]? := List.getElem?_take_of_lt hmod_lt
    rw [htake_get]
    have hfi : f i = w[i]? := by simp [f, Nat.mod_eq_of_lt hlt_w]
    have hfm : f (i % p₀) = w[i % p₀]? := by
      simp [f, Nat.mod_eq_of_lt (lt_of_lt_of_le hmod_lt hp₀_le)]
    rw [← hfi, ← hfm]
    have hi_eq : i = i % p₀ + (i / p₀) * p₀ := by
      have := Nat.div_add_mod i p₀
      have : p₀ * (i / p₀) = (i / p₀) * p₀ := Nat.mul_comm _ _
      omega
    conv_lhs => rw [hi_eq]
    exact hper_mul p₀ (i / p₀) hp₀ (i % p₀)
  · have hi_pow : ¬ i < (wordPow t m).length := by
      rw [wordPow_length, ht_len, Nat.mul_comm]; omega
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hi),
        List.getElem?_eq_none (Nat.le_of_not_lt hi_pow)]

theorem exists_not_comm_of_isNonCyclicPreimage {α Q : Type*} {A : LetterAutomaton α Q}
    {e : Q → Q → Prop} (hnc : IsNonCyclicPreimage A e) :
    ∃ x y : List α, InHClass A e (pathRel A x) ∧ InHClass A e (pathRel A y) ∧
      x ++ y ≠ y ++ x := by
  by_contra hall
  push Not at hall
  by_cases hne : ∃ w₀ : List α, InHClass A e (pathRel A w₀) ∧ w₀ ≠ []
  · rcases hne with ⟨w₀, hw₀, hw₀_ne⟩
    rcases exists_primitive_root hw₀_ne with ⟨t, _, ht⟩
    apply hnc
    refine ⟨t, fun w hw => ?_⟩
    by_cases hw_nil : w = []
    · exact ⟨0, hw_nil⟩
    · have hcomm : w ++ w₀ = w₀ ++ w := hall w w₀ hw hw₀
      rcases comm_exists_common_root (w.length + w₀.length) w w₀ rfl hcomm with
        ⟨r, ⟨a, rfl⟩, ⟨b, hb⟩⟩
      rcases ht r ⟨b, hb⟩ with ⟨c, rfl⟩
      exact ⟨c * a, (wordPow_mul t c a).symm⟩
  · push Not at hne
    apply hnc
    exact ⟨[], fun w hw => ⟨0, hne w hw⟩⟩

/-- Positive powers preserve non-commutation. -/
theorem not_comm_wordPow {α : Type*} {x y : List α} (hnc : x ++ y ≠ y ++ x)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    wordPow x a ++ wordPow y b ≠ wordPow y b ++ wordPow x a := by
  intro hcomm
  have hx_ne : x ≠ [] := by rintro rfl; simp at hnc
  have hy_ne : y ≠ [] := by rintro rfl; simp at hnc
  rcases comm_exists_common_root _ _ _ rfl hcomm with ⟨r, ⟨p, hp⟩, ⟨q, hq⟩⟩
  have hxa_ne : wordPow x a ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp only [wordPow_length, List.length_nil] at this
    have : 0 < x.length := List.length_pos_of_ne_nil hx_ne
    nlinarith
  have hyb_ne : wordPow y b ≠ [] := by
    intro h0
    have := congrArg List.length h0
    simp only [wordPow_length, List.length_nil] at this
    have : 0 < y.length := List.length_pos_of_ne_nil hy_ne
    nlinarith
  rcases exists_primitive_root hxa_ne with ⟨t₁, ht₁_ne, ht₁⟩
  rcases ht₁ x ⟨a, rfl⟩ with ⟨m₁, rfl⟩
  rcases ht₁ r ⟨p, hp⟩ with ⟨c₁, hr_eq⟩
  -- Wait: r is a power of t₁, so y^b = r^q = t₁^(c₁ * q)!
  have hyb_eq : wordPow y b = wordPow t₁ (c₁ * q) := by
    rw [hq, hr_eq, wordPow_mul]
  rcases exists_primitive_root hyb_ne with ⟨t₂, ht₂_ne, ht₂⟩
  rcases ht₂ y ⟨b, rfl⟩ with ⟨m₂, rfl⟩
  rcases ht₂ t₁ ⟨c₁ * q, hyb_eq⟩ with ⟨c₂, rfl⟩
  apply hnc
  rw [← wordPow_mul, ← wordPow_add, ← wordPow_add, Nat.add_comm]

/-- In a finite monoid, every `h ∈ H_e` has a positive power equal to `e`. -/
theorem exists_wordPow_eq_idem_of_inHClass {α Q : Type*} [Finite Q] {A : LetterAutomaton α Q}
    {e : Q → Q → Prop} (_he : IsIdempotent A e) {w : List α} (hw : InHClass A e (pathRel A w)) :
    ∃ k : ℕ, 1 ≤ k ∧ pathRel A (wordPow w k) = e := by
  let _ : Fintype (Q → Q → Prop) := Fintype.ofFinite _
  let f : ℕ → (Q → Q → Prop) := fun k => pathRel A (wordPow w (k + 1))
  rcases Finite.exists_ne_map_eq_of_infinite f with ⟨i, j, hij_ne, hfij⟩
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hfij.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
  rcases hw with ⟨_, heh, hhe, h', _, heh', hhe', hhh', hh'h⟩
  have he_pow : ∀ k : ℕ, 1 ≤ k → relComp e (pathRel A (wordPow w k)) = pathRel A (wordPow w k) := by
    intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      rw [wordPow_succ, pathRel_append, ← relComp_assoc, heh]
  have hcancel_one : ∀ k : ℕ, 1 ≤ k →
      relComp h' (pathRel A (wordPow w (k + 1))) = pathRel A (wordPow w k) := by
    intro k hk
    rw [wordPow_succ, pathRel_append, ← relComp_assoc, hh'h, he_pow k hk]
  have hcancel_many : ∀ m k : ℕ, 1 ≤ k →
      pathRel A (wordPow w (m + k)) = pathRel A (wordPow w m) →
      m ≥ 1 →
      pathRel A (wordPow w k) = e := by
    intro m
    induction m with
    | zero => intro _ _ _ hm; omega
    | succ m ih =>
      intro k hk heq _
      cases m with
      | zero =>
        -- pathRel (w^(1 + k)) = pathRel (w^1)
        have h1 : relComp h' (pathRel A (wordPow w (1 + k))) =
            relComp h' (pathRel A (wordPow w 1)) := congrArg (relComp h') heq
        rw [Nat.add_comm 1 k, hcancel_one k hk, wordPow_one, hh'h] at h1
        exact h1
      | succ m' =>
        have h1 : relComp h' (pathRel A (wordPow w (m' + 1 + 1 + k))) =
            relComp h' (pathRel A (wordPow w (m' + 1 + 1))) := congrArg (relComp h') heq
        have hL : m' + 1 + 1 + k = (m' + 1 + k) + 1 := by omega
        rw [hL, hcancel_one (m' + 1 + k) (by omega), hcancel_one (m' + 1) (by omega)] at h1
        exact ih k hk h1 (by omega)
  refine ⟨j - i, by omega, ?_⟩
  have hadd : (i + 1) + (j - i) = j + 1 := by omega
  apply hcancel_many (i + 1) (j - i) (by omega) _ (by omega)
  rw [hadd]
  exact hfij.symm

/-- Non-cyclic `φ⁻¹(H_e)` yields distinct equal-length words `u, v` inducing `e` with `|u| > M`. -/
theorem exists_equal_len_loops {α Q : Type*} [Finite Q] {A : LetterAutomaton α Q}
    {e : Q → Q → Prop} (he : IsIdempotent A e) (hnc : IsNonCyclicPreimage A e) (M : ℕ) :
    ∃ u v : List α,
      pathRel A u = e ∧ pathRel A v = e ∧ u ≠ v ∧ u.length = v.length ∧ M < u.length := by
  rcases exists_not_comm_of_isNonCyclicPreimage hnc with ⟨x, y, hx, hy, hxy⟩
  rcases exists_wordPow_eq_idem_of_inHClass he hx with ⟨a, ha, hxa⟩
  rcases exists_wordPow_eq_idem_of_inHClass he hy with ⟨b, hb, hyb⟩
  have hnc' : wordPow x a ++ wordPow y b ≠ wordPow y b ++ wordPow x a :=
    not_comm_wordPow hxy ha hb
  let u₀ := wordPow x a ++ wordPow y b
  let v₀ := wordPow y b ++ wordPow x a
  have hu₀_rel : pathRel A u₀ = e := by rw [pathRel_append, hxa, hyb, he.2]
  have hv₀_rel : pathRel A v₀ = e := by rw [pathRel_append, hyb, hxa, he.2]
  have hlen₀ : u₀.length = v₀.length := by simp [u₀, v₀, Nat.add_comm]
  have hu₀_pos : 0 < u₀.length := by
    by_contra h0
    have hu0 : u₀ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hv0 : v₀ = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact hnc' (hu0.trans hv0.symm)
  let u := wordPow u₀ (M + 1)
  let v := wordPow v₀ (M + 1)
  refine ⟨u, v, pathRel_wordPow_idem hu₀_rel he.2 (M + 1) (by omega),
    pathRel_wordPow_idem hv₀_rel he.2 (M + 1) (by omega), ?_, ?_, ?_⟩
  · intro heq
    have htake := congrArg (List.take u₀.length) heq
    have hu_take : u.take u₀.length = u₀ := by
      simp [u, wordPow_succ]
    have hv_take : v.take u₀.length = v₀ := by
      rw [hlen₀]
      simp [v, wordPow_succ]
    rw [hu_take, hv_take] at htake
    exact hnc' htake
  · simp [u, v, wordPow_length, hlen₀]
  · rw [wordPow_length]
    have : (M + 1) * 1 ≤ (M + 1) * u₀.length := Nat.mul_le_mul_left _ hu₀_pos
    omega

/-! ### Digit encoding, base-`b` rational fractions, and earliest least rotation -/

/-- Find the first index where two equal-length distinct words differ. -/
theorem exists_first_diff {α : Type*} {u v : List α} (hlen : u.length = v.length) (hne : u ≠ v) :
    ∃ idx : ℕ, idx < u.length ∧
      (∀ k < idx, u[k]? = v[k]?) ∧ u[idx]? ≠ v[idx]? := by
  classical
  have hex : ∃ idx, idx < u.length ∧ u[idx]? ≠ v[idx]? := by
    by_contra hall
    push Not at hall
    apply hne
    apply List.ext_getElem?
    intro k
    by_cases hk : k < u.length
    · exact hall k hk
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk),
          List.getElem?_eq_none (by omega)]
  let idx := Nat.find hex
  have hspec := Nat.find_spec hex
  refine ⟨idx, hspec.1, fun k hk => ?_, hspec.2⟩
  by_contra hdiff
  exact Nat.find_min hex hk ⟨lt_trans hk hspec.1, hdiff⟩

/-- Assign digits in `{1, ..., b - 2}` to all letters of `u ++ v` (with `b ≥ 4`) so that
`digit` is injective on `u ++ v` and `u > v` lexicographically. -/
theorem exists_digit_ordering {α : Type*} {u v : List α}
    (hlen : u.length = v.length) (hne : u ≠ v) :
    ∃ (b : ℕ) (digit : α → ℕ) (idx : ℕ),
      4 ≤ b ∧
      idx < u.length ∧
      (∀ k < idx, u[k]? = v[k]?) ∧
      (∀ a ∈ u ++ v, 1 ≤ digit a ∧ digit a ≤ b - 2) ∧
      (∀ a ∈ u ++ v, ∀ c ∈ u ++ v, digit a = digit c → a = c) ∧
      (∀ a c, u[idx]? = some a → v[idx]? = some c → digit c < digit a) := by
  classical
  rcases exists_first_diff hlen hne with ⟨idx, hidx_lt, hpre, hdiff⟩
  let S : Finset α := (u ++ v).toFinset
  let e : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  have ha_mem : u[idx] ∈ S := by
    simp [S]
  have hidx_v : idx < v.length := hlen ▸ hidx_lt
  have hc_mem : v[idx] ∈ S := by
    simp [S]
  have hac_ne : u[idx] ≠ v[idx] := by
    intro h
    apply hdiff
    rw [List.getElem?_eq_getElem hidx_lt, List.getElem?_eq_getElem hidx_v, h]
  have hS_ge2 : 2 ≤ S.card := by
    have hpair : ({u[idx], v[idx]} : Finset α) ⊆ S := by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact ha_mem
      · exact hc_mem
    have hcard_pair : ({u[idx], v[idx]} : Finset α).card = 2 :=
      Finset.card_pair hac_ne
    calc 2 = ({u[idx], v[idx]} : Finset α).card := hcard_pair.symm
      _ ≤ S.card := Finset.card_le_card hpair
  let raw : α → ℕ := fun x => if hx : x ∈ S then (e ⟨x, hx⟩).1 + 1 else 0
  have hraw_ne : raw u[idx] ≠ raw v[idx] := by
    intro h
    simp only [raw, ha_mem, hc_mem, ↓reduceDIte] at h
    have heq : e ⟨u[idx], ha_mem⟩ = e ⟨v[idx], hc_mem⟩ := Fin.ext (by omega)
    have hsub := e.injective heq
    exact hac_ne (congrArg Subtype.val hsub)
  let b : ℕ := S.card + 3
  let digit : α → ℕ :=
    if raw v[idx] < raw u[idx] then raw
    else fun x => if hx : x ∈ S then S.card + 1 - ((e ⟨x, hx⟩).1 + 1) else 0
  refine ⟨b, digit, idx, by omega, hidx_lt, hpre, ?_, ?_, ?_⟩
  · intro x hx
    have hxS : x ∈ S := List.mem_toFinset.mpr hx
    by_cases hcmp : raw v[idx] < raw u[idx]
    · simp only [digit, hcmp, ↓reduceIte, raw, hxS, ↓reduceDIte, b]
      have := (e ⟨x, hxS⟩).2
      omega
    · simp only [digit, hcmp, ↓reduceIte, hxS, ↓reduceDIte, b]
      have := (e ⟨x, hxS⟩).2
      omega
  · intro x hx y hy hdig
    have hxS : x ∈ S := List.mem_toFinset.mpr hx
    have hyS : y ∈ S := List.mem_toFinset.mpr hy
    by_cases hcmp : raw v[idx] < raw u[idx]
    · simp only [digit, hcmp, ↓reduceIte, raw, hxS, hyS, ↓reduceDIte] at hdig
      have heq : e ⟨x, hxS⟩ = e ⟨y, hyS⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (e.injective heq)
    · simp only [digit, hcmp, ↓reduceIte, hxS, hyS, ↓reduceDIte] at hdig
      have hxlt := (e ⟨x, hxS⟩).2
      have hylt := (e ⟨y, hyS⟩).2
      have heq : e ⟨x, hxS⟩ = e ⟨y, hyS⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (e.injective heq)
  · intro a c ha hc
    rw [List.getElem?_eq_getElem hidx_lt] at ha
    rw [List.getElem?_eq_getElem hidx_v] at hc
    injection ha with ha
    injection hc with hc
    subst ha; subst hc
    by_cases hcmp : raw v[idx] < raw u[idx]
    · simp [digit, hcmp]
    · have hgt : raw u[idx] < raw v[idx] := lt_of_le_of_ne (not_lt.mp hcmp) hraw_ne
      simp only [digit, hcmp, ↓reduceIte, ha_mem, hc_mem, ↓reduceDIte]
      simp only [raw, ha_mem, hc_mem, ↓reduceDIte] at hgt
      have h1 := (e ⟨u[idx], ha_mem⟩).2
      have h2 := (e ⟨v[idx], hc_mem⟩).2
      omega

/-- Base-`b` value of a finite digit word `w`: `0.w = ∑_{k=0}^{|w|-1} digit(w[k]) * b^{-(k+1)}`. -/
def baseVal {α : Type*} (b : ℕ) (digit : α → ℕ) : List α → ℚ
  | [] => 0
  | a :: w => ((digit a : ℚ) + baseVal b digit w) / (b : ℚ)

theorem baseVal_append {α : Type*} (b : ℕ) (hb : b ≠ 0) (digit : α → ℕ) (w₁ w₂ : List α) :
    baseVal b digit (w₁ ++ w₂) =
      baseVal b digit w₁ + ((b : ℚ)⁻¹) ^ w₁.length * baseVal b digit w₂ := by
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  induction w₁ with
  | nil => simp [baseVal]
  | cons a w₁ ih =>
    simp only [List.cons_append, baseVal, List.length_cons, ih]
    rw [pow_succ']
    field_simp [hbQ]
    ring

theorem baseVal_nonneg {α : Type*} (b : ℕ) (digit : α → ℕ) (w : List α) :
    0 ≤ baseVal b digit w := by
  induction w with
  | nil => simp [baseVal]
  | cons a w ih =>
    simp only [baseVal]
    apply div_nonneg
    · exact add_nonneg (Nat.cast_nonneg _) ih
    · exact Nat.cast_nonneg _

theorem baseVal_lt_one {α : Type*} (b : ℕ) (hb : 2 ≤ b) (digit : α → ℕ) (w : List α)
    (hdig : ∀ a ∈ w, digit a ≤ b - 1) :
    baseVal b digit w < 1 := by
  have hbpos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
  induction w with
  | nil => simp [baseVal]
  | cons a w ih =>
    simp only [baseVal]
    have ha : (digit a : ℚ) ≤ (b : ℚ) - 1 := by
      have h1 : digit a ≤ b - 1 := hdig a (by simp)
      have h2 : digit a + 1 ≤ b := by omega
      have h3 : (digit a : ℚ) + 1 ≤ (b : ℚ) := by exact_mod_cast h2
      linarith
    have hw : baseVal b digit w < 1 := ih (fun x hx => hdig x (by simp [hx]))
    rw [div_lt_iff₀ hbpos]
    linarith

theorem baseVal_lt_of_first_diff {α : Type*} (b : ℕ) (hb : 2 ≤ b) (digit : α → ℕ)
    (w₁ w₂ : List α) (k : ℕ) (hk₁ : k < w₁.length) (hk₂ : k < w₂.length)
    (hpre : ∀ j < k, w₁[j]? = w₂[j]?)
    (hlt : digit w₁[k] < digit w₂[k])
    (hdig₁ : ∀ a ∈ w₁, digit a ≤ b - 1) :
    baseVal b digit w₁ < baseVal b digit w₂ := by
  have hbpos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
  induction k generalizing w₁ w₂ with
  | zero =>
    cases w₁ with
    | nil => simp at hk₁
    | cons a₁ t₁ =>
      cases w₂ with
      | nil => simp at hk₂
      | cons a₂ t₂ =>
        simp only [baseVal]
        rw [div_lt_div_iff_of_pos_right hbpos]
        simp only [List.getElem_cons_zero] at hlt
        have ha_lt : (digit a₁ : ℚ) + 1 ≤ (digit a₂ : ℚ) := by exact_mod_cast hlt
        have ht₁ : baseVal b digit t₁ < 1 := baseVal_lt_one b hb digit t₁ (fun x hx => hdig₁ x (by simp [hx]))
        have ht₂ : 0 ≤ baseVal b digit t₂ := baseVal_nonneg b digit t₂
        linarith
  | succ k ih =>
    cases w₁ with
    | nil => simp at hk₁
    | cons a₁ t₁ =>
      cases w₂ with
      | nil => simp at hk₂
      | cons a₂ t₂ =>
        have ha : a₁ = a₂ := by
          have h0 := hpre 0 (Nat.zero_lt_succ k)
          simp at h0
          exact h0
        subst ha
        simp only [baseVal]
        rw [div_lt_div_iff_of_pos_right hbpos]
        have hih : baseVal b digit t₁ < baseVal b digit t₂ :=
          ih t₁ t₂ (by simpa using hk₁) (by simpa using hk₂)
            (fun j hj => by have := hpre (j + 1) (Nat.succ_lt_succ hj); simpa using this)
            (by simpa using hlt)
            (fun x hx => hdig₁ x (by simp [hx]))
        linarith

/-- Cyclic word slice of length `m` from a nonempty word `W` starting at `t`. -/
def cycSlice {α : Type*} (W : List α) (hW : W ≠ []) (t m : ℕ) : List α :=
  (List.range m).map fun k => W[(t + k) % W.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hW))

theorem cycSlice_length {α : Type*} (W : List α) (hW : W ≠ []) (t m : ℕ) :
    (cycSlice W hW t m).length = m := by
  simp [cycSlice]

theorem cycSlice_getElem {α : Type*} (W : List α) (hW : W ≠ []) (t m k : ℕ) (hk : k < m) :
    (cycSlice W hW t m)[k]'(by rw [cycSlice_length]; exact hk) =
      W[(t + k) % W.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hW)) := by
  simp [cycSlice]

theorem cycSlice_getElem? {α : Type*} (W : List α) (hW : W ≠ []) (t m k : ℕ) (hk : k < m) :
    (cycSlice W hW t m)[k]? = some (W[(t + k) % W.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hW))) := by
  rw [List.getElem?_eq_getElem (by rw [cycSlice_length]; exact hk), cycSlice_getElem W hW t m k hk]

theorem cycSlice_mem {α : Type*} (W : List α) (hW : W ≠ []) (t m : ℕ) {a : α}
    (ha : a ∈ cycSlice W hW t m) : a ∈ W := by
  simp only [cycSlice, List.mem_map] at ha
  rcases ha with ⟨k, _, rfl⟩
  exact List.getElem_mem _

theorem cycSlice_add {α : Type*} (W : List α) (hW : W ≠ []) (t m₁ m₂ : ℕ) :
    cycSlice W hW t (m₁ + m₂) = cycSlice W hW t m₁ ++ cycSlice W hW (t + m₁) m₂ := by
  apply List.ext_getElem
  · simp [cycSlice_length]
  · intro i hi₁ hi₂
    by_cases h1 : i < m₁
    · rw [cycSlice_getElem W hW t (m₁ + m₂) i (by simpa [cycSlice_length] using hi₁),
          List.getElem_append_left (by rw [cycSlice_length]; exact h1),
          cycSlice_getElem W hW t m₁ i h1]
    · rw [cycSlice_getElem W hW t (m₁ + m₂) i (by simpa [cycSlice_length] using hi₁),
          List.getElem_append_right (by rw [cycSlice_length]; omega)]
      simp only [cycSlice_length]
      rw [cycSlice_getElem W hW (t + m₁) m₂ (i - m₁) (by simp [cycSlice_length] at hi₂; omega)]
      congr 1
      have : t + i = t + m₁ + (i - m₁) := by omega
      rw [this]

theorem cycSlice_mod {α : Type*} (W : List α) (hW : W ≠ []) (t m : ℕ) :
    cycSlice W hW (t % W.length) m = cycSlice W hW t m := by
  apply List.ext_getElem
  · simp [cycSlice_length]
  · intro i hi₁ hi₂
    rw [cycSlice_getElem W hW (t % W.length) m i (by simpa [cycSlice_length] using hi₁),
        cycSlice_getElem W hW t m i (by simpa [cycSlice_length] using hi₂)]
    congr 1
    rw [Nat.mod_add_mod]

theorem cycSlice_zero_eq_take {α : Type*} (W : List α) (hW : W ≠ []) {m : ℕ} (hm : m ≤ W.length) :
    cycSlice W hW 0 m = W.take m := by
  apply List.ext_getElem
  · simp [cycSlice_length, hm]
  · intro i hi₁ hi₂
    have him : i < m := by simpa [cycSlice_length] using hi₁
    rw [cycSlice_getElem W hW 0 m i him, List.getElem_take]
    congr 1
    simp [Nat.mod_eq_of_lt (lt_of_lt_of_le him hm)]

theorem cycSlice_period {α : Type*} (W : List α) (hW : W ≠ []) :
    cycSlice W hW 0 W.length = W := by
  rw [cycSlice_zero_eq_take W hW (le_refl _), List.take_length]

/-- Exact rational value `F_t` of the infinite periodic word `W^∞` starting at position `t`. -/
def rotVal {α : Type*} (b : ℕ) (digit : α → ℕ) (W : List α) (hW : W ≠ []) (t : ℕ) : ℚ :=
  baseVal b digit (cycSlice W hW t W.length) / (1 - ((b : ℚ)⁻¹) ^ W.length)

theorem rotVal_mod {α : Type*} (b : ℕ) (digit : α → ℕ) (W : List α) (hW : W ≠ []) (t : ℕ) :
    rotVal b digit W hW (t % W.length) = rotVal b digit W hW t := by
  simp [rotVal, cycSlice_mod]

theorem rotVal_shift {α : Type*} (b : ℕ) (hb : 2 ≤ b) (digit : α → ℕ)
    (W : List α) (hW : W ≠ []) (t h : ℕ) :
    rotVal b digit W hW t =
      baseVal b digit (cycSlice W hW t h) +
        ((b : ℚ)⁻¹) ^ h * rotVal b digit W hW (t + h) := by
  have hb0 : b ≠ 0 := by omega
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hWpos : 0 < W.length := List.length_pos_of_ne_nil hW
  have hden_pos : (0 : ℚ) < 1 - ((b : ℚ)⁻¹) ^ W.length := by
    have hinv_lt : (b : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b by omega))
    have hpow_lt : ((b : ℚ)⁻¹) ^ W.length < 1 :=
      pow_lt_one₀ (inv_nonneg.mpr (Nat.cast_nonneg b)) hinv_lt (Nat.ne_of_gt hWpos)
    linarith
  have hden_ne : 1 - ((b : ℚ)⁻¹) ^ W.length ≠ 0 := ne_of_gt hden_pos
  have hper_t : cycSlice W hW (t + W.length) h = cycSlice W hW t h := by
    rw [← cycSlice_mod W hW (t + W.length) h, Nat.add_mod_right, cycSlice_mod]
  have hslice_eq : cycSlice W hW t h ++ cycSlice W hW (t + h) W.length =
      cycSlice W hW t W.length ++ cycSlice W hW t h := by
    calc cycSlice W hW t h ++ cycSlice W hW (t + h) W.length
        = cycSlice W hW t (h + W.length) := (cycSlice_add W hW t h W.length).symm
      _ = cycSlice W hW t (W.length + h) := by rw [Nat.add_comm]
      _ = cycSlice W hW t W.length ++ cycSlice W hW (t + W.length) h := cycSlice_add W hW t W.length h
      _ = cycSlice W hW t W.length ++ cycSlice W hW t h := by rw [hper_t]
  have hbv := congrArg (baseVal b digit) hslice_eq
  rw [baseVal_append b hb0, baseVal_append b hb0, cycSlice_length, cycSlice_length] at hbv
  simp only [rotVal]
  apply mul_right_cancel₀ hden_ne
  rw [div_mul_cancel₀ _ hden_ne, add_mul, mul_assoc, div_mul_cancel₀ _ hden_ne]
  linarith

theorem rotVal_bounds {α : Type*} (b : ℕ) (hb : 4 ≤ b) (digit : α → ℕ)
    (W : List α) (hW : W ≠ []) (hdig : ∀ a ∈ W, 1 ≤ digit a ∧ digit a ≤ b - 2) (t : ℕ) :
    0 < rotVal b digit W hW t ∧ rotVal b digit W hW t < 1 := by
  have hbpos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (show 0 < b by omega)
  have hWpos : 0 < W.length := List.length_pos_of_ne_nil hW
  have hden_pos : (0 : ℚ) < 1 - ((b : ℚ)⁻¹) ^ W.length := by
    have hinv_lt : (b : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b by omega))
    have hpow_lt : ((b : ℚ)⁻¹) ^ W.length < 1 :=
      pow_lt_one₀ (inv_nonneg.mpr (Nat.cast_nonneg b)) hinv_lt (Nat.ne_of_gt hWpos)
    linarith
  have hbv_pos : 0 < baseVal b digit (cycSlice W hW t W.length) := by
    cases h : cycSlice W hW t W.length with
    | nil =>
      have := congrArg List.length h
      rw [cycSlice_length, List.length_nil] at this
      omega
    | cons a rest =>
      simp only [baseVal]
      apply div_pos _ hbpos
      have ha : a ∈ W := cycSlice_mem W hW t W.length (by rw [h]; simp)
      have ha1 : (1 : ℚ) ≤ (digit a : ℚ) := by exact_mod_cast (hdig a ha).1
      have hrest : 0 ≤ baseVal b digit rest := baseVal_nonneg b digit rest
      linarith
  have hbv_upper : ∀ w : List α, (∀ a ∈ w, digit a ≤ b - 2) →
      baseVal b digit w ≤ (1 - ((b : ℚ)⁻¹) ^ w.length) * (((b : ℚ) - 2) / ((b : ℚ) - 1)) := by
    intro w hw
    induction w with
    | nil => simp [baseVal]
    | cons a w ih =>
      simp only [baseVal, List.length_cons]
      have ha : (digit a : ℚ) ≤ (b : ℚ) - 2 := by
        have h1 : digit a ≤ b - 2 := hw a (by simp)
        have h2 : digit a + 2 ≤ b := by omega
        have h3 : (digit a : ℚ) + 2 ≤ (b : ℚ) := by exact_mod_cast h2
        linarith
      have hrest := ih (fun x hx => hw x (by simp [hx]))
      have hb1 : (0 : ℚ) < (b : ℚ) - 1 := by
        have : (1 : ℚ) < (b : ℚ) := by exact_mod_cast (show 1 < b by omega)
        linarith
      rw [div_le_iff₀ hbpos]
      have hcalc : (1 - ((b : ℚ)⁻¹) ^ (w.length + 1)) * (((b : ℚ) - 2) / ((b : ℚ) - 1)) * (b : ℚ) =
          ((b : ℚ) - 2) + (1 - ((b : ℚ)⁻¹) ^ w.length) * (((b : ℚ) - 2) / ((b : ℚ) - 1)) := by
        rw [pow_succ']
        have hbne : (b : ℚ) ≠ 0 := ne_of_gt hbpos
        have hb1ne : (b : ℚ) - 1 ≠ 0 := ne_of_gt hb1
        field_simp [hbne, hb1ne]
        ring
      linarith
  have hfrac_lt : ((b : ℚ) - 2) / ((b : ℚ) - 1) < 1 := by
    have hb1 : (0 : ℚ) < (b : ℚ) - 1 := by
      have : (1 : ℚ) < (b : ℚ) := by exact_mod_cast (show 1 < b by omega)
      linarith
    rw [div_lt_iff₀ hb1]
    linarith
  constructor
  · exact div_pos hbv_pos hden_pos
  · rw [rotVal, div_lt_iff₀ hden_pos]
    have h1 := hbv_upper (cycSlice W hW t W.length)
      (fun a ha => (hdig a (cycSlice_mem W hW t W.length ha)).2)
    rw [cycSlice_length] at h1
    nlinarith

/-- Properties of the earliest least rotation `p` of `U = u^3 v` (`|u| = |v| = L`, `u > v`). -/
theorem exists_earliest_least_rotation {α : Type*} {u v : List α}
    (hlen : u.length = v.length) (_hne : u ≠ v)
    {b : ℕ} (hb : 4 ≤ b) {digit : α → ℕ} {idx : ℕ}
    (hidx_lt : idx < u.length)
    (hpre : ∀ k < idx, u[k]? = v[k]?)
    (hdig : ∀ a ∈ u ++ v, 1 ≤ digit a ∧ digit a ≤ b - 2)
    (hdig_lt : ∀ a c, u[idx]? = some a → v[idx]? = some c → digit c < digit a) :
    let U := wordPow u 3 ++ v
    have hU : U ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp only [U, List.length_append, wordPow_length, List.length_nil] at this
      omega
    ∃ p : ℕ,
      2 * u.length ≤ p ∧ p < U.length ∧
      (∀ t : ℕ, rotVal b digit U hU p ≤ rotVal b digit U hU t) ∧
      (∀ t < p, rotVal b digit U hU p < rotVal b digit U hU t) ∧
      (∀ h : ℕ, 0 < h → h ≤ u.length →
        cycSlice U hU (p - h) h ≠ cycSlice U hU p h) := by
  intro U hU
  let L := u.length
  have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hidx_lt
  have hUlen : U.length = 4 * L := by
    simp [U, wordPow_length, hlen, L]; ring
  have hUdig : ∀ a ∈ U, 1 ≤ digit a ∧ digit a ≤ b - 2 := by
    intro a ha
    apply hdig a
    simp only [U, wordPow, List.append_nil, List.mem_append] at ha ⊢
    tauto
  -- Helper: U[k] for k < 4L
  have hU_get_u : ∀ k : ℕ, k < 3 * L → U[k]? = u[k % L]? := by
    intro k hk
    have hk' : k < (wordPow u 3).length := by simp [wordPow_length]; omega
    rw [List.getElem?_append_left hk']
    have hu_ne : u ≠ [] := by intro h0; simp [h0] at hidx_lt
    exact wordPow_getElem?_eq_mod hu_ne 3 k hk'
  have hU_get_v : ∀ k : ℕ, k < L → U[3 * L + k]? = v[k]? := by
    intro k hk
    have hlen3 : (wordPow u 3).length = 3 * L := by simp [wordPow_length, L]
    rw [List.getElem?_append_right (by omega), hlen3]
    simp
  -- Key comparison: for every i < 2L, rotVal (i + L) < rotVal i!
  have hshift_lt : ∀ i : ℕ, i < 2 * L → rotVal b digit U hU (i + L) < rotVal b digit U hU i := by
    intro i hi
    have hden_pos : (0 : ℚ) < 1 - ((b : ℚ)⁻¹) ^ U.length := by
      have hinv_lt : (b : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < b by omega))
      have hpow_lt : ((b : ℚ)⁻¹) ^ U.length < 1 :=
        pow_lt_one₀ (inv_nonneg.mpr (Nat.cast_nonneg b)) hinv_lt (by omega)
      linarith
    simp only [rotVal]
    rw [div_lt_div_iff_of_pos_right hden_pos]
    let m := 2 * L - i + idx
    have hm_lt : m < U.length := by omega
    apply baseVal_lt_of_first_diff b (by omega) digit _ _ m
      (by rw [cycSlice_length]; exact hm_lt)
      (by rw [cycSlice_length]; exact hm_lt)
    · intro k hk
      rw [cycSlice_getElem? U hU (i + L) U.length k (lt_trans hk hm_lt),
          cycSlice_getElem? U hU i U.length k (lt_trans hk hm_lt),
          ← List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_of_ne_nil hU)),
          ← List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_of_ne_nil hU)),
          Nat.mod_eq_of_lt (by omega : i + L + k < U.length),
          Nat.mod_eq_of_lt (by omega : i + k < U.length)]
      by_cases hlt1 : k < 2 * L - i
      · have h1 : U[i + L + k]? = u[(i + L + k) % L]? := hU_get_u _ (by omega)
        have h2 : U[i + k]? = u[(i + k) % L]? := hU_get_u _ (by omega)
        have hmod : (i + L + k) % L = (i + k) % L := by
          have : i + L + k = (i + k) + L := by omega
          rw [this, Nat.add_mod_right]
        rw [hmod] at h1
        exact h1.trans h2.symm
      · let j := k - (2 * L - i)
        have hj_lt : j < idx := by omega
        have h1 : U[i + L + k]? = v[j]? := by
          have : i + L + k = 3 * L + j := by omega
          rw [this]; exact hU_get_v j (lt_trans hj_lt hidx_lt)
        have h2 : U[i + k]? = u[j]? := by
          have h2a := hU_get_u (i + k) (by omega)
          have hmod : (i + k) % L = j := by
            have : i + k = j + 2 * L := by omega
            rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_trans hj_lt hidx_lt)]
          rwa [hmod] at h2a
        rw [h1, h2, hpre j hj_lt]
    · rw [cycSlice_getElem U hU (i + L) U.length m hm_lt,
          cycSlice_getElem U hU i U.length m hm_lt]
      have h1 : U[(i + L + m) % U.length]? = v[idx]? := by
        rw [Nat.mod_eq_of_lt (by omega)]
        have : i + L + m = 3 * L + idx := by omega
        rw [this]; exact hU_get_v idx hidx_lt
      have h2 : U[(i + m) % U.length]? = u[idx]? := by
        rw [Nat.mod_eq_of_lt (by omega)]
        have h2a := hU_get_u (i + m) (by omega)
        have hmod : (i + m) % L = idx := by
          have : i + m = idx + 2 * L := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hidx_lt]
        rwa [hmod] at h2a
      rw [List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))] at h1 h2
      exact hdig_lt _ _ h2.symm h1.symm
    · intro a ha
      have := (hUdig a (cycSlice_mem U hU _ _ ha)).2
      omega
  -- Choose the minimum value among Fin U.length and its earliest index p
  have hne_fin : (Finset.univ : Finset (Fin U.length)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let vals := (Finset.univ : Finset (Fin U.length)).image (fun i => rotVal b digit U hU i.1)
  have hvals_ne : vals.Nonempty := hne_fin.image _
  let minVal := vals.min' hvals_ne
  have hmin_mem : ∃ t : ℕ, t < U.length ∧ rotVal b digit U hU t = minVal := by
    have hmem := Finset.min'_mem vals hvals_ne
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact ⟨i.1, i.2, hi⟩
  let p := Nat.find hmin_mem
  have hp_spec := Nat.find_spec hmin_mem
  have hp_le_all : ∀ t : ℕ, rotVal b digit U hU p ≤ rotVal b digit U hU t := by
    intro t
    rw [hp_spec.2, ← rotVal_mod]
    apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨⟨t % U.length, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, rfl⟩
  have hp_strict_lt : ∀ t < p, rotVal b digit U hU p < rotVal b digit U hU t := by
    intro t ht
    refine lt_of_le_of_ne (hp_le_all t) ?_
    intro heq
    have : t < U.length ∧ rotVal b digit U hU t = minVal :=
      ⟨lt_trans ht hp_spec.1, heq.symm.trans hp_spec.2⟩
    exact Nat.find_min hmin_mem ht this
  have hp_ge_2L : 2 * L ≤ p := by
    by_contra hlt
    have h1 := hshift_lt p (Nat.lt_of_not_le hlt)
    have h2 := hp_le_all (p + L)
    linarith
  refine ⟨p, hp_ge_2L, hp_spec.1, hp_le_all, hp_strict_lt, ?_⟩
  intro h hh0 hhl heq_slice
  have hlt1 : rotVal b digit U hU p < rotVal b digit U hU (p - h) :=
    hp_strict_lt (p - h) (by omega)
  have hs1 := rotVal_shift b (by omega) digit U hU (p - h) h
  have hs2 := rotVal_shift b (by omega) digit U hU p h
  have hp_sub_add : p - h + h = p := by omega
  rw [hp_sub_add, heq_slice] at hs1
  have hinv_pos : (0 : ℚ) < ((b : ℚ)⁻¹) ^ h :=
    pow_pos (inv_pos.mpr (by exact_mod_cast (show 0 < b by omega))) h
  have hlt2 : rotVal b digit U hU (p + h) < rotVal b digit U hU p := by
    nlinarith
  have hge2 := hp_le_all (p + h)
  linarith

end GroupsOfCodesQuestion5
