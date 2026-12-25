module

public import PeriodicShiftCodes.Defs
public import Mathlib.Data.List.PeriodicityLemma

@[expose] public section

/-!
# Overlap of Unbordered Powers and Lemma 3

This module formalizes Section 3 of the manuscript:
1. Unbordered words are primitive (`Unbordered.primitive`), and distinct cyclic rotations
   of an unbordered word are pairwise distinct (`Unbordered.rotate_injOn`).
2. Self-overlap rigidity for powers of an unbordered word (`wordPower_overlap_mod`):
   if two occurrences of `z = u^m` overlap in a common word, their starting positions
   agree modulo `u.length`.
3. **Lemma 3** (`isCode_insert_wordPower_of_unbordered`): if `X` is a code, `u` is
   unbordered, `m ≥ 1`, and `u^m ∉ Fact (WordMonoid X)`, then `insert (u^m) X` is a code.

The proof of Lemma 3 is decomposed into bounded helper lemmas mirroring the
shortest-counterexample argument in the manuscript.
-/

set_option autoImplicit false

namespace PeriodicShiftCodes

section UnborderedAndPrimitive

variable {A : Type*}

/-- Equivalently, a nonempty word `u` is unbordered iff no `0 < d < u.length`
satisfies `u.take d = u.drop (u.length - d)`. -/
theorem unbordered_iff_take_ne_drop {u : List A} :
    Unbordered u ↔
      u ≠ [] ∧ ∀ d : ℕ, 0 < d → d < u.length → u.take d ≠ u.drop (u.length - d) := by
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun d hd0 hd hEq => ?_⟩
    have hpre : u.take d <+: u := List.take_prefix d u
    have hsuf : u.drop (u.length - d) <:+ u := List.drop_suffix (u.length - d) u
    rw [← hEq] at hsuf
    have hlen : (u.take d).length = d := List.length_take_of_le (Nat.le_of_lt hd)
    have hbne : u.take d ≠ [] := by
      intro he
      rw [he] at hlen
      simp at hlen
      omega
    exact h (u.take d) hbne (by omega) ⟨hpre, hsuf⟩
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun b hbne hblt ⟨hpre, hsuf⟩ => ?_⟩
    have hb_pos : 0 < b.length := List.length_pos_of_ne_nil hbne
    have htake : u.take b.length = b := by
      rcases hpre with ⟨t, rfl⟩
      simp
    have hdrop : u.drop (u.length - b.length) = b := by
      rcases hsuf with ⟨p, rfl⟩
      simp only [List.length_append, Nat.add_sub_cancel]
      simp
    exact h b.length hb_pos hblt (htake.trans hdrop.symm)

/-- Equivalently, `u` is unbordered iff for all `0 < k < u.length`, `u.drop k` is not a prefix of `u`. -/
theorem unbordered_iff_not_drop_prefix {u : List A} :
    Unbordered u ↔ u ≠ [] ∧ ∀ k : ℕ, 0 < k → k < u.length → ¬(u.drop k <+: u) := by
  rw [unbordered_iff_take_ne_drop]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun k hk0 hk hpre => ?_⟩
    set d := u.length - k
    have hd0 : 0 < d := by omega
    have hdl : d < u.length := by omega
    have hlen : (u.drop k).length = d := by simp [d]
    have htake : u.take d = u.drop k := by
      rcases hpre with ⟨t, ht⟩
      have h1 := congrArg (List.take d) ht
      rw [List.take_append_of_le_length (by omega), ← hlen, List.take_length] at h1
      rw [← hlen]
      exact h1.symm
    have hk_eq : u.length - d = k := by omega
    rw [← hk_eq] at htake
    exact h d hd0 hdl htake
  · rintro ⟨hne, h⟩
    refine ⟨hne, fun d hd0 hd hEq => ?_⟩
    set k := u.length - d
    have hk0 : 0 < k := by omega
    have hkl : k < u.length := by omega
    have hpre : u.drop k <+: u := by
      rw [← hEq]
      exact List.take_prefix d u
    exact h k hk0 hkl hpre

/-- Every unbordered word is primitive. -/
theorem Unbordered.primitive {u : List A} (hu : Unbordered u) : Primitive u := by
  refine ⟨hu.1, fun v k hk => ?_⟩
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
  · have : k = 0 := by omega
    subst this
    simp at hk
    exact absurd hk hu.1
  · rfl
  · by_cases hv : v = []
    · subst hv
      have hnil : ∀ n : ℕ, wordPower ([] : List A) n = [] := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => simp [wordPower_succ, ih]
      rw [hnil] at hk
      exact absurd hk hu.1
    · have hvlen : 0 < v.length := List.length_pos_of_ne_nil hv
      have hulen : u.length = k * v.length := by rw [hk, length_wordPower]
      have hvlt : v.length < u.length := by
        rw [hulen]
        calc
          v.length = 1 * v.length := (Nat.one_mul _).symm
          _ < k * v.length := Nat.mul_lt_mul_of_pos_right hk1 hvlen
      have hk_pos : 0 < k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
      have hpre : v <+: u := by
        rw [hk, wordPower_succ]
        exact List.prefix_append _ _
      have hsuf : v <:+ u := by
        rw [hk, wordPower_succ_right]
        exact List.suffix_append _ _
      exact absurd ⟨hpre, hsuf⟩ (hu.2 v hv hvlt)

/-- An unbordered word `u` cannot equal a nontrivial cyclic rotation `u.rotate k` for `0 < k < u.length`. -/
theorem Unbordered.ne_rotate {u : List A} (hu : Unbordered u) {k : ℕ}
    (hk0 : 0 < k) (hk : k < u.length) : u ≠ u.rotate k := by
  intro heq
  rw [unbordered_iff_not_drop_prefix] at hu
  apply hu.2 k hk0 hk
  have hrot : u.rotate k = u.drop k ++ u.take k := List.rotate_eq_drop_append_take (Nat.le_of_lt hk)
  have hpre : u.drop k <+: u.rotate k := by rw [hrot]; exact List.prefix_append _ _
  rwa [← heq] at hpre

/-- All `u.length` cyclic rotations of an unbordered word `u` are pairwise distinct. -/
theorem Unbordered.rotate_inj {u : List A} (hu : Unbordered u) {i j : ℕ}
    (hi : i < u.length) (hj : j < u.length) (h : u.rotate i = u.rotate j) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi h.symm (Nat.le_of_not_ge hij)).symm
  by_cases heq : i = j
  · exact heq
  · have hdiff_pos : 0 < j - i := by omega
    have hdiff_lt : j - i < u.length := by omega
    have hrot : u = u.rotate (j - i) := by
      have h1 : (u.rotate i).rotate (u.length - i) = (u.rotate j).rotate (u.length - i) :=
        congrArg (fun l => l.rotate (u.length - i)) h
      rw [List.rotate_rotate, List.rotate_rotate] at h1
      have hi1 : i + (u.length - i) = u.length := by omega
      have hj1 : j + (u.length - i) = (j - i) + u.length := by omega
      have hlen_rot : ∀ l : List A, ∀ m : ℕ, (l.rotate m).rotate l.length = l.rotate m := by
        intro l m
        rw [← List.length_rotate l m, List.rotate_length]
      rw [hi1, List.rotate_length, hj1, ← List.rotate_rotate, hlen_rot] at h1
      exact h1
    exact absurd hrot (hu.ne_rotate hdiff_pos hdiff_lt)

private theorem rotate_eq_self_getElem {u : List A} {k : ℕ} (h : u.rotate k = u) (hu : u ≠ [])
    (i : ℕ) (hi : i < u.length) :
    u[(i + k) % u.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hu)) = u[i] := by
  have hlen : (u.rotate k).length = u.length := List.length_rotate u k
  have hget := (List.ext_getElem_iff.mp h).2 i (by omega) hi
  rw [List.getElem_rotate] at hget
  exact hget

/-- Indexing lemma: the `t`-th character of `wordPower u m` is `u[t % u.length]`. -/
theorem getElem_wordPower {u : List A} (hu : u ≠ []) (m t : ℕ)
    (ht : t < (wordPower u m).length) :
    (wordPower u m)[t] = u[t % u.length]'(Nat.mod_lt t (List.length_pos_of_ne_nil hu)) := by
  induction m generalizing t with
  | zero =>
    simp at ht
  | succ m ih =>
    by_cases h : t < u.length
    · have ht1 : t < (u ++ wordPower u m).length := by simpa [wordPower_succ] using ht
      have hmod_lt : t % u.length < u.length := Nat.mod_lt t (List.length_pos_of_ne_nil hu)
      calc
        (wordPower u (m + 1))[t] = (u ++ wordPower u m)[t]'ht1 := by simp [wordPower_succ]
        _ = u[t] := List.getElem_append_left h
        _ = u[t % u.length]'hmod_lt := by congr 1; exact (Nat.mod_eq_of_lt h).symm
    · have hge : u.length ≤ t := Nat.le_of_not_lt h
      have ht1 : t < (u ++ wordPower u m).length := by simpa [wordPower_succ] using ht
      have ht' : t - u.length < (wordPower u m).length := by
        simp only [List.length_append, length_wordPower] at ht1 ⊢
        omega
      have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
      have hmod1 : (t - u.length) % u.length < u.length := Nat.mod_lt _ hu_pos
      have hmod2 : t % u.length < u.length := Nat.mod_lt _ hu_pos
      calc
        (wordPower u (m + 1))[t] = (u ++ wordPower u m)[t]'ht1 := by simp [wordPower_succ]
        _ = (wordPower u m)[t - u.length]'ht' := List.getElem_append_right hge
        _ = u[(t - u.length) % u.length]'hmod1 := ih (t - u.length) ht'
        _ = u[t % u.length]'hmod2 := by congr 1; exact (Nat.mod_eq_sub_mod hge).symm

private theorem rotate_gcd {A : Type*} (u : List A) (a b : ℕ)
    (ha : u.rotate a = u) (hb : u.rotate b = u) : u.rotate (Nat.gcd a b) = u := by
  induction a, b using Nat.gcd.induction with
  | H0 b => simpa using hb
  | H1 a b ha_pos ih =>
    rw [Nat.gcd_rec]
    have hdiv : b = b % a + a * (b / a) := by rw [Nat.add_comm]; exact (Nat.div_add_mod b a).symm
    have hrot_mul : ∀ m : ℕ, (l : List A) → l.rotate a = l → l.rotate (a * m) = l := by
      intro m l hl
      induction m with
      | zero => simp
      | succ m ihm => rw [Nat.mul_succ, ← List.rotate_rotate, ihm, hl]
    have hmod : u.rotate (b % a) = u := by
      have h1 := hrot_mul (b / a) (u.rotate (b % a)) (by
        rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate, ha])
      rw [List.rotate_rotate, ← hdiv, hb] at h1
      exact h1.symm
    exact ih hmod ha

/-- A nonempty word `u` is primitive iff all its `u.length` cyclic rotations are distinct. -/
theorem Primitive.rotate_inj {u : List A} (hu : Primitive u) {i j : ℕ}
    (hi : i < u.length) (hj : j < u.length) (h : u.rotate i = u.rotate j) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi h.symm (Nat.le_of_not_ge hij)).symm
  by_cases heq : i = j
  · exact heq
  · set k := j - i
    have hk_pos : 0 < k := by omega
    have hk_lt : k < u.length := by omega
    have hrot : u.rotate k = u := by
      have h1 : (u.rotate i).rotate (u.length - i) = (u.rotate j).rotate (u.length - i) :=
        congrArg (fun l => l.rotate (u.length - i)) h
      rw [List.rotate_rotate, List.rotate_rotate] at h1
      have hi1 : i + (u.length - i) = u.length := by omega
      have hj1 : j + (u.length - i) = k + u.length := by omega
      have hlen_rot : (u.rotate k).rotate u.length = u.rotate k := by
        rw [← List.length_rotate u k, List.rotate_length]
      rw [hi1, List.rotate_length, hj1, ← List.rotate_rotate, hlen_rot] at h1
      exact h1.symm
    set d := Nat.gcd k u.length
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left u.length hk_pos
    have hd_dvd_k : d ∣ k := Nat.gcd_dvd_left k u.length
    have hd_dvd_len : d ∣ u.length := Nat.gcd_dvd_right k u.length
    have hd_lt : d < u.length := lt_of_le_of_lt (Nat.le_of_dvd hk_pos hd_dvd_k) hk_lt
    have hrot_d : u.rotate d = u := rotate_gcd u k u.length hrot (List.rotate_length u)
    have hper : ∀ t : ℕ, (htd : t + d < u.length) → u[t + d]'htd = u[t]'(by omega) := by
      intro t htd
      have ht : t < u.length := by omega
      have h1 := rotate_eq_self_getElem hrot_d hu.1 t ht
      rw [← h1]
      congr 1
      exact (Nat.mod_eq_of_lt htd).symm
    set q := u.length / d
    have hq_mul : q * d = u.length := Nat.div_mul_cancel hd_dvd_len
    have hq_gt : 1 < q := by
      by_contra hle
      have : q * d ≤ 1 * d := Nat.mul_le_mul_right d (by omega)
      omega
    have hpow : u = wordPower (u.take d) q := by
      have hu_len_eq : u.length = (wordPower (u.take d) q).length := by
        simp [length_wordPower, List.length_take_of_le (Nat.le_of_lt hd_lt), hq_mul]
      have hud_ne : u.take d ≠ [] := by
        intro he
        have := congrArg List.length he
        simp [List.length_take_of_le (Nat.le_of_lt hd_lt)] at this
        omega
      have hud_len : (u.take d).length = d := List.length_take_of_le (Nat.le_of_lt hd_lt)
      have h_mod_eq : ∀ i : ℕ, (hi : i < u.length) →
          u[i]'hi = u[i % d]'(lt_trans (Nat.mod_lt i hd_pos) hd_lt) := by
        intro i
        induction i using Nat.strong_induction_on with
        | ind i ih =>
          intro hi
          by_cases hid : i < d
          · congr 1
            exact (Nat.mod_eq_of_lt hid).symm
          · have hge : d ≤ i := Nat.le_of_not_lt hid
            have h1 := hper (i - d) (by omega)
            have hsub : i - d + d = i := by omega
            have h1' : u[i]'hi = u[i - d]'(by omega) := by
              calc
                u[i]'hi = u[i - d + d]'(by omega) := by congr 1; omega
                _ = u[i - d]'(by omega) := h1
            have ih1 := ih (i - d) (by omega) (by omega)
            rw [h1', ih1]
            congr 1
            exact (Nat.mod_eq_sub_mod hge).symm
      apply List.ext_getElem hu_len_eq
      intro i hi₁ hi₂
      rw [getElem_wordPower hud_ne q i hi₂, List.getElem_take]
      simp only [hud_len]
      exact h_mod_eq i hi₁
    have := hu.2 (u.take d) q hpow
    omega

end UnborderedAndPrimitive

section OverlapRigidity

variable {A : Type*}

/-- A factor of `wordPower u m` of length `u.length` starting at offset `r` equals `u.rotate (r % u.length)`. -/
theorem take_drop_wordPower_eq_rotate {u : List A} (hu : u ≠ []) (m r : ℕ)
    (hr : r + u.length ≤ (wordPower u m).length) :
    ((wordPower u m).drop r).take u.length = u.rotate (r % u.length) := by
  have hlen : (((wordPower u m).drop r).take u.length).length = (u.rotate (r % u.length)).length := by
    simp only [List.length_take, List.length_drop, List.length_rotate]
    omega
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  simp only [List.getElem_take, List.getElem_drop, List.getElem_rotate]
  have hi_u : i < u.length := by
    simp only [List.length_rotate] at hi₂
    exact hi₂
  have hri : r + i < (wordPower u m).length := by omega
  rw [getElem_wordPower hu m (r + i) hri]
  congr 1
  rw [Nat.add_mod, Nat.mod_eq_of_lt hi_u, Nat.add_comm]

/-- Core overlap lemma for powers of an unbordered word: -/
theorem wordPower_overlap_mod {u w p₁ s₁ p₂ s₂ : List A} {m : ℕ}
    (hu : Unbordered u) (hm : 1 ≤ m)
    (h₁ : p₁ ++ wordPower u m ++ s₁ = w)
    (h₂ : p₂ ++ wordPower u m ++ s₂ = w)
    (hij : p₁.length ≤ p₂.length)
    (hov : p₂.length < p₁.length + (wordPower u m).length) :
    ∃ ℓ : ℕ, ℓ < m ∧ p₂.length - p₁.length = ℓ * u.length ∧
      (w.drop p₁.length).take ((p₂.length - p₁.length) + (wordPower u m).length) =
        wordPower u (m + ℓ) := by
  set d := p₂.length - p₁.length
  have hu_ne : u ≠ [] := hu.1
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
  have hz_len : (wordPower u m).length = m * u.length := length_wordPower u m
  have hd_lt_z : d < (wordPower u m).length := by omega
  have hw_drop1 : (w.drop p₁.length).take (wordPower u m).length = wordPower u m := by
    rw [← h₁, List.append_assoc, List.drop_left' rfl, List.take_left' rfl]
  have hw_drop2 : (w.drop p₂.length).take (wordPower u m).length = wordPower u m := by
    rw [← h₂, List.append_assoc, List.drop_left' rfl, List.take_left' rfl]
  -- First show u.length ∣ d
  have hdvd : u.length ∣ d := by
    set ov := (wordPower u m).length - d
    have hov_pos : 0 < ov := by omega
    by_cases hov_lt : ov < u.length
    · -- Overlap of length ov < u.length gives a border of u of length ov
      have htake_u : u.take ov = (wordPower u m).take ov := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [wordPower_succ, List.take_append_of_le_length (Nat.le_of_lt hov_lt)]
      have hdrop_u : u.drop (u.length - ov) = (wordPower u m).drop ((wordPower u m).length - ov) := by
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [wordPower_succ_right]
        have hlen_suf : (wordPower u m' ++ u).length - ov = (wordPower u m').length + (u.length - ov) := by
          simp only [List.length_append]
          omega
        rw [hlen_suf, List.drop_append]
        have hle1 : (wordPower u m').length ≤ (wordPower u m').length + (u.length - ov) := Nat.le_add_right _ _
        rw [List.drop_of_length_le hle1, List.nil_append, Nat.add_sub_cancel_left]
      have h_ov_eq : (wordPower u m).drop d = (wordPower u m).drop ((wordPower u m).length - ov) := by
        congr 1; omega
      have h_slice1 : (w.drop p₂.length).take ov = (wordPower u m).drop d := by
        have hp2 : p₂.length = p₁.length + d := by omega
        rw [← h₁, List.append_assoc, hp2, ← List.drop_drop, List.drop_left' rfl]
        rw [List.drop_append_of_le_length (Nat.le_of_lt hd_lt_z)]
        have hov_eq : ((wordPower u m).drop d).length = ov := by simp [ov]
        rw [List.take_append_of_le_length (by rw [hov_eq])]
        rw [← hov_eq, List.take_length]
      have h_slice2 : (w.drop p₂.length).take ov = (wordPower u m).take ov := by
        rw [← h₂, List.append_assoc, List.drop_left' rfl, List.take_append_of_le_length (by omega)]
      have hborder : u.take ov = u.drop (u.length - ov) := by
        rw [htake_u, hdrop_u, ← h_ov_eq, ← h_slice1, h_slice2]
      rw [unbordered_iff_take_ne_drop] at hu
      exact absurd hborder (hu.2 ov hov_pos hov_lt)
    · -- Overlap length ov ≥ u.length, so d + u.length ≤ (wordPower u m).length
      have hdu : d + u.length ≤ (wordPower u m).length := by omega
      have h_slice1 : ((w.drop p₂.length).take u.length) = u.rotate (d % u.length) := by
        rw [← take_drop_wordPower_eq_rotate hu_ne m d hdu]
        rw [← hw_drop1]
        have hdrop_eq : (w.drop p₁.length).drop d = w.drop p₂.length := by
          rw [List.drop_drop]; congr 1; omega
        rw [List.drop_take, List.take_take, min_eq_left (by omega), hdrop_eq]
      have h_slice2 : ((w.drop p₂.length).take u.length) = u := by
        rw [← h₂, List.append_assoc, List.drop_left' rfl]
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        rw [wordPower_succ, List.append_assoc, List.take_append_of_le_length (le_refl _)]
        simp
      have hrot : u.rotate 0 = u.rotate (d % u.length) := by
        rw [List.rotate_zero]
        exact h_slice2.symm.trans h_slice1
      have hmod0 : 0 = d % u.length :=
        hu.rotate_inj hu_pos (Nat.mod_lt d hu_pos) hrot
      exact Nat.dvd_of_mod_eq_zero hmod0.symm
  obtain ⟨ℓ, hℓ_eq⟩ := hdvd
  have hℓ_mul : d = ℓ * u.length := by rw [hℓ_eq, Nat.mul_comm]
  have hℓ_lt : ℓ < m := by
    have hlt_mul : ℓ * u.length < m * u.length := by
      calc
        ℓ * u.length = d := hℓ_mul.symm
        _ < (wordPower u m).length := hd_lt_z
        _ = m * u.length := hz_len
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  refine ⟨ℓ, hℓ_lt, hℓ_mul, ?_⟩
  have htake_eq : (w.drop p₁.length).take (d + (wordPower u m).length) =
      (wordPower u m).take d ++ wordPower u m := by
    have hsplit : (w.drop p₁.length).take (d + (wordPower u m).length) =
        (w.drop p₁.length).take d ++ ((w.drop p₁.length).drop d).take (wordPower u m).length := by
      rw [← List.take_add]
    rw [hsplit]
    congr 1
    · rw [← hw_drop1, List.take_take, min_eq_left (Nat.le_of_lt hd_lt_z)]
    · have hdrop_eq : (w.drop p₁.length).drop d = w.drop p₂.length := by
        rw [List.drop_drop]; congr 1; omega
      rw [hdrop_eq, hw_drop2]
  rw [htake_eq]
  have htake_wp : (wordPower u m).take d = wordPower u ℓ := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hℓ_lt)
    rw [hk, wordPower_add, hℓ_mul, ← length_wordPower u ℓ, List.take_left]
  rw [htake_wp, ← wordPower_add, Nat.add_comm ℓ m]

end OverlapRigidity

section Lemma3

variable {A : Type*}

/-- Helper representation of a list of words `ws` containing at least one occurrence of `z`:
splits `ws` at a chosen occurrence into `wsL ++ [z] ++ wsR`. -/
theorem exists_split_of_mem {α : Type*} {ws : List α} {z : α} (hz : z ∈ ws) :
    ∃ wsL wsR : List α, ws = wsL ++ [z] ++ wsR := by
  rcases List.append_of_mem hz with ⟨wsL, wsR, rfl⟩
  exact ⟨wsL, wsR, by simp⟩

/-- When a factorization `ws` over `insert z X` has no `z`, it is a factorization over `X`. -/
theorem mem_X_of_mem_insert_ne {X : Set (List A)} {z : List A} {ws : List (List A)}
    (hws : ∀ x ∈ ws, x ∈ insert z X) (hz : z ∉ ws) : ∀ x ∈ ws, x ∈ X := by
  intro x hx
  rcases hws x hx with rfl | hxX
  · exact absurd hx hz
  · exact hxX

/-- **Step 1 of Lemma 3 (minimal ambiguity):** -/
theorem exists_minimal_ambiguity {X : Set (List A)} {z : List A}
    (hX : IsCode X) (hz : z ≠ []) (hnot : ¬IsCode (insert z X)) :
    ∃ (w : List A) (ws₁ ws₂ : List (List A)),
      (∀ x ∈ ws₁, x ∈ insert z X) ∧
      (∀ x ∈ ws₂, x ∈ insert z X) ∧
      ws₁.flatten = w ∧
      ws₂.flatten = w ∧
      ws₁ ≠ ws₂ ∧
      ∀ (w' : List A) (ws₁' ws₂' : List (List A)),
        w'.length < w.length →
        (∀ x ∈ ws₁', x ∈ insert z X) →
        (∀ x ∈ ws₂', x ∈ insert z X) →
        ws₁'.flatten = w' →
        ws₂'.flatten = w' →
        ws₁' = ws₂' := by
  classical
  have hne : ∀ x ∈ insert z X, x ≠ [] := by
    rintro x (rfl | hx)
    · exact hz
    · exact hX.1 x hx
  have hex : ∃ n : ℕ, ∃ (w : List A) (ws₁ ws₂ : List (List A)),
      w.length = n ∧ (∀ x ∈ ws₁, x ∈ insert z X) ∧ (∀ x ∈ ws₂, x ∈ insert z X) ∧
      ws₁.flatten = w ∧ ws₂.flatten = w ∧ ws₁ ≠ ws₂ := by
    by_contra hall
    apply hnot
    refine ⟨hne, fun ws₁ ws₂ h₁ h₂ heq => ?_⟩
    by_contra hne_ws
    exact hall ⟨ws₁.flatten.length, ws₁.flatten, ws₁, ws₂, rfl, h₁, h₂, rfl, heq.symm, hne_ws⟩
  let n₀ := Nat.find hex
  obtain ⟨w, ws₁, ws₂, hw_len, h₁, h₂, hf₁, hf₂, hne_ws⟩ := Nat.find_spec hex
  refine ⟨w, ws₁, ws₂, h₁, h₂, hf₁, hf₂, hne_ws, fun w' ws₁' ws₂' hlt h₁' h₂' hf₁' hf₂' => ?_⟩
  by_contra hne'
  have : w'.length < n₀ := by omega
  exact Nat.find_min hex this ⟨w', ws₁', ws₂', rfl, h₁', h₂', hf₁', hf₂', hne'⟩

private theorem not_mem_of_disjoint_blocks {A : Type*} (z : List A) (hz_ne : z ≠ [])
    (ws : List (List A)) (i : ℕ) (hlen : i + z.length ≤ ws.flatten.length)
    (hdisj : ∀ wsL wsR : List (List A), ws = wsL ++ [z] ++ wsR →
      wsL.flatten.length + z.length ≤ i ∨ i + z.length ≤ wsL.flatten.length) :
    ∃ wsM : List (List A), (∀ x ∈ wsM, x ≠ z ∧ x ∈ ws) ∧
      IsFactor ((ws.flatten.drop i).take z.length) wsM.flatten := by
  induction ws generalizing i with
  | nil =>
    simp at hlen
    exact ⟨[], by simp, by simp [IsFactor]⟩
  | cons x xs ih =>
    by_cases hxz : x = z
    · have h0 := hdisj [] xs (by simp [hxz])
      simp only [List.flatten_nil, List.length_nil, Nat.zero_add] at h0
      rcases h0 with hle | hle
      · have hi_ge : x.length ≤ i := by rw [hxz]; exact hle
        have hlen' : (i - x.length) + z.length ≤ xs.flatten.length := by
          simp only [List.flatten_cons, List.length_append] at hlen
          omega
        have hdisj' : ∀ wsL wsR : List (List A), xs = wsL ++ [z] ++ wsR →
            wsL.flatten.length + z.length ≤ i - x.length ∨ i - x.length + z.length ≤ wsL.flatten.length := by
          intro wsL wsR hxs
          have := hdisj (x :: wsL) wsR (by simp [hxs])
          simp only [List.flatten_cons, List.length_append] at this
          omega
        obtain ⟨wsM, hwsM, hfac⟩ := ih (i - x.length) hlen' hdisj'
        refine ⟨wsM, fun y hy => ⟨(hwsM y hy).1, List.mem_cons_of_mem _ (hwsM y hy).2⟩, ?_⟩
        rw [List.flatten_cons, List.drop_append]
        simp only [List.drop_of_length_le hi_ge, List.nil_append]
        exact hfac
      · have hz_pos : 0 < z.length := List.length_pos_of_ne_nil hz_ne
        omega
    · by_cases hix : x.length ≤ i
      · have hlen' : (i - x.length) + z.length ≤ xs.flatten.length := by
          simp only [List.flatten_cons, List.length_append] at hlen
          omega
        have hdisj' : ∀ wsL wsR : List (List A), xs = wsL ++ [z] ++ wsR →
            wsL.flatten.length + z.length ≤ i - x.length ∨ i - x.length + z.length ≤ wsL.flatten.length := by
          intro wsL wsR hxs
          have := hdisj (x :: wsL) wsR (by simp [hxs])
          simp only [List.flatten_cons, List.length_append] at this
          omega
        obtain ⟨wsM, hwsM, hfac⟩ := ih (i - x.length) hlen' hdisj'
        refine ⟨wsM, fun y hy => ⟨(hwsM y hy).1, List.mem_cons_of_mem _ (hwsM y hy).2⟩, ?_⟩
        rw [List.flatten_cons, List.drop_append]
        simp only [List.drop_of_length_le hix, List.nil_append]
        exact hfac
      · clear ih
        have hxi : i < x.length := Nat.lt_of_not_ge hix
        have hsplit_first : ∃ ys₁ ys₂ : List (List A), (∀ y ∈ ys₁, y ≠ z) ∧
            (ys₂ = [] ∨ ∃ ys₂', ys₂ = z :: ys₂') ∧ x :: xs = ys₁ ++ ys₂ := by
          have aux : ∀ l : List (List A), ∃ l₁ l₂ : List (List A),
              (∀ y ∈ l₁, y ≠ z) ∧ (l₂ = [] ∨ ∃ l₂', l₂ = z :: l₂') ∧ l = l₁ ++ l₂ := by
            intro l
            induction l with
            | nil => exact ⟨[], [], by simp, Or.inl rfl, rfl⟩
            | cons a as iha =>
              by_cases haz : a = z
              · subst haz
                exact ⟨[], a :: as, by simp, Or.inr ⟨as, rfl⟩, rfl⟩
              · rcases iha with ⟨l₁, l₂, hl₁, hl₂, rfl⟩
                exact ⟨a :: l₁, l₂, fun y hy => by rcases List.mem_cons.mp hy with rfl | hy; exact haz; exact hl₁ y hy, hl₂, rfl⟩
          exact aux (x :: xs)
        rcases hsplit_first with ⟨ys₁, ys₂, hys₁_ne, hys₂_eq, heq_list⟩
        have hys₁_sub : ∀ y ∈ ys₁, y ∈ x :: xs := fun y hy => by rw [heq_list]; exact List.mem_append_left _ hy
        have hys₁_ne_nil : ys₁ ≠ [] := by
          intro hnil
          subst hnil
          simp only [List.nil_append] at heq_list
          rcases hys₂_eq with rfl | ⟨ys₂', rfl⟩
          · simp at heq_list
          · injection heq_list with hxz'
            exact hxz hxz'
        have hlen_ys₁ : i + z.length ≤ ys₁.flatten.length := by
          rcases hys₂_eq with rfl | ⟨ys₂', rfl⟩
          · rw [heq_list, List.append_nil] at hlen; exact hlen
          · have h0 := hdisj ys₁ ys₂' (by simpa [List.append_assoc] using heq_list)
            rcases h0 with hle | hle
            · obtain ⟨y₀, ys₁', hy₀⟩ : ∃ y₀ ys₁', ys₁ = y₀ :: ys₁' := List.exists_cons_of_ne_nil hys₁_ne_nil
              rw [hy₀] at heq_list
              injection heq_list with hyx
              have hyx' : y₀ = x := hyx.symm
              have hlen_ge : x.length ≤ ys₁.flatten.length := by
                rw [hy₀, hyx', List.flatten_cons, List.length_append]
                omega
              omega
            · exact hle
        refine ⟨ys₁, fun y hy => ⟨hys₁_ne y hy, hys₁_sub y hy⟩, ?_⟩
        have hflat : (x :: xs).flatten = ys₁.flatten ++ ys₂.flatten := by
          rw [heq_list, List.flatten_append]
        have hi_le_ys₁ : i ≤ ys₁.flatten.length := by omega
        have hdrop_len : z.length ≤ (ys₁.flatten.drop i).length := by
          rw [List.length_drop]; omega
        rw [hflat, List.drop_append_of_le_length hi_le_ys₁, List.take_append_of_le_length hdrop_len]
        exact ⟨ys₁.flatten.take i, ys₁.flatten.drop (i + z.length), by
          rw [List.append_assoc]
          have htake_drop_eq : (ys₁.flatten.drop i).take z.length ++ ys₁.flatten.drop (i + z.length) =
              ys₁.flatten.drop i := by
            have hd : ys₁.flatten.drop (i + z.length) = (ys₁.flatten.drop i).drop z.length := by
              rw [List.drop_drop, Nat.add_comm]
            rw [hd, List.take_append_drop]
          rw [htake_drop_eq, List.take_append_drop]⟩

/-- **Step 2 of Lemma 3 (forced overlap of `z`-occurrences):** -/
theorem minimal_ambiguity_overlapping_copies {X : Set (List A)} {z : List A}
    (hX : IsCode X) (hz_ne : z ≠ []) (hz_not_fact : z ∉ Fact (WordMonoid X))
    {w : List A} {ws₁ ws₂ : List (List A)}
    (h₁ : ∀ x ∈ ws₁, x ∈ insert z X) (h₂ : ∀ x ∈ ws₂, x ∈ insert z X)
    (hf₁ : ws₁.flatten = w) (hf₂ : ws₂.flatten = w) (hne : ws₁ ≠ ws₂) :
    ∃ (ws₁L ws₁R ws₂L ws₂R : List (List A)),
      ws₁ = ws₁L ++ [z] ++ ws₁R ∧
      ws₂ = ws₂L ++ [z] ++ ws₂R ∧
      ws₁L.flatten.length < ws₂L.flatten.length + z.length ∧
      ws₂L.flatten.length < ws₁L.flatten.length + z.length := by
  classical
  have hz_mem_either : z ∈ ws₁ ∨ z ∈ ws₂ := by
    by_contra hneither
    rw [not_or] at hneither
    have h₁X := mem_X_of_mem_insert_ne h₁ hneither.1
    have h₂X := mem_X_of_mem_insert_ne h₂ hneither.2
    exact hne (hX.unique h₁X h₂X (hf₁.trans hf₂.symm))
  have hno_disj : ∀ (wsₐ ws_b : List (List A)) (wsₐL wsₐR : List (List A)),
      (∀ x ∈ ws_b, x ∈ insert z X) →
      wsₐ.flatten = ws_b.flatten →
      wsₐ = wsₐL ++ [z] ++ wsₐR →
      (∀ ws_bL ws_bR : List (List A), ws_b = ws_bL ++ [z] ++ ws_bR →
        ws_bL.flatten.length + z.length ≤ wsₐL.flatten.length ∨
        wsₐL.flatten.length + z.length ≤ ws_bL.flatten.length) →
      False := by
    intro wsₐ ws_b wsₐL wsₐR hb hflat ha hdisj
    set i := wsₐL.flatten.length
    have hlen : i + z.length ≤ ws_b.flatten.length := by
      rw [← hflat, ha]
      simp [i]
    obtain ⟨wsM, hwsM, hfac⟩ := not_mem_of_disjoint_blocks z hz_ne ws_b i hlen hdisj
    have hslice : (ws_b.flatten.drop i).take z.length = z := by
      rw [← hflat, ha]
      simp [i]
    rw [hslice] at hfac
    have hwsM_X : ∀ x ∈ wsM, x ∈ X := fun x hx => by
      rcases hb x (hwsM x hx).2 with rfl | hxX
      · exact absurd rfl (hwsM x hx).1
      · exact hxX
    exact hz_not_fact ⟨wsM.flatten, ⟨wsM, hwsM_X, rfl⟩, hfac⟩
  rcases hz_mem_either with hz₁ | hz₂
  · obtain ⟨ws₁L, ws₁R, hws₁⟩ := exists_split_of_mem hz₁
    by_contra hno
    push Not at hno
    exact hno_disj ws₁ ws₂ ws₁L ws₁R h₂ (hf₁.trans hf₂.symm) hws₁
      (fun ws₂L ws₂R hws₂ => by
        by_cases hlt : ws₁L.flatten.length < ws₂L.flatten.length + z.length
        · exact Or.inr (hno ws₁L ws₁R ws₂L ws₂R hws₁ hws₂ hlt)
        · exact Or.inl (Nat.le_of_not_lt hlt))
  · obtain ⟨ws₂L, ws₂R, hws₂⟩ := exists_split_of_mem hz₂
    by_contra hno
    push Not at hno
    exact hno_disj ws₂ ws₁ ws₂L ws₂R h₁ (hf₂.trans hf₁.symm) hws₂
      (fun ws₁L ws₁R hws₁ => by
        by_cases hlt : ws₁L.flatten.length < ws₂L.flatten.length + z.length
        · exact Or.inl (hno ws₁L ws₁R ws₂L ws₂R hws₁ hws₂ hlt)
        · exact Or.inr (Nat.le_of_not_lt hlt))

/-- **Step 3 of Lemma 3 (deletion / insertion reduction for overlapping `z = u^m`):** -/
theorem overlapping_wordPower_delete_eq {u : List A} {m ℓ : ℕ}
    (_hm : 1 ≤ m) (hℓ : ℓ < m)
    {ws₁L ws₁R ws₂L ws₂R : List (List A)}
    (heq : (ws₁L ++ [wordPower u m] ++ ws₁R).flatten =
           (ws₂L ++ [wordPower u m] ++ ws₂R).flatten)
    (hij : ws₁L.flatten.length ≤ ws₂L.flatten.length)
    (hdiff : ws₂L.flatten.length - ws₁L.flatten.length = ℓ * u.length) :
    ws₂L.flatten = ws₁L.flatten ++ wordPower u ℓ ∧
    ws₁R.flatten = wordPower u ℓ ++ ws₂R.flatten ∧
    (ws₁L ++ ws₁R).flatten = (ws₂L ++ ws₂R).flatten := by
  simp only [List.flatten_append, List.flatten_singleton, List.append_assoc] at heq
  set d := ws₂L.flatten.length - ws₁L.flatten.length
  have hlen_d : d = (wordPower u ℓ).length := by
    rw [length_wordPower, hdiff]
  have htake_eq : (ws₁L.flatten ++ (wordPower u m ++ ws₁R.flatten)).take ws₂L.flatten.length = ws₂L.flatten := by
    rw [heq, List.take_left' rfl]
  have h_wp_take : (wordPower u m).take d = wordPower u ℓ := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hℓ)
    rw [hk, wordPower_add, hlen_d, List.take_left]
  have h2L : ws₂L.flatten = ws₁L.flatten ++ wordPower u ℓ := by
    rw [← htake_eq, List.take_append]
    have h1 : ws₁L.flatten.take ws₂L.flatten.length = ws₁L.flatten :=
      List.take_of_length_le hij
    have hle_wp : d ≤ (wordPower u m).length := by
      rw [hlen_d, length_wordPower, length_wordPower]
      exact Nat.mul_le_mul_right u.length (Nat.le_of_lt hℓ)
    rw [h1, List.take_append_of_le_length hle_wp]
    exact congrArg (ws₁L.flatten ++ ·) h_wp_take
  have h1R : ws₁R.flatten = wordPower u ℓ ++ ws₂R.flatten := by
    rw [h2L, List.append_assoc] at heq
    have hcancel := List.append_cancel_left heq
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hℓ)
    have hm_split : wordPower u m = wordPower u ℓ ++ wordPower u k := by
      rw [hk, wordPower_add]
    have hm_split_r : wordPower u m = wordPower u k ++ wordPower u ℓ := by
      rw [hk, Nat.add_comm, wordPower_add]
    rw [hm_split, List.append_assoc] at hcancel
    have hcancel2 := List.append_cancel_left hcancel
    rw [← hm_split, hm_split_r, List.append_assoc] at hcancel2
    exact List.append_cancel_left hcancel2
  refine ⟨h2L, h1R, ?_⟩
  simp only [List.flatten_append, h2L, h1R, List.append_assoc]

/-- Helper for the `i = j` (`ℓ = 0`) case of Lemma 3: if two splits of the same nonempty-word
factorization have identical prefix flattenings, the splits themselves are identical. -/
theorem eq_of_append_eq_of_flatten_eq {X : Set (List A)} (hX_ne : ∀ x ∈ X, x ≠ [])
    {ws₁L ws₁R ws₂L ws₂R : List (List A)}
    (h₁L : ∀ x ∈ ws₁L, x ∈ X) (h₂L : ∀ x ∈ ws₂L, x ∈ X)
    (hdel : ws₁L ++ ws₁R = ws₂L ++ ws₂R)
    (hflat : ws₁L.flatten = ws₂L.flatten) :
    ws₁L = ws₂L ∧ ws₁R = ws₂R := by
  rcases List.append_eq_append_iff.mp hdel with ⟨mid, h2L, h1R⟩ | ⟨mid, h1L', h2R⟩
  · have hmid_flat : mid.flatten = [] := by
      have h1 : ws₁L.flatten ++ mid.flatten = ws₁L.flatten ++ [] := by
        rw [← List.flatten_append, ← h2L, hflat, List.append_nil]
      exact List.append_cancel_left h1
    have hmid_nil : mid = [] := by
      cases mid with
      | nil => rfl
      | cons y ys =>
        have hy : y ∈ ws₂L := by rw [h2L]; simp
        have hne : y ≠ [] := hX_ne y (h₂L y hy)
        simp only [List.flatten_cons, List.append_eq_nil_iff] at hmid_flat
        exact absurd hmid_flat.1 hne
    subst hmid_nil
    simp at h2L h1R
    exact ⟨h2L.symm, h1R⟩
  · have hmid_flat : mid.flatten = [] := by
      have h1 : ws₂L.flatten ++ mid.flatten = ws₂L.flatten ++ [] := by
        rw [← List.flatten_append, ← h1L', hflat, List.append_nil]
      exact List.append_cancel_left h1
    have hmid_nil : mid = [] := by
      cases mid with
      | nil => rfl
      | cons y ys =>
        have hy : y ∈ ws₁L := by rw [h1L']; simp
        have hne : y ≠ [] := hX_ne y (h₁L y hy)
        simp only [List.flatten_cons, List.append_eq_nil_iff] at hmid_flat
        exact absurd hmid_flat.1 hne
    subst hmid_nil
    simp at h1L' h2R
    exact ⟨h1L', h2R.symm⟩

/-- **Step 4 of Lemma 3 (Cut-index recovery and `i < j` contradiction):** -/
theorem wordPower_mem_fact_of_cut_diff {X : Set (List A)} {u : List A} {m ℓ : ℕ}
    (_hX : IsCode X) (hu : u ≠ []) (hℓpos : 0 < ℓ) (hℓm : ℓ < m)
    {ws₁L ws₁R ws₂L ws₂R : List (List A)}
    (h₂L : ∀ x ∈ ws₂L, x ∈ insert (wordPower u m) X)
    (hdel : ws₁L ++ ws₁R = ws₂L ++ ws₂R)
    (hflat : ws₂L.flatten = ws₁L.flatten ++ wordPower u ℓ) :
    wordPower u m ∈ Fact (WordMonoid X) := by
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
  have hlen_lt : ws₁L.flatten.length < ws₂L.flatten.length := by
    rw [hflat, List.length_append, length_wordPower]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hℓpos hu_pos)
  have hprefix : ∃ mid : List (List A), ws₂L = ws₁L ++ mid := by
    rcases List.append_eq_append_iff.mp hdel with ⟨mid, h2L, _⟩ | ⟨mid, h1L', _⟩
    · exact ⟨mid, h2L⟩
    · have := congrArg (fun l : List (List A) => l.flatten.length) h1L'
      simp only [List.flatten_append, List.length_append] at this
      omega
  rcases hprefix with ⟨mid, rfl⟩
  have hmid_flat : mid.flatten = wordPower u ℓ := by
    rw [List.flatten_append] at hflat
    exact List.append_cancel_left hflat
  have hmid_X : ∀ x ∈ mid, x ∈ X := by
    intro x hx
    have hx_ins := h₂L x (List.mem_append_right ws₁L hx)
    rcases hx_ins with rfl | hxX
    · have hle : (wordPower u m).length ≤ mid.flatten.length := by
        rcases List.append_of_mem hx with ⟨a, b, rfl⟩
        simp only [List.flatten_append, List.flatten_cons, List.length_append]
        omega
      rw [hmid_flat, length_wordPower, length_wordPower] at hle
      have hlt_mul : ℓ * u.length < m * u.length := Nat.mul_lt_mul_of_pos_right hℓm hu_pos
      omega
    · exact hxX
  have hℓ_mem : wordPower u ℓ ∈ WordMonoid X := ⟨mid, hmid_X, hmid_flat⟩
  have hmℓ_mem : wordPower u (m * ℓ) ∈ WordMonoid X := by
    have : ∀ k : ℕ, wordPower u (k * ℓ) ∈ WordMonoid X := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, wordPower_add]
        exact append_mem_wordMonoid ih hℓ_mem
    exact this m
  refine ⟨wordPower u (m * ℓ), hmℓ_mem, ?_⟩
  have hm_le : m ≤ m * ℓ := Nat.le_mul_of_pos_right m hℓpos
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm_le
  rw [hk, wordPower_add]
  exact isFactor_append_left _ _

/-- **Lemma 3** (manuscript):
Let `X` be a code, `u` be unbordered, and `m ≥ 1`.
If `u^m ∉ Fact (X*)`, then `X ∪ {u^m}` is a code. -/
theorem isCode_insert_wordPower_of_unbordered {X : Set (List A)} {u : List A} {m : ℕ}
    (hX : IsCode X) (hu : Unbordered u) (hm : 1 ≤ m)
    (hnot : wordPower u m ∉ Fact (WordMonoid X)) :
    IsCode (insert (wordPower u m) X) := by
  by_contra hnot_code
  have hz_ne : wordPower u m ≠ [] := wordPower_ne_nil hu.1 hm
  obtain ⟨w, ws₁, ws₂, h₁, h₂, hf₁, hf₂, hne, hmin⟩ :=
    exists_minimal_ambiguity hX hz_ne hnot_code
  obtain ⟨ws₁L, ws₁R, ws₂L, ws₂R, hws₁, hws₂, hov₁, hov₂⟩ :=
    minimal_ambiguity_overlapping_copies hX hz_ne hnot h₁ h₂ hf₁ hf₂ hne
  wlog hij : ws₁L.flatten.length ≤ ws₂L.flatten.length generalizing ws₁ ws₂ ws₁L ws₁R ws₂L ws₂R
  · exact this ws₂ ws₁ h₂ h₁ hf₂ hf₁ hne.symm
      ws₂L ws₂R ws₁L ws₁R hws₂ hws₁ hov₂ hov₁ (Nat.le_of_not_ge hij)
  have hsplit1 : ws₁L.flatten ++ wordPower u m ++ ws₁R.flatten = w := by
    rw [← hf₁, hws₁]; simp [List.append_assoc]
  have hsplit2 : ws₂L.flatten ++ wordPower u m ++ ws₂R.flatten = w := by
    rw [← hf₂, hws₂]; simp [List.append_assoc]
  obtain ⟨ℓ, hℓm, hdiff, _⟩ := wordPower_overlap_mod hu hm hsplit1 hsplit2 hij hov₂
  have heq_flat : (ws₁L ++ [wordPower u m] ++ ws₁R).flatten =
      (ws₂L ++ [wordPower u m] ++ ws₂R).flatten := by
    rw [← hws₁, ← hws₂, hf₁, hf₂]
  obtain ⟨hflat2L, _, hdel_flat⟩ := overlapping_wordPower_delete_eq hm hℓm heq_flat hij hdiff
  have hdel_len : (ws₁L ++ ws₁R).flatten.length < w.length := by
    have hlen_eq : w.length = (ws₁L ++ ws₁R).flatten.length + (wordPower u m).length := by
      rw [← hf₁, hws₁]
      simp only [List.flatten_append, List.flatten_singleton, List.length_append]
      omega
    have hz_pos : 0 < (wordPower u m).length := List.length_pos_of_ne_nil hz_ne
    omega
  have h₁del : ∀ x ∈ ws₁L ++ ws₁R, x ∈ insert (wordPower u m) X := fun x hx => by
    apply h₁ x
    rw [hws₁]
    rcases List.mem_append.mp hx with hx | hx <;> simp [hx]
  have h₂del : ∀ x ∈ ws₂L ++ ws₂R, x ∈ insert (wordPower u m) X := fun x hx => by
    apply h₂ x
    rw [hws₂]
    rcases List.mem_append.mp hx with hx | hx <;> simp [hx]
  have hdel : ws₁L ++ ws₁R = ws₂L ++ ws₂R :=
    hmin (ws₁L ++ ws₁R).flatten (ws₁L ++ ws₁R) (ws₂L ++ ws₂R) hdel_len h₁del h₂del rfl hdel_flat.symm
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    simp only [wordPower_zero, List.append_nil] at hflat2L
    have h_ne_ins : ∀ x ∈ insert (wordPower u m) X, x ≠ [] := by
      rintro x (rfl | hx)
      · exact hz_ne
      · exact hX.1 x hx
    obtain ⟨hL_eq, hR_eq⟩ := eq_of_append_eq_of_flatten_eq h_ne_ins
      (fun x hx => h₁ x (by rw [hws₁]; simp [hx]))
      (fun x hx => h₂ x (by rw [hws₂]; simp [hx]))
      hdel hflat2L.symm
    apply hne
    rw [hws₁, hws₂, hL_eq, hR_eq]
  · have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
    exact absurd (wordPower_mem_fact_of_cut_diff hX hu.1 hℓpos hℓm
      (fun x hx => h₂ x (by rw [hws₂]; simp [hx])) hdel hflat2L) hnot

end Lemma3

end PeriodicShiftCodes
