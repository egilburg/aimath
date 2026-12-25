module

public import PeriodicShiftCodes.Overlap
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Least Period Words and Lyndon Unborderedness

This module formalizes the Lyndon-word step in Section 4 of the manuscript:
1. Every periodic sequence `f : ℤ → A` admits a positive **least period** `p ≥ 1`,
   and its period word `u₀ = seqBlock f 0 p` is primitive (`Primitive u₀`).
2. Given `[LinearOrder A]`, any primitive word `u₀` has a lexicographically least
   cyclic rotation `u = u₀.rotate k`, which is a Lyndon word (`IsLyndon u`).
3. Every Lyndon word is unbordered (`IsLyndon.unbordered`, Lothaire Proposition 5.1.2).
4. Lifting from `[LinearOrder A]` to `[Fintype A]` by transferring the standard order on
   `Fin (Fintype.card A)` along `Fintype.equivFin A` yields `exists_unbordered_least_period_word`:
   for any `[Fintype A]` and periodic `f : ℤ → A`, there exist `p ≥ 1`, an unbordered
   period word `u` of length `p` (occurring as `seqBlock f k p`), such that `p` is the
   least period of `f` and `ShiftFact (PeriodicOrbit f)` consists of all factors of powers
   of `u`.
-/

set_option autoImplicit false

namespace PeriodicShiftCodes

section LeastPeriod

variable {A : Type*}

/-- `IsLeastPeriod f p` asserts that `p` is the smallest positive period of `f : ℤ → A`. -/
def IsLeastPeriod (f : ℤ → A) (p : ℕ) : Prop :=
  HasSeqPeriod f p ∧ ∀ q : ℕ, HasSeqPeriod f q → p ≤ q

/-- Any periodic sequence `f : ℤ → A` has a least period `p ≥ 1`. -/
theorem exists_leastPeriod {f : ℤ → A} (hf : IsPeriodic f) :
    ∃ p : ℕ, IsLeastPeriod f p := by
  classical
  exact ⟨Nat.find hf, Nat.find_spec hf, fun q hq => Nat.find_min' hf hq⟩

/-- A period `p` of `f` divides? Rather, if `p` is the least period and `q` is any period
of `f`, then `p ∣ q`. (Useful for `p = 1` or proving primitivity of `seqBlock f k p`.) -/
theorem IsLeastPeriod.dvd_of_hasSeqPeriod {f : ℤ → A} {p q : ℕ}
    (hp : IsLeastPeriod f p) (hq : HasSeqPeriod f q) : p ∣ q := by
  by_contra hdvd
  have hmod_pos : 0 < q % p := Nat.pos_of_ne_zero (fun h => hdvd (Nat.dvd_of_mod_eq_zero h))
  have hmod_lt : q % p < p := Nat.mod_lt q hp.1.1
  have hper_mod : HasSeqPeriod f (q % p) := by
    refine ⟨hmod_pos, fun n => ?_⟩
    have hmul : ∀ m : ℕ, ∀ x : ℤ, f (x + (m * p : ℕ)) = f x := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ihm =>
        intro x
        rw [Nat.succ_mul, Int.natCast_add, ← add_assoc, hp.1.2, ihm x]
    have h1 := hq.2 n
    have h2 : n + (q : ℤ) = (n + ((q % p : ℕ) : ℤ)) + (((q / p) * p : ℕ) : ℤ) := by
      have hdiv : q = (q / p) * p + q % p := by rw [Nat.mul_comm]; exact (Nat.div_add_mod q p).symm
      omega
    rw [h2, hmul] at h1
    exact h1
  have hle := hp.2 (q % p) hper_mod
  omega

/-- If `p` is the least period of `f`, then for every starting index `k : ℤ`,
the period word `seqBlock f k p` is primitive. -/
theorem IsLeastPeriod.primitive_seqBlock {f : ℤ → A} {p : ℕ}
    (hp : IsLeastPeriod f p) (k : ℤ) :
    Primitive (seqBlock f k p) := by
  have hne : seqBlock f k p ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [length_seqBlock, List.length_nil] at this
    have := hp.1.1
    omega
  refine ⟨hne, fun v d hd => ?_⟩
  rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd1
  · have : d = 0 := by omega
    subst this
    simp at hd
    exact absurd hd hne
  · rfl
  · by_cases hv : v = []
    · subst hv
      have hnil : ∀ n : ℕ, wordPower ([] : List A) n = [] := by
        intro n; induction n with | zero => simp | succ n ih => simp [wordPower_succ, ih]
      rw [hnil] at hd
      exact absurd hd hne
    · have hv_pos : 0 < v.length := List.length_pos_of_ne_nil hv
      have hlen : p = d * v.length := by
        have := congrArg List.length hd
        simpa [length_wordPower] using this
      have hv_lt : v.length < p := by
        rw [hlen]
        calc
          v.length = 1 * v.length := (Nat.one_mul _).symm
          _ < d * v.length := Nat.mul_lt_mul_of_pos_right hd1 hv_pos
      have hv_per : HasSeqPeriod f v.length := by
        refine ⟨hv_pos, fun n => ?_⟩
        have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.1.1
        set q : ℤ := (n - k) / (p : ℤ)
        set r : ℤ := (n - k) % (p : ℤ)
        have hr_nn : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hp_pos)
        have hr_lt : r < p := Int.emod_lt_of_pos _ hp_pos
        have hdiv : (p : ℤ) * q + r = n - k := Int.mul_ediv_add_emod (n - k) p
        have hn_eq : n = k + r + q * (p : ℤ) := by
          have : q * (p : ℤ) = (p : ℤ) * q := Int.mul_comm q p
          omega
        have happly_mul : ∀ x : ℤ, ∀ t : ℤ, f (x + t * (p : ℤ)) = f x := by
          intro x t
          induction t using Int.induction_on with
          | zero => simp
          | succ t ih =>
            have heq : x + ((t : ℤ) + 1) * (p : ℤ) = (x + (t : ℤ) * (p : ℤ)) + (p : ℤ) := by
              rw [Int.add_mul, Int.one_mul, Int.add_assoc]
            rw [heq, hp.1.2, ih]
          | pred t ih =>
            have heq : x + (-(t : ℤ)) * (p : ℤ) = x + (-(t : ℤ) - 1) * (p : ℤ) + (p : ℤ) := by
              rw [Int.sub_mul, Int.one_mul]; omega
            have hstep := hp.1.2 (x + (-(t : ℤ) - 1) * (p : ℤ))
            rw [← heq, ih] at hstep
            exact hstep.symm
        set r_nat : ℕ := r.toNat
        have hr_cast : (r_nat : ℤ) = r := Int.toNat_of_nonneg hr_nn
        have hr_nat_lt : r_nat < p := by omega
        have hfn : f n = f (k + (r_nat : ℤ)) := by
          rw [hn_eq, ← hr_cast]
          exact happly_mul (k + (r_nat : ℤ)) q
        have hfn_v : f (n + (v.length : ℤ)) = f (k + ((r_nat + v.length : ℕ) : ℤ)) := by
          have hadd : n + (v.length : ℤ) = k + ((r_nat + v.length : ℕ) : ℤ) + q * (p : ℤ) := by
            rw [hn_eq, ← hr_cast]; push_cast; omega
          rw [hadd]
          exact happly_mul _ q
        by_cases hrv : r_nat + v.length < p
        · have h1 : f (k + (r_nat : ℤ)) = (seqBlock f k p)[r_nat]'(by simp [hr_nat_lt]) := by
            simp [seqBlock]
          have h2 : f (k + ((r_nat + v.length : ℕ) : ℤ)) = (seqBlock f k p)[r_nat + v.length]'(by simp [hrv]) := by
            simp [seqBlock]
          rw [hfn, hfn_v, h1, h2]
          have hd_len : (wordPower v d).length = p := by rw [← hd, length_seqBlock]
          have hget1 : (seqBlock f k p)[r_nat]'(by simp [hr_nat_lt]) = (wordPower v d)[r_nat]'(by omega) := by
            congr 1
          have hget2 : (seqBlock f k p)[r_nat + v.length]'(by simp [hrv]) =
              (wordPower v d)[r_nat + v.length]'(by omega) := by
            congr 1
          rw [hget1, hget2, getElem_wordPower hv d _ (by omega), getElem_wordPower hv d _ (by omega)]
          congr 1
          simp [Nat.add_mod_right]
        · have hge : p ≤ r_nat + v.length := Nat.le_of_not_lt hrv
          have hlt2 : r_nat + v.length - p < p := by omega
          have hfn_v2 : f (k + ((r_nat + v.length : ℕ) : ℤ)) = f (k + ((r_nat + v.length - p : ℕ) : ℤ)) := by
            have hadd : k + ((r_nat + v.length : ℕ) : ℤ) = (k + ((r_nat + v.length - p : ℕ) : ℤ)) + (p : ℤ) := by
              omega
            rw [hadd]
            exact hp.1.2 _
          have h1 : f (k + (r_nat : ℤ)) = (seqBlock f k p)[r_nat]'(by simp [hr_nat_lt]) := by
            simp [seqBlock]
          have h2 : f (k + ((r_nat + v.length - p : ℕ) : ℤ)) =
              (seqBlock f k p)[r_nat + v.length - p]'(by simp [hlt2]) := by
            simp [seqBlock]
          rw [hfn, hfn_v, hfn_v2, h1, h2]
          have hd_len : (wordPower v d).length = p := by rw [← hd, length_seqBlock]
          have hget1 : (seqBlock f k p)[r_nat]'(by simp [hr_nat_lt]) = (wordPower v d)[r_nat]'(by omega) := by
            congr 1
          have hget2 : (seqBlock f k p)[r_nat + v.length - p]'(by simp [hlt2]) =
              (wordPower v d)[r_nat + v.length - p]'(by omega) := by
            congr 1
          rw [hget1, hget2, getElem_wordPower hv d _ (by omega), getElem_wordPower hv d _ (by omega)]
          congr 1
          have hp_dvd : v.length ∣ p := ⟨d, by rw [hlen, Nat.mul_comm]⟩
          have hmod_eq : (r_nat + v.length - p) % v.length = r_nat % v.length := by
            rcases hp_dvd with ⟨c, hc⟩
            have hsub_add : (r_nat + v.length - p) + p = r_nat + v.length := by omega
            have hmod1 : ((r_nat + v.length - p) + p) % v.length = (r_nat + v.length - p) % v.length := by
              rw [Nat.add_mod, hc, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
            rw [← hmod1, hsub_add, Nat.add_mod_right]
          exact hmod_eq
      have := hp.2 v.length hv_per
      omega

end LeastPeriod

section LyndonWords

variable {A : Type*} [LinearOrder A]

/-- Helper for lexicographic order on lists of equal length:
if `a ++ b < c ++ d` with `a.length = c.length` and `a ≠ c`, then `a < c`. -/
theorem lex_lt_prefix_of_length_eq {a b c d : List A}
    (hlen : a.length = c.length) (hne : a ≠ c) (hlt : a ++ b < c ++ d) : a < c := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases c with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append] at hlt
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact List.Lex.rel hxy
      · have hne' : xs ≠ ys := fun h => hne (by rw [h])
        cases hlt with
        | cons hlt' => exact List.Lex.cons (ih hlen hne' hlt')
        | rel hlt' => exact absurd hlt' (lt_irrefl x)
      · cases hlt with
        | rel hlt' => exact absurd (lt_trans hlt' hyx) (lt_irrefl x)
        | cons _ => exact absurd rfl (ne_of_gt hyx)

/-- Helper for lexicographic order: if `a < c` with `a.length = c.length`, then `a ++ b < c ++ d`. -/
theorem lex_append_lt_of_lt_length_eq {a b c d : List A}
    (hlen : a.length = c.length) (hlt : a < c) : a ++ b < c ++ d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact absurd hlt (lt_irrefl [])
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases c with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append]
      cases hlt with
      | rel hxy => exact List.Lex.rel hxy
      | cons hxs => exact List.Lex.cons (ih hlen hxs)

/-- Every Lyndon word is unbordered (Lothaire, Proposition 5.1.2). -/
theorem IsLyndon.unbordered {u : List A} (hu : IsLyndon u) : Unbordered u := by
  refine ⟨hu.1, fun b hbne hblt ⟨hpre, hsuf⟩ => ?_⟩
  rcases hpre with ⟨c, hbc⟩
  rcases hsuf with ⟨d, hdb⟩
  have hb_pos : 0 < b.length := List.length_pos_of_ne_nil hbne
  have hlen_cd : c.length = d.length := by
    have h1 := congrArg List.length hbc
    have h2 := congrArg List.length hdb
    simp only [List.length_append] at h1 h2
    omega
  have hc_pos : 0 < c.length := by
    have h1 := congrArg List.length hbc
    simp only [List.length_append] at h1
    omega
  have hd_pos : 0 < d.length := by omega
  have hc_lt : c.length < u.length := by
    have h1 := congrArg List.length hbc
    simp only [List.length_append] at h1
    omega
  have hd_lt : d.length < u.length := by omega
  have hrot_d : u.rotate d.length = b ++ d := by
    rw [← hdb, List.rotate_append_length_eq]
  have hrot_b : u.rotate b.length = c ++ b := by
    rw [← hbc, List.rotate_append_length_eq]
  have hlt1 : u < u.rotate d.length := hu.2 d.length hd_pos hd_lt
  have hlt2 : u < u.rotate b.length := hu.2 b.length hb_pos hblt
  rw [hrot_d, ← hbc] at hlt1
  have hcd : c < d := by
    have hcancel : ∀ p : List A, p ++ c < p ++ d → c < d := by
      intro p hp
      induction p with
      | nil => simpa using hp
      | cons x xs ih =>
        simp only [List.cons_append] at hp
        cases hp with
        | rel h => exact absurd h (lt_irrefl x)
        | cons h => exact ih h
    exact hcancel b hlt1
  rw [hrot_b, ← hdb] at hlt2
  have hdc : c ++ b < d ++ b := lex_append_lt_of_lt_length_eq hlen_cd hcd
  exact absurd (lt_trans hlt2 hdc) (lt_irrefl (d ++ b))

/-- Among the finite nonempty set `{u₀.rotate k | k < u₀.length}` of cyclic rotations of a
primitive word `u₀`, the lexicographically smallest rotation `u` is a Lyndon word. -/
theorem exists_isLyndon_rotate_of_primitive {u₀ : List A} (hu₀ : Primitive u₀) :
    ∃ k : ℕ, k < u₀.length ∧ IsLyndon (u₀.rotate k) := by
  have hu₀_pos : 0 < u₀.length := List.length_pos_of_ne_nil hu₀.1
  let s : Finset (Fin u₀.length) := Finset.univ
  have hs : s.Nonempty := ⟨⟨0, hu₀_pos⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, _, hk₀_min⟩ := Finset.exists_min_image s (fun i : Fin u₀.length => u₀.rotate i.val) hs
  refine ⟨k₀.val, k₀.isLt, ?_⟩
  refine ⟨?_, fun j hj0 hj => ?_⟩
  · intro hnil
    have hlen := congrArg List.length hnil
    rw [List.length_rotate, List.length_nil] at hlen
    omega
  · have hj_lt : j < u₀.length := by rwa [List.length_rotate] at hj
    set k₁ : Fin u₀.length := ⟨(k₀.val + j) % u₀.length, Nat.mod_lt _ hu₀_pos⟩
    have hrot_eq : (u₀.rotate k₀.val).rotate j = u₀.rotate k₁.val := by
      rw [List.rotate_rotate]
      exact (List.rotate_mod u₀ (k₀.val + j)).symm
    have hle : u₀.rotate k₀.val ≤ (u₀.rotate k₀.val).rotate j := by
      rw [hrot_eq]
      exact hk₀_min k₁ (Finset.mem_univ _)
    have hne : u₀.rotate k₀.val ≠ (u₀.rotate k₀.val).rotate j := by
      intro heq
      rw [hrot_eq] at heq
      have hidx : k₀.val = k₁.val := hu₀.rotate_inj k₀.isLt k₁.isLt heq
      have hmod_ne : k₀.val ≠ (k₀.val + j) % u₀.length := by
        intro h
        by_cases hlt : k₀.val + j < u₀.length
        · rw [Nat.mod_eq_of_lt hlt] at h
          omega
        · have hge : u₀.length ≤ k₀.val + j := Nat.le_of_not_lt hlt
          have hlt2 : k₀.val + j - u₀.length < u₀.length := by omega
          have hmod_sub : (k₀.val + j) % u₀.length = k₀.val + j - u₀.length := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
          rw [hmod_sub] at h
          omega
      exact hmod_ne hidx
    exact lt_of_le_of_ne hle hne

end LyndonWords

section FintypeLift

variable {A : Type*}

/-- Construct an unbordered period word of least length from a periodic sequence over a finite alphabet.
We avoid requiring `[LinearOrder A]` in the theorem signature by inducing a linear order from
`Fintype.equivFin A` inside the proof! -/
theorem exists_unbordered_least_period_word [Fintype A] {f : ℤ → A} (hf : IsPeriodic f) :
    ∃ (p : ℕ) (k : ℤ) (u : List A),
      IsLeastPeriod f p ∧
      u = seqBlock f k p ∧
      u.length = p ∧
      Unbordered u := by
  obtain ⟨p, hp⟩ := exists_leastPeriod hf
  let _ : LinearOrder A := LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  have hprim : Primitive (seqBlock f 0 p) := hp.primitive_seqBlock 0
  obtain ⟨r, hr_lt, hlyn⟩ := exists_isLyndon_rotate_of_primitive hprim
  have hr_lt_p : r < p := by simpa using hr_lt
  have hrot_eq : (seqBlock f 0 p).rotate r = seqBlock f (r : ℤ) p := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp only [List.length_rotate, length_seqBlock] at hi₁ hi₂
    rw [List.getElem_rotate, getElem_seqBlock _ _ _ _ (by simp; exact Nat.mod_lt _ hp.1.1),
        getElem_seqBlock _ _ _ _ (by simp; exact hi₂)]
    simp only [length_seqBlock, zero_add]
    by_cases hlt : i + r < p
    · rw [Nat.mod_eq_of_lt hlt]
      congr 1; omega
    · have hge : p ≤ i + r := Nat.le_of_not_lt hlt
      have hlt2 : i + r - p < p := by omega
      have hmod : (i + r) % p = i + r - p := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
      rw [hmod]
      have hper : f ((r : ℤ) + (i : ℤ)) = f (((i + r - p : ℕ) : ℤ) + (p : ℤ)) := by
        congr 1; omega
      rw [hper, hp.1.2]
  refine ⟨p, (r : ℤ), seqBlock f (r : ℤ) p, hp, rfl, length_seqBlock f r p, ?_⟩
  rw [← hrot_eq]
  exact hlyn.unbordered

end FintypeLift

end PeriodicShiftCodes
