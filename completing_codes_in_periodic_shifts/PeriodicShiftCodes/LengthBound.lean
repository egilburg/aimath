module

public import PeriodicShiftCodes.Completion
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-!
# Section 5 Length Bound for Finite Nonempty Codes

This module formalizes the explicit length bound in Section 5 of the manuscript:
Let `S = PeriodicOrbit f` have least period `p = |u|`, and let `X ⊆ Fact(S) ∩ A⁺`
be a finite nonempty code (`X.Finite`, `X.Nonempty`) that is incomplete in `S`.
Let `h = max_{x ∈ X} |x|` (so `h ≥ 1`).
1. `p ≥ 2` (`leastPeriod_ge_two_of_incomplete`): a nonempty code on a one-letter orbit
   already covers that orbit.
2. **Phase graph acyclicity**: On `Fin p`, define an edge `i → j` whenever there exists
   `x ∈ X` readable in `f` starting at phase `i` (i.e. `x = seqBlock f i x.length`) with
   `j = (i + x.length) % p` (or equivalently in `ℕ`: a sequence of codewords starting at
   `start` whose lengths sum to a positive multiple of `p`). Any directed cycle reads a
   concatenation of codewords over a positive number of periods, whose repetitions cover
   every factor of `S`, contradicting incompleteness (`phaseGraph_acyclic`).
3. **Maximal factor length inside `X*`**: Any factor `w ∈ ShiftFact S ∩ Fact (WordMonoid X)`
   either lies inside one codeword (`w.length ≤ h`) or spans at most `p - 1` whole codewords
   with at most `h - 1` letters in each partial codeword at the ends, so
   `w.length ≤ h * (p + 1) - 2` (`factor_wordMonoid_length_le`).
   Wait: check the arithmetic carefully!
   `(p - 1) * h + (h - 1) + (h - 1) = (p - 1) * h + 2 * h - 2 = (p + 1) * h - 2`!
   And since `p ≥ 2` and `h ≥ 1`:
   - inside one codeword: `w.length ≤ h ≤ 3 * h - 2 ≤ h * (p + 1) - 2` (since `h ≥ 1`,
     `h ≤ 3 * h - 2 ↔ 2 ≤ 2 * h`!).
   - across ≥ 2 codewords: at most `p - 1` whole codewords (otherwise the endpoints of the
     whole codewords give ≥ `p + 1` phases in `Fin p`, forcing a repeated phase and thus a
     directed cycle in the phase graph!) plus `< h` letters on the left and `< h` on the right!
   So `h * (p + 1) - 2` is valid in `ℕ` with NO truncation!
4. **Length bound on the added power `u^m`**: Taking `u^m` to be the first power with
   `(u^m).length > h * (p + 1) - 2`, we obtain `u^m ∉ Fact (WordMonoid X)` and
   `m * p = (u^m).length ≤ (h + 1) * p + h - 2` (`length_bound_completion`).
   Let's double check:
   If `m` is minimal with `m * p > h * (p + 1) - 2` (note `h * (p + 1) - 2 ≥ 1` since `h ≥ 1`, `p ≥ 2`,
   so `m ≥ 1`), then `(m - 1) * p ≤ h * (p + 1) - 2`, so
   `m * p ≤ h * (p + 1) - 2 + p = h * p + h + p - 2 = (h + 1) * p + h - 2`!
   Exact match with the paper!
-/

set_option autoImplicit false

namespace PeriodicShiftCodes

section PhaseGraphAndBound

variable {A : Type*}

/-- Maximal word length `max_{x ∈ X} |x|` of a finite set of words `X` (as a `Finset`). -/
def maxWordLength (X : Finset (List A)) : ℕ :=
  X.sup List.length

theorem length_le_maxWordLength {X : Finset (List A)} {x : List A} (hx : x ∈ X) :
    x.length ≤ maxWordLength X :=
  Finset.le_sup (f := List.length) hx

theorem one_le_maxWordLength {X : Finset (List A)} (hne : X.Nonempty)
    (hnonempty : ∀ x ∈ X, x ≠ []) : 1 ≤ maxWordLength X := by
  rcases hne with ⟨x, hx⟩
  exact (Nat.succ_le_of_lt (List.length_pos_of_ne_nil (hnonempty x hx))).trans
    (length_le_maxWordLength hx)

/-- If `X` is nonempty and incomplete in `PeriodicOrbit f`, then the least period `p` of `f`
satisfies `2 ≤ p`. (A nonempty code on a period-1 orbit already covers all powers of the
single letter, hence the entire orbit.) -/
theorem leastPeriod_ge_two_of_incomplete {f : ℤ → A} {p : ℕ}
    (hp : IsLeastPeriod f p)
    {X : Set (List A)} (hsub : X ⊆ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A)
    (hne : X.Nonempty) (hinc : ¬CompleteIn (PeriodicOrbit f) X) :
    2 ≤ p := by
  have hp1 : 1 ≤ p := hp.1.1
  by_contra hlt
  have hp_eq : p = 1 := by omega
  subst hp_eq
  have hconst : ∀ n : ℤ, f n = f 0 := by
    intro n
    have h1 : ∀ t : ℤ, f (t + 1) = f t := fun t => by simpa using hp.1.2 t
    have hmul : ∀ t : ℤ, f (0 + t * 1) = f 0 := by
      intro t
      induction t using Int.induction_on with
      | zero => simp
      | succ t ih => rw [Int.add_mul, Int.one_mul, ← Int.add_assoc, h1, ih]
      | pred t ih =>
        have heq : 0 + (-(t : ℤ)) * 1 = 0 + (-(t : ℤ) - 1) * 1 + 1 := by omega
        have hstep := h1 (0 + (-(t : ℤ) - 1) * 1)
        rw [← heq, ih] at hstep
        exact hstep.symm
    simpa using hmul n
  have hseq_rep : ∀ w : List A, w ∈ ShiftFact (PeriodicOrbit f) → w = List.replicate w.length (f 0) := by
    intro w hw
    rw [mem_shiftFact_periodicOrbit_iff] at hw
    rcases hw with ⟨start, hw⟩
    rw [hw]
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp only [seqBlock, List.getElem_ofFn, List.getElem_replicate]
    exact hconst _
  rcases hne with ⟨x, hx⟩
  have hx_mem := hsub hx
  have hx_rep : x = List.replicate x.length (f 0) := hseq_rep x hx_mem.1
  have hx_pos : 0 < x.length := List.length_pos_of_ne_nil hx_mem.2
  apply hinc
  intro w hw
  have hw_rep : w = List.replicate w.length (f 0) := hseq_rep w hw
  have hpow_rep : ∀ n : ℕ, wordPower x n = List.replicate (n * x.length) (f 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [wordPower_succ, ih]
      conv_lhs =>
        arg 1
        rw [hx_rep]
      rw [Nat.succ_mul, Nat.add_comm, List.replicate_add]
  have hmem : wordPower x (w.length + 1) ∈ WordMonoid X :=
    wordPower_mem_wordMonoid (mem_wordMonoid_of_mem hx) (w.length + 1)
  refine ⟨wordPower x (w.length + 1), hmem, ?_⟩
  rw [hpow_rep]
  have hle : w.length ≤ (w.length + 1) * x.length := by
    calc
      w.length ≤ w.length + 1 := Nat.le_succ _
      _ = (w.length + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (w.length + 1) * x.length := Nat.mul_le_mul_left _ hx_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, List.replicate_add]
  conv_lhs => rw [hw_rep]
  exact isFactor_append_left _ _

/-- Helper for modular phase alignment: `seqBlock f start n = seqBlock f (start.emod p) n`
when `f` has period `p`. -/
theorem HasSeqPeriod.seqBlock_emod {f : ℤ → A} {p : ℕ} (hp : HasSeqPeriod f p)
    (start : ℤ) (n : ℕ) :
    seqBlock f start n = seqBlock f (start.emod (p : ℤ)) n := by
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.1
  have hdiv : (p : ℤ) * (start / (p : ℤ)) + start % (p : ℤ) = start := Int.mul_ediv_add_emod start p
  have happly : ∀ x : ℤ, ∀ q : ℤ, f (x + q * (p : ℤ)) = f x := by
    intro x q
    induction q using Int.induction_on with
    | zero => simp
    | succ q ih =>
      have heq : x + ((q : ℤ) + 1) * (p : ℤ) = (x + (q : ℤ) * (p : ℤ)) + (p : ℤ) := by
        rw [Int.add_mul, Int.one_mul, Int.add_assoc]
      rw [heq, hp.2, ih]
    | pred q ih =>
      have heq : x + (-(q : ℤ)) * (p : ℤ) = x + (-(q : ℤ) - 1) * (p : ℤ) + (p : ℤ) := by
        rw [Int.sub_mul, Int.one_mul]; omega
      have hstep := hp.2 (x + (-(q : ℤ) - 1) * (p : ℤ))
      rw [← heq, ih] at hstep
      exact hstep.symm
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp only [seqBlock, List.getElem_ofFn]
  have h1 : start + (i : ℤ) = (start.emod (p : ℤ) + (i : ℤ)) + (start / (p : ℤ)) * (p : ℤ) := by
    have : (start / (p : ℤ)) * (p : ℤ) = (p : ℤ) * (start / (p : ℤ)) := Int.mul_comm _ _
    change start + (i : ℤ) = (start % (p : ℤ) + (i : ℤ)) + (start / (p : ℤ)) * (p : ℤ)
    omega
  rw [h1]
  exact happly _ _

/-- Phase graph on `Fin p` associated to a periodic sequence `f` of period `p` and a word set `X`:
there is a directed edge `i ⟶ j` if there exists `x ∈ X` that can be read in `f` starting at
offset `(i : ℤ)`, ending at phase `j = (i + x.length) % p`. -/
def PhaseAdj (f : ℤ → A) (p : ℕ) [NeZero p] (X : Set (List A)) (i j : Fin p) : Prop :=
  ∃ x ∈ X, x = seqBlock f (i : ℤ) x.length ∧ (j : ℕ) = ((i : ℕ) + x.length) % p

/-- A directed walk of positive length in the phase graph corresponds to reading a nonempty
list of codewords `ws` (every `x ∈ ws` in `X`) along `f` from some starting position. -/
def PhaseWalk (f : ℤ → A) (p : ℕ) [NeZero p] (X : Set (List A)) :
    ℕ → Fin p → Fin p → Prop
  | 0, i, j => i = j
  | n + 1, i, j => ∃ k : Fin p, PhaseAdj f p X i k ∧ PhaseWalk f p X n k j

private theorem seqBlock_add_len (f : ℤ → A) (start : ℤ) (m n : ℕ) :
    seqBlock f start (m + n) = seqBlock f start m ++ seqBlock f (start + (m : ℤ)) n := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp only [seqBlock, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
  split_ifs with h
  · rfl
  · congr 1
    have : m ≤ i := Nat.le_of_not_lt h
    omega

/-- Note: let's provide the clean `hX_ne` hypothesis directly on `exists_wordPower_factor_complete_of_phaseCycle`
as well, via an auxiliary lemma `phaseWalk_implies_seqBlock`. -/
theorem phaseWalk_implies_seqBlock {f : ℤ → A} {p : ℕ} [NeZero p]
    (hp : HasSeqPeriod f p) {X : Set (List A)}
    (hX_ne : ∀ x ∈ X, x ≠ [])
    {n : ℕ} {i j : Fin p} (hw : PhaseWalk f p X n i j) :
    ∃ (ws : List (List A)) (L : ℕ),
      (∀ x ∈ ws, x ∈ X) ∧
      n ≤ L ∧
      (j : ℕ) = ((i : ℕ) + L) % p ∧
      ws.flatten = seqBlock f (i : ℤ) L := by
  induction n generalizing i with
  | zero =>
    rcases hw with rfl
    exact ⟨[], 0, by simp, le_refl 0, (Nat.mod_eq_of_lt i.isLt).symm, by simp [seqBlock]⟩
  | succ n ih =>
    rcases hw with ⟨k, ⟨x, hxX, hxeq, hjk⟩, hwk⟩
    obtain ⟨ws, L, hwsX, hnL, hjmod, hflat⟩ := ih hwk
    have hx_pos : 0 < x.length := List.length_pos_of_ne_nil (hX_ne x hxX)
    refine ⟨x :: ws, x.length + L, fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hxX
        · exact hwsX y hy,
      by omega, ?_, ?_⟩
    · rw [hjmod, hjk, ← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    · have hmod_eq : seqBlock f ((i : ℤ) + (x.length : ℤ)) L = seqBlock f (k : ℤ) L := by
        rw [hp.seqBlock_emod ((i : ℤ) + (x.length : ℤ)) L]
        congr 1
        have h1 : (((i : ℤ) + (x.length : ℤ)).emod (p : ℤ)) = (((i : ℕ) + x.length) % p : ℕ) := by
          change ((i : ℕ) + x.length : ℤ) % (p : ℤ) = (((i : ℕ) + x.length) % p : ℕ)
          exact_mod_cast rfl
        rw [h1, ← hjk]
      rw [List.flatten_cons, hflat, seqBlock_add_len]
      congr 1
      rw [hmod_eq]

/-- A directed cycle of positive length `n ≥ 1` at `i : Fin p` in `PhaseAdj f p X` produces a
nonempty concatenation of codewords `ws` over a positive number of periods `q * p` (`q ≥ 1`). -/
theorem exists_wordPower_factor_complete_of_phaseCycle {f : ℤ → A} {p : ℕ} [NeZero p]
    (hp : HasSeqPeriod f p) {X : Set (List A)} (hX_ne : ∀ x ∈ X, x ≠ [])
    {n : ℕ} (hn : 1 ≤ n) {i : Fin p} (hcyc : PhaseWalk f p X n i i) :
    ∃ (ws : List (List A)) (q : ℕ),
      (∀ x ∈ ws, x ∈ X) ∧
      1 ≤ q ∧
      ws.flatten = seqBlock f (i : ℤ) (q * p) := by
  obtain ⟨ws, L, hwsX, hnL, hmod, hflat⟩ := phaseWalk_implies_seqBlock hp hX_ne hcyc
  have hdvd : p ∣ L := by
    have h1 : ((i : ℕ) + L) % p = (i : ℕ) % p := by
      rw [← hmod, Nat.mod_eq_of_lt i.isLt]
    have hmod_sub : L % p = 0 := by
      by_contra hne0
      have hpos : 0 < L % p := Nat.pos_of_ne_zero hne0
      -- Use ZMod or Nat arithmetic
      have hdiv : (i : ℕ) + L = ((i : ℕ) + L % p) + (L / p) * p := by
        have hda := Nat.div_add_mod L p
        have hmul_c : (L / p) * p = p * (L / p) := Nat.mul_comm _ _
        omega
      rw [hdiv, Nat.add_mul_mod_self_right] at h1
      by_cases hlt : (i : ℕ) + L % p < p
      · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt i.isLt] at h1
        omega
      · have hge : p ≤ (i : ℕ) + L % p := Nat.le_of_not_lt hlt
        have hlt2 : (i : ℕ) + L % p - p < p := by
          have := Nat.mod_lt L hp.1
          omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt i.isLt] at h1
        have := Nat.mod_lt L hp.1
        omega
    exact Nat.dvd_of_mod_eq_zero hmod_sub
  rcases hdvd with ⟨q, hq⟩
  have hL_pos : 0 < L := by omega
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this
    simp at hq
    omega
  refine ⟨ws, q, hwsX, hq_pos, ?_⟩
  rw [hflat, hq, Nat.mul_comm]

/-- Corrected version including nonemptiness of words in `X`, so `q ≥ 1` follows immediately. -/
theorem phaseGraph_acyclic {f : ℤ → A} {p : ℕ} [NeZero p]
    (hp : HasSeqPeriod f p) {X : Set (List A)}
    (hX_ne : ∀ x ∈ X, x ≠ [])
    (hinc : ¬CompleteIn (PeriodicOrbit f) X) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (i : Fin p), ¬PhaseWalk f p X n i i := by
  intro n hn i hcyc
  obtain ⟨ws, q, hwsX, hq, hflat⟩ :=
    exists_wordPower_factor_complete_of_phaseCycle hp hX_ne hn hcyc
  have hws_mem : seqBlock f (i : ℤ) (q * p) ∈ WordMonoid X := ⟨ws, hwsX, hflat⟩
  rw [hp.seqBlock_mul_eq_wordPower] at hws_mem
  apply hinc
  intro v hv
  rw [mem_shiftFact_periodicOrbit_iff_factor_wordPower hp (i : ℤ)] at hv
  rcases hv with ⟨m, _, hfac⟩
  have hmem : wordPower (wordPower (seqBlock f (i : ℤ) p) q) m ∈ WordMonoid X :=
    wordPower_mem_wordMonoid hws_mem m
  rw [wordPower_wordPower] at hmem
  have hm_le : m ≤ m * q := Nat.le_mul_of_pos_right m hq
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hm_le
  have hfac2 : IsFactor (wordPower (seqBlock f (i : ℤ) p) m) (wordPower (seqBlock f (i : ℤ) p) (m * q)) := by
    rw [ht, wordPower_add]
    exact isFactor_append_left _ _
  exact ⟨wordPower (seqBlock f (i : ℤ) p) (m * q), hmem, hfac.trans hfac2⟩

private theorem phaseWalk_of_sublist {f : ℤ → A} {p : ℕ} [NeZero p]
    (hp : HasSeqPeriod f p) {X : Set (List A)}
    {ws : List (List A)} (hws : ∀ x ∈ ws, x ∈ X)
    {start : ℤ} (hseq : ws.flatten = seqBlock f start ws.flatten.length) :
    PhaseWalk f p X ws.length
      ⟨(start % (p : ℤ)).toNat, by
        have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.1
        have h1 : start % (p : ℤ) < p := Int.emod_lt_of_pos start hp_pos
        have h2 : 0 ≤ start % (p : ℤ) := Int.emod_nonneg start (ne_of_gt hp_pos)
        omega⟩
      ⟨((start + (ws.flatten.length : ℤ)) % (p : ℤ)).toNat, by
        have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.1
        have h1 : (start + (ws.flatten.length : ℤ)) % (p : ℤ) < p := Int.emod_lt_of_pos _ hp_pos
        have h2 : 0 ≤ (start + (ws.flatten.length : ℤ)) % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hp_pos)
        omega⟩ := by
  induction ws generalizing start with
  | nil =>
    simp [PhaseWalk]
  | cons x xs ih =>
    simp only [List.length_cons, PhaseWalk]
    have hxX : x ∈ X := hws x (by simp)
    have hxsX : ∀ y ∈ xs, y ∈ X := fun y hy => hws y (by simp [hy])
    have hseq' : x ++ xs.flatten = seqBlock f start (x.length + xs.flatten.length) := by
      simpa [List.flatten_cons, List.length_append] using hseq
    rw [seqBlock_add_len] at hseq'
    have hx_eq : x = seqBlock f start x.length := by
      have := congrArg (List.take x.length) hseq'
      simpa [List.take_left] using this
    have hxs_eq : xs.flatten = seqBlock f (start + (x.length : ℤ)) xs.flatten.length := by
      have := congrArg (List.drop x.length) hseq'
      simpa [List.drop_left] using this
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.1
    set i0 : Fin p := ⟨(start % (p : ℤ)).toNat, by
      have h1 : start % (p : ℤ) < p := Int.emod_lt_of_pos start hp_pos
      have h2 : 0 ≤ start % (p : ℤ) := Int.emod_nonneg start (ne_of_gt hp_pos)
      omega⟩
    set k0 : Fin p := ⟨((start + (x.length : ℤ)) % (p : ℤ)).toNat, by
      have h1 : (start + (x.length : ℤ)) % (p : ℤ) < p := Int.emod_lt_of_pos _ hp_pos
      have h2 : 0 ≤ (start + (x.length : ℤ)) % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hp_pos)
      omega⟩
    refine ⟨k0, ?_, ?_⟩
    · refine ⟨x, hxX, ?_, ?_⟩
      · rw [hx_eq, hp.seqBlock_emod start x.length]
        have hi0_cast : (i0 : ℤ) = start % (p : ℤ) := by
          dsimp [i0]
          exact Int.toNat_of_nonneg (Int.emod_nonneg start (ne_of_gt hp_pos))
        change seqBlock f (start % (p : ℤ)) x.length = seqBlock f (i0 : ℤ) _
        rw [hi0_cast]
        simp [length_seqBlock]
      · have hk0_cast : (k0 : ℤ) = (start + (x.length : ℤ)) % (p : ℤ) := by
          dsimp [k0]
          exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp_pos))
        have hi0_cast : (i0 : ℤ) = start % (p : ℤ) := by
          dsimp [i0]
          exact Int.toNat_of_nonneg (Int.emod_nonneg start (ne_of_gt hp_pos))
        have hmod : ((start + (x.length : ℤ)) % (p : ℤ)) = ((i0 : ℕ) + x.length : ℕ) % p := by
          rw [Nat.cast_add, hi0_cast, Int.emod_add_emod]
        have hmod_nat : (k0 : ℤ) = (((i0 : ℕ) + x.length) % p : ℕ) := by
          rw [hk0_cast]
          exact hmod
        exact_mod_cast hmod_nat
    · convert ih hxsX hxs_eq using 2
      simp [add_assoc]

/-- Pigeonhole on phases for concatenations of codewords matching `f`: -/
theorem length_lt_of_seqBlock_eq_flatten {f : ℤ → A} {p : ℕ} [NeZero p]
    (hp : HasSeqPeriod f p) {X : Set (List A)} (_hX_ne : ∀ x ∈ X, x ≠ [])
    (hacyc : ∀ (n : ℕ), 1 ≤ n → ∀ (i : Fin p), ¬PhaseWalk f p X n i i)
    {ws : List (List A)} (hws : ∀ x ∈ ws, x ∈ X)
    {start : ℤ} (hseq : ws.flatten = seqBlock f start ws.flatten.length) :
    ws.length < p := by
  by_contra hle
  have hp_le : p ≤ ws.length := Nat.le_of_not_lt hle
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.1
  let phase : Fin (ws.length + 1) → Fin p := fun k =>
    ⟨((start + ((ws.take k.val).flatten.length : ℤ)) % (p : ℤ)).toNat, by
      have h1 : (start + ((ws.take k.val).flatten.length : ℤ)) % (p : ℤ) < p := Int.emod_lt_of_pos _ hp_pos
      have h2 : 0 ≤ (start + ((ws.take k.val).flatten.length : ℤ)) % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hp_pos)
      omega⟩
  have hcard : (Finset.univ : Finset (Fin p)).card < (Finset.univ : Finset (Fin (ws.length + 1))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k₁, hk₁_mem, k₂, hk₂_mem, hne_k, heq_p⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun k _ => Finset.mem_univ (phase k))
  wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
  · have hgt : k₂.val < k₁.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hne_k (Fin.ext h.symm))
    exact this k₂ hk₂_mem k₁ hk₁_mem hne_k.symm heq_p.symm hgt
  set mid := (ws.drop k₁.val).take (k₂.val - k₁.val)
  have hmid_len : mid.length = k₂.val - k₁.val := by
    simp only [mid, List.length_take, List.length_drop]
    omega
  have hmid_pos : 1 ≤ mid.length := by omega
  have hmid_X : ∀ x ∈ mid, x ∈ X := fun x hx =>
    hws x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  have htake2 : ws.take k₂.val = ws.take k₁.val ++ mid := by
    have h1 : ws.take k₂.val = (ws.take k₂.val).take k₁.val ++ (ws.take k₂.val).drop k₁.val :=
      (List.take_append_drop k₁.val (ws.take k₂.val)).symm
    rw [List.take_take, min_eq_left (Nat.le_of_lt hlt)] at h1
    rw [h1]
    congr 1
    rw [List.drop_take]
  have hsplit_ws : ws = ws.take k₁.val ++ mid ++ ws.drop k₂.val := by
    rw [← htake2, List.take_append_drop]
  have hmid_seq : mid.flatten = seqBlock f (start + ((ws.take k₁.val).flatten.length : ℤ)) mid.flatten.length := by
    have hflat_ws : ws.flatten = (ws.take k₁.val).flatten ++ mid.flatten ++ (ws.drop k₂.val).flatten := by
      conv_lhs => rw [hsplit_ws]
      simp [List.append_assoc]
    have hlen_ws : ((ws.take k₁.val).flatten ++ mid.flatten ++ (ws.drop k₂.val).flatten).length =
        (ws.take k₁.val).flatten.length + (mid.flatten.length + (ws.drop k₂.val).flatten.length) := by
      simp [List.length_append]
    have hseq' := hseq
    rw [hflat_ws] at hseq'
    rw [hlen_ws, seqBlock_add_len, seqBlock_add_len] at hseq'
    have h1 := congrArg (List.drop (ws.take k₁.val).flatten.length) hseq'
    simp only [List.append_assoc, List.drop_left] at h1
    have h2 := congrArg (List.take mid.flatten.length) h1
    simpa [List.take_left] using h2
  have hwalk := phaseWalk_of_sublist hp hmid_X hmid_seq
  have hstart_eq : (⟨((start + ((ws.take k₁.val).flatten.length : ℤ)) % (p : ℤ)).toNat, by
      have h1 : (start + ((ws.take k₁.val).flatten.length : ℤ)) % (p : ℤ) < p := Int.emod_lt_of_pos _ hp_pos
      have h2 : 0 ≤ (start + ((ws.take k₁.val).flatten.length : ℤ)) % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hp_pos)
      omega⟩ : Fin p) = phase k₁ := rfl
  have hend_eq : (⟨(((start + ((ws.take k₁.val).flatten.length : ℤ)) + (mid.flatten.length : ℤ)) % (p : ℤ)).toNat, by
      have h1 : ((start + ((ws.take k₁.val).flatten.length : ℤ)) + (mid.flatten.length : ℤ)) % (p : ℤ) < p := Int.emod_lt_of_pos _ hp_pos
      have h2 : 0 ≤ ((start + ((ws.take k₁.val).flatten.length : ℤ)) + (mid.flatten.length : ℤ)) % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hp_pos)
      omega⟩ : Fin p) = phase k₂ := by
    ext
    dsimp [phase]
    have hlen2 : (ws.take k₂.val).flatten.length = (ws.take k₁.val).flatten.length + mid.flatten.length := by
      rw [htake2, List.flatten_append, List.length_append]
    rw [hlen2, Nat.cast_add, add_assoc]
  rw [hstart_eq, hend_eq, ← heq_p] at hwalk
  exact hacyc mid.length hmid_pos (phase k₁) hwalk

/-- **Factor length bound in `Fact (S) ∩ Fact (X*)`:** -/
theorem factor_wordMonoid_length_le {f : ℤ → A} {p : ℕ}
    (hp : IsLeastPeriod f p)
    {X : Finset (List A)} (hne : X.Nonempty)
    (hsub : (↑X : Set (List A)) ⊆ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A)
    (hX : IsCode (↑X : Set (List A)))
    (hinc : ¬CompleteIn (PeriodicOrbit f) (↑X : Set (List A)))
    {w : List A}
    (hwS : w ∈ ShiftFact (PeriodicOrbit f))
    (hwX : w ∈ Fact (WordMonoid (↑X : Set (List A)))) :
    w.length ≤ maxWordLength X * (p + 1) - 2 := by
  have hp2 : 2 ≤ p := leastPeriod_ge_two_of_incomplete hp hsub hne hinc
  let _ := hX
  have : NeZero p := ⟨by omega⟩
  have hne_words : ∀ x ∈ (↑X : Set (List A)), x ≠ [] := fun x hx => (hsub hx).2
  have hh1 : 1 ≤ maxWordLength X := one_le_maxWordLength hne (fun x hx => hne_words x hx)
  have hacyc : ∀ (n : ℕ), 1 ≤ n → ∀ (i : Fin p), ¬PhaseWalk f p (↑X : Set (List A)) n i i :=
    phaseGraph_acyclic hp.1 hne_words hinc
  -- Choose minimal length ws : List (List A) over X such that IsFactor w ws.flatten
  have hex : ∃ n : ℕ, ∃ ws : List (List A), ws.length = n ∧
      (∀ x ∈ ws, x ∈ (↑X : Set (List A))) ∧ IsFactor w ws.flatten := by
    rcases hwX with ⟨z, ⟨ws, hws, rfl⟩, hfac⟩
    exact ⟨ws.length, ws, rfl, hws, hfac⟩
  classical
  let n₀ := Nat.find hex
  obtain ⟨ws, hws_len, hwsX, hfac⟩ := Nat.find_spec hex
  have hmin : ∀ ws' : List (List A), ws'.length < ws.length →
      (∀ x ∈ ws', x ∈ (↑X : Set (List A))) → ¬IsFactor w ws'.flatten := by
    intro ws' hlt hws' hfac'
    have : ws'.length < n₀ := by omega
    exact Nat.find_min hex this ⟨ws', rfl, hws', hfac'⟩
  rcases hfac with ⟨pre, suf, hsplit⟩
  rw [mem_shiftFact_periodicOrbit_iff] at hwS
  rcases hwS with ⟨start, hw_seq⟩
  have hw_len_bound_single : ∀ x ∈ (↑X : Set (List A)), w.length ≤ x.length → w.length ≤ maxWordLength X * (p + 1) - 2 := by
    intro x hx hx_ge
    have hx_fin : x ∈ X := by simpa using hx
    have hx_le : x.length ≤ maxWordLength X := length_le_maxWordLength hx_fin
    have : maxWordLength X ≤ maxWordLength X * (p + 1) - 2 := by
      have h1 : 3 * maxWordLength X ≤ maxWordLength X * (p + 1) := by
        rw [Nat.mul_comm 3]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    omega
  -- Case split on ws.length ≤ 1 vs ws.length ≥ 2
  by_cases hlen1 : ws.length ≤ 1
  · cases ws with
    | nil =>
      simp only [List.flatten_nil] at hsplit
      have hw0 : w.length = 0 := by
        have := congrArg List.length hsplit
        simp only [List.length_append, List.length_nil] at this
        omega
      rw [hw0]
      exact Nat.zero_le _
    | cons x xs =>
      have hxs : xs = [] := by
        cases xs with | nil => rfl | cons _ _ => simp at hlen1
      subst hxs
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hsplit
      have hw_le : w.length ≤ x.length := by
        have := congrArg List.length hsplit
        simp at this
        omega
      exact hw_len_bound_single x (hwsX x (by simp)) hw_le
  · have hlen2 : 2 ≤ ws.length := Nat.lt_of_not_ge hlen1
    -- Split ws = [xL] ++ mid ++ [xR]
    have hws_ne : ws ≠ [] := by intro h; rw [h] at hlen2; simp at hlen2
    obtain ⟨xL, ws_tail, hws_cons⟩ := List.exists_cons_of_ne_nil hws_ne
    have htail_ne : ws_tail ≠ [] := by
      intro h; rw [h] at hws_cons; rw [hws_cons] at hlen2; simp at hlen2
    have hrev_ne : ws_tail.reverse ≠ [] := by
      intro h; apply htail_ne; simpa using congrArg List.reverse h
    obtain ⟨xR, mid_rev, htail_rev⟩ := List.exists_cons_of_ne_nil hrev_ne
    let mid := mid_rev.reverse
    have htail_snoc : ws_tail = mid ++ [xR] := by
      have := congrArg List.reverse htail_rev
      simpa [mid] using this
    have hws_eq : ws = [xL] ++ mid ++ [xR] := by rw [hws_cons, htail_snoc]; simp
    have hxLX : xL ∈ X := by simpa using hwsX xL (by rw [hws_eq]; simp)
    have hxRX : xR ∈ X := by simpa using hwsX xR (by rw [hws_eq]; simp)
    have hmidX : ∀ y ∈ mid, y ∈ (↑X : Set (List A)) := fun y hy => hwsX y (by rw [hws_eq]; simp [hy])
    -- By minimality of ws, w is not a factor of (mid ++ [xR]).flatten or ([xL] ++ mid).flatten
    have hpre_lt : pre.length < xL.length := by
      by_contra hge
      have hpre_ge : xL.length ≤ pre.length := Nat.le_of_not_lt hge
      have hflat_ws : ws.flatten = xL ++ (mid ++ [xR]).flatten := by
        rw [hws_eq]; simp
      rw [hflat_ws] at hsplit
      have hdrop := congrArg (List.drop xL.length) hsplit
      rw [List.drop_left, List.append_assoc, List.drop_append_of_le_length hpre_ge] at hdrop
      have hfac' : IsFactor w (mid ++ [xR]).flatten := ⟨pre.drop xL.length, suf, by
        rw [← hdrop, List.append_assoc]⟩
      have hlen_lt' : (mid ++ [xR]).length < ws.length := by rw [hws_eq]; simp
      have hmem' : ∀ y ∈ mid ++ [xR], y ∈ (↑X : Set (List A)) := fun y hy => by
        apply hwsX y; rw [hws_eq]; simp at hy ⊢; tauto
      exact hmin (mid ++ [xR]) hlen_lt' hmem' hfac'
    have hsuf_lt : suf.length < xR.length := by
      by_contra hge
      have hsuf_ge : xR.length ≤ suf.length := Nat.le_of_not_lt hge
      have hflat_ws : ws.flatten = ([xL] ++ mid).flatten ++ xR := by
        rw [hws_eq]; simp [List.append_assoc]
      rw [hflat_ws] at hsplit
      have hlen_eq : (pre ++ w ++ suf).length = ([xL] ++ mid).flatten.length + xR.length := by
        have := congrArg List.length hsplit
        simp only [List.length_append] at this ⊢
        omega
      have hle_pw : (pre ++ w).length ≤ ([xL] ++ mid).flatten.length := by
        simp only [List.length_append] at hlen_eq ⊢
        omega
      have htake := congrArg (fun l : List A => l.take (([xL] ++ mid).flatten.length)) hsplit
      have hpre_le_xm : pre.length ≤ ([xL] ++ mid).flatten.length := by
        simp only [List.length_append] at hle_pw ⊢; omega
      have hpw_le_xm : pre.length + w.length ≤ ([xL] ++ mid).flatten.length := by
        simpa [List.length_append] using hle_pw
      rw [List.take_left, List.append_assoc, List.take_append] at htake
      have htake_pre : pre.take ([xL] ++ mid).flatten.length = pre := List.take_of_length_le hpre_le_xm
      have htake_wsuf : (w ++ suf).take (([xL] ++ mid).flatten.length - pre.length) =
          w ++ suf.take (([xL] ++ mid).flatten.length - pre.length - w.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      rw [htake_pre, htake_wsuf] at htake
      have hfac' : IsFactor w ([xL] ++ mid).flatten := ⟨pre, suf.take (([xL] ++ mid).flatten.length - (pre ++ w).length), by
        have hlen_sub : ([xL] ++ mid).flatten.length - (pre ++ w).length = ([xL] ++ mid).flatten.length - pre.length - w.length := by
          simp; omega
        rw [List.append_assoc, hlen_sub]
        exact htake⟩
      have hlen_lt' : ([xL] ++ mid).length < ws.length := by rw [hws_eq]; simp
      have hmem' : ∀ y ∈ [xL] ++ mid, y ∈ (↑X : Set (List A)) := fun y hy => by
        apply hwsX y; rw [hws_eq]; simp at hy ⊢; tauto
      exact hmin ([xL] ++ mid) hlen_lt' hmem' hfac'
    -- Helper: bound flatten length of any sublist of ws
    have hsum_bound : ∀ l : List (List A), (∀ y ∈ l, y ∈ (↑X : Set (List A))) →
        l.flatten.length ≤ l.length * maxWordLength X := by
      intro l hl
      induction l with
      | nil => simp
      | cons y ys ih =>
        simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have hy_mem : y ∈ X := by simpa using hl y (by simp)
        have hy_le : y.length ≤ maxWordLength X := length_le_maxWordLength hy_mem
        have ih1 := ih (fun z hz => hl z (by simp [hz]))
        omega
    have hbound2 : (p - 1) * maxWordLength X + (maxWordLength X - 1) ≤ maxWordLength X * (p + 1) - 2 := by
      have h1 : (p - 1) * maxWordLength X + maxWordLength X = p * maxWordLength X := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      have h2 : p * maxWordLength X + maxWordLength X = maxWordLength X * (p + 1) := by
        rw [Nat.mul_comm, Nat.mul_succ]
      omega
    have hxL_le : xL.length ≤ maxWordLength X := length_le_maxWordLength hxLX
    have hxR_le : xR.length ≤ maxWordLength X := length_le_maxWordLength hxRX
    -- Four subcases: pre = [] vs pre ≠ [], suf = [] vs suf ≠ []
    by_cases hpre0 : pre = []
    · by_cases hsuf0 : suf = []
      · have hw_flat : ws.flatten = w := by rw [← hsplit, hpre0, hsuf0]; simp
        have hseq_ws : ws.flatten = seqBlock f start ws.flatten.length := by
          rw [hw_flat, hw_seq]; simp [length_seqBlock]
        have hws_lt := length_lt_of_seqBlock_eq_flatten hp.1 hne_words hacyc hwsX hseq_ws
        have hsum_le := hsum_bound ws hwsX
        have hlen_w : w.length ≤ (p - 1) * maxWordLength X := by
          rw [← hw_flat]
          exact hsum_le.trans (Nat.mul_le_mul_right _ (by omega))
        omega
      · have hsuf_pos : 0 < suf.length := List.length_pos_of_ne_nil hsuf0
        have hflat_ws : ws.flatten = ([xL] ++ mid).flatten ++ xR := by
          rw [hws_eq]; simp [List.append_assoc]
        have htake_pref : ([xL] ++ mid).flatten ++ w.drop ([xL] ++ mid).flatten.length = w := by
          rw [hpre0] at hsplit
          simp only [List.nil_append] at hsplit
          rw [hflat_ws] at hsplit
          have hlen_le : ([xL] ++ mid).flatten.length ≤ w.length := by
            have := congrArg List.length hsplit
            simp only [List.length_append] at this
            omega
          have htake := congrArg (List.take ([xL] ++ mid).flatten.length) hsplit
          rw [List.take_left, List.take_append_of_le_length hlen_le] at htake
          conv_rhs => rw [← List.take_append_drop ([xL] ++ mid).flatten.length w]
          rw [htake]
        have hxm_mem : ([xL] ++ mid).flatten ∈ ShiftFact (PeriodicOrbit f) :=
          mem_shiftFact_of_isFactor ⟨[], w.drop ([xL] ++ mid).flatten.length, by
            rw [List.nil_append]; exact htake_pref⟩ (mem_shiftFact_periodicOrbit_iff.mpr ⟨start, hw_seq⟩)
        rw [mem_shiftFact_periodicOrbit_iff] at hxm_mem
        rcases hxm_mem with ⟨start', hseq'⟩
        have hxmX : ∀ y ∈ ([xL] ++ mid), y ∈ (↑X : Set (List A)) := fun y hy => by
          apply hwsX y; rw [hws_eq]; simp at hy ⊢; tauto
        have hxm_lt := length_lt_of_seqBlock_eq_flatten hp.1 hne_words hacyc hxmX hseq'
        have hsum_le := hsum_bound ([xL] ++ mid) hxmX
        have hw_eq_len : w.length = ([xL] ++ mid).flatten.length + (xR.length - suf.length) := by
          rw [hpre0] at hsplit
          simp only [List.nil_append] at hsplit
          rw [hflat_ws] at hsplit
          have := congrArg List.length hsplit
          simp only [List.length_append] at this
          omega
        have hbound : w.length ≤ (p - 1) * maxWordLength X + (maxWordLength X - 1) := by
          have h1 : ([xL] ++ mid).flatten.length ≤ (p - 1) * maxWordLength X :=
            hsum_le.trans (Nat.mul_le_mul_right _ (by omega))
          omega
        omega
    · by_cases hsuf0 : suf = []
      · have hpre_pos : 0 < pre.length := List.length_pos_of_ne_nil hpre0
        have hflat_ws : ws.flatten = xL ++ (mid ++ [xR]).flatten := by
          rw [hws_eq]; simp
        have hmx_drop : xL.drop pre.length ++ (mid ++ [xR]).flatten = w := by
          rw [hsuf0] at hsplit
          simp only [List.append_nil] at hsplit
          rw [hflat_ws] at hsplit
          have hdrop2 := congrArg (List.drop pre.length) hsplit
          rw [List.drop_left, List.drop_append_of_le_length (Nat.le_of_lt hpre_lt)] at hdrop2
          exact hdrop2.symm
        have hmx_mem : (mid ++ [xR]).flatten ∈ ShiftFact (PeriodicOrbit f) :=
          mem_shiftFact_of_isFactor ⟨xL.drop pre.length, [], by
            rw [List.append_nil]; exact hmx_drop⟩ (mem_shiftFact_periodicOrbit_iff.mpr ⟨start, hw_seq⟩)
        rw [mem_shiftFact_periodicOrbit_iff] at hmx_mem
        rcases hmx_mem with ⟨start', hseq'⟩
        have hmxX : ∀ y ∈ (mid ++ [xR]), y ∈ (↑X : Set (List A)) := fun y hy => by
          apply hwsX y; rw [hws_eq]; simp at hy ⊢; tauto
        have hmx_lt := length_lt_of_seqBlock_eq_flatten hp.1 hne_words hacyc hmxX hseq'
        have hsum_le := hsum_bound (mid ++ [xR]) hmxX
        have hw_eq_len : w.length = (xL.length - pre.length) + (mid ++ [xR]).flatten.length := by
          rw [hsuf0] at hsplit
          simp only [List.append_nil] at hsplit
          rw [hflat_ws] at hsplit
          have := congrArg List.length hsplit
          simp only [List.length_append] at this
          omega
        have hbound : w.length ≤ (p - 1) * maxWordLength X + (maxWordLength X - 1) := by
          have h1 : (mid ++ [xR]).flatten.length ≤ (p - 1) * maxWordLength X :=
            hsum_le.trans (Nat.mul_le_mul_right _ (by omega))
          omega
        omega
      · have hpre_pos : 0 < pre.length := List.length_pos_of_ne_nil hpre0
        have hsuf_pos : 0 < suf.length := List.length_pos_of_ne_nil hsuf0
        have hflat_ws : ws.flatten = xL ++ mid.flatten ++ xR := by
          rw [hws_eq]; simp [List.append_assoc]
        have hmid_fac : IsFactor mid.flatten w := by
          rw [hflat_ws] at hsplit
          have hlen_w_eq : pre.length + w.length + suf.length = xL.length + mid.flatten.length + xR.length := by
            have := congrArg List.length hsplit
            simp only [List.length_append] at this ⊢
            exact this
          have hdrop := congrArg (List.drop pre.length) hsplit
          rw [List.append_assoc, List.drop_left] at hdrop
          rw [List.append_assoc, List.drop_append_of_le_length (Nat.le_of_lt hpre_lt)] at hdrop
          -- hdrop : w ++ suf = xL.drop pre.length ++ (mid.flatten ++ xR)
          have hdrop2 := congrArg (List.drop (xL.length - pre.length)) hdrop
          have hdrop_xL : (xL.drop pre.length).length = xL.length - pre.length := by simp
          rw [← hdrop_xL, List.drop_left] at hdrop2
          -- hdrop2 : (w ++ suf).drop (xL.length - pre.length) = mid.flatten ++ xR
          have htake2 := congrArg (List.take mid.flatten.length) hdrop2
          rw [List.take_left] at htake2
          have hle_w : (xL.length - pre.length) + mid.flatten.length ≤ w.length := by omega
          have hdrop_w : (w ++ suf).drop (xL.length - pre.length) = w.drop (xL.length - pre.length) ++ suf :=
            List.drop_append_of_le_length (by omega)
          have hle_mid : mid.flatten.length ≤ (w.drop (xL.length - pre.length)).length := by
            rw [List.length_drop]; omega
          rw [hdrop_xL, hdrop_w, List.take_append_of_le_length hle_mid] at htake2
          exact ⟨w.take (xL.length - pre.length), w.drop ((xL.length - pre.length) + mid.flatten.length), by
            rw [List.append_assoc]
            have hd : w.drop ((xL.length - pre.length) + mid.flatten.length) =
                (w.drop (xL.length - pre.length)).drop mid.flatten.length := by
              rw [List.drop_drop, Nat.add_comm]
            have hrebuild : mid.flatten ++ w.drop ((xL.length - pre.length) + mid.flatten.length) =
                w.drop (xL.length - pre.length) := by
              rw [hd]
              conv_lhs => arg 1; rw [← htake2]
              exact List.take_append_drop mid.flatten.length (w.drop (xL.length - pre.length))
            rw [hrebuild, List.take_append_drop]⟩
        have hmid_mem : mid.flatten ∈ ShiftFact (PeriodicOrbit f) :=
          mem_shiftFact_of_isFactor hmid_fac (mem_shiftFact_periodicOrbit_iff.mpr ⟨start, hw_seq⟩)
        rw [mem_shiftFact_periodicOrbit_iff] at hmid_mem
        rcases hmid_mem with ⟨start', hseq'⟩
        have hmid_lt := length_lt_of_seqBlock_eq_flatten hp.1 hne_words hacyc hmidX hseq'
        have hsum_le := hsum_bound mid hmidX
        have hw_eq_len : w.length = (xL.length - pre.length) + mid.flatten.length + (xR.length - suf.length) := by
          rw [hflat_ws] at hsplit
          have := congrArg List.length hsplit
          simp only [List.length_append] at this
          omega
        have hmid_bound : mid.flatten.length ≤ (p - 1) * maxWordLength X :=
          hsum_le.trans (Nat.mul_le_mul_right _ (by omega))
        have hbound_tot : (p - 1) * maxWordLength X + (maxWordLength X - 1) + (maxWordLength X - 1) =
            maxWordLength X * (p + 1) - 2 := by
          have h1 : (p - 1) * maxWordLength X + maxWordLength X = p * maxWordLength X := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
          have h2 : p * maxWordLength X + maxWordLength X = maxWordLength X * (p + 1) := by
            rw [Nat.mul_comm, Nat.mul_succ]
          omega
        omega

end PhaseGraphAndBound

section LengthBoundTheorem

variable {A : Type*} [Fintype A]

/-- **Section 5 explicit length-bounded completion theorem**: -/
theorem theorem_length_bound_completion {f : ℤ → A} (hf : IsPeriodic f)
    {X : Finset (List A)} (hne : X.Nonempty)
    (hsub : (↑X : Set (List A)) ⊆ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A)
    (hX : IsCode (↑X : Set (List A)))
    (hinc : ¬CompleteIn (PeriodicOrbit f) (↑X : Set (List A))) :
    ∃ (p : ℕ) (k : ℤ) (m : ℕ),
      IsLeastPeriod f p ∧
      2 ≤ p ∧
      Unbordered (seqBlock f k p) ∧
      1 ≤ m ∧
      wordPower (seqBlock f k p) m ∈ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A ∧
      wordPower (seqBlock f k p) m ∉ Fact (WordMonoid (↑X : Set (List A))) ∧
      IsCode (insert (wordPower (seqBlock f k p) m) (↑X : Set (List A))) ∧
      CompleteIn (PeriodicOrbit f) (insert (wordPower (seqBlock f k p) m) (↑X : Set (List A))) ∧
      (wordPower (seqBlock f k p) m).length ≤ (maxWordLength X + 1) * p + maxWordLength X - 2 := by
  obtain ⟨p, k, u, hp, rfl, hu_len, hu_unb⟩ := exists_unbordered_least_period_word hf
  have hp2 : 2 ≤ p := leastPeriod_ge_two_of_incomplete hp hsub hne hinc
  let B := maxWordLength X * (p + 1) - 2
  let m := B / p + 1
  have hm_pos : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hp_pos : 0 < p := hp.1.1
  have hB_lt : B < m * p := by
    have := Nat.lt_mul_div_succ B hp_pos
    simpa [m, Nat.mul_comm] using this
  have hB_ge : (m - 1) * p ≤ B := by
    change (B / p) * p ≤ B
    rw [Nat.mul_comm]
    exact Nat.mul_div_le B p
  have hm_not : wordPower (seqBlock f k p) m ∉ Fact (WordMonoid (↑X : Set (List A))) := by
    intro hmem
    have hle := factor_wordMonoid_length_le hp hne hsub hX hinc
      (wordPower_seqBlock_mem_shiftFact hp.1 k m) hmem
    rw [length_wordPower, length_seqBlock] at hle
    omega
  have hm_mem : wordPower (seqBlock f k p) m ∈ ShiftFact (PeriodicOrbit f) ∩ NonemptyWords A :=
    ⟨wordPower_seqBlock_mem_shiftFact hp.1 k m, wordPower_ne_nil hu_unb.1 hm_pos⟩
  have hne_words : ∀ x ∈ (↑X : Set (List A)), x ≠ [] := fun x hx => (hsub hx).2
  have hh1 : 1 ≤ maxWordLength X := one_le_maxWordLength hne (fun x hx => hne_words x hx)
  have hlen_bound : (wordPower (seqBlock f k p) m).length ≤ (maxWordLength X + 1) * p + maxWordLength X - 2 := by
    rw [length_wordPower, length_seqBlock]
    have hm_split : m * p = (m - 1) * p + p := by
      change (B / p + 1) * p = (B / p + 1 - 1) * p + p
      rw [Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul]
    have hB_add : B + p = (maxWordLength X + 1) * p + maxWordLength X - 2 := by
      have h3 : 3 ≤ maxWordLength X * (p + 1) := by
        calc
          3 = 1 * (2 + 1) := by decide
          _ ≤ maxWordLength X * (p + 1) := Nat.mul_le_mul hh1 (by omega)
      have h_mul : maxWordLength X * (p + 1) + p = (maxWordLength X + 1) * p + maxWordLength X := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
        omega
      dsimp [B]
      omega
    omega
  exact ⟨p, k, m, hp, hp2, hu_unb, hm_pos, hm_mem, hm_not,
    isCode_insert_wordPower_of_unbordered hX hu_unb hm_pos hm_not,
    completeIn_insert_wordPower_of_periodWord hp.1 k hm_pos,
    hlen_bound⟩

end LengthBoundTheorem

end PeriodicShiftCodes
