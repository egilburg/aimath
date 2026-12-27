module

public import ShorAndStrongTriangle.DivisorGraphCore

/-!
# Order 1..72 Divisor-Graph Classification Certificate Types & Fast Kernel Verifier

This module defines the certificate types `OrientRefute` and `GraphClassCert`, a
precomputed bitwise/rotational verifier `checkOrderRangeCerts` (plus full-order wrapper
`checkOrderCerts`) that is mathematically equivalent to `DivisorGraphCore` predicates while
running orders of magnitude faster under `decide +kernel`, and the soundness theorem
`checkOrderRangeCerts_sound` / `checkOrderCerts_sound`.

This file imports ONLY `ShorAndStrongTriangle.DivisorGraphCore`.
-/

set_option autoImplicit false


@[expose] public section

namespace ShorAndStrongTriangle

section SpecTypes

/-- Refutation certificate for a single divisor-graph orientation `(n, mask, p, q)`. -/
inductive OrientRefute where
  | multPruned
  | noClique (cert : CliqueRefute)
  | noCliquePrev
  | noCliqueComp
  | noAdmissibleLead (cert : CliqueRefute)
  | noPairClique (d : Nat) (cert : CliqueRefute)
  deriving Repr, DecidableEq

/-- Classification certificate for `(n, mask, p, q)` with `mask ≤ complementMask n mask`. -/
inductive GraphClassCert where
  | pruned (refDirect : OrientRefute) (refComp : OrientRefute)
  | ordinaryDirect (U V : List Nat)
  | ordinaryComp (U V : List Nat)
  | residual
  deriving Repr, DecidableEq

/-- Pure `DivisorGraphCore`-level equivalent of `SatisfiesOrderGraphPruning`. -/
structure PruningHyp (n mask p q : ℕ) : Prop where
  p_pos : 0 < p
  q_pos : 0 < q
  prod_eq : p * q = n
  mask_lt : mask < 2 ^ (properDivisors n).length
  tail_closed : checkTailMultiplierClosure n mask p = true
  has_clique_zero : ∃ C : Finset ℕ, IsClique n mask C ∧ C.card = p ∧ 0 ∈ C
  has_lead_clique_zero :
    ∃ I : Finset ℕ, IsClique n (admissibleLeadMask n mask q) I ∧ I.card = q ∧ 0 ∈ I
  has_pair_clique :
    ∀ d ∈ properDivisors n, maskHasDivisor n mask d = true →
      ∃ C : Finset ℕ, IsClique n mask C ∧ C.card = p ∧ 0 ∈ C ∧ d ∈ C

theorem mem_properDivisors_of_maskHasDivisor {n mask d : ℕ}
    (h : maskHasDivisor n mask d = true) : d ∈ properDivisors n := by
  unfold maskHasDivisor at h
  cases hidx : divisorIndex? n d with
  | none => rw [hidx] at h; cases h
  | some i => exact List.mem_of_getElem? (divisorIndex?_some_lt hidx).2

/-- Direct specification checker for `OrientRefute` (shared `noCliquePrev`/`noCliqueComp` require context). -/
def checkOrientRefute (n mask p q : ℕ) : OrientRefute → Bool
  | .multPruned => checkMultiplierPruned n mask p
  | .noClique cert => checkNoCliqueFromZero n mask p cert
  | .noCliquePrev => false
  | .noCliqueComp => false
  | .noAdmissibleLead cert => checkAdmissibleLeadRefute n mask q cert
  | .noPairClique d cert => maskHasDivisor n mask d && checkNoPairClique n mask p d cert

theorem checkOrientRefute_sound {n mask p q : ℕ} {ref : OrientRefute}
    (hok : checkOrientRefute n mask p q ref = true) : ¬ PruningHyp n mask p q := by
  intro h
  cases ref with
  | multPruned =>
    simp only [checkOrientRefute, checkMultiplierPruned, Bool.not_eq_true'] at hok
    rw [h.tail_closed] at hok
    cases hok
  | noClique cert =>
    obtain ⟨C, hC, hCp, _⟩ := h.has_clique_zero
    exact checkNoCliqueFromZero_sound hok ⟨C, hC, hCp⟩
  | noCliquePrev =>
    simp [checkOrientRefute] at hok
  | noCliqueComp =>
    simp [checkOrientRefute] at hok
  | noAdmissibleLead cert =>
    obtain ⟨I, hI, hIq, _⟩ := h.has_lead_clique_zero
    exact checkAdmissibleLeadRefute_sound hok ⟨I, hI, hIq⟩
  | noPairClique d cert =>
    simp only [checkOrientRefute, Bool.and_eq_true] at hok
    have hd := mem_properDivisors_of_maskHasDivisor hok.1
    exact checkNoPairClique_sound hok.2 (h.has_pair_clique d hd hok.1)

/-- Direct specification checker for `GraphClassCert`. -/
def checkGraphClassCert (n mask p q : ℕ) : GraphClassCert → Bool
  | .pruned refDirect refComp =>
    checkOrientRefute n mask p q refDirect &&
    checkOrientRefute n (complementMask n mask) q p refComp
  | .ordinaryDirect U V => checkOrdinaryPartition n mask p q U V
  | .ordinaryComp U V => checkOrdinaryPartition n (complementMask n mask) q p U V
  | .residual => true

theorem checkGraphClassCert_sound {n mask p q : ℕ} {cert : GraphClassCert}
    (hok : checkGraphClassCert n mask p q cert = true)
    {T : Finset (ℕ × ℕ)} (hT : RealizesDivisorGraph n mask p q T)
    (hprune : PruningHyp n mask p q ∨ PruningHyp n (complementMask n mask) q p) :
    cert = .residual ∨ ∀ k : ℕ, (shortCells k T).card ≤ k := by
  cases cert with
  | residual => exact Or.inl rfl
  | pruned refDirect refComp =>
    simp only [checkGraphClassCert, Bool.and_eq_true] at hok
    rcases hprune with h1 | h2
    · exact absurd h1 (checkOrientRefute_sound hok.1)
    · exact absurd h2 (checkOrientRefute_sound hok.2)
  | ordinaryDirect U V =>
    right
    intro k
    exact ordinary_partition_triangle_le hok hT k
  | ordinaryComp U V =>
    right
    intro k
    rw [← shortCells_image_swap k T]
    exact ordinary_partition_triangle_le hok hT.transpose_complement k

end SpecTypes

section TrivialFactorizations

private theorem not_mem_properDivisors_self (n : ℕ) : n ∉ properDivisors n := by
  rw [mem_properDivisors_iff]
  omega

private theorem maskHasDivisor_self_false (n mask : ℕ) : maskHasDivisor n mask n = false := by
  unfold maskHasDivisor
  cases hidx : divisorIndex? n n with
  | none => rfl
  | some _ =>
    exfalso
    exact not_mem_properDivisors_self n (List.mem_of_getElem? (divisorIndex?_some_lt hidx).2)

private theorem all_zero_of_pruning_one {n mask : ℕ} (hn : 0 < n)
    (h : PruningHyp n mask 1 n) :
    ∀ d ∈ properDivisors n, maskHasDivisor n mask d = false := by
  intro d hd
  by_contra htrue
  have hmd : maskHasDivisor n mask d = true := by simpa using htrue
  have hstep := checkTailMultiplierClosure_spec h.tail_closed d hd hmd 0 hn
    ((Nat.coprime_zero_left 1).mpr rfl)
  rw [Nat.zero_mul, Nat.gcd_zero_left, maskHasDivisor_self_false] at hstep
  cases hstep

private theorem all_one_of_pruning_n {n mask : ℕ} (hn : 0 < n)
    (h : PruningHyp n mask n 1) :
    ∀ d ∈ properDivisors n, maskHasDivisor n mask d = true := by
  obtain ⟨C, hC, hCcard, _⟩ := h.has_clique_zero
  have hsub : C ⊆ Finset.range n := fun x hx => Finset.mem_range.mpr (hC.1 x hx)
  have hCeq : C = Finset.range n :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hCcard, Finset.card_range])
  intro d hd
  have hd_lt : d < n := (mem_properDivisors_iff.mp hd).1
  have hd_pos : 0 < d := (mem_properDivisors_iff.mp hd).2.1
  have hd_dvd : d ∣ n := (mem_properDivisors_iff.mp hd).2.2
  have h0C : 0 ∈ C := hCeq ▸ Finset.mem_range.mpr hn
  have hdC : d ∈ C := hCeq ▸ Finset.mem_range.mpr hd_lt
  have hadj := hC.2 0 h0C d hdC (Nat.ne_of_gt hd_pos).symm
  unfold adjMask at hadj
  rw [ite_eq_right (by simp [hn.ne'])] at hadj
  simp only [Bool.and_eq_true] at hadj
  have hmod : modDiff n 0 d = n - d := by
    unfold modDiff
    rw [Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt (by omega)]
  have hgcd : Nat.gcd (modDiff n 0 d) n = d := by
    rw [hmod, gcd_sub_right_self (le_of_lt hd_lt), Nat.gcd_eq_left hd_dvd]
  rw [hgcd] at hadj
  exact hadj.2

private theorem triangle_le_of_all_zero {n mask : ℕ} {T : Finset (ℕ × ℕ)} (hn : 0 < n)
    (hT : RealizesDivisorGraph n mask 1 n T)
    (hzero : ∀ d ∈ properDivisors n, maskHasDivisor n mask d = false)
    (k : ℕ) : (shortCells k T).card ≤ k := by
  have hI : IsIndep n mask (Finset.range n) := by
    refine ⟨fun x hx => Finset.mem_range.mp hx, fun x hx y hy hne => ?_⟩
    have hxlt := Finset.mem_range.mp hx
    have hylt := Finset.mem_range.mp hy
    have hmod : x % n ≠ y % n := by
      rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt]; exact hne
    have hd := gcd_modDiff_mem_properDivisors hn hmod
    unfold adjMask
    rw [ite_eq_right (by simp [hn.ne'])]
    simp [hzero _ hd]
  have hrow : ∀ x < n, (T.filter (fun cell => cell.1 = x)).card = 1 := by
    intro x hx
    have hCx : IsClique n mask ({x} : Finset ℕ) :=
      ⟨fun a ha => by simp only [Finset.mem_singleton] at ha; subst ha; exact hx,
       fun a ha b hb hne => by
         simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact absurd rfl hne⟩
    have hhit := hT.rect_hit_one {x} hCx (Finset.card_singleton x) (Finset.range n) hI
      (Finset.card_range n)
    have hfeq : T.filter (fun cell => cell.1 ∈ ({x} : Finset ℕ) ∧ cell.2 ∈ Finset.range n) =
        T.filter (fun cell => cell.1 = x) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_range]
      constructor
      · rintro ⟨hab, ha, _⟩; exact ⟨hab, ha⟩
      · rintro ⟨hab, ha⟩; exact ⟨hab, ha, (hT.in_bounds (a, b) hab).2⟩
    rw [hfeq] at hhit
    exact hhit
  have hcov : shortCells k T ⊆ (Finset.range (min k n)).biUnion (fun x => T.filter (fun cell => cell.1 = x)) := by
    intro ⟨a, b⟩ hab
    simp only [shortCells, Finset.mem_filter] at hab
    have hbnd := hT.in_bounds (a, b) hab.1
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_filter.mpr ⟨hab.1, rfl⟩
  have hle : (shortCells k T).card ≤ ∑ x ∈ Finset.range (min k n), (T.filter (fun cell => cell.1 = x)).card :=
    le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have hsum : (∑ x ∈ Finset.range (min k n), (T.filter (fun cell => cell.1 = x)).card) = min k n := by
    calc ∑ x ∈ Finset.range (min k n), (T.filter (fun cell => cell.1 = x)).card
        = ∑ _x ∈ Finset.range (min k n), 1 := Finset.sum_congr rfl fun x hx =>
            hrow x (by have := Finset.mem_range.mp hx; omega)
      _ = min k n := by simp
  omega

private theorem triangle_le_of_all_one {n mask : ℕ} {T : Finset (ℕ × ℕ)} (hn : 0 < n)
    (hT : RealizesDivisorGraph n mask n 1 T)
    (hone : ∀ d ∈ properDivisors n, maskHasDivisor n mask d = true)
    (k : ℕ) : (shortCells k T).card ≤ k := by
  have hC : IsClique n mask (Finset.range n) := by
    refine ⟨fun x hx => Finset.mem_range.mp hx, fun x hx y hy hne => ?_⟩
    have hxlt := Finset.mem_range.mp hx
    have hylt := Finset.mem_range.mp hy
    have hmod : x % n ≠ y % n := by
      rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt]; exact hne
    have hd := gcd_modDiff_mem_properDivisors hn hmod
    have hr0 : modDiff n x y ≠ 0 := mt (modDiff_eq_zero_iff hn).mp hmod
    unfold adjMask
    rw [ite_eq_right (by simp [hn.ne'])]
    simp [bne_iff_ne.mpr hr0, hone _ hd]
  have hcol : ∀ y < n, (T.filter (fun cell => cell.2 = y)).card = 1 := by
    intro y hy
    have hIy : IsIndep n mask ({y} : Finset ℕ) :=
      ⟨fun a ha => by simp only [Finset.mem_singleton] at ha; subst ha; exact hy,
       fun a ha b hb hne => by
         simp only [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact absurd rfl hne⟩
    have hhit := hT.rect_hit_one (Finset.range n) hC (Finset.card_range n) {y} hIy
      (Finset.card_singleton y)
    have hfeq : T.filter (fun cell => cell.1 ∈ Finset.range n ∧ cell.2 ∈ ({y} : Finset ℕ)) =
        T.filter (fun cell => cell.2 = y) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_range]
      constructor
      · rintro ⟨hab, _, hb⟩; exact ⟨hab, hb⟩
      · rintro ⟨hab, hb⟩; exact ⟨hab, (hT.in_bounds (a, b) hab).1, hb⟩
    rw [hfeq] at hhit
    exact hhit
  have hcov : shortCells k T ⊆ (Finset.range (min k n)).biUnion (fun y => T.filter (fun cell => cell.2 = y)) := by
    intro ⟨a, b⟩ hab
    simp only [shortCells, Finset.mem_filter] at hab
    have hbnd := hT.in_bounds (a, b) hab.1
    refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_filter.mpr ⟨hab.1, rfl⟩
  have hle : (shortCells k T).card ≤ ∑ y ∈ Finset.range (min k n), (T.filter (fun cell => cell.2 = y)).card :=
    le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have hsum : (∑ y ∈ Finset.range (min k n), (T.filter (fun cell => cell.2 = y)).card) = min k n := by
    calc ∑ y ∈ Finset.range (min k n), (T.filter (fun cell => cell.2 = y)).card
        = ∑ _y ∈ Finset.range (min k n), 1 := Finset.sum_congr rfl fun y hy =>
            hcol y (by have := Finset.mem_range.mp hy; omega)
      _ = min k n := by simp
  omega

theorem trivial_p_one_triangle_le {n mask : ℕ} {T : Finset (ℕ × ℕ)}
    (hT : RealizesDivisorGraph n mask 1 n T)
    (hprune : PruningHyp n mask 1 n ∨ PruningHyp n (complementMask n mask) n 1)
    (k : ℕ) : (shortCells k T).card ≤ k := by
  have hn : 0 < n := hprune.elim (fun h => h.q_pos) (fun h => h.p_pos)
  rcases hprune with h1 | h2
  · exact triangle_le_of_all_zero hn hT (all_zero_of_pruning_one hn h1) k
  · rw [← shortCells_image_swap k T]
    exact triangle_le_of_all_one hn hT.transpose_complement (all_one_of_pruning_n hn h2) k

theorem trivial_p_n_triangle_le {n mask : ℕ} {T : Finset (ℕ × ℕ)}
    (hT : RealizesDivisorGraph n mask n 1 T)
    (hprune : PruningHyp n mask n 1 ∨ PruningHyp n (complementMask n mask) 1 n)
    (k : ℕ) : (shortCells k T).card ≤ k := by
  have hn : 0 < n := hprune.elim (fun h => h.p_pos) (fun h => h.q_pos)
  rcases hprune with h1 | h2
  · exact triangle_le_of_all_one hn hT (all_one_of_pruning_n hn h1) k
  · rw [← shortCells_image_swap k T]
    exact triangle_le_of_all_zero hn hT.transpose_complement (all_zero_of_pruning_one hn h2) k

end TrivialFactorizations

section FastEquivalence

/-- Precomputed `divisorIndex? n d` for `0 ≤ d ≤ n`. -/
def buildDivIdx (n : ℕ) : Array (Option ℕ) :=
  ((List.range (n + 1)).map (divisorIndex? n)).toArray

/-- Precomputed `if u == 0 then none else divisorIndex? n (Nat.gcd u n)` for `0 ≤ u < n`. -/
def buildGcdIdx (n : ℕ) : Array (Option ℕ) :=
  ((List.range n).map fun u => if u == 0 then none else divisorIndex? n (Nat.gcd u n)).toArray

/-- Fast bitmask of neighbors of `0` in `(n, mask)` using precomputed `gcdIdx`. -/
def fastAdj0 (n mask : ℕ) (gcdIdx : Array (Option ℕ)) : ℕ :=
  (List.range n).foldl (fun acc u =>
    match gcdIdx[u]? with
    | some (some i) => if mask.testBit i then acc ||| (1 <<< u) else acc
    | _ => acc) 0

/-- Cyclic left rotation of an `n`-bit mask by `v < n`. -/
def rotLeftMask (n adj0 v : ℕ) : ℕ :=
  if v == 0 then adj0
  else (((adj0 <<< v) ||| (adj0 >>> (n - v))) &&& fullMask n)

/-- Fast adjacency bitmask array for `(n, mask)` obtained by rotating `adj0`. -/
def fastAdjArray (n adj0 : ℕ) : Array ℕ :=
  ((List.range n).map (rotLeftMask n adj0)).toArray

/-- Fast complement adjacency bitmask array obtained from `adjArr`. -/
def fastCompAdjArray (n : ℕ) (adjArr : Array ℕ) : Array ℕ :=
  ((List.range n).map fun v =>
    (fullMask n ^^^ adjArr[v]?.getD 0) ^^^ (1 <<< v)).toArray

private theorem foldl_fastAdj0_eq (n mask : ℕ) :
    ∀ m ≤ n,
      (List.range m).foldl (fun acc u =>
        match (buildGcdIdx n)[u]? with
        | some (some i) => if mask.testBit i then acc ||| (1 <<< u) else acc
        | _ => acc) 0 =
      (List.range m).foldl (fun acc u =>
        if adjMask n mask 0 u then acc ||| (1 <<< u) else acc) 0 := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm' : m ≤ n := by omega
    have hmlt : m < n := by omega
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih hm']
    have hget : (buildGcdIdx n)[m]? =
        some (if m == 0 then none else divisorIndex? n (Nat.gcd m n)) := by
      simp [buildGcdIdx, hmlt]
    rw [hget]
    by_cases hm0 : m = 0
    · subst hm0
      simp [adjMask_irrefl]
    · have hne0 : (m == 0) = false := beq_false_of_ne hm0
      have hmod : modDiff n 0 m = n - m := by
        unfold modDiff
        rw [Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt hmlt, Nat.mod_eq_of_lt (by omega)]
      have hgcd : Nat.gcd (modDiff n 0 m) n = Nat.gcd m n := by
        rw [hmod, gcd_sub_right_self (le_of_lt hmlt)]
      have hr0 : (modDiff n 0 m != 0) = true :=
        bne_iff_ne.mpr (by rw [hmod]; exact Nat.sub_ne_zero_of_lt hmlt)
      have hadj : adjMask n mask 0 m = maskHasDivisor n mask (Nat.gcd m n) := by
        unfold adjMask
        rw [ite_eq_right (by simp [(Nat.lt_of_le_of_lt (Nat.zero_le m) hmlt).ne'])]
        dsimp only
        rw [hr0, hgcd, Bool.true_and]
      rw [hne0, ite_eq_right Bool.false_ne_true, hadj]
      unfold maskHasDivisor
      cases hidx : divisorIndex? n (Nat.gcd m n) <;> simp

theorem fastAdj0_eq (n mask : ℕ) :
    fastAdj0 n mask (buildGcdIdx n) = adjBitmask n mask 0 :=
  foldl_fastAdj0_eq n mask n (le_refl n)

theorem rotLeftMask_eq {n mask v : ℕ} (hv : v < n) :
    rotLeftMask n (adjBitmask n mask 0) v = adjBitmask n mask v := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le v) hv
  by_cases hv0 : v = 0
  · subst hv0; simp [rotLeftMask]
  · apply Nat.eq_of_testBit_eq
    intro u
    rw [rotLeftMask, ite_eq_right (by simp [hv0]), testBit_adjBitmask]
    rw [Nat.testBit_and, Nat.testBit_or, fullMask, Nat.shiftLeft_eq 1 n, Nat.one_mul,
      Nat.testBit_two_pow_sub_one]
    by_cases hun : u < n
    · simp only [hun, decide_true, Bool.and_true, Bool.true_and]
      by_cases hvu : v ≤ u
      · have h1 : (adjBitmask n mask 0 <<< v).testBit u = adjMask n mask 0 (u - v) := by
          rw [Nat.testBit_shiftLeft, decide_eq_true hvu, Bool.true_and, testBit_adjBitmask,
            decide_eq_true (by omega), Bool.true_and]
        have h2 : (adjBitmask n mask 0 >>> (n - v)).testBit u = false := by
          rw [Nat.testBit_shiftRight, testBit_adjBitmask, decide_eq_false (by omega), Bool.false_and]
        rw [h1, h2, Bool.or_false]
        have hadd := adjMask_add n mask 0 (u - v) v
        rw [Nat.zero_add, Nat.sub_add_cancel hvu] at hadd
        exact hadd.symm
      · have huv : u < v := Nat.lt_of_not_ge hvu
        have h1 : (adjBitmask n mask 0 <<< v).testBit u = false := by
          rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]
        have h2 : (adjBitmask n mask 0 >>> (n - v)).testBit u =
            adjMask n mask 0 (u + (n - v)) := by
          rw [Nat.testBit_shiftRight, Nat.add_comm (n - v) u, testBit_adjBitmask,
            decide_eq_true (by omega), Bool.true_and]
        rw [h1, h2, Bool.false_or]
        have hadd := adjMask_add n mask 0 (u + (n - v)) v
        have hsum : u + (n - v) + v = u + n := by omega
        rw [Nat.zero_add, hsum] at hadd
        rw [← hadd, ← adjMask_mod n mask v (u + n), Nat.add_mod_right, adjMask_mod]
    · simp [hun]

theorem fastAdjArray_eq (n mask : ℕ) :
    fastAdjArray n (adjBitmask n mask 0) = adjArray n mask := by
  unfold fastAdjArray adjArray
  apply Array.ext
  · simp
  · intro i hi1 hi2
    have hi : i < n := by simpa using hi1
    simp [rotLeftMask_eq hi]

theorem fastCompAdjArray_eq (n mask : ℕ) :
    fastCompAdjArray n (adjArray n mask) = adjArray n (complementMask n mask) := by
  unfold fastCompAdjArray
  apply Array.ext
  · simp [adjArray]
  · intro i hi1 hi2
    have hi : i < n := by simpa using hi1
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
    rw [adjArray_getElem? hi, Option.getD_some]
    have hcomp_elem : (adjArray n (complementMask n mask))[i] = adjBitmask n (complementMask n mask) i := by
      simp [adjArray]
    rw [hcomp_elem]
    apply Nat.eq_of_testBit_eq
    intro u
    rw [Nat.testBit_xor, Nat.testBit_xor, fullMask, Nat.shiftLeft_eq 1 n, Nat.shiftLeft_eq 1 i,
      Nat.one_mul, Nat.one_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow,
      testBit_adjBitmask, testBit_adjBitmask]
    by_cases hun : u < n
    · simp only [hun, decide_true, Bool.true_and]
      by_cases hiu : i = u
      · subst hiu
        simp [adjMask_irrefl]
      · have hmod : i % n ≠ u % n := by
          rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hun]; exact hiu
        simp [hiu, adjMask_complement hn hmod]
    · simp [hun, show i ≠ u by omega]

/-- Precomputed multiplier-closure requirement for one divisor `d` and `p`. -/
def multReqForDiv (n p d : ℕ) (divIdx : Array (Option ℕ)) : Bool × ℕ :=
  (List.range n).foldl (fun (bad, req) u =>
    if Nat.Coprime u p then
      let g := Nat.gcd (u * d) n
      match divIdx[g]? with
      | some (some j) => (bad, req ||| (1 <<< j))
      | _ => (true, req)
    else (bad, req)) (false, 0)

/-- Precomputed multiplier-closure table for `(n, p)`. -/
def buildMultReqs (n p : ℕ) (divIdx : Array (Option ℕ)) : List (ℕ × Bool × ℕ) :=
  (List.range (properDivisors n).length).zip (properDivisors n) |>.map fun (i, d) =>
    let (bad, req) := multReqForDiv n p d divIdx
    (i, bad, req)

/-- Fast `O(divs.length)` check equivalent to `checkTailMultiplierClosure n mask p`. -/
def fastCheckTailClosed (mask : ℕ) (reqs : List (ℕ × Bool × ℕ)) : Bool :=
  reqs.all fun (i, bad, req) =>
    !(mask.testBit i) || (!bad && ((mask &&& req) == req))

private theorem multReqForDiv_foldl_spec {n p d : ℕ} (hn : 0 < n) (divIdx : Array (Option ℕ))
    (hdiv : ∀ g ≤ n, divIdx[g]? = some (divisorIndex? n g)) :
    ∀ m ≤ n, ∀ bad0 : Bool × ℕ,
      let res := (List.range m).foldl (fun (acc : Bool × ℕ) u =>
        if Nat.Coprime u p then
          let g := Nat.gcd (u * d) n
          match divIdx[g]? with
          | some (some j) => (acc.1, acc.2 ||| (1 <<< j))
          | _ => (true, acc.2)
        else acc) (bad0.1, bad0.2)
      (res.1 = true ↔ bad0.1 = true ∨
        ∃ u < m, Nat.Coprime u p ∧ divisorIndex? n (Nat.gcd (u * d) n) = none) ∧
      (∀ j : ℕ, res.2.testBit j = true ↔ bad0.2.testBit j = true ∨
        ∃ u < m, Nat.Coprime u p ∧ divisorIndex? n (Nat.gcd (u * d) n) = some j) := by
  intro m hm
  induction m with
  | zero =>
    intro bad0
    simp
  | succ m ih =>
    intro bad0
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hm_le : m ≤ n := by omega
    have ih' := ih hm_le bad0
    set acc := (List.range m).foldl (fun (acc : Bool × ℕ) u =>
      if Nat.Coprime u p then
        let g := Nat.gcd (u * d) n
        match divIdx[g]? with
        | some (some j) => (acc.1, acc.2 ||| (1 <<< j))
        | _ => (true, acc.2)
      else acc) (bad0.1, bad0.2)
    have hgle : Nat.gcd (m * d) n ≤ n := Nat.gcd_le_right _ hn
    have hget := hdiv (Nat.gcd (m * d) n) hgle
    by_cases hcop : Nat.Coprime m p
    · simp only [ite_eq_left hcop, hget]
      cases hidx : divisorIndex? n (Nat.gcd (m * d) n) with
      | none =>
        dsimp only
        refine ⟨?_, ?_⟩
        · simp only [true_iff]; exact Or.inr ⟨m, Nat.lt_succ_self m, hcop, hidx⟩
        · intro j
          rw [ih'.2 j]
          constructor
          · rintro (h | ⟨u, hu, hcu, hgu⟩)
            · exact Or.inl h
            · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, hcu, hgu⟩
          · rintro (h | ⟨u, hu, hcu, hgu⟩)
            · exact Or.inl h
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
              · exact Or.inr ⟨u, hu', hcu, hgu⟩
              · rw [hidx] at hgu; cases hgu
      | some k =>
        dsimp only
        refine ⟨?_, ?_⟩
        · rw [ih'.1]
          constructor
          · rintro (h | ⟨u, hu, hcu, hgu⟩)
            · exact Or.inl h
            · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, hcu, hgu⟩
          · rintro (h | ⟨u, hu, hcu, hgu⟩)
            · exact Or.inl h
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
              · exact Or.inr ⟨u, hu', hcu, hgu⟩
              · rw [hidx] at hgu; cases hgu
        · intro j
          rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul,
            Nat.testBit_two_pow, ih'.2 j]
          constructor
          · rintro ((h | ⟨u, hu, hcu, hgu⟩) | hkj)
            · exact Or.inl h
            · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, hcu, hgu⟩
            · simp only [decide_eq_true_eq] at hkj
              subst hkj
              exact Or.inr ⟨m, Nat.lt_succ_self m, hcop, hidx⟩
          · rintro (h | ⟨u, hu, hcu, hgu⟩)
            · exact Or.inl (Or.inl h)
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
              · exact Or.inl (Or.inr ⟨u, hu', hcu, hgu⟩)
              · rw [hidx] at hgu
                cases hgu
                exact Or.inr (by simp)
    · simp only [ite_eq_right hcop]
      refine ⟨?_, ?_⟩
      · rw [ih'.1]
        constructor
        · rintro (h | ⟨u, hu, hcu, hgu⟩)
          · exact Or.inl h
          · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, hcu, hgu⟩
        · rintro (h | ⟨u, hu, hcu, hgu⟩)
          · exact Or.inl h
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
            · exact Or.inr ⟨u, hu', hcu, hgu⟩
            · exact absurd hcu hcop
      · intro j
        rw [ih'.2 j]
        constructor
        · rintro (h | ⟨u, hu, hcu, hgu⟩)
          · exact Or.inl h
          · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, hcu, hgu⟩
        · rintro (h | ⟨u, hu, hcu, hgu⟩)
          · exact Or.inl h
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
            · exact Or.inr ⟨u, hu', hcu, hgu⟩
            · exact absurd hcu hcop

theorem fastCheckTailClosed_eq {n mask p : ℕ} (hn : 0 < n) :
    fastCheckTailClosed mask (buildMultReqs n p (buildDivIdx n)) =
      checkTailMultiplierClosure n mask p := by
  have hdiv : ∀ g ≤ n, (buildDivIdx n)[g]? = some (divisorIndex? n g) := by
    intro g hg
    simp [buildDivIdx, Nat.lt_succ_of_le hg]
  apply Bool.eq_iff_iff.mpr
  simp only [fastCheckTailClosed, buildMultReqs, List.all_eq_true, List.mem_map,
    Prod.exists, forall_exists_index, and_imp, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, checkTailMultiplierClosure, decide_eq_false_iff_not, List.mem_range]
  constructor
  · intro hfast d hd
    obtain ⟨i, hi_idx, hilt⟩ := divisorIndex?_isSome_of_mem hd
    have hget : (properDivisors n)[i]? = some d := (divisorIndex?_some_lt hi_idx).2
    have hget_elem : (properDivisors n)[i] = d :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem hilt, hget])
    have hzip : (i, d) ∈ (List.range (properDivisors n).length).zip (properDivisors n) := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp [hilt], ?_⟩
      simp [List.getElem_zip, List.getElem_range, hget_elem]
    have hspec := multReqForDiv_foldl_spec hn (buildDivIdx n) hdiv (p := p) (d := d) n (le_refl n)
      (false, 0)
    cases hreq : multReqForDiv n p d (buildDivIdx n) with
    | mk bad req =>
      have hfast' := hfast (i, bad, req) i d hzip (by rw [hreq])
      by_cases hmi : mask.testBit i = true
      · right
        have hmd_t : maskHasDivisor n mask d = true := by simp [maskHasDivisor, hi_idx, hmi]
        rcases hfast' with hfalse | ⟨hnbad, hand⟩
        · rw [hmi] at hfalse; cases hfalse
        · intro u hu
          by_cases hcop : Nat.Coprime u p
          · right
            have hbad_f : bad = false := by simpa using hnbad
            have hspec1 := hspec.1
            have hspec2 := hspec.2
            change (multReqForDiv n p d (buildDivIdx n)).1 = true ↔ _ at hspec1
            change ∀ j, (multReqForDiv n p d (buildDivIdx n)).2.testBit j = true ↔ _ at hspec2
            rw [hreq] at hspec1 hspec2
            cases hidxg : divisorIndex? n (Nat.gcd (u * d) n) with
            | none =>
              have hbad_t : bad = true := hspec1.mpr (Or.inr ⟨u, hu, hcop, hidxg⟩)
              rw [hbad_f] at hbad_t; cases hbad_t
            | some j =>
              have hreq_j : req.testBit j = true := (hspec2 j).mpr (Or.inr ⟨u, hu, hcop, hidxg⟩)
              have hand_eq : (mask &&& req) = req := by simpa using hand
              have hbit : (mask &&& req).testBit j = true := by rw [hand_eq]; exact hreq_j
              rw [Nat.testBit_and, Bool.and_eq_true] at hbit
              simp [maskHasDivisor, hidxg, hbit.1]
          · exact Or.inl hcop
      · left
        have hmi_f : mask.testBit i = false := Bool.eq_false_iff.mpr hmi
        simp [maskHasDivisor, hi_idx, hmi_f]
  · rintro hspec ⟨i, bad, req⟩ i' d hzip hpair
    have hlen : i' < (List.range (properDivisors n).length).length ∧
        i' < (properDivisors n).length := by
      have := List.of_mem_zip hzip
      simp only [List.mem_range] at this
      exact ⟨by simpa using this.1, this.1⟩
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hzip
    simp only [List.getElem_zip, List.getElem_range] at hk_eq
    have hi'_eq : k = i' := congrArg Prod.fst hk_eq
    subst k
    have hd_get : (properDivisors n)[i']? = some d := by
      have hd_eq : (properDivisors n)[i'] = d := by simpa using congrArg Prod.snd hk_eq
      rw [List.getElem?_eq_getElem hlen.2, hd_eq]
    have hd_mem : d ∈ properDivisors n := List.mem_of_getElem? hd_get
    have hd_idx : divisorIndex? n d = some i' := by
      cases hx : divisorIndex? n d with
      | none => exact absurd hd_mem (divisorIndex?_none_not_mem hx)
      | some j =>
        obtain ⟨hj_lt, hj_get⟩ := divisorIndex?_some_lt hx
        have hnod : (properDivisors n).Nodup :=
          (List.nodup_range.filter _ : (properDivisors n).Nodup)
        have hjk : j = i' := by
          have hj' : (properDivisors n)[j] = d := by
            simpa [List.getElem?_eq_getElem hj_lt] using hj_get
          have hk' : (properDivisors n)[i'] = d := by
            simpa [List.getElem?_eq_getElem hlen.2] using hd_get
          exact (List.Nodup.getElem_inj_iff hnod).mp (hj'.trans hk'.symm)
        subst j; rfl
    rcases Prod.mk.inj hpair with ⟨hi_eq, hpair_snd⟩
    subst i
    have hmult_eq : multReqForDiv n p d (buildDivIdx n) = (bad, req) :=
      Prod.ext (congrArg Prod.fst hpair_snd) (congrArg Prod.snd hpair_snd)
    by_cases hmk : mask.testBit i' = true
    · right
      have hmd_t : maskHasDivisor n mask d = true := by simp [maskHasDivisor, hd_idx, hmk]
      have hclosed := hspec d hd_mem
      rcases hclosed with hmd_f | hall
      · rw [hmd_t] at hmd_f; cases hmd_f
      · have hm_spec := multReqForDiv_foldl_spec hn (buildDivIdx n) hdiv (p := p) (d := d)
          n (le_refl n) (false, 0)
        have hspec1 := hm_spec.1
        have hspec2 := hm_spec.2
        change (multReqForDiv n p d (buildDivIdx n)).1 = true ↔ _ at hspec1
        change ∀ j, (multReqForDiv n p d (buildDivIdx n)).2.testBit j = true ↔ _ at hspec2
        rw [hmult_eq] at hspec1 hspec2
        refine ⟨?_, ?_⟩
        · by_contra hbad
          have hbad_t : bad = true := by simpa using hbad
          obtain ⟨u, hu, hcop, hidxg⟩ := (hspec1.mp hbad_t).resolve_left (by simp)
          rcases hall u hu with hnot | hok
          · exact absurd hcop hnot
          · simp [maskHasDivisor, hidxg] at hok
        · simp only [beq_iff_eq]
          apply Nat.eq_of_testBit_eq
          intro j
          rw [Nat.testBit_and]
          by_cases hreqj : req.testBit j = true
          · obtain ⟨u, hu, hcop, hidxg⟩ := ((hspec2 j).mp hreqj).resolve_left (by simp)
            rcases hall u hu with hnot | hok
            · exact absurd hcop hnot
            · simp only [maskHasDivisor, hidxg] at hok
              rw [hok, hreqj]; rfl
          · have hreq_f : req.testBit j = false := Bool.eq_false_iff.mpr hreqj
            rw [hreq_f, Bool.and_false]
    · left
      simp [hmk]

/-- Precomputed admissible-lead exclusion bitmask for `(n, q)` and divisor `d`. -/
def leadForbidForDiv (n q d : ℕ) (divIdx : Array (Option ℕ)) : Bool × ℕ :=
  (List.range n).foldl (fun (badN, forbid) u =>
    if Nat.Coprime u q then
      let g := Nat.gcd (u * d) n
      if g < n then
        match divIdx[g]? with
        | some (some j) => (badN, forbid ||| (1 <<< j))
        | _ => (badN, forbid)
      else (true, forbid)
    else (badN, forbid)) (false, 0)

/-- Precomputed admissible-lead info for `(n, q)`. -/
def buildLeadInfos (n q : ℕ) (divIdx : Array (Option ℕ)) : List (ℕ × Bool × ℕ) :=
  (List.range (properDivisors n).length).zip (properDivisors n) |>.map fun (i, d) =>
    let (badN, forbid) := leadForbidForDiv n q d divIdx
    (i, badN, forbid)

/-- Fast computation of `admissibleLeadMask n mask q` in `O(divs.length)` bitwise ops. -/
def fastAdmissibleLeadMask (mask : ℕ) (infos : List (ℕ × Bool × ℕ)) : ℕ :=
  infos.foldl (fun acc (i, badN, forbid) =>
    if !badN && ((mask &&& forbid) == 0) then acc ||| (1 <<< i) else acc) 0

private theorem leadForbidForDiv_foldl_spec {n q d : ℕ} (hn : 0 < n) (divIdx : Array (Option ℕ))
    (hdiv : ∀ g ≤ n, divIdx[g]? = some (divisorIndex? n g)) :
    ∀ m ≤ n, ∀ init : Bool × ℕ,
      let res := (List.range m).foldl (fun (acc : Bool × ℕ) u =>
        if Nat.Coprime u q then
          let g := Nat.gcd (u * d) n
          if g < n then
            match divIdx[g]? with
            | some (some j) => (acc.1, acc.2 ||| (1 <<< j))
            | _ => (acc.1, acc.2)
          else (true, acc.2)
        else acc) (init.1, init.2)
      (res.1 = true ↔ init.1 = true ∨
        ∃ u < m, Nat.Coprime u q ∧ ¬ (Nat.gcd (u * d) n < n)) ∧
      (∀ j : ℕ, res.2.testBit j = true ↔ init.2.testBit j = true ∨
        ∃ u < m, Nat.Coprime u q ∧ Nat.gcd (u * d) n < n ∧
          divisorIndex? n (Nat.gcd (u * d) n) = some j) := by
  intro m hm
  induction m with
  | zero => intro init; simp
  | succ m ih =>
    intro init
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hm_le : m ≤ n := by omega
    have ih' := ih hm_le init
    have hgle : Nat.gcd (m * d) n ≤ n := Nat.gcd_le_right _ hn
    have hget := hdiv (Nat.gcd (m * d) n) hgle
    by_cases hcop : Nat.Coprime m q
    · simp only [ite_eq_left hcop]
      by_cases hglt : Nat.gcd (m * d) n < n
      · simp only [ite_eq_left hglt, hget]
        cases hidx : divisorIndex? n (Nat.gcd (m * d) n) with
        | none =>
          dsimp only
          refine ⟨?_, ?_⟩
          · rw [ih'.1]
            constructor
            · rintro (h | ⟨u, hu, hcu, hnu⟩)
              · exact Or.inl h
              · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, hcu, hnu⟩
            · rintro (h | ⟨u, hu, hcu, hnu⟩)
              · exact Or.inl h
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
                · exact Or.inr ⟨u, hu', hcu, hnu⟩
                · exact absurd hglt hnu
          · intro j
            rw [ih'.2 j]
            constructor
            · rintro (h | ⟨u, hu, hcu, hlt, hgu⟩)
              · exact Or.inl h
              · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, hcu, hlt, hgu⟩
            · rintro (h | ⟨u, hu, hcu, hlt, hgu⟩)
              · exact Or.inl h
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
                · exact Or.inr ⟨u, hu', hcu, hlt, hgu⟩
                · rw [hidx] at hgu; cases hgu
        | some k =>
          dsimp only
          refine ⟨?_, ?_⟩
          · rw [ih'.1]
            constructor
            · rintro (h | ⟨u, hu, hcu, hnu⟩)
              · exact Or.inl h
              · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, hcu, hnu⟩
            · rintro (h | ⟨u, hu, hcu, hnu⟩)
              · exact Or.inl h
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
                · exact Or.inr ⟨u, hu', hcu, hnu⟩
                · exact absurd hglt hnu
          · intro j
            rw [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul,
              Nat.testBit_two_pow, ih'.2 j]
            constructor
            · rintro ((h | ⟨u, hu, hcu, hlt, hgu⟩) | hkj)
              · exact Or.inl h
              · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, hcu, hlt, hgu⟩
              · simp only [decide_eq_true_eq] at hkj
                subst hkj
                exact Or.inr ⟨m, Nat.lt_succ_self m, hcop, hglt, hidx⟩
            · rintro (h | ⟨u, hu, hcu, hlt, hgu⟩)
              · exact Or.inl (Or.inl h)
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
                · exact Or.inl (Or.inr ⟨u, hu', hcu, hlt, hgu⟩)
                · rw [hidx] at hgu; cases hgu; exact Or.inr (by simp)
      · simp only [ite_eq_right hglt]
        refine ⟨?_, ?_⟩
        · simp only [true_iff]; exact Or.inr ⟨m, Nat.lt_succ_self m, hcop, hglt⟩
        · intro j
          rw [ih'.2 j]
          constructor
          · rintro (h | ⟨u, hu, hcu, hlt, hgu⟩)
            · exact Or.inl h
            · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, hcu, hlt, hgu⟩
          · rintro (h | ⟨u, hu, hcu, hlt, hgu⟩)
            · exact Or.inl h
            · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
              · exact Or.inr ⟨u, hu', hcu, hlt, hgu⟩
              · exact absurd hlt hglt
    · simp only [ite_eq_right hcop]
      refine ⟨?_, ?_⟩
      · rw [ih'.1]
        constructor
        · rintro (h | ⟨u, hu, hcu, hnu⟩)
          · exact Or.inl h
          · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, hcu, hnu⟩
        · rintro (h | ⟨u, hu, hcu, hnu⟩)
          · exact Or.inl h
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
            · exact Or.inr ⟨u, hu', hcu, hnu⟩
            · exact absurd hcu hcop
      · intro j
        rw [ih'.2 j]
        constructor
        · rintro (h | ⟨u, hu, hcu, hlt, hgu⟩)
          · exact Or.inl h
          · exact Or.inr ⟨u, Nat.lt_succ_of_lt hu, hcu, hlt, hgu⟩
        · rintro (h | ⟨u, hu, hcu, hlt, hgu⟩)
          · exact Or.inl h
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu' | rfl
            · exact Or.inr ⟨u, hu', hcu, hlt, hgu⟩
            · exact absurd hcu hcop

private theorem admissibleLeadMask_foldl_ge (n mask q k : ℕ) :
    ∀ m init : ℕ, init.testBit k = false → m ≤ k →
      ((List.range m).foldl (fun acc i =>
        match (properDivisors n)[i]? with
        | none => acc
        | some d =>
          let ok := (List.range n).all fun u =>
            !(decide (Nat.Coprime u q)) ||
            (Nat.gcd (u * d) n < n && !(maskHasDivisor n mask (Nat.gcd (u * d) n)))
          if ok then acc ||| (1 <<< i) else acc) init).testBit k = false := by
  intro m
  induction m with
  | zero => intro init hinit _; simpa using hinit
  | succ m ih =>
    intro init hinit hmk
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev := ih init hinit (by omega)
    cases (properDivisors n)[m]? with
    | none => exact hprev
    | some d =>
      dsimp only
      split_ifs
      · rw [Nat.testBit_or, hprev, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
          decide_eq_false (by omega), Bool.false_or]
      · exact hprev

private theorem fastAdmissibleLeadMask_foldl_testBit (mask : ℕ) :
    ∀ (infos : List (ℕ × Bool × ℕ)) (init k : ℕ),
      (infos.foldl (fun acc (i, badN, forbid) =>
        if !badN && ((mask &&& forbid) == 0) then acc ||| (1 <<< i) else acc) init).testBit k =
      (init.testBit k ||
        infos.any (fun (i, badN, forbid) => (i == k) && !badN && ((mask &&& forbid) == 0))) := by
  intro infos
  induction infos with
  | nil => intro init k; simp
  | cons x xs ih =>
    intro init k
    rcases x with ⟨i, badN, forbid⟩
    simp only [List.foldl_cons, List.any_cons]
    by_cases hok : (!badN && ((mask &&& forbid) == 0)) = true
    · rw [ite_eq_left hok, ih, Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      rcases Bool.and_eq_true _ _ |>.mp hok with ⟨hnb, hzero⟩
      by_cases hik : i = k
      · subst hik; simp [hnb, hzero]
      · have heq : (i == k) = false := beq_false_of_ne hik
        simp [hik, heq]
    · have hokf : (!badN && ((mask &&& forbid) == 0)) = false := Bool.eq_false_iff.mpr hok
      rw [ite_eq_right hok, ih, Bool.and_assoc, hokf, Bool.and_false, Bool.false_or]

theorem fastAdmissibleLeadMask_eq {n mask q : ℕ} (hn : 0 < n) :
    fastAdmissibleLeadMask mask (buildLeadInfos n q (buildDivIdx n)) =
      admissibleLeadMask n mask q := by
  have hdiv : ∀ g ≤ n, (buildDivIdx n)[g]? = some (divisorIndex? n g) := by
    intro g hg
    simp [buildDivIdx, Nat.lt_succ_of_le hg]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [fastAdmissibleLeadMask, fastAdmissibleLeadMask_foldl_testBit]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hany
    rw [List.any_eq_true] at hany
    rcases hany with ⟨⟨i, badN, forbid⟩, hmem, hcond⟩
    simp only [buildLeadInfos, List.mem_map, Prod.exists] at hmem
    rcases hmem with ⟨i', d, hzip, hpair⟩
    rcases Prod.mk.inj hpair with ⟨hi_eq, hpair_snd⟩
    subst i'
    have hforbid_eq : leadForbidForDiv n q d (buildDivIdx n) = (badN, forbid) :=
      Prod.ext (congrArg Prod.fst hpair_snd) (congrArg Prod.snd hpair_snd)
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨hik, hnb⟩, hzero⟩
    subst i
    have hi_lt : k < (properDivisors n).length := (List.of_mem_zip hzip).1 |> List.mem_range.mp
    obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp hzip
    simp only [List.getElem_zip, List.getElem_range] at hm_eq
    have him : m = k := congrArg Prod.fst hm_eq
    subst m
    have hd_get : (properDivisors n)[k]? = some d := by
      have hd_eq : (properDivisors n)[k] = d := by simpa using congrArg Prod.snd hm_eq
      rw [List.getElem?_eq_getElem hi_lt, hd_eq]
    have hd_mem : d ∈ properDivisors n := List.mem_of_getElem? hd_get
    have hd_idx : divisorIndex? n d = some k := by
      cases hx : divisorIndex? n d with
      | none => exact absurd hd_mem (divisorIndex?_none_not_mem hx)
      | some j =>
        obtain ⟨hj_lt, hj_get⟩ := divisorIndex?_some_lt hx
        have hnod : (properDivisors n).Nodup := (List.nodup_range.filter _)
        have hji : j = k := (List.Nodup.getElem_inj_iff hnod).mp (by
          simpa [List.getElem?_eq_getElem hj_lt, List.getElem?_eq_getElem hi_lt] using
            hj_get.trans hd_get.symm)
        subst j; rfl
    have hspec := leadForbidForDiv_foldl_spec hn (buildDivIdx n) hdiv (q := q) (d := d)
      n (le_refl n) (false, 0)
    have hspec1 := hspec.1
    have hspec2 := hspec.2
    change (leadForbidForDiv n q d (buildDivIdx n)).1 = true ↔ _ at hspec1
    change ∀ j, (leadForbidForDiv n q d (buildDivIdx n)).2.testBit j = true ↔ _ at hspec2
    rw [hforbid_eq] at hspec1 hspec2
    have hbad_f : badN = false := by simpa using hnb
    have hzero_eq : (mask &&& forbid) = 0 := by simpa using hzero
    have hmadm : maskHasDivisor n (admissibleLeadMask n mask q) d = true := by
      rw [maskHasDivisor_admissibleLeadMask_iff]
      refine ⟨hd_mem, fun u hu hcop => ?_⟩
      have hglt : Nat.gcd (u * d) n < n := by
        by_contra hnlt
        have hbad_t : badN = true := hspec1.mpr (Or.inr ⟨u, hu, hcop, hnlt⟩)
        rw [hbad_f] at hbad_t; cases hbad_t
      refine ⟨hglt, ?_⟩
      cases hidxg : divisorIndex? n (Nat.gcd (u * d) n) with
      | none => simp [maskHasDivisor, hidxg]
      | some j =>
        have hforb_j : forbid.testBit j = true :=
          (hspec2 j).mpr (Or.inr ⟨u, hu, hcop, hglt, hidxg⟩)
        have hbit : (mask &&& forbid).testBit j = false := by rw [hzero_eq, Nat.zero_testBit]
        rw [Nat.testBit_and, hforb_j, Bool.and_true] at hbit
        simp [maskHasDivisor, hidxg, hbit]
    simpa [maskHasDivisor, hd_idx] using hmadm
  · intro htest
    by_cases hk : k < (properDivisors n).length
    · have hk_get : (properDivisors n)[k]? = some (properDivisors n)[k] :=
        List.getElem?_eq_getElem hk
      set d := (properDivisors n)[k]
      have hd_mem : d ∈ properDivisors n := List.getElem_mem hk
      have hd_idx : divisorIndex? n d = some k := by
        cases hx : divisorIndex? n d with
        | none => exact absurd hd_mem (divisorIndex?_none_not_mem hx)
        | some j =>
          obtain ⟨hj_lt, hj_get⟩ := divisorIndex?_some_lt hx
          have hnod : (properDivisors n).Nodup := (List.nodup_range.filter _)
          have hjk : j = k := (List.Nodup.getElem_inj_iff hnod).mp (by
            simpa [List.getElem?_eq_getElem hj_lt, hk_get] using hj_get)
          subst hjk; rfl
      have hmadm : maskHasDivisor n (admissibleLeadMask n mask q) d = true := by
        simpa [maskHasDivisor, hd_idx] using htest
      obtain ⟨_, hcond⟩ := maskHasDivisor_admissibleLeadMask_iff.mp hmadm
      have hspec := leadForbidForDiv_foldl_spec hn (buildDivIdx n) hdiv (q := q) (d := d)
        n (le_refl n) (false, 0)
      cases hforb : leadForbidForDiv n q d (buildDivIdx n) with
      | mk badN forbid =>
        have hspec1 := hspec.1
        have hspec2 := hspec.2
        change (leadForbidForDiv n q d (buildDivIdx n)).1 = true ↔ _ at hspec1
        change ∀ j, (leadForbidForDiv n q d (buildDivIdx n)).2.testBit j = true ↔ _ at hspec2
        rw [hforb] at hspec1 hspec2
        have hbad_f : badN = false := by
          by_contra hbt
          have hbt' : badN = true := by simpa using hbt
          obtain ⟨u, hu, hcop, hnlt⟩ := (hspec1.mp hbt').resolve_left (by simp)
          exact hnlt (hcond u hu hcop).1
        have hzero_eq : (mask &&& forbid) = 0 := by
          apply Nat.eq_of_testBit_eq
          intro j
          rw [Nat.zero_testBit, Nat.testBit_and]
          by_cases hfj : forbid.testBit j = true
          · obtain ⟨u, hu, hcop, _, hidxg⟩ := ((hspec2 j).mp hfj).resolve_left (by simp)
            have hmf := (hcond u hu hcop).2
            simp [maskHasDivisor, hidxg] at hmf
            rw [hmf, Bool.false_and]
          · have hfj' : forbid.testBit j = false := Bool.eq_false_iff.mpr hfj
            rw [hfj', Bool.and_false]
        rw [List.any_eq_true]
        have hzip : (k, d) ∈ (List.range (properDivisors n).length).zip (properDivisors n) := by
          rw [List.mem_iff_getElem]
          exact ⟨k, by simp [hk], by simp [List.getElem_zip, List.getElem_range]; rfl⟩
        refine ⟨(k, badN, forbid), ?_, ?_⟩
        · simp only [buildLeadInfos, List.mem_map, Prod.exists]
          exact ⟨k, d, hzip, by simp [hforb]⟩
        · simp [hbad_f, hzero_eq]
    · exfalso
      have hbad : (admissibleLeadMask n mask q).testBit k = false := by
        unfold admissibleLeadMask
        exact admissibleLeadMask_foldl_ge n mask q k (properDivisors n).length 0 (Nat.zero_testBit k)
          (Nat.le_of_not_lt hk)
      rw [hbad] at htest
      cases htest

/-- Fast adjacency lookup from precomputed `adjArr`. -/
def fastAdjMask (adjArr : Array ℕ) (x y : ℕ) : Bool :=
  match adjArr[x]? with
  | some row => row.testBit y
  | none => false

def fastCheckCliqueList (n : ℕ) (adjArr : Array ℕ) (p : ℕ) (c : List ℕ) : Bool :=
  validIndexList n c && (c.length == p) && checkAllPairs (fastAdjMask adjArr) c

def fastCheckIndepList (n : ℕ) (adjArr : Array ℕ) (q : ℕ) (s : List ℕ) : Bool :=
  validIndexList n s && (s.length == q) && checkAllPairs (fun x y => !(fastAdjMask adjArr x y)) s

def fastCheckOrdinaryPartition (n : ℕ) (adjArr : Array ℕ) (p q : ℕ) (U V : List ℕ) : Bool :=
  (p * q == n) &&
  fastCheckCliqueList n adjArr p U &&
  fastCheckIndepList n adjArr q V &&
  checkOrdinarySums n U V

private theorem fastAdjMask_eq_adjMask {n mask x y : ℕ} (hx : x < n) (hy : y < n) :
    fastAdjMask (adjArray n mask) x y = adjMask n mask x y := by
  unfold fastAdjMask
  rw [adjArray_getElem? hx]
  dsimp only
  rw [testBit_adjBitmask, decide_eq_true hy, Bool.true_and]

private theorem list_all_congr {f g : ℕ → Bool} :
    ∀ l : List ℕ, (∀ x ∈ l, f x = g x) → l.all f = l.all g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons]
    rw [h x List.mem_cons_self, list_all_congr xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem checkAllPairs_congr {p₁ p₂ : ℕ → ℕ → Bool} {l : List ℕ}
    (h : ∀ x ∈ l, ∀ y ∈ l, p₁ x y = p₂ x y) :
    checkAllPairs p₁ l = checkAllPairs p₂ l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [checkAllPairs]
    have h1 : as.all (p₁ a) = as.all (p₂ a) :=
      list_all_congr as (fun y hy => h a List.mem_cons_self y (List.mem_cons_of_mem a hy))
    have h2 : checkAllPairs p₁ as = checkAllPairs p₂ as :=
      ih (fun x hx y hy => h x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
    rw [h1, h2]

theorem fastCheckOrdinaryPartition_eq {n mask p q : ℕ} {U V : List ℕ} :
    fastCheckOrdinaryPartition n (adjArray n mask) p q U V =
      checkOrdinaryPartition n mask p q U V := by
  unfold fastCheckOrdinaryPartition checkOrdinaryPartition
    fastCheckCliqueList checkCliqueList fastCheckIndepList checkIndepList
  congr 1; congr 1
  · congr 1
    by_cases hv : validIndexList n U = true
    · have hlt := (validIndexList_spec hv).2
      rw [hv, Bool.true_and]
      congr 1
      exact checkAllPairs_congr fun x hx y hy => fastAdjMask_eq_adjMask (hlt x hx) (hlt y hy)
    · have hvf : validIndexList n U = false := Bool.eq_false_iff.mpr hv
      simp [hvf]
  · by_cases hv : validIndexList n V = true
    · have hlt := (validIndexList_spec hv).2
      rw [hv, Bool.true_and]
      congr 1
      exact checkAllPairs_congr fun x hx y hy => by
        rw [fastAdjMask_eq_adjMask (hlt x hx) (hlt y hy)]
    · have hvf : validIndexList n V = false := Bool.eq_false_iff.mpr hv
      simp [hvf]

def cosetMaskForDiv (n d : ℕ) : ℕ :=
  (List.range n).foldl (fun acc u =>
    if u != 0 && Nat.gcd u n == d then acc ||| (1 <<< u) else acc) 0

def buildCosetMasks (n : ℕ) : List (ℕ × ℕ) :=
  let ds := properDivisors n
  (List.range ds.length).zip (ds.map (cosetMaskForDiv n))

def fastAdj0Coset (mask : ℕ) (cosets : List (ℕ × ℕ)) : ℕ :=
  cosets.foldl (fun acc (i, cm) => if mask.testBit i then acc ||| cm else acc) 0

private theorem cosetMaskForDiv_foldl_testBit (n d : ℕ) :
    ∀ m ≤ n, ∀ u : ℕ,
      ((List.range m).foldl (fun acc v =>
        if v != 0 && Nat.gcd v n == d then acc ||| (1 <<< v) else acc) 0).testBit u = true ↔
        u < m ∧ u ≠ 0 ∧ Nat.gcd u n = d := by
  intro m hm
  induction m with
  | zero => intro u; simp
  | succ m ih =>
    intro u
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih' := ih (by omega) u
    simp only [Nat.shiftLeft_eq, Nat.one_mul] at ih'
    by_cases hcond : (m != 0 && Nat.gcd m n == d) = true
    · simp only [ite_eq_left hcond, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq]
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
      constructor
      · rintro (h | rfl)
        · obtain ⟨hum, hm0, hgcd⟩ := ih'.mp h
          exact ⟨by omega, hm0, hgcd⟩
        · exact ⟨Nat.lt_succ_self m, hcond.1, hcond.2⟩
      · rintro ⟨hum, hu0, hgcd⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hum with hlt | rfl
        · exact Or.inl (ih'.mpr ⟨hlt, hu0, hgcd⟩)
        · exact Or.inr rfl
    · have hfalse : (m != 0 && Nat.gcd m n == d) = false := Bool.eq_false_iff.mpr hcond
      rw [ite_eq_right (by simp [hfalse])]
      simp only [Nat.shiftLeft_eq, Nat.one_mul]
      rw [ih']
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, not_and] at hcond
      constructor
      · rintro ⟨hum, hu0, hgcd⟩; exact ⟨by omega, hu0, hgcd⟩
      · rintro ⟨hum, hu0, hgcd⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hum with hlt | rfl
        · exact ⟨hlt, hu0, hgcd⟩
        · exact absurd hgcd (hcond hu0)

private theorem divisorIndex?_go_getElem {xs : List ℕ} (hnodup : xs.Nodup) :
    ∀ (base k : ℕ) (hk : k < xs.length), divisorIndex?.go xs[k] base xs = some (base + k) := by
  induction xs with
  | nil => intro base k hk; simp at hk
  | cons x xs ih =>
    intro base k hk
    rw [List.nodup_cons] at hnodup
    cases k with
    | zero => simp [divisorIndex?.go]
    | succ k' =>
      have hk' : k' < xs.length := by simpa using hk
      have hne : x ≠ xs[k'] := fun h => hnodup.1 (h ▸ List.getElem_mem hk')
      simp only [List.getElem_cons_succ, divisorIndex?.go, beq_iff_eq, ite_eq_right hne]
      rw [ih hnodup.2 (base + 1) k' hk', Nat.add_assoc, Nat.add_comm 1 k']

private theorem divisorIndex?_getElem {n k : ℕ} (hk : k < (properDivisors n).length) :
    divisorIndex? n (properDivisors n)[k] = some k := by
  have hnodup : (properDivisors n).Nodup :=
    List.Nodup.filter _ List.nodup_range
  unfold divisorIndex?
  simpa using divisorIndex?_go_getElem hnodup 0 k hk

private theorem foldl_fastAdj0Coset_testBit (mask : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (init u : ℕ),
      (l.foldl (fun acc (i, cm) => if mask.testBit i then acc ||| cm else acc) init).testBit u = true ↔
        init.testBit u = true ∨ ∃ p ∈ l, mask.testBit p.1 = true ∧ p.2.testBit u = true := by
  intro l
  induction l with
  | nil => intro init u; simp
  | cons p ps ih =>
    intro init u
    rcases p with ⟨i, cm⟩
    rw [List.foldl_cons]
    by_cases hi : mask.testBit i = true
    · simp only [ite_eq_left hi]
      rw [ih (init ||| cm) u, Nat.testBit_or, Bool.or_eq_true]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ((h0 | hcm) | ⟨q, hq, hq1, hq2⟩)
        · exact Or.inl h0
        · exact Or.inr (Or.inl ⟨hi, hcm⟩)
        · exact Or.inr (Or.inr ⟨q, hq, hq1, hq2⟩)
      · rintro (h0 | (⟨_, hcm⟩ | ⟨q, hq, hq1, hq2⟩))
        · exact Or.inl (Or.inl h0)
        · exact Or.inl (Or.inr hcm)
        · exact Or.inr ⟨q, hq, hq1, hq2⟩
    · simp only [hi, Bool.false_eq_true, ↓reduceIte]
      rw [ih init u]
      simp only [List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro (h0 | ⟨q, hq, hq1, hq2⟩)
        · exact Or.inl h0
        · exact Or.inr (Or.inr ⟨q, hq, hq1, hq2⟩)
      · rintro (h0 | (⟨hi', _⟩ | ⟨q, hq, hq1, hq2⟩))
        · exact Or.inl h0
        · exact absurd hi' hi
        · exact Or.inr ⟨q, hq, hq1, hq2⟩

theorem fastAdj0Coset_eq (n mask : ℕ) :
    fastAdj0Coset mask (buildCosetMasks n) = adjBitmask n mask 0 := by
  apply Nat.eq_of_testBit_eq
  intro u
  rw [testBit_adjBitmask]
  by_cases hun : u < n
  · simp only [hun, decide_true, Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [fastAdj0Coset, foldl_fastAdj0Coset_testBit]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, buildCosetMasks]
    have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le u) hun
    constructor
    · rintro ⟨⟨i, cm⟩, hmem, hmi, hcmu⟩
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨k, hk_lt, hget⟩ := hmem
      have hk_ds : k < (properDivisors n).length := by simpa using hk_lt
      have hget_pair : (k, cosetMaskForDiv n (properDivisors n)[k]) = (i, cm) := by
        simpa [hk_ds] using hget
      rcases Prod.ext_iff.mp hget_pair with ⟨rfl, rfl⟩
      rw [cosetMaskForDiv, cosetMaskForDiv_foldl_testBit n (properDivisors n)[k] n (le_refl n) u] at hcmu
      obtain ⟨_, hu0, hgcd⟩ := hcmu
      have hmod : modDiff n 0 u = n - u := by
        unfold modDiff
        rw [Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt hun, Nat.mod_eq_of_lt (by omega)]
      have hgcd' : Nat.gcd (modDiff n 0 u) n = Nat.gcd u n := by
        rw [hmod, gcd_sub_right_self (le_of_lt hun)]
      have hr0 : (modDiff n 0 u != 0) = true :=
        bne_iff_ne.mpr (by rw [hmod]; exact Nat.sub_ne_zero_of_lt hun)
      have hidx : divisorIndex? n (properDivisors n)[k] = some k :=
        divisorIndex?_getElem hk_ds
      simp only [adjMask, hpos.ne', beq_iff_eq, ↓reduceIte]
      rw [hr0, Bool.true_and]
      unfold maskHasDivisor
      rw [hgcd', hgcd, hidx]
      exact hmi
    · intro hadj
      unfold adjMask at hadj
      rw [ite_eq_right (by simp [hpos.ne'])] at hadj
      simp only [Bool.and_eq_true, bne_iff_ne] at hadj
      rcases hadj with ⟨hmod0, hhas⟩
      have hu0 : u ≠ 0 := by
        intro h0; subst h0; simp [modDiff] at hmod0
      have hmod : modDiff n 0 u = n - u := by
        unfold modDiff
        rw [Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt hun, Nat.mod_eq_of_lt (by omega)]
      have hgcd' : Nat.gcd (modDiff n 0 u) n = Nat.gcd u n := by
        rw [hmod, gcd_sub_right_self (le_of_lt hun)]
      rw [hgcd'] at hhas
      unfold maskHasDivisor at hhas
      cases hidx : divisorIndex? n (Nat.gcd u n) with
      | none => rw [hidx] at hhas; cases hhas
      | some k =>
        rw [hidx] at hhas
        obtain ⟨hk_ds, hget_d⟩ := divisorIndex?_some_lt hidx
        have hdk : (properDivisors n)[k] = Nat.gcd u n := by
          simpa [List.getElem?_eq_getElem hk_ds] using hget_d
        refine ⟨(k, cosetMaskForDiv n (properDivisors n)[k]), ?_, hhas, ?_⟩
        · rw [List.mem_iff_getElem]
          refine ⟨k, by simp [hk_ds], ?_⟩
          simp [List.getElem_zip, List.getElem_range, List.getElem_map]
        · rw [cosetMaskForDiv, cosetMaskForDiv_foldl_testBit n _ n (le_refl n) u]
          exact ⟨hun, hu0, hdk.symm⟩
  · simp only [hun, decide_false, Bool.false_and]
    apply Bool.eq_false_iff.mpr
    intro htrue
    rw [fastAdj0Coset, foldl_fastAdj0Coset_testBit] at htrue
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, buildCosetMasks] at htrue
    obtain ⟨⟨i, cm⟩, hmem, _, hcmu⟩ := htrue
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨k, hk_lt, hget⟩ := hmem
    have hk_ds : k < (properDivisors n).length := by simpa using hk_lt
    have hget_pair : (k, cosetMaskForDiv n (properDivisors n)[k]) = (i, cm) := by
      simpa [hk_ds] using hget
    rcases Prod.ext_iff.mp hget_pair with ⟨_, rfl⟩
    rw [cosetMaskForDiv, cosetMaskForDiv_foldl_testBit n _ n (le_refl n) u] at hcmu
    exact hun hcmu.1

theorem compAdj0_eq {n mask : ℕ} (hn : 0 < n) :
    ((fullMask n ^^^ 1) ^^^ adjBitmask n mask 0) = adjBitmask n (complementMask n mask) 0 := by
  apply Nat.eq_of_testBit_eq
  intro u
  rw [Nat.testBit_xor, Nat.testBit_xor, fullMask, Nat.shiftLeft_eq 1 n, Nat.one_mul,
    Nat.testBit_two_pow_sub_one, testBit_adjBitmask, testBit_adjBitmask]
  have h1bit : (1 : ℕ).testBit u = decide (u = 0) := by
    rw [← Nat.pow_zero 2, Nat.testBit_two_pow]; simp [eq_comm]
  rw [h1bit]
  by_cases hun : u < n
  · simp only [hun, decide_true, Bool.true_and]
    by_cases hu0 : u = 0
    · subst hu0; simp [adjMask_irrefl]
    · have hmod : (0 : ℕ) % n ≠ u % n := by
        rw [Nat.zero_mod, Nat.mod_eq_of_lt hun]; exact Ne.symm hu0
      simp [hu0, adjMask_complement hn hmod]
  · simp [hun, show u ≠ 0 by omega]

def fastIsIndepMaskAux (adj0 : ℕ) : ℕ → ℕ → Bool
  | 0, rem => rem == 0
  | fuel + 1, rem =>
    if rem == 0 then true
    else if rem % 256 == 0 then fastIsIndepMaskAux adj0 fuel (rem / 256)
    else if rem % 16 == 0 then fastIsIndepMaskAux adj0 fuel (rem / 16)
    else
      (if rem % 2 == 1 then (rem &&& adj0) == 0 else true) &&
      fastIsIndepMaskAux adj0 fuel (rem / 2)

def fastIsIndepMask (pow2n n adj0 c : ℕ) : Bool :=
  (c < pow2n) && fastIsIndepMaskAux adj0 n c

private theorem testBit_eq_false_of_mod_two_pow {r k j : ℕ} (hmod : r % 2 ^ k = 0) (hj : j < k) :
    r.testBit j = false := by
  have hr : r = r / 2 ^ k * 2 ^ k := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)).symm
  rw [hr, Nat.mul_comm, Nat.testBit_two_pow_mul]
  simp [hj]

private theorem fastIsIndepMaskAux_sound (adj0 c : ℕ) :
    ∀ fuel k rem : ℕ,
      (∀ j : ℕ, rem.testBit j = c.testBit (k + j)) →
      fastIsIndepMaskAux adj0 fuel rem = true →
      ∀ x y : ℕ, k ≤ x → x < y → c.testBit x = true → c.testBit y = true →
        adj0.testBit (y - x) = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro k rem hshift hok x y hkx _ hcx _
    simp only [fastIsIndepMaskAux, beq_iff_eq] at hok
    subst hok
    have h0 : c.testBit (k + (x - k)) = (0 : ℕ).testBit (x - k) := (hshift (x - k)).symm
    rw [show k + (x - k) = x by omega, Nat.zero_testBit, hcx] at h0
    cases h0
  | succ fuel ih =>
    intro k rem hshift hok x y hkx hxy hcx hcy
    unfold fastIsIndepMaskAux at hok
    by_cases hrem0 : rem = 0
    · subst hrem0
      have h0 : c.testBit (k + (x - k)) = (0 : ℕ).testBit (x - k) := (hshift (x - k)).symm
      rw [show k + (x - k) = x by omega, Nat.zero_testBit, hcx] at h0
      cases h0
    · have hrem0_f : (rem == 0) = false := beq_false_of_ne hrem0
      rw [ite_eq_right (by simp [hrem0_f])] at hok
      by_cases hm256 : rem % 256 = 0
      · have hm256_t : (rem % 256 == 0) = true := beq_iff_eq.mpr hm256
        rw [ite_eq_left hm256_t] at hok
        have hm8 : rem % 2 ^ 8 = 0 := by simpa using hm256
        have hx_ge : k + 8 ≤ x := by
          by_contra hlt
          have hxk : x - k < 8 := by omega
          have hf := testBit_eq_false_of_mod_two_pow hm8 hxk
          rw [hshift (x - k), show k + (x - k) = x by omega, hcx] at hf
          cases hf
        refine ih (k + 8) (rem / 256) ?_ hok x y hx_ge hxy hcx hcy
        intro j
        rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
        rw [show k + 8 + j = k + (8 + j) by omega]
        exact hshift (8 + j)
      · have hm256_f : (rem % 256 == 0) = false := beq_false_of_ne hm256
        rw [ite_eq_right (by simp [hm256_f])] at hok
        by_cases hm16 : rem % 16 = 0
        · have hm16_t : (rem % 16 == 0) = true := beq_iff_eq.mpr hm16
          rw [ite_eq_left hm16_t] at hok
          have hm4 : rem % 2 ^ 4 = 0 := by simpa using hm16
          have hx_ge : k + 4 ≤ x := by
            by_contra hlt
            have hxk : x - k < 4 := by omega
            have hf := testBit_eq_false_of_mod_two_pow hm4 hxk
            rw [hshift (x - k), show k + (x - k) = x by omega, hcx] at hf
            cases hf
          refine ih (k + 4) (rem / 16) ?_ hok x y hx_ge hxy hcx hcy
          intro j
          rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
          rw [show k + 4 + j = k + (4 + j) by omega]
          exact hshift (4 + j)
        · have hm16_f : (rem % 16 == 0) = false := beq_false_of_ne hm16
          rw [ite_eq_right (by simp [hm16_f]), Bool.and_eq_true] at hok
          rcases hok with ⟨hok_step, hok_rest⟩
          by_cases hxk : x = k
          · subst hxk
            have hr0 : rem.testBit 0 = true := by simpa using (hshift 0).trans hcx
            rw [Nat.testBit_zero] at hr0
            have hm1 : (rem % 2 == 1) = true := by simpa using hr0
            rw [ite_eq_left hm1, beq_iff_eq] at hok_step
            have hbit : (rem &&& adj0).testBit (y - x) = false := by
              rw [hok_step, Nat.zero_testBit]
            rw [Nat.testBit_and, hshift (y - x), show x + (y - x) = y by omega, hcy, Bool.true_and] at hbit
            exact hbit
          · have hx_gt : k + 1 ≤ x := by omega
            refine ih (k + 1) (rem / 2) ?_ hok_rest x y hx_gt hxy hcx hcy
            intro j
            rw [← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
            rw [show k + 1 + j = k + (1 + j) by omega]
            exact hshift (1 + j)

private theorem isIndepMaskAux_complete {adj : Array ℕ} {c n : ℕ}
    (_hsize : adj.size = n)
    (hbound : ∀ w : ℕ, c.testBit w = true → w < n)
    (hzero : ∀ w : ℕ, c.testBit w = true → ∃ nb, adj[w]? = some nb ∧ (c &&& nb) = 0) :
    ∀ fuel v rem : ℕ, v + fuel = n →
      (∀ k : ℕ, rem.testBit k = c.testBit (v + k)) →
      isIndepMaskAux adj c fuel v rem = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro v rem hvn hshift
    simp only [isIndepMaskAux, beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit, hshift k]
    by_contra htrue
    have hlt := hbound (v + k) (by simpa using htrue)
    omega
  | succ fuel ih =>
    intro v rem hvn hshift
    unfold isIndepMaskAux
    by_cases hrem0 : rem = 0
    · simp [hrem0]
    · have hne : (rem == 0) = false := beq_false_of_ne hrem0
      rw [ite_eq_right (by simp [hne])]
      simp only [Bool.and_eq_true]
      constructor
      · by_cases hm1 : rem % 2 = 1
        · have hm1' : (rem % 2 == 1) = true := beq_iff_eq.mpr hm1
          rw [ite_eq_left hm1']
          have hcv : c.testBit v = true := by
            have := (hshift 0).symm
            rw [Nat.add_zero, Nat.testBit_zero] at this
            simpa [hm1] using this
          obtain ⟨nb, hget, hz⟩ := hzero v hcv
          rw [hget, beq_iff_eq]
          exact hz
        · have hm1' : (rem % 2 == 1) = false := beq_false_of_ne hm1
          rw [ite_eq_right (by simp [hm1'])]
      · refine ih (v + 1) (rem / 2) (by omega) ?_
        intro k
        rw [← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
        rw [show v + 1 + k = v + (1 + k) by omega]
        exact hshift (1 + k)

private theorem adjMask_eq_testBit_adj0 {n mask x y : ℕ} (hx : x < n) (hy : y < n) :
    adjMask n mask x y = (adjBitmask n mask 0).testBit (if x ≤ y then y - x else x - y) := by
  by_cases hxy : x ≤ y
  · rw [ite_eq_left hxy]
    by_cases heq : x = y
    · subst heq; rw [Nat.sub_self, testBit_adjBitmask, adjMask_irrefl, adjMask_irrefl, Bool.and_false]
    · have hlt : x < y := Nat.lt_of_le_of_ne hxy heq
      have hdiff_lt : y - x < n := by omega
      rw [testBit_adjBitmask, decide_eq_true hdiff_lt, Bool.true_and]
      have hadd := adjMask_add n mask 0 (y - x) x
      rw [Nat.zero_add, Nat.sub_add_cancel hxy] at hadd
      exact hadd
  · rw [ite_eq_right hxy]
    have hlt : y < x := Nat.lt_of_not_ge hxy
    have hdiff_lt : x - y < n := by omega
    rw [testBit_adjBitmask, decide_eq_true hdiff_lt, Bool.true_and]
    have hadd := adjMask_add n mask 0 (x - y) y
    rw [Nat.zero_add, Nat.sub_add_cancel (le_of_lt hlt), adjMask_symm n mask y x] at hadd
    exact hadd

theorem fastIsIndepMask_sound {n mask c : ℕ}
    (hok : fastIsIndepMask (2 ^ n) n (adjBitmask n mask 0) c = true) :
    isIndepMask (adjArray n mask) c = true := by
  simp only [fastIsIndepMask, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hc_lt, haux⟩
  have hbound : ∀ w : ℕ, c.testBit w = true → w < n := by
    intro w hw
    by_contra hge
    have hnw : n ≤ w := Nat.le_of_not_lt hge
    have hpow_le : 2 ^ n ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hnw
    have hcw_lt : c < 2 ^ w := Nat.lt_of_lt_of_le hc_lt hpow_le
    have hdiv : c / 2 ^ w = 0 := Nat.div_eq_of_lt hcw_lt
    have hf : c.testBit w = false := by
      rw [show w = w + 0 by rfl, ← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow, hdiv]
      rfl
    rw [hf] at hw
    cases hw
  have hpair_false : ∀ x y : ℕ, c.testBit x = true → c.testBit y = true → adjMask n mask x y = false := by
    intro x y hcx hcy
    have hx := hbound x hcx
    have hy := hbound y hcy
    rw [adjMask_eq_testBit_adj0 hx hy]
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · rw [ite_eq_left (le_of_lt hlt)]
      exact fastIsIndepMaskAux_sound (adjBitmask n mask 0) c n 0 c (by simp) haux x y (Nat.zero_le x) hlt hcx hcy
    · rw [ite_eq_left (le_refl x), Nat.sub_self, testBit_adjBitmask]
      simp [adjMask_irrefl]
    · rw [ite_eq_right (Nat.not_le_of_gt hgt)]
      exact fastIsIndepMaskAux_sound (adjBitmask n mask 0) c n 0 c (by simp) haux y x (Nat.zero_le y) hgt hcy hcx
  unfold isIndepMask
  refine isIndepMaskAux_complete (by simp [adjArray]) hbound ?_ (adjArray n mask).size 0 c (by simp [adjArray]) (by simp)
  intro w hw
  have hw_lt := hbound w hw
  refine ⟨adjBitmask n mask w, adjArray_getElem? hw_lt, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro u
  rw [Nat.zero_testBit, Nat.testBit_and, testBit_adjBitmask]
  by_cases hcu : c.testBit u = true
  · rw [hcu, Bool.true_and]
    by_cases hun : u < n
    · simp only [hun, decide_true, Bool.true_and]
      exact hpair_false w u hw hcu
    · simp [hun]
  · have hcf : c.testBit u = false := Bool.eq_false_iff.mpr hcu
    rw [hcf, Bool.false_and]

def fastCheckCliqueRefute (n pow2n adj0 need cand : ℕ) : CliqueRefute → Bool
  | .colorBound colors =>
    (colors.length < need) &&
    ((cand &&& colors.foldl (· ||| ·) 0) == cand) &&
    colors.all (fastIsIndepMask pow2n n adj0)
  | .branch v withV withoutV =>
    (0 < need) && (v < n) && cand.testBit v &&
    let nb := rotLeftMask n adj0 v
    fastCheckCliqueRefute n pow2n adj0 (need - 1) (cand &&& nb) withV &&
    fastCheckCliqueRefute n pow2n adj0 need (cand ^^^ (1 <<< v)) withoutV

theorem fastCheckCliqueRefute_sound {n mask need cand : ℕ} {tree : CliqueRefute}
    (hok : fastCheckCliqueRefute n (2 ^ n) (adjBitmask n mask 0) need cand tree = true) :
    checkCliqueRefute (adjArray n mask) need cand tree = true := by
  induction tree generalizing need cand with
  | colorBound colors =>
    simp only [fastCheckCliqueRefute, checkCliqueRefute, Bool.and_eq_true, List.all_eq_true] at hok ⊢
    exact ⟨hok.1, fun c hc => fastIsIndepMask_sound (hok.2 c hc)⟩
  | branch v withV withoutV ihV ihNo =>
    simp only [fastCheckCliqueRefute, checkCliqueRefute, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    rcases hok with ⟨⟨⟨hneed, hv⟩, hcand⟩, hwith, hwithout⟩
    rw [adjArray_getElem? hv]
    dsimp only
    rw [rotLeftMask_eq hv] at hwith
    simp only [Bool.and_eq_true]
    exact ⟨⟨hneed, hcand⟩, ihV hwith, ihNo hwithout⟩

def fastAdj0Pair (adj0 x y : ℕ) : Bool :=
  adj0.testBit (if x ≤ y then y - x else x - y)

def fastCheckOrdSums (n full : ℕ) (U V : List ℕ) : Bool :=
  (U.length * V.length == n) &&
  (U.all fun u => V.all fun v => u + v < n) &&
  ((U.foldl (fun acc u => V.foldl (fun a v => a ||| (1 <<< (u + v))) acc) 0) == full)

def fastCheckOrd (n full adj0 p q : ℕ) (U V : List ℕ) : Bool :=
  (p * q == n) &&
  validIndexList n U && (U.length == p) && checkAllPairs (fastAdj0Pair adj0) U &&
  validIndexList n V && (V.length == q) && checkAllPairs (fun x y => !(fastAdj0Pair adj0 x y)) V &&
  fastCheckOrdSums n full U V

private theorem foldl_ordSums_inner (u : ℕ) (V : List ℕ) (init k : ℕ) :
    (V.foldl (fun a v => a ||| (1 <<< (u + v))) init).testBit k = true ↔
      init.testBit k = true ∨ ∃ v ∈ V, u + v = k := by
  induction V generalizing init with
  | nil => simp
  | cons v vs ih =>
    rw [List.foldl_cons, ih (init ||| (1 <<< (u + v))), Nat.testBit_or, Bool.or_eq_true,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h0 | rfl) | ⟨w, hw, hwk⟩)
      · exact Or.inl h0
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨w, hw, hwk⟩)
    · rintro (h0 | (hw | ⟨w, hw, hwk⟩))
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr hw)
      · exact Or.inr ⟨w, hw, hwk⟩

private theorem foldl_ordSums_outer (U V : List ℕ) (init k : ℕ) :
    (U.foldl (fun acc u => V.foldl (fun a v => a ||| (1 <<< (u + v))) acc) init).testBit k = true ↔
      init.testBit k = true ∨ ∃ u ∈ U, ∃ v ∈ V, u + v = k := by
  induction U generalizing init with
  | nil => simp
  | cons u us ih =>
    rw [List.foldl_cons, ih _, foldl_ordSums_inner]
    simp only [List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h0 | ⟨v, hv, hvk⟩) | ⟨u', hu', v, hv, hvk⟩)
      · exact Or.inl h0
      · exact Or.inr (Or.inl ⟨v, hv, hvk⟩)
      · exact Or.inr (Or.inr ⟨u', hu', v, hv, hvk⟩)
    · rintro (h0 | (⟨v, hv, hvk⟩ | ⟨u', hu', v, hv, hvk⟩))
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr ⟨v, hv, hvk⟩)
      · exact Or.inr ⟨u', hu', v, hv, hvk⟩

private theorem length_flatMap_map_add (U V : List ℕ) :
    (U.flatMap fun u => V.map fun v => u + v).length = U.length * V.length := by
  induction U with
  | nil => simp
  | cons u us ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
    ring

private theorem checkUniqueAux_complete {depth bound : Nat} (hb : bound ≤ 2 ^ depth) :
    ∀ {seen : Trie Bool} (_ : seen.WF depth) {xs : List Nat},
      xs.Nodup → (∀ x ∈ xs, x < bound) → (∀ x ∈ xs, seen.get? depth x = none) →
      checkUniqueAux depth bound seen xs = true := by
  intro seen hwf xs hnodup hlt hnone
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    have hx_lt : x < bound := hlt x List.mem_cons_self
    have hx_none : seen.get? depth x = none := hnone x List.mem_cons_self
    simp only [checkUniqueAux, ite_eq_left hx_lt, hx_none]
    refine ih (Trie.WF_set hwf) hnodup.2 (fun y hy => hlt y (List.mem_cons_of_mem x hy)) ?_
    intro y hy
    have hne : x ≠ y := fun h => hnodup.1 (h ▸ hy)
    rw [Trie.get?_set_ne hwf (Nat.lt_of_lt_of_le hx_lt hb)
      (Nat.lt_of_lt_of_le (hlt y (List.mem_cons_of_mem x hy)) hb) hne]
    exact hnone y (List.mem_cons_of_mem x hy)

private theorem checkUniqueNat_complete {xs : List Nat} (h : xs.Nodup) :
    checkUniqueNat xs = true := by
  unfold checkUniqueNat
  split_ifs with hall
  · simp only [List.all_eq_true, decide_eq_true_eq] at hall
    exact checkUniqueAux_complete (by decide) (Trie.WF_empty 16) h hall (fun _ _ => rfl)
  · exact decide_eq_true h

theorem fastCheckOrdSums_sound {n : ℕ} {U V : List ℕ}
    (hok : fastCheckOrdSums n (fullMask n) U V = true) :
    checkOrdinarySums n U V = true := by
  simp only [fastCheckOrdSums, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hlen, hlt⟩, hmask⟩
  simp only [checkOrdinarySums, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq]
  refine ⟨⟨hlen, hlt⟩, ?_⟩
  let S := U.flatMap fun u => V.map fun v => u + v
  have hsub : S.toFinset ⊆ Finset.range n := by
    intro k hk
    rw [List.mem_toFinset, List.mem_flatMap] at hk
    obtain ⟨u, hu, hk'⟩ := hk
    rw [List.mem_map] at hk'
    obtain ⟨v, hv, rfl⟩ := hk'
    exact Finset.mem_range.mpr (hlt u hu v hv)
  have hsup : Finset.range n ⊆ S.toFinset := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    have hfull_bit : (fullMask n).testBit k = true := by
      rw [fullMask, Nat.shiftLeft_eq 1 n, Nat.one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hkn
    rw [← hmask, foldl_ordSums_outer] at hfull_bit
    rcases hfull_bit with h0 | ⟨u, hu, v, hv, huv⟩
    · simp at h0
    · rw [List.mem_toFinset, List.mem_flatMap]
      exact ⟨u, hu, List.mem_map.mpr ⟨v, hv, huv⟩⟩
  have heq_fs : S.toFinset = Finset.range n := Finset.Subset.antisymm hsub hsup
  have hdedup_fs : S.dedup.toFinset = S.toFinset := Finset.ext fun x => by simp
  have hcard : S.dedup.length = S.length := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup S), hdedup_fs, heq_fs,
      Finset.card_range, length_flatMap_map_add, hlen]
  have hnodup : S.Nodup :=
    ((List.dedup_sublist S).eq_of_length hcard) ▸ List.nodup_dedup S
  exact checkUniqueNat_complete hnodup

theorem fastCheckOrd_sound {n mask p q : ℕ} {U V : List ℕ}
    (hok : fastCheckOrd n (fullMask n) (adjBitmask n mask 0) p q U V = true) :
    checkOrdinaryPartition n mask p q U V = true := by
  simp only [fastCheckOrd, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨hpq, hvalU⟩, hlenU⟩, hpairsU⟩, hvalV⟩, hlenV⟩, hpairsV⟩, hsums⟩
  obtain ⟨_, hUlt⟩ := validIndexList_spec hvalU
  obtain ⟨_, hVlt⟩ := validIndexList_spec hvalV
  have hU_congr : checkAllPairs (fastAdj0Pair (adjBitmask n mask 0)) U = checkAllPairs (adjMask n mask) U :=
    checkAllPairs_congr (fun x hx y hy => (adjMask_eq_testBit_adj0 (hUlt x hx) (hUlt y hy)).symm)
  have hV_congr : checkAllPairs (fun x y => !(fastAdj0Pair (adjBitmask n mask 0) x y)) V =
      checkAllPairs (fun x y => !(adjMask n mask x y)) V :=
    checkAllPairs_congr (fun x hx y hy => by
      simp only [fastAdj0Pair, adjMask_eq_testBit_adj0 (hVlt x hx) (hVlt y hy)])
  simp only [checkOrdinaryPartition, checkCliqueList, checkIndepList, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨hpq, ⟨⟨hvalU, hlenU⟩, hU_congr ▸ hpairsU⟩⟩, ⟨⟨hvalV, hlenV⟩, hV_congr ▸ hpairsV⟩⟩,
    fastCheckOrdSums_sound hsums⟩

def fastHasDiv (mask d : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (d0, i) :: rest => if d0 == d then mask.testBit i else fastHasDiv mask d rest

private theorem fastHasDiv_go_eq (mask d : ℕ) :
    ∀ (xs : List ℕ) (base : ℕ),
      fastHasDiv mask d (xs.zip (List.range' base xs.length)) =
        match divisorIndex?.go d base xs with
        | some i => mask.testBit i
        | none => false := by
  intro xs
  induction xs with
  | nil => intro base; simp [fastHasDiv, divisorIndex?.go]
  | cons x xs ih =>
    intro base
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons, fastHasDiv, divisorIndex?.go]
    by_cases hxd : (x == d) = true
    · simp [hxd]
    · simp [hxd, ih (base + 1)]

theorem fastHasDiv_eq (n mask d : ℕ) :
    fastHasDiv mask d ((properDivisors n).zip (List.range (properDivisors n).length)) =
      maskHasDivisor n mask d := by
  rw [List.range_eq_range', fastHasDiv_go_eq]
  rfl

end FastEquivalence

section OrderRangeVerifier

/-- Precomputed per-divisor info for `(n, p)` with `q = n / p`. -/
structure DivOrientInfo where
  p : ℕ
  q : ℕ
  multDir : List (ℕ × Bool × ℕ)
  multComp : List (ℕ × Bool × ℕ)
  leadDir : List (ℕ × Bool × ℕ)
  leadComp : List (ℕ × Bool × ℕ)

def checkDirOrient (n pow2n mask adj0 : ℕ) (cosets divPairs : List (ℕ × ℕ))
    (p q : ℕ) (multReqs leadInfos : List (ℕ × Bool × ℕ)) (hasPrev : Bool) : OrientRefute → Bool
  | .multPruned => !(fastCheckTailClosed mask multReqs)
  | .noClique cert => (0 < n) && (0 < p) && fastCheckCliqueRefute n pow2n adj0 (p - 1) adj0 cert
  | .noCliquePrev => hasPrev
  | .noCliqueComp => false
  | .noAdmissibleLead cert =>
    let h := fastAdmissibleLeadMask mask leadInfos
    let h0 := fastAdj0Coset h cosets
    (0 < n) && (0 < q) && fastCheckCliqueRefute n pow2n h0 (q - 1) h0 cert
  | .noPairClique d cert =>
    (0 < n) && (2 ≤ p) && (d < n) &&
    fastHasDiv mask d divPairs &&
    adj0.testBit d &&
    fastCheckCliqueRefute n pow2n adj0 (p - 2) (adj0 &&& rotLeftMask n adj0 d) cert

def checkCompOrient (n pow2n comp compAdj0 : ℕ) (cosets divPairs : List (ℕ × ℕ))
    (p q : ℕ) (multReqs leadInfos : List (ℕ × Bool × ℕ)) (compMinQ : Option ℕ) : OrientRefute → Bool
  | .multPruned => !(fastCheckTailClosed comp multReqs)
  | .noClique cert => (0 < n) && (0 < q) && fastCheckCliqueRefute n pow2n compAdj0 (q - 1) compAdj0 cert
  | .noCliquePrev => false
  | .noCliqueComp => match compMinQ with | some q0 => q0 ≤ q | none => false
  | .noAdmissibleLead cert =>
    let h := fastAdmissibleLeadMask comp leadInfos
    let h0 := fastAdj0Coset h cosets
    (0 < n) && (0 < p) && fastCheckCliqueRefute n pow2n h0 (p - 1) h0 cert
  | .noPairClique d cert =>
    (0 < n) && (2 ≤ q) && (d < n) &&
    fastHasDiv comp d divPairs &&
    compAdj0.testBit d &&
    fastCheckCliqueRefute n pow2n compAdj0 (q - 2) (compAdj0 &&& rotLeftMask n compAdj0 d) cert

def checkFastCert (n pow2n full mask comp adj0 compAdj0 : ℕ) (cosets divPairs : List (ℕ × ℕ))
    (info : DivOrientInfo) (residuals : List (ℕ × ℕ))
    (hasDirPrev : Bool) (compMinQ : Option ℕ) : GraphClassCert → Bool
  | .pruned r1 r2 =>
    checkDirOrient n pow2n mask adj0 cosets divPairs info.p info.q info.multDir info.leadDir hasDirPrev r1 &&
    checkCompOrient n pow2n comp compAdj0 cosets divPairs info.p info.q info.multComp info.leadComp compMinQ r2
  | .ordinaryDirect U V => fastCheckOrd n full adj0 info.p info.q U V
  | .ordinaryComp U V => fastCheckOrd n full compAdj0 info.q info.p U V
  | .residual => residuals.contains (mask, info.p)

def isNoCliqueDirCert : GraphClassCert → Bool
  | .pruned (.noClique _) _ => true
  | .pruned .noCliquePrev _ => true
  | _ => false

def checkMaskPCerts (n pow2n full mask comp adj0 compAdj0 : ℕ) (cosets divPairs : List (ℕ × ℕ))
    (residuals : List (ℕ × ℕ)) (hasDirPrev : Bool) (compMinQ : Option ℕ) :
    List DivOrientInfo → List (ℕ × GraphClassCert) → Bool
  | [], [] => true
  | info :: infos, (p, cert) :: rest =>
    (p == info.p) &&
    checkFastCert n pow2n full mask comp adj0 compAdj0 cosets divPairs info residuals hasDirPrev compMinQ cert &&
    checkMaskPCerts n pow2n full mask comp adj0 compAdj0 cosets divPairs residuals
      (hasDirPrev || isNoCliqueDirCert cert) compMinQ infos rest
  | _, _ => false

abbrev OrderEntries := List (ℕ × Option (ℕ × CliqueRefute) × List (ℕ × GraphClassCert))

def checkMasksRangeLoop (n allMask pow2n full nzMask : ℕ) (cosets divPairs : List (ℕ × ℕ))
    (infos : List DivOrientInfo) (residuals : List (ℕ × ℕ)) :
    ℕ → ℕ → OrderEntries → Bool
  | _, 0, [] => true
  | _, 0, _ :: _ => false
  | mask, count + 1, (m, compShared, pCerts) :: rest =>
    (m == mask) &&
    let comp := allMask ^^^ mask
    let adj0 := fastAdj0Coset mask cosets
    let compAdj0 := nzMask ^^^ adj0
    let (compOk, compMinQ) := match compShared with
      | none => (true, none)
      | some (q0, cert) =>
        ((0 < q0) && fastCheckCliqueRefute n pow2n compAdj0 (q0 - 1) compAdj0 cert, some q0)
    compOk &&
    checkMaskPCerts n pow2n full mask comp adj0 compAdj0 cosets divPairs residuals false compMinQ infos pCerts &&
    checkMasksRangeLoop n allMask pow2n full nzMask cosets divPairs infos residuals (mask + 1) count rest
  | _, _ + 1, [] => false

/-- Fast kernel-verified checker for all `(mask, p)` with `lo ≤ mask < hi` and `1 < p < n`, `p ∣ n`. -/
def checkOrderRangeCerts (n lo hi : ℕ)
    (entries : OrderEntries)
    (residuals : List (ℕ × ℕ)) : Bool :=
  if n == 0 then false
  else
    let ds := properDivisors n
    let ps := ds.filter (1 < ·)
    if ps.isEmpty then entries.isEmpty
    else if hi ≤ lo then entries.isEmpty
    else
      let allMask := (1 <<< ds.length) - 1
      let divIdx := buildDivIdx n
      let divPairs := ds.zip (List.range ds.length)
      let cosets := buildCosetMasks n
      let pow2n := 1 <<< n
      let full := pow2n - 1
      let nzMask := full ^^^ 1
      let infos : List DivOrientInfo := ps.map fun p =>
        let q := n / p
        { p := p
          q := q
          multDir := buildMultReqs n p divIdx
          multComp := buildMultReqs n q divIdx
          leadDir := buildLeadInfos n q divIdx
          leadComp := buildLeadInfos n p divIdx }
      checkMasksRangeLoop n allMask pow2n full nzMask cosets divPairs infos residuals lo (hi - lo) entries

/-- Full-order convenience wrapper covering all `mask ≤ allClassesMask n / 2`. -/
def checkOrderCerts (n : ℕ)
    (entries : OrderEntries)
    (residuals : List (ℕ × ℕ)) : Bool :=
  checkOrderRangeCerts n 0 (allClassesMask n / 2 + 1) entries residuals

private theorem no_clique_mono {n mask p0 p : ℕ} (hle : p0 ≤ p)
    (hno : ¬ ∃ C : Finset ℕ, IsClique n mask C ∧ C.card = p0) :
    ¬ ∃ C : Finset ℕ, IsClique n mask C ∧ C.card = p := by
  rintro ⟨C, hC, hCp⟩
  have hle_card : p0 ≤ C.card := hCp ▸ hle
  obtain ⟨C₀, hC₀_sub, hC₀_card⟩ := Finset.exists_subset_card_eq hle_card
  have hC₀_clq : IsClique n mask C₀ :=
    ⟨fun x hx => hC.1 x (hC₀_sub hx), fun x hx y hy hne => hC.2 x (hC₀_sub hx) y (hC₀_sub hy) hne⟩
  exact hno ⟨C₀, hC₀_clq, hC₀_card⟩

private theorem checkDirOrient_sound {n mask p q : ℕ} (hn : 0 < n)
    (multDir leadDir : List (ℕ × Bool × ℕ))
    (hmult : multDir = buildMultReqs n p (buildDivIdx n))
    (hlead : leadDir = buildLeadInfos n q (buildDivIdx n))
    {hasPrev : Bool}
    (hprev : hasPrev = true → ∃ p0 ≤ p, ¬ ∃ C : Finset ℕ, IsClique n mask C ∧ C.card = p0)
    {ref : OrientRefute}
    (hok : checkDirOrient n (2 ^ n) mask (adjBitmask n mask 0) (buildCosetMasks n)
      ((properDivisors n).zip (List.range (properDivisors n).length)) p q multDir leadDir hasPrev ref = true) :
    ¬ PruningHyp n mask p q := by
  intro hp
  cases ref with
  | multPruned =>
    simp only [checkDirOrient, hmult, fastCheckTailClosed_eq hn, Bool.not_eq_true'] at hok
    rw [hp.tail_closed] at hok
    cases hok
  | noClique cert =>
    simp only [checkDirOrient, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hcore : checkNoCliqueFromZero n mask p cert = true := by
      simp only [checkNoCliqueFromZero, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hok.1, fastCheckCliqueRefute_sound hok.2⟩
    obtain ⟨C, hC, hCp, _⟩ := hp.has_clique_zero
    exact checkNoCliqueFromZero_sound hcore ⟨C, hC, hCp⟩
  | noCliquePrev =>
    obtain ⟨p0, hp0_le, hno⟩ := hprev hok
    obtain ⟨C, hC, hCp, _⟩ := hp.has_clique_zero
    exact no_clique_mono hp0_le hno ⟨C, hC, hCp⟩
  | noCliqueComp =>
    simp [checkDirOrient] at hok
  | noAdmissibleLead cert =>
    simp only [checkDirOrient, hlead, fastAdmissibleLeadMask_eq hn, fastAdj0Coset_eq,
      Bool.and_eq_true, decide_eq_true_eq] at hok
    have hcore : checkAdmissibleLeadRefute n mask q cert = true := by
      simp only [checkAdmissibleLeadRefute, checkNoCliqueFromZero, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨hok.1, fastCheckCliqueRefute_sound hok.2⟩
    obtain ⟨I, hI, hIq, _⟩ := hp.has_lead_clique_zero
    exact checkAdmissibleLeadRefute_sound hcore ⟨I, hI, hIq⟩
  | noPairClique d cert =>
    simp only [checkDirOrient, fastHasDiv_eq, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨_, hp2⟩, hd_lt⟩, hdiv⟩, hadj0d⟩, href⟩
    have hd_mem := mem_properDivisors_of_maskHasDivisor hdiv
    have h0d : adjMask n mask 0 d = true := by
      rwa [testBit_adjBitmask, decide_eq_true hd_lt, Bool.true_and] at hadj0d
    have hadj0d_eq : adjBitmask n mask 0 &&& rotLeftMask n (adjBitmask n mask 0) d =
        adjBitmask n mask 0 &&& adjBitmask n mask d := by
      rw [rotLeftMask_eq hd_lt]
    rw [hadj0d_eq] at href
    have hcore : checkNoPairClique n mask p d cert = true := by
      simp only [checkNoPairClique, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨hn, hp2⟩, hd_lt⟩, h0d⟩, fastCheckCliqueRefute_sound href⟩
    exact checkNoPairClique_sound hcore (hp.has_pair_clique d hd_mem hdiv)

private theorem checkCompOrient_sound {n mask p q : ℕ} (hn : 0 < n)
    (multComp leadComp : List (ℕ × Bool × ℕ))
    (hmult : multComp = buildMultReqs n q (buildDivIdx n))
    (hlead : leadComp = buildLeadInfos n p (buildDivIdx n))
    {compMinQ : Option ℕ}
    (hcomp : ∀ q0, compMinQ = some q0 → ¬ ∃ C : Finset ℕ, IsClique n (complementMask n mask) C ∧ C.card = q0)
    {ref : OrientRefute}
    (hok : checkCompOrient n (2 ^ n) (complementMask n mask) (adjBitmask n (complementMask n mask) 0)
      (buildCosetMasks n) ((properDivisors n).zip (List.range (properDivisors n).length))
      p q multComp leadComp compMinQ ref = true) :
    ¬ PruningHyp n (complementMask n mask) q p := by
  intro hp
  cases ref with
  | multPruned =>
    simp only [checkCompOrient, hmult, fastCheckTailClosed_eq hn, Bool.not_eq_true'] at hok
    rw [hp.tail_closed] at hok
    cases hok
  | noClique cert =>
    simp only [checkCompOrient, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hcore : checkNoCliqueFromZero n (complementMask n mask) q cert = true := by
      simp only [checkNoCliqueFromZero, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hok.1, fastCheckCliqueRefute_sound hok.2⟩
    obtain ⟨C, hC, hCq, _⟩ := hp.has_clique_zero
    exact checkNoCliqueFromZero_sound hcore ⟨C, hC, hCq⟩
  | noCliquePrev =>
    simp [checkCompOrient] at hok
  | noCliqueComp =>
    cases hcm : compMinQ with
    | none => simp [checkCompOrient, hcm] at hok
    | some q0 =>
      simp only [checkCompOrient, hcm, decide_eq_true_eq] at hok
      obtain ⟨C, hC, hCq, _⟩ := hp.has_clique_zero
      exact no_clique_mono hok (hcomp q0 hcm) ⟨C, hC, hCq⟩
  | noAdmissibleLead cert =>
    simp only [checkCompOrient, hlead, fastAdmissibleLeadMask_eq hn, fastAdj0Coset_eq,
      Bool.and_eq_true, decide_eq_true_eq] at hok
    have hcore : checkAdmissibleLeadRefute n (complementMask n mask) p cert = true := by
      simp only [checkAdmissibleLeadRefute, checkNoCliqueFromZero, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨hok.1, fastCheckCliqueRefute_sound hok.2⟩
    obtain ⟨I, hI, hIp, _⟩ := hp.has_lead_clique_zero
    exact checkAdmissibleLeadRefute_sound hcore ⟨I, hI, hIp⟩
  | noPairClique d cert =>
    simp only [checkCompOrient, fastHasDiv_eq, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨_, hq2⟩, hd_lt⟩, hdiv⟩, hadj0d⟩, href⟩
    have hd_mem := mem_properDivisors_of_maskHasDivisor hdiv
    have h0d : adjMask n (complementMask n mask) 0 d = true := by
      rwa [testBit_adjBitmask, decide_eq_true hd_lt, Bool.true_and] at hadj0d
    have hadj0d_eq : adjBitmask n (complementMask n mask) 0 &&&
          rotLeftMask n (adjBitmask n (complementMask n mask) 0) d =
        adjBitmask n (complementMask n mask) 0 &&& adjBitmask n (complementMask n mask) d := by
      rw [rotLeftMask_eq hd_lt]
    rw [hadj0d_eq] at href
    have hcore : checkNoPairClique n (complementMask n mask) q d cert = true := by
      simp only [checkNoPairClique, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨hn, hq2⟩, hd_lt⟩, h0d⟩, fastCheckCliqueRefute_sound href⟩
    exact checkNoPairClique_sound hcore (hp.has_pair_clique d hd_mem hdiv)

private theorem checkMaskPCerts_sound {n mask : ℕ} (hn : 0 < n)
    (residuals : List (ℕ × ℕ)) (compMinQ : Option ℕ)
    (hcomp : ∀ q0, compMinQ = some q0 → ¬ ∃ C : Finset ℕ, IsClique n (complementMask n mask) C ∧ C.card = q0) :
    ∀ (infos : List DivOrientInfo) (pCerts : List (ℕ × GraphClassCert)) (hasDirPrev : Bool),
      infos.Pairwise (fun a b => a.p ≤ b.p) →
      (hasDirPrev = true → ∀ info ∈ infos, ∃ p0 ≤ info.p,
        ¬ ∃ C : Finset ℕ, IsClique n mask C ∧ C.card = p0) →
      (∀ info ∈ infos,
        info.multDir = buildMultReqs n info.p (buildDivIdx n) ∧
        info.multComp = buildMultReqs n info.q (buildDivIdx n) ∧
        info.leadDir = buildLeadInfos n info.q (buildDivIdx n) ∧
        info.leadComp = buildLeadInfos n info.p (buildDivIdx n)) →
      checkMaskPCerts n (2 ^ n) (fullMask n) mask (complementMask n mask)
        (adjBitmask n mask 0) (adjBitmask n (complementMask n mask) 0)
        (buildCosetMasks n) ((properDivisors n).zip (List.range (properDivisors n).length))
        residuals hasDirPrev compMinQ infos pCerts = true →
      ∀ info ∈ infos, ∀ {T : Finset (ℕ × ℕ)},
        RealizesDivisorGraph n mask info.p info.q T →
        (PruningHyp n mask info.p info.q ∨ PruningHyp n (complementMask n mask) info.q info.p) →
        (∀ k : ℕ, (shortCells k T).card ≤ k) ∨ (mask, info.p) ∈ residuals := by
  intro infos
  induction infos with
  | nil =>
    intro pCerts hasDirPrev _ _ _ _ info hmem
    simp at hmem
  | cons info rest ih =>
    intro pCerts hasDirPrev hsorted hprev hinfo_spec hok i₀ hi₀ T hT hprune
    cases pCerts with
    | nil => simp [checkMaskPCerts] at hok
    | cons pc ps =>
      rcases pc with ⟨p, cert⟩
      simp only [checkMaskPCerts, Bool.and_eq_true, beq_iff_eq] at hok
      rcases hok with ⟨⟨hp_eq, hcert⟩, hrest⟩
      have hspec := hinfo_spec info List.mem_cons_self
      have hsorted_parts := List.pairwise_cons.mp hsorted
      have hprev_here : hasDirPrev = true → ∃ p0 ≤ info.p,
          ¬ ∃ C : Finset ℕ, IsClique n mask C ∧ C.card = p0 :=
        fun h => hprev h info List.mem_cons_self
      have hprev_next : (hasDirPrev || isNoCliqueDirCert cert) = true →
          ∀ j ∈ rest, ∃ p0 ≤ j.p, ¬ ∃ C : Finset ℕ, IsClique n mask C ∧ C.card = p0 := by
        intro hor j hj
        rcases Bool.or_eq_true_iff.mp hor with hp1 | hnc
        · exact hprev hp1 j (List.mem_cons_of_mem info hj)
        · have hle_ij : info.p ≤ j.p := hsorted_parts.1 j hj
          cases cert with
          | pruned r1 r2 =>
            cases r1 with
            | noClique c =>
              simp only [checkFastCert, Bool.and_eq_true] at hcert
              have hno : ¬ ∃ C : Finset ℕ, IsClique n mask C ∧ C.card = info.p := by
                rintro ⟨C, hC, hCp⟩
                simp only [checkDirOrient, Bool.and_eq_true, decide_eq_true_eq] at hcert
                have hcore : checkNoCliqueFromZero n mask info.p c = true := by
                  simp only [checkNoCliqueFromZero, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨hcert.1.1, fastCheckCliqueRefute_sound hcert.1.2⟩
                exact checkNoCliqueFromZero_sound hcore ⟨C, hC, hCp⟩
              exact ⟨info.p, hle_ij, hno⟩
            | noCliquePrev =>
              obtain ⟨p0, hp0_le, hno⟩ := hprev_here (by
                by_contra hfalse
                have hf : hasDirPrev = false := Bool.eq_false_iff.mpr hfalse
                simp [checkFastCert, checkDirOrient, hf] at hcert)
              exact ⟨p0, le_trans hp0_le hle_ij, hno⟩
            | multPruned | noCliqueComp | noAdmissibleLead _ | noPairClique _ _ =>
              simp [isNoCliqueDirCert] at hnc
          | ordinaryDirect _ _ | ordinaryComp _ _ | residual =>
            simp [isNoCliqueDirCert] at hnc
      rcases List.mem_cons.mp hi₀ with rfl | hi₀'
      · cases cert with
        | pruned r1 r2 =>
          simp only [checkFastCert, Bool.and_eq_true] at hcert
          exfalso
          rcases hprune with h1 | h2
          · exact checkDirOrient_sound hn i₀.multDir i₀.leadDir
              hspec.1 hspec.2.2.1 hprev_here hcert.1 h1
          · exact checkCompOrient_sound hn i₀.multComp i₀.leadComp
              hspec.2.1 hspec.2.2.2 hcomp hcert.2 h2
        | ordinaryDirect U V =>
          simp only [checkFastCert] at hcert
          exact Or.inl (ordinary_partition_triangle_le (fastCheckOrd_sound hcert) hT)
        | ordinaryComp U V =>
          simp only [checkFastCert] at hcert
          left
          intro k
          rw [← shortCells_image_swap k T]
          exact ordinary_partition_triangle_le (fastCheckOrd_sound hcert) hT.transpose_complement k
        | residual =>
          simp only [checkFastCert, List.contains_eq_mem, decide_eq_true_eq] at hcert
          exact Or.inr hcert
      · exact ih ps (hasDirPrev || isNoCliqueDirCert cert) hsorted_parts.2 hprev_next
          (fun x hx => hinfo_spec x (List.mem_cons_of_mem info hx)) hrest i₀ hi₀' hT hprune

private theorem checkMasksRangeLoop_sound {n : ℕ} (hn : 0 < n)
    (infos : List DivOrientInfo) (residuals : List (ℕ × ℕ))
    (hsorted : infos.Pairwise (fun a b => a.p ≤ b.p))
    (hinfo_spec : ∀ info ∈ infos,
      info.multDir = buildMultReqs n info.p (buildDivIdx n) ∧
      info.multComp = buildMultReqs n info.q (buildDivIdx n) ∧
      info.leadDir = buildLeadInfos n info.q (buildDivIdx n) ∧
      info.leadComp = buildLeadInfos n info.p (buildDivIdx n)) :
    ∀ (count lo : ℕ) (entries : OrderEntries),
      checkMasksRangeLoop n (allClassesMask n) (2 ^ n) (fullMask n) (fullMask n ^^^ 1)
        (buildCosetMasks n) ((properDivisors n).zip (List.range (properDivisors n).length))
        infos residuals lo count entries = true →
      ∀ mask, lo ≤ mask → mask < lo + count →
        ∀ info ∈ infos, ∀ {T : Finset (ℕ × ℕ)},
          RealizesDivisorGraph n mask info.p info.q T →
          (PruningHyp n mask info.p info.q ∨ PruningHyp n (complementMask n mask) info.q info.p) →
          (∀ k : ℕ, (shortCells k T).card ≤ k) ∨ (mask, info.p) ∈ residuals := by
  intro count
  induction count with
  | zero =>
    intro lo entries _ mask hlo hlt
    omega
  | succ count ih =>
    intro lo entries hok mask hlo hlt info hinfo T hT hprune
    cases entries with
    | nil => simp [checkMasksRangeLoop] at hok
    | cons entry rest =>
      rcases entry with ⟨m, compShared, pCerts⟩
      simp only [checkMasksRangeLoop, Bool.and_eq_true, beq_iff_eq] at hok
      rcases hok with ⟨hm_eq, hrest1⟩
      subst hm_eq
      rcases Nat.eq_or_lt_of_le hlo with hmlo | hgt
      · subst hmlo
        have hcomp_eq : allClassesMask n ^^^ m = complementMask n m := rfl
        have hadj0_eq : fastAdj0Coset m (buildCosetMasks n) = adjBitmask n m 0 :=
          fastAdj0Coset_eq n m
        have hcompAdj0_eq : (fullMask n ^^^ 1) ^^^ fastAdj0Coset m (buildCosetMasks n) =
            adjBitmask n (complementMask n m) 0 := by
          rw [hadj0_eq, compAdj0_eq hn]
        cases compShared with
        | none =>
          dsimp only at hrest1
          rw [hcomp_eq, hadj0_eq] at hrest1
          rw [compAdj0_eq hn] at hrest1
          exact checkMaskPCerts_sound hn residuals none (fun _ h => by cases h)
            infos pCerts false hsorted (fun h => by cases h) hinfo_spec hrest1.1.2 info hinfo hT hprune
        | some qc =>
          rcases qc with ⟨q0, cert⟩
          dsimp only at hrest1
          rw [hcomp_eq, hadj0_eq] at hrest1
          rw [compAdj0_eq hn] at hrest1
          have hcomp_no : ∀ q', some q0 = some q' →
              ¬ ∃ C : Finset ℕ, IsClique n (complementMask n m) C ∧ C.card = q' := by
            intro q' hq'
            cases hq'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest1
            have hcore : checkNoCliqueFromZero n (complementMask n m) q0 cert = true := by
              simp only [checkNoCliqueFromZero, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨hn, hrest1.1.1.1⟩, fastCheckCliqueRefute_sound hrest1.1.1.2⟩
            exact checkNoCliqueFromZero_sound hcore
          exact checkMaskPCerts_sound hn residuals (some q0) hcomp_no
            infos pCerts false hsorted (fun h => by cases h) hinfo_spec hrest1.1.2 info hinfo hT hprune
      · exact ih (m + 1) rest hrest1.2 mask (by omega) (by omega) info hinfo hT hprune

private theorem properDivisors_pairwise_le (n : ℕ) :
    (properDivisors n).Pairwise (· ≤ ·) := by
  unfold properDivisors
  refine List.Pairwise.filter _ ?_
  have hrange : ∀ k : ℕ, (List.range k).Pairwise (· ≤ ·) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.pairwise_append]
      exact ⟨ih, by simp, fun a ha b hb => by
        simp only [List.mem_range] at ha
        simp only [List.mem_singleton] at hb
        omega⟩
  exact hrange n

/-- **Master Range Soundness Theorem**:
    If `checkOrderRangeCerts n lo hi entries residuals = true`, then for every
    `mask` with `lo ≤ mask < hi` and every nontrivial divisor `1 < p < n` with `p * q = n`,
    any realizing table `T` surviving pruning in either orientation either satisfies
    `(shortCells k T).card ≤ k` for all `k` or `(mask, p) ∈ residuals`. -/
theorem checkOrderRangeCerts_sound
    {n lo hi : ℕ}
    {entries : OrderEntries}
    {residuals : List (ℕ × ℕ)}
    (hok : checkOrderRangeCerts n lo hi entries residuals = true)
    {mask p q : ℕ} {T : Finset (ℕ × ℕ)}
    (hlo : lo ≤ mask) (hhi : mask < hi)
    (hp_gt : 1 < p) (hp_lt : p < n)
    (hreal : RealizesDivisorGraph n mask p q T)
    (hprune : PruningHyp n mask p q ∨ PruningHyp n (complementMask n mask) q p) :
    (∀ k : ℕ, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals := by
  have hn : 0 < n := by omega
  have hps_mem : p ∈ (properDivisors n).filter (1 < ·) := by
    rw [List.mem_filter, mem_properDivisors_iff]
    exact ⟨⟨hp_lt, by omega, ⟨q, hreal.prod_eq.symm⟩⟩, decide_eq_true hp_gt⟩
  have hps_ne : ((properDivisors n).filter (1 < ·)).isEmpty = false := by
    cases h : (properDivisors n).filter (1 < ·) with
    | nil => rw [h] at hps_mem; simp at hps_mem
    | cons _ _ => rfl
  have hlt_lo_hi : ¬ (hi ≤ lo) := by omega
  unfold checkOrderRangeCerts at hok
  rw [ite_eq_right (by simp [hn.ne']), ite_eq_right (by simp [hps_ne]), ite_eq_right hlt_lo_hi] at hok
  dsimp only at hok
  have hpow_eq : (1 <<< n) = 2 ^ n := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hfull_eq : (1 <<< n) - 1 = fullMask n := by rw [fullMask]
  have hall_eq : (1 <<< (properDivisors n).length) - 1 = allClassesMask n := by rw [allClassesMask]
  rw [hall_eq, hfull_eq, hpow_eq] at hok
  set ps := (properDivisors n).filter (1 < ·)
  set divIdx := buildDivIdx n
  set infos : List DivOrientInfo := ps.map fun p =>
    let q := n / p
    { p := p
      q := q
      multDir := buildMultReqs n p divIdx
      multComp := buildMultReqs n q divIdx
      leadDir := buildLeadInfos n q divIdx
      leadComp := buildLeadInfos n p divIdx }
  have hsorted : infos.Pairwise (fun a b => a.p ≤ b.p) := by
    rw [List.pairwise_map]
    exact ((properDivisors_pairwise_le n).filter _).imp (fun h => h)
  have hinfo_spec : ∀ info ∈ infos,
      info.multDir = buildMultReqs n info.p (buildDivIdx n) ∧
      info.multComp = buildMultReqs n info.q (buildDivIdx n) ∧
      info.leadDir = buildLeadInfos n info.q (buildDivIdx n) ∧
      info.leadComp = buildLeadInfos n info.p (buildDivIdx n) := by
    intro info hmem
    simp only [infos, List.mem_map] at hmem
    rcases hmem with ⟨p', _, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hq_eq : n / p = q := by
    rw [← hreal.prod_eq, Nat.mul_div_cancel_left q (by omega)]
  have hinfo_mem :
      ({ p := p, q := q,
         multDir := buildMultReqs n p divIdx, multComp := buildMultReqs n q divIdx,
         leadDir := buildLeadInfos n q divIdx, leadComp := buildLeadInfos n p divIdx } : DivOrientInfo) ∈ infos := by
    simp only [infos, List.mem_map]
    exact ⟨p, hps_mem, by simp [hq_eq]⟩
  exact checkMasksRangeLoop_sound hn infos residuals hsorted hinfo_spec
    (hi - lo) lo entries hok mask hlo (by omega) _ hinfo_mem hreal hprune

private theorem two_pow_sub_one_xor_eq_sub :
    ∀ L mask : ℕ, mask < 2 ^ L → (2 ^ L - 1) ^^^ mask = (2 ^ L - 1) - mask := by
  intro L
  induction L with
  | zero =>
    intro mask hmask
    have : mask = 0 := by omega
    subst this
    simp
  | succ L ih =>
    intro mask hmask
    have hpow : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by omega)
    have hdiv_lt : mask / 2 < 2 ^ L := by
      rw [Nat.pow_succ] at hmask
      omega
    have ih_div := ih (mask / 2) hdiv_lt
    have hle_L : mask / 2 ≤ 2 ^ L - 1 := by omega
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor]
    cases k with
    | zero =>
      rw [Nat.testBit_two_pow_sub_one]
      have hpos : (0 : ℕ) < L + 1 := by omega
      simp only [hpos, decide_true, Nat.testBit_zero]
      have hsub_eq : 2 ^ (L + 1) - 1 - mask =
          2 * ((2 ^ L - 1) - mask / 2) + (1 - mask % 2) := by
        rw [Nat.pow_succ]
        have hm2 : mask % 2 < 2 := Nat.mod_lt mask (by omega)
        omega
      rw [hsub_eq]
      rcases Nat.mod_two_eq_zero_or_one mask with hm0 | hm1
      · simp [hm0]
      · simp [hm1]
    | succ k =>
      rw [Nat.testBit_two_pow_sub_one]
      have hsub_eq : 2 ^ (L + 1) - 1 - mask =
          2 * ((2 ^ L - 1) - mask / 2) + (1 - mask % 2) := by
        rw [Nat.pow_succ]
        have hm2 : mask % 2 < 2 := Nat.mod_lt mask (by omega)
        omega
      rw [hsub_eq]
      have hbit_rhs : (2 * ((2 ^ L - 1) - mask / 2) + (1 - mask % 2)).testBit (k + 1) =
          ((2 ^ L - 1) - mask / 2).testBit k := by
        have hlt2 : 1 - mask % 2 < 2 := by omega
        have hdiv : (2 * ((2 ^ L - 1) - mask / 2) + (1 - mask % 2)) / 2 = (2 ^ L - 1) - mask / 2 := by
          omega
        rw [Nat.testBit_succ, hdiv]
      rw [hbit_rhs, ← ih_div, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_succ]
      have hiff : decide (k + 1 < L + 1) = decide (k < L) := by simp
      rw [hiff, ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

theorem mask_lt_half_of_le_complement {n mask p q : ℕ}
    (hle_comp : mask ≤ complementMask n mask)
    (hprune : PruningHyp n mask p q ∨ PruningHyp n (complementMask n mask) q p) :
    mask < allClassesMask n / 2 + 1 := by
  have hmask_lt : mask < 2 ^ (properDivisors n).length := by
    rcases hprune with h1 | h2
    · exact h1.mask_lt
    · by_contra hge
      have hge' : 2 ^ (properDivisors n).length ≤ mask := Nat.le_of_not_lt hge
      have hall_lt : allClassesMask n < 2 ^ (properDivisors n).length := by
        rw [allClassesMask, Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.sub_lt (Nat.pow_pos (by omega)) (by omega)
      have hcomp_ge : 2 ^ (properDivisors n).length ≤ complementMask n mask := by
        by_contra hlt_comp
        have hlt' : complementMask n mask < 2 ^ (properDivisors n).length := Nat.lt_of_not_ge hlt_comp
        have hx : allClassesMask n ^^^ complementMask n mask < 2 ^ (properDivisors n).length :=
          Nat.xor_lt_two_pow hall_lt hlt'
        have hinv : allClassesMask n ^^^ complementMask n mask = mask := by
          simp only [complementMask]
          rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        rw [hinv] at hx
        omega
      exact absurd h2.mask_lt (Nat.not_lt_of_ge hcomp_ge)
  have hcomp_eq : complementMask n mask = allClassesMask n - mask := by
    rw [complementMask, allClassesMask, Nat.shiftLeft_eq, Nat.one_mul]
    exact two_pow_sub_one_xor_eq_sub (properDivisors n).length mask hmask_lt
  rw [hcomp_eq] at hle_comp
  omega

/-- **Full-Order Soundness Theorem** (including trivial `p = 1` and `p = n`):
    If `checkOrderCerts n entries residuals = true`, then for EVERY `mask ≤ complementMask n mask`,
    EVERY factorization `p * q = n` (`0 < p, 0 < q`), and EVERY realizing table `T` surviving
    pruning in either orientation, either `∀ k, (shortCells k T).card ≤ k` or `(mask, p) ∈ residuals`. -/
theorem checkOrderCerts_sound
    {n : ℕ}
    {entries : OrderEntries}
    {residuals : List (ℕ × ℕ)}
    (hok : checkOrderCerts n entries residuals = true)
    {mask p q : ℕ} {T : Finset (ℕ × ℕ)}
    (hle_comp : mask ≤ complementMask n mask)
    (hp_pos : 0 < p) (hq_pos : 0 < q)
    (hreal : RealizesDivisorGraph n mask p q T)
    (hprune : PruningHyp n mask p q ∨ PruningHyp n (complementMask n mask) q p) :
    (∀ k : ℕ, (shortCells k T).card ≤ k) ∨ (mask, p) ∈ residuals := by
  have hpq : p * q = n := hreal.prod_eq
  have hle_half : mask < allClassesMask n / 2 + 1 :=
    mask_lt_half_of_le_complement hle_comp hprune
  by_cases hp1 : p = 1
  · subst hp1
    have hqn : q = n := by omega
    subst hqn
    exact Or.inl (trivial_p_one_triangle_le hreal hprune)
  · by_cases hpn : p = n
    · subst hpn
      have hq1 : q = 1 := by nlinarith
      subst hq1
      exact Or.inl (trivial_p_n_triangle_le hreal hprune)
    · have hp_gt : 1 < p := by omega
      have hp_lt : p < n := by
        have hle_n : p ≤ n := by
          rw [← hpq]; exact Nat.le_mul_of_pos_right p hq_pos
        omega
      exact checkOrderRangeCerts_sound hok (Nat.zero_le mask) hle_half hp_gt hp_lt hreal hprune

end OrderRangeVerifier

end ShorAndStrongTriangle
