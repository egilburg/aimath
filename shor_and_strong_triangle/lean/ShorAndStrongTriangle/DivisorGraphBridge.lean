import ShorAndStrongTriangle.CommonBorder
import ShorAndStrongTriangle.DivisorGraphCore

/-!
# Divisor-Graph Reduction Bridge (`Bayonet.IsCBC` → `RealizesDivisorGraph`)

This module formalizes Section 4.1 of *Finite noncompletion of Shor's code and sharp
triangle violations for complete bayonet codes*, bridging `Bayonet.IsCBC n T₀` to
`DivisorGraphCore.RealizesDivisorGraph` and the three `OrderGraphs(n)` pruning
conditions from `divisor_reduction.py`:

1. **`SatisfiesOrderGraphPruning n mask p q`**:
   Bundles `0 < p`, `0 < q`, `p * q = n`, `mask < 2 ^ (properDivisors n).length`,
   `checkTailMultiplierClosure n mask p = true`, existence of a `p`-clique containing `0`
   (and for every `d` in `mask`, a `p`-clique containing `0` and `d`), and existence of a
   `q`-clique containing `0` in `admissibleLeadMask n mask q` (yielding a `q`-indep in `(n, mask)`).
2. **`divisor_graph_reduction`**:
   Given `hCBC : Bayonet.IsCBC n T₀`, let `(P, Q)` be the common border from
   `lemma_2_common_border` and let `mask` be the bitmask of all proper divisors `d`
   realized as `Nat.gcd (j₁ - j₂).val n` for distinct `j₁, j₂ ∈ rightVisible P S c`
   across `S ∈ FullClosure T₀ P Q`. Then `RealizesDivisorGraph n mask P.card Q.card T₀.toFinset`
   and `SatisfiesOrderGraphPruning n mask P.card Q.card` hold.
3. **`divisor_graph_reduction_up_to_complement`**:
   Reduces up to `transpose_complement` so that `mask ≤ complementMask n mask`
   (matching `g ≤ all_classes // 2` in `divisor_reduction.py`) while preserving
   `(shortCells k T).card` identically for all `k`.
-/

set_option autoImplicit false

namespace ShorAndStrongTriangle

section OrderGraphPruningSpec

/-- The necessary divisor-graph conditions enforced by `OrderGraphs(n)` in
    `divisor_reduction.py` for an orientation `(n, mask, p, q)`. -/
structure SatisfiesOrderGraphPruning (n mask p q : ℕ) : Prop where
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

private theorem adjMask_eq_true_iff {n mask x y : ℕ} (hn : 0 < n) :
    adjMask n mask x y = true ↔
      modDiff n x y ≠ 0 ∧ maskHasDivisor n mask (Nat.gcd (modDiff n x y) n) = true := by
  unfold adjMask
  rw [if_neg (by simp [hn.ne'])]
  simp [bne_iff_ne]

theorem isIndep_of_isClique_admissibleLeadMask {n mask q : ℕ} {I : Finset ℕ}
    (hI : IsClique n (admissibleLeadMask n mask q) I) :
    IsIndep n mask I := by
  refine ⟨hI.1, fun x hx y hy hne => ?_⟩
  have hx_lt := hI.1 x hx
  have hy_lt := hI.1 y hy
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le x) hx_lt
  have h1_lt : 1 < n := by omega
  obtain ⟨hr0, hmask_adm⟩ := (adjMask_eq_true_iff hn).mp (hI.2 x hx y hy hne)
  have hspec := (maskHasDivisor_admissibleLeadMask_iff.mp hmask_adm).2 1 h1_lt (Nat.coprime_one_left q)
  rw [one_mul, Nat.gcd_assoc, Nat.gcd_self] at hspec
  by_contra htrue
  have htrue' : adjMask n mask x y = true := by simpa using htrue
  have hmd := ((adjMask_eq_true_iff hn).mp htrue').2
  rw [hspec.2] at hmd
  cases hmd

theorem SatisfiesOrderGraphPruning.has_indep_zero {n mask p q : ℕ}
    (h : SatisfiesOrderGraphPruning n mask p q) :
    ∃ I : Finset ℕ, IsIndep n mask I ∧ I.card = q ∧ 0 ∈ I := by
  obtain ⟨I, hI, hIq, h0I⟩ := h.has_lead_clique_zero
  exact ⟨I, isIndep_of_isClique_admissibleLeadMask hI, hIq, h0I⟩

theorem SatisfiesOrderGraphPruning.not_checkMultiplierPruned {n mask p q : ℕ}
    (h : SatisfiesOrderGraphPruning n mask p q) :
    checkMultiplierPruned n mask p = false := by
  simp [checkMultiplierPruned, h.tail_closed]

theorem SatisfiesOrderGraphPruning.not_checkNoCliqueFromZero {n mask p q : ℕ} {tree : CliqueRefute}
    (h : SatisfiesOrderGraphPruning n mask p q) :
    checkNoCliqueFromZero n mask p tree = false := by
  by_contra htrue
  have htrue' : checkNoCliqueFromZero n mask p tree = true := by simpa using htrue
  obtain ⟨C, hC, hCp, _⟩ := h.has_clique_zero
  exact checkNoCliqueFromZero_sound htrue' ⟨C, hC, hCp⟩

theorem SatisfiesOrderGraphPruning.not_checkAdmissibleLeadRefute {n mask p q : ℕ}
    {tree : CliqueRefute} (h : SatisfiesOrderGraphPruning n mask p q) :
    checkAdmissibleLeadRefute n mask q tree = false := by
  by_contra htrue
  have htrue' : checkAdmissibleLeadRefute n mask q tree = true := by simpa using htrue
  obtain ⟨I, hI, hIq, _⟩ := h.has_lead_clique_zero
  exact checkAdmissibleLeadRefute_sound htrue' ⟨I, hI, hIq⟩

theorem SatisfiesOrderGraphPruning.not_checkNoPairClique {n mask p q d : ℕ} {tree : CliqueRefute}
    (h : SatisfiesOrderGraphPruning n mask p q)
    (hd : d ∈ properDivisors n) (hmd : maskHasDivisor n mask d = true) :
    checkNoPairClique n mask p d tree = false := by
  by_contra htrue
  have htrue' : checkNoPairClique n mask p d tree = true := by simpa using htrue
  exact checkNoPairClique_sound htrue' (h.has_pair_clique d hd hmd)

end OrderGraphPruningSpec

section BitmaskAndNumberTheoryHelpers

private def propMask (n : ℕ) (pred : ℕ → Prop) [DecidablePred pred] : ℕ :=
  (List.range (properDivisors n).length).foldl
    (fun acc i =>
      match (properDivisors n)[i]? with
      | none => acc
      | some d => if pred d then acc ||| (1 <<< i) else acc)
    0

private theorem or_lt_two_pow {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    a ||| b < 2 ^ k := by
  induction k generalizing a b with
  | zero =>
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0; simp
  | succ k ih =>
    have ha_div : a / 2 < 2 ^ k := by omega
    have hb_div : b / 2 < 2 ^ k := by omega
    have hrec := ih ha_div hb_div
    have hdiv : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
      have h2 : ∀ x : ℕ, x / 2 = x >>> 1 := fun x => by
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      rw [h2, h2 a, h2 b, Nat.shiftRight_or_distrib]
    have hmod : (a ||| b) % 2 < 2 := Nat.mod_lt _ (by omega)
    omega

private theorem propMask_foldl_lt (n : ℕ) (pred : ℕ → Prop) [DecidablePred pred] :
    ∀ m : ℕ,
      (List.range m).foldl
        (fun acc i =>
          match (properDivisors n)[i]? with
          | none => acc
          | some d => if pred d then acc ||| (1 <<< i) else acc)
        0 < 2 ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hprev2 :
        (List.range m).foldl
          (fun acc i =>
            match (properDivisors n)[i]? with
            | none => acc
            | some d => if pred d then acc ||| (1 <<< i) else acc)
          0 < 2 ^ (m + 1) := by
      have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    cases (properDivisors n)[m]? with
    | none => exact hprev2
    | some d =>
      dsimp only
      split_ifs
      · apply or_lt_two_pow hprev2
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self m)
      · exact hprev2

private theorem propMask_lt (n : ℕ) (pred : ℕ → Prop) [DecidablePred pred] :
    propMask n pred < 2 ^ (properDivisors n).length :=
  propMask_foldl_lt n pred (properDivisors n).length

private theorem propMask_foldl_testBit (n : ℕ) (pred : ℕ → Prop) [DecidablePred pred]
    (m init k : ℕ) :
    ((List.range m).foldl
      (fun acc i =>
        match (properDivisors n)[i]? with
        | none => acc
        | some d => if pred d then acc ||| (1 <<< i) else acc)
      init).testBit k =
    (init.testBit k ||
      (decide (k < m) &&
        match (properDivisors n)[k]? with
        | none => false
        | some d => decide (pred d))) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases hm : (properDivisors n)[m]? with
    | none =>
      rw [ih k]
      by_cases hkm : k = m
      · subst hkm; simp [hm]
      · have hlt_iff : (k < m + 1) ↔ (k < m) := by omega
        simp [hlt_iff]
    | some d =>
      dsimp only
      by_cases hpd : pred d
      · rw [if_pos hpd, Nat.testBit_or, ih k, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        by_cases hkm : k = m
        · subst hkm; simp [hm, hpd]
        · have hlt_iff : (k < m + 1) ↔ (k < m) := by omega
          simp [Ne.symm hkm, hlt_iff]
      · rw [if_neg hpd, ih k]
        by_cases hkm : k = m
        · subst hkm; simp [hm, hpd]
        · have hlt_iff : (k < m + 1) ↔ (k < m) := by omega
          simp [hlt_iff]

private theorem maskHasDivisor_propMask_iff {n : ℕ} {pred : ℕ → Prop} [DecidablePred pred]
    {d : ℕ} :
    maskHasDivisor n (propMask n pred) d = true ↔ d ∈ properDivisors n ∧ pred d := by
  unfold maskHasDivisor propMask
  cases hidx : divisorIndex? n d with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    intro ⟨hd, _⟩
    exact divisorIndex?_none_not_mem hidx hd
  | some k =>
    dsimp only
    obtain ⟨hk_lt, hk_get⟩ := divisorIndex?_some_lt hidx
    have hd_mem : d ∈ properDivisors n := List.mem_of_getElem? hk_get
    rw [propMask_foldl_testBit]
    simp only [Nat.zero_testBit, Bool.false_or, hk_lt, decide_true, Bool.true_and, hk_get,
      decide_eq_true_eq]
    exact ⟨fun hp => ⟨hd_mem, hp⟩, fun ⟨_, hp⟩ => hp⟩

private theorem gcd_mod_right (a n : ℕ) : Nat.gcd (a % n) n = Nat.gcd a n := by
  rw [← Nat.gcd_rec n a, Nat.gcd_comm]

private theorem zmod_sub_val_eq_modDiff {n : ℕ} [NeZero n] (a b : ℕ) :
    ((a : ZMod n) - (b : ZMod n)).val = modDiff n a b := by
  have hn : 0 < n := NeZero.pos n
  have ha : a % n < n := Nat.mod_lt a hn
  have hb : b % n < n := Nat.mod_lt b hn
  have hle : b % n ≤ a % n + n := by omega
  have hcast : ((a : ZMod n) - (b : ZMod n)) = ((a % n + n - b % n : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
    simp only [ZMod.natCast_mod]
  rw [hcast, ZMod.val_natCast]
  rfl

private theorem zmod_val_nat_sub_eq_modDiff {n : ℕ} [NeZero n] (x y : ZMod n) :
    (x - y).val = modDiff n x.val y.val := by
  have h := zmod_sub_val_eq_modDiff (n := n) x.val y.val
  simpa only [ZMod.natCast_zmod_val] using h

private theorem exists_coprime_mul_zmod_eq {n : ℕ} (hn : 0 < n) {x y : ZMod n}
    (hgcd : Nat.gcd x.val n = Nat.gcd y.val n) :
    ∃ u : ℕ, Nat.Coprime u n ∧ (u : ZMod n) * x = y := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  set d := Nat.gcd x.val n
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hn
  have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right _ _
  have hd_dvd_x : d ∣ x.val := Nat.gcd_dvd_left _ _
  have hd_dvd_y : d ∣ y.val := hgcd ▸ Nat.gcd_dvd_left _ _
  set n' := n / d
  set a' := x.val / d
  set b' := y.val / d
  have hn'_pos : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn hd_dvd_n) hd_pos
  have : NeZero n' := ⟨Nat.ne_of_gt hn'_pos⟩
  have hn_eq : d * n' = n := Nat.mul_div_cancel' hd_dvd_n
  have hx_eq : d * a' = x.val := Nat.mul_div_cancel' hd_dvd_x
  have hy_eq : d * b' = y.val := Nat.mul_div_cancel' hd_dvd_y
  have ha' : Nat.Coprime a' n' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hb' : Nat.Coprime b' n' := by
    have h := Nat.coprime_div_gcd_div_gcd (m := y.val) (n := n) (hgcd ▸ hd_pos)
    simpa [b', n', ← hgcd] using h
  let u₀ : (ZMod n')ˣ := ZMod.unitOfCoprime b' hb' * (ZMod.unitOfCoprime a' ha')⁻¹
  let v : ℕ := (u₀ : ZMod n').val
  have hv_cast : (v : ZMod n') = (u₀ : ZMod n') := ZMod.natCast_zmod_val _
  have hv_cop : Nat.Coprime v n' := by
    rw [← ZMod.isUnit_iff_coprime, hv_cast]
    exact u₀.isUnit
  have hva_z : ((v * a' : ℕ) : ZMod n') = (b' : ZMod n') := by
    push_cast
    rw [hv_cast]
    have hu0 : (u₀ : ZMod n') =
        ((ZMod.unitOfCoprime b' hb' : (ZMod n')ˣ) : ZMod n') *
          (((ZMod.unitOfCoprime a' ha')⁻¹ : (ZMod n')ˣ) : ZMod n') := by
      simp [u₀, Units.val_mul]
    rw [hu0, ZMod.coe_unitOfCoprime, mul_assoc, ← ZMod.coe_unitOfCoprime a' ha',
      ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  let S_bad : Finset ℕ := n.primeFactors.filter (fun q => ¬ q ∣ n' ∧ ¬ q ∣ v)
  let t : ℕ := ∏ q ∈ S_bad, q
  let u : ℕ := v + t * n'
  have hu_cop : Nat.Coprime u n := by
    by_contra hnot
    let q := (Nat.gcd u n).minFac
    have hq_prime : q.Prime := Nat.minFac_prime hnot
    have hq_dvd_gcd : q ∣ Nat.gcd u n := Nat.minFac_dvd _
    have hq_u : q ∣ u := dvd_trans hq_dvd_gcd (Nat.gcd_dvd_left _ _)
    have hq_n : q ∣ n := dvd_trans hq_dvd_gcd (Nat.gcd_dvd_right _ _)
    have hq_pf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_n, hn.ne'⟩
    by_cases hq_n' : q ∣ n'
    · have hq_tn' : q ∣ t * n' := dvd_mul_of_dvd_right hq_n' t
      have hq_v : q ∣ v := (Nat.dvd_add_left hq_tn').mp hq_u
      have hq_1 : q ∣ Nat.gcd v n' := Nat.dvd_gcd hq_v hq_n'
      rw [hv_cop.gcd_eq_one] at hq_1
      exact hq_prime.ne_one (Nat.dvd_one.mp hq_1)
    · by_cases hq_v : q ∣ v
      · have hq_tn' : q ∣ t * n' := (Nat.dvd_add_right hq_v).mp hq_u
        have hq_t : q ∣ t := (hq_prime.dvd_mul.mp hq_tn').resolve_right hq_n'
        obtain ⟨r, hr_mem, hqr⟩ := (hq_prime.prime.dvd_finsetProd_iff _).mp hq_t
        have hr_pf : r ∈ n.primeFactors := (Finset.mem_filter.mp hr_mem).1
        have hr_prime : r.Prime := (Nat.mem_primeFactors.mp hr_pf).1
        have hq_eq_r : q = r := (Nat.prime_dvd_prime_iff_eq hq_prime hr_prime).mp hqr
        subst hq_eq_r
        exact (Finset.mem_filter.mp hr_mem).2.2 hq_v
      · have hq_bad : q ∈ S_bad := Finset.mem_filter.mpr ⟨hq_pf, hq_n', hq_v⟩
        have hq_t : q ∣ t := Finset.dvd_prod_of_mem _ hq_bad
        have hq_tn' : q ∣ t * n' := dvd_mul_of_dvd_left hq_t n'
        have hq_v' : q ∣ v := (Nat.dvd_add_left hq_tn').mp hq_u
        exact hq_v hq_v'
  have hua_mod : (u * a') % n' = b' % n' := by
    have hz : ((u * a' : ℕ) : ZMod n') = (b' : ZMod n') := by
      dsimp [u]
      push_cast
      rw [add_mul, mul_assoc, ZMod.natCast_self]
      simpa using hva_z
    have hv_eq := congrArg ZMod.val hz
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hv_eq
  have hux_mod : (u * x.val) % n = y.val % n := by
    calc
      (u * x.val) % n = (d * (u * a')) % (d * n') := by rw [← hx_eq, hn_eq]; ring_nf
      _ = d * ((u * a') % n') := Nat.mul_mod_mul_left d (u * a') n'
      _ = d * (b' % n') := by rw [hua_mod]
      _ = (d * b') % (d * n') := (Nat.mul_mod_mul_left d b' n').symm
      _ = y.val % n := by rw [hy_eq, hn_eq]
  have hu_eq : (u : ZMod n) * x = y := by
    have hz : ((u * x.val : ℕ) : ZMod n) = (y.val : ZMod n) := by
      apply ZMod.val_injective n
      rwa [ZMod.val_natCast, ZMod.val_natCast]
    push_cast at hz
    simpa only [ZMod.natCast_zmod_val] using hz
  exact ⟨u, hu_cop, hu_eq⟩

private theorem mem_toFinset_iff_mem_toZModTable {n : ℕ} {T₀ : List Bayonet.Cell}
    (hCBC : Bayonet.IsCBC n T₀) (a b : ℕ) :
    (a, b) ∈ T₀.toFinset ↔
      a < n ∧ b < n ∧ ((a : ZMod n), (b : ZMod n)) ∈ toZModTable n T₀ := by
  have hn : 0 < n := isCBC_pos hCBC
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hnorm := isCBC_normalized hCBC
  rw [List.mem_toFinset, mem_toZModTable]
  constructor
  · intro hab
    have hlt := hnorm (a, b) hab
    exact ⟨hlt.1, hlt.2, (a, b), hab, rfl⟩
  · rintro ⟨ha, hb, q, hq, hqeq⟩
    have hqn := hnorm q hq
    have h1 : q.1 = a := by
      have := congrArg ZMod.val (congrArg Prod.fst hqeq)
      simpa [ZMod.val_natCast_of_lt hqn.1, ZMod.val_natCast_of_lt ha] using this
    have h2 : q.2 = b := by
      have := congrArg ZMod.val (congrArg Prod.snd hqeq)
      simpa [ZMod.val_natCast_of_lt hqn.2, ZMod.val_natCast_of_lt hb] using this
    rcases q with ⟨q1, q2⟩
    simp only at h1 h2
    subst h1; subst h2
    exact hq

theorem shortCells_toFinset_eq_filter_length {T : List Bayonet.Cell}
    (hnodup : T.Nodup) (k : ℕ) :
    (shortCells k T.toFinset).card = (T.filter (fun p => p.1 + p.2 + 1 ≤ k)).length := by
  have hset : shortCells k T.toFinset = (T.filter (fun p => p.1 + p.2 + 1 ≤ k)).toFinset := by
    ext p
    simp [shortCells, List.mem_toFinset]
  rw [hset, List.toFinset_card_of_nodup (hnodup.filter _)]

theorem shortCells_toFinset_le_cbcTriangleCount {n : ℕ} {T₀ : List Bayonet.Cell}
    (hCBC : Bayonet.IsCBC n T₀) (k : ℕ) :
    (shortCells k T₀.toFinset).card ≤ cbcTriangleCount n T₀ k := by
  rw [shortCells_toFinset_eq_filter_length (isCBC_nodup hCBC) k]
  exact filter_length_le_cbcTriangleCount n T₀ k

theorem shortCells_toFinset_eq_cbcTriangleCount {n : ℕ} {T₀ : List Bayonet.Cell}
    (hCBC : Bayonet.IsCBC n T₀) {k : ℕ} (hk : k < n) :
    (shortCells k T₀.toFinset).card = cbcTriangleCount n T₀ k := by
  rw [shortCells_toFinset_eq_filter_length (isCBC_nodup hCBC) k,
    cbcTriangleCount_eq_filter_length n T₀ k hk]

end BitmaskAndNumberTheoryHelpers

section DivisorGraphReduction

private def IsTailDiff (n : ℕ) (T₀ : List Bayonet.Cell) (P Q : Finset (ZMod n)) (d : ℕ) : Prop :=
  d ∈ properDivisors n ∧
    ∃ S : Finset (ZMod n × ZMod n), FullClosure T₀ P Q S ∧
      ∃ c : ZMod n, ∃ j₁ ∈ rightVisible P S c, ∃ j₂ ∈ rightVisible P S c,
        j₁ ≠ j₂ ∧ Nat.gcd (j₁ - j₂).val n = d

open Classical in
private noncomputable def tailDiffMask (n : ℕ) (T₀ : List Bayonet.Cell) (P Q : Finset (ZMod n)) : ℕ :=
  propMask n (IsTailDiff n T₀ P Q)

private theorem tailDiffMask_lt (n : ℕ) (T₀ : List Bayonet.Cell) (P Q : Finset (ZMod n)) :
    tailDiffMask n T₀ P Q < 2 ^ (properDivisors n).length := by
  classical
  exact propMask_lt n (IsTailDiff n T₀ P Q)

private theorem maskHasDivisor_tailDiffMask_iff {n : ℕ} {T₀ : List Bayonet.Cell}
    {P Q : Finset (ZMod n)} {d : ℕ} :
    maskHasDivisor n (tailDiffMask n T₀ P Q) d = true ↔ IsTailDiff n T₀ P Q d := by
  classical
  rw [tailDiffMask, maskHasDivisor_propMask_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

private theorem gcd_zmod_sub_mem_properDivisors {n : ℕ} (hn : 0 < n) {x y : ZMod n} (hne : x ≠ y) :
    Nat.gcd (x - y).val n ∈ properDivisors n := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [mem_properDivisors_iff]
  have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hval_pos : 0 < (x - y).val := by
    refine Nat.pos_of_ne_zero fun h0 => hsub_ne ?_
    rw [← ZMod.natCast_zmod_val (x - y), h0, Nat.cast_zero]
  have hval_lt : (x - y).val < n := ZMod.val_lt _
  have hd_pos : 0 < Nat.gcd (x - y).val n := Nat.gcd_pos_of_pos_right _ hn
  have hd_le : Nat.gcd (x - y).val n ≤ (x - y).val :=
    Nat.le_of_dvd hval_pos (Nat.gcd_dvd_left _ _)
  exact ⟨lt_of_le_of_lt hd_le hval_lt, hd_pos, Nat.gcd_dvd_right _ _⟩

private theorem coprime_of_coprime_mul {u a b : ℕ} (h : Nat.Coprime u (a * b)) :
    Nat.Coprime u a :=
  h.coprime_dvd_right (dvd_mul_right a b)

private theorem tailDiffMask_closed {n : ℕ} {T₀ : List Bayonet.Cell} (hCBC : Bayonet.IsCBC n T₀)
    {P Q : Finset (ZMod n)} (h0P : (0 : ZMod n) ∈ P) (h0Q : (0 : ZMod n) ∈ Q)
    (hPQ_tile : ZModTiling n P Q)
    (hJC_part : ∀ {T : Finset (ZMod n × ZMod n)}, JoinClosure T₀ T → IsRectPartition P Q T)
    (hJC_cross : ∀ {S U : Finset (ZMod n × ZMod n)}, JoinClosure T₀ S → JoinClosure T₀ U →
      ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q U e)) :
    checkTailMultiplierClosure n (tailDiffMask n T₀ P Q) P.card = true := by
  have hn : 0 < n := isCBC_pos hCBC
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hPQ : P.card * Q.card = n := hPQ_tile.card_mul
  have hcordero := cordero_multiplier_closure hCBC h0P h0Q hPQ_tile hJC_part hJC_cross
  simp only [checkTailMultiplierClosure, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.mem_range]
  intro d hd
  by_cases hmd : maskHasDivisor n (tailDiffMask n T₀ P Q) d = true
  · right
    intro u hu
    by_cases hcop : Nat.Coprime u P.card
    · right
      obtain ⟨_, S, hS, c, j₁, hj₁, j₂, hj₂, hjne, hgcd⟩ := maskHasDivisor_tailDiffMask_iff.mp hmd
      have hd_lt : d < n := (mem_properDivisors_iff.mp hd).1
      have hd_dvd : d ∣ n := (mem_properDivisors_iff.mp hd).2.2
      have hgcd_d : Nat.gcd (j₁ - j₂).val n = Nat.gcd (d : ZMod n).val n := by
        rw [hgcd, ZMod.val_natCast_of_lt hd_lt, Nat.gcd_eq_left hd_dvd]
      obtain ⟨v, hv_cop_n, hv_eq⟩ := exists_coprime_mul_zmod_eq hn hgcd_d
      have hv_cop_p : Nat.Coprime v P.card := coprime_of_coprime_mul (hPQ ▸ hv_cop_n)
      let S₁ := dilateRight v S
      have hS₁ : FullClosure T₀ P Q S₁ := FullClosure.dilateR hS hv_cop_p
      let k₁ := (v : ZMod n) * j₁
      let k₂ := (v : ZMod n) * j₂
      have hk₁ : k₁ ∈ rightVisible P S₁ c := by
        rw [rightVisible_dilateRight]
        exact Finset.mem_image_of_mem _ hj₁
      have hk₂ : k₂ ∈ rightVisible P S₁ c := by
        rw [rightVisible_dilateRight]
        exact Finset.mem_image_of_mem _ hj₂
      have hk_diff : k₁ - k₂ = (d : ZMod n) := by
        dsimp [k₁, k₂]
        rw [← mul_sub, hv_eq]
      have hS₁_part := (hcordero.1 hS₁).1
      obtain ⟨hRcQ, hRc_card⟩ := zmodTiling_rightVisible_of_partition hS₁_part hPQ c
      have hk_ne : k₁ ≠ k₂ := by
        intro h0
        have : (d : ZMod n) = 0 := by rw [← hk_diff, h0, sub_self]
        have hval := congrArg ZMod.val this
        rw [ZMod.val_natCast_of_lt hd_lt, ZMod.val_zero] at hval
        exact (mem_properDivisors_iff.mp hd).2.1.ne' hval
      have hmul := hRcQ.mul_coprime_left (hRc_card ▸ hcop)
      have hinj := Finset.card_image_iff.mp hmul.2
      let S₂ := dilateRight u S₁
      have hS₂ : FullClosure T₀ P Q S₂ := FullClosure.dilateR hS₁ hcop
      let m₁ := (u : ZMod n) * k₁
      let m₂ := (u : ZMod n) * k₂
      have hm₁ : m₁ ∈ rightVisible P S₂ c := by
        rw [rightVisible_dilateRight]
        exact Finset.mem_image_of_mem _ hk₁
      have hm₂ : m₂ ∈ rightVisible P S₂ c := by
        rw [rightVisible_dilateRight]
        exact Finset.mem_image_of_mem _ hk₂
      have hm_ne : m₁ ≠ m₂ := fun h => hk_ne (hinj hk₁ hk₂ h)
      have hm_diff : m₁ - m₂ = ((u * d : ℕ) : ZMod n) := by
        dsimp [m₁, m₂]
        rw [← mul_sub, hk_diff, Nat.cast_mul]
      have hgcd_ud : Nat.gcd (m₁ - m₂).val n = Nat.gcd (u * d) n := by
        rw [hm_diff, ZMod.val_natCast, gcd_mod_right]
      have hmem_pd : Nat.gcd (u * d) n ∈ properDivisors n := by
        rw [← hgcd_ud]
        exact gcd_zmod_sub_mem_properDivisors hn hm_ne
      exact maskHasDivisor_tailDiffMask_iff.mpr
        ⟨hmem_pd, S₂, hS₂, c, m₁, hm₁, m₂, hm₂, hm_ne, hgcd_ud⟩
    · exact Or.inl hcop
  · left
    exact Bool.eq_false_iff.mpr hmd

private theorem rightVisible_isClique {n : ℕ} (hn : 0 < n) {T₀ : List Bayonet.Cell}
    {P Q : Finset (ZMod n)} {S : Finset (ZMod n × ZMod n)} (hS : FullClosure T₀ P Q S)
    (c s : ZMod n) (hcard_c : (rightVisible P S c).card = P.card) :
    let C := ((rightVisible P S c).image (· + s)).image ZMod.val
    IsClique n (tailDiffMask n T₀ P Q) C ∧ C.card = P.card := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let R := rightVisible P S c
  let Rsh := R.image (· + s)
  let C := Rsh.image ZMod.val
  have hsh_inj : Function.Injective (fun x : ZMod n => x + s) := fun x y h => add_right_cancel h
  have hval_inj : Function.Injective (ZMod.val : ZMod n → ℕ) := ZMod.val_injective n
  have hC_card : C.card = P.card := by
    rw [Finset.card_image_of_injective _ hval_inj, Finset.card_image_of_injective _ hsh_inj, hcard_c]
  refine ⟨⟨?_, ?_⟩, hC_card⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
    exact ZMod.val_lt z
  · intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨zx, hzx, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨zy, hzy, rfl⟩
    rcases Finset.mem_image.mp hzx with ⟨jx, hjx, rfl⟩
    rcases Finset.mem_image.mp hzy with ⟨jy, hjy, rfl⟩
    have hj_ne : jx ≠ jy := fun h => hne (by rw [h])
    have hmod_ne : (jx + s).val % n ≠ (jy + s).val % n := by
      rw [Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)]
      exact hne
    have hr0 : modDiff n (jx + s).val (jy + s).val ≠ 0 := mt (modDiff_eq_zero_iff hn).mp hmod_ne
    have hdiff_val : modDiff n (jx + s).val (jy + s).val = (jx - jy).val := by
      rw [← zmod_val_nat_sub_eq_modDiff]
      congr 1
      ring
    have hgcd_eq : Nat.gcd (modDiff n (jx + s).val (jy + s).val) n = Nat.gcd (jx - jy).val n := by
      rw [hdiff_val]
    have hmem_pd : Nat.gcd (jx - jy).val n ∈ properDivisors n :=
      gcd_zmod_sub_mem_properDivisors hn hj_ne
    have hmd : maskHasDivisor n (tailDiffMask n T₀ P Q) (Nat.gcd (jx - jy).val n) = true :=
      maskHasDivisor_tailDiffMask_iff.mpr ⟨hmem_pd, S, hS, c, jx, hjx, jy, hjy, hj_ne, rfl⟩
    rw [adjMask_eq_true_iff hn]
    exact ⟨hr0, hgcd_eq ▸ hmd⟩

private theorem leftVisible_isClique_admissibleLead {n : ℕ} {T₀ : List Bayonet.Cell}
    (hCBC : Bayonet.IsCBC n T₀)
    {P Q : Finset (ZMod n)} (h0P : (0 : ZMod n) ∈ P) (h0Q : (0 : ZMod n) ∈ Q)
    (hPQ_tile : ZModTiling n P Q)
    (hJC_part : ∀ {T : Finset (ZMod n × ZMod n)}, JoinClosure T₀ T → IsRectPartition P Q T)
    (hJC_cross : ∀ {S U : Finset (ZMod n × ZMod n)}, JoinClosure T₀ S → JoinClosure T₀ U →
      ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q U e))
    {U : Finset (ZMod n × ZMod n)} (hU : FullClosure T₀ P Q U) (e s : ZMod n) :
    let I := ((leftVisible Q U e).image (· + s)).image ZMod.val
    IsClique n (admissibleLeadMask n (tailDiffMask n T₀ P Q) Q.card) I ∧ I.card = Q.card := by
  have hn : 0 < n := isCBC_pos hCBC
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hPQ : P.card * Q.card = n := hPQ_tile.card_mul
  have hcordero := cordero_multiplier_closure hCBC h0P h0Q hPQ_tile hJC_part hJC_cross
  have hU_part := (hcordero.1 hU).1
  obtain ⟨hPLe, hLe_card⟩ := zmodTiling_leftVisible_of_partition hU_part hPQ e
  let L := leftVisible Q U e
  let Lsh := L.image (· + s)
  let I := Lsh.image ZMod.val
  have hsh_inj : Function.Injective (fun x : ZMod n => x + s) := fun x y h => add_right_cancel h
  have hval_inj : Function.Injective (ZMod.val : ZMod n → ℕ) := ZMod.val_injective n
  have hI_card : I.card = Q.card := by
    rw [Finset.card_image_of_injective _ hval_inj, Finset.card_image_of_injective _ hsh_inj, hLe_card]
  refine ⟨⟨?_, ?_⟩, hI_card⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, _, rfl⟩
    exact ZMod.val_lt z
  · intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨zx, hzx, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨zy, hzy, rfl⟩
    rcases Finset.mem_image.mp hzx with ⟨ix, hix, rfl⟩
    rcases Finset.mem_image.mp hzy with ⟨iy, hiy, rfl⟩
    have hi_ne : ix ≠ iy := fun h => hne (by rw [h])
    have hmod_ne : (ix + s).val % n ≠ (iy + s).val % n := by
      rw [Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)]
      exact hne
    have hr0 : modDiff n (ix + s).val (iy + s).val ≠ 0 := mt (modDiff_eq_zero_iff hn).mp hmod_ne
    have hdiff_val : modDiff n (ix + s).val (iy + s).val = (ix - iy).val := by
      rw [← zmod_val_nat_sub_eq_modDiff]
      congr 1
      ring
    set d := Nat.gcd (ix - iy).val n
    have hgcd_eq : Nat.gcd (modDiff n (ix + s).val (iy + s).val) n = d := by
      rw [hdiff_val]
    have hd_mem : d ∈ properDivisors n := gcd_zmod_sub_mem_properDivisors hn hi_ne
    have hd_lt : d < n := (mem_properDivisors_iff.mp hd_mem).1
    have hd_dvd : d ∣ n := (mem_properDivisors_iff.mp hd_mem).2.2
    have hadm : maskHasDivisor n (admissibleLeadMask n (tailDiffMask n T₀ P Q) Q.card) d = true := by
      rw [maskHasDivisor_admissibleLeadMask_iff]
      refine ⟨hd_mem, fun v hv hcop_v => ?_⟩
      have hgcd_d : Nat.gcd (ix - iy).val n = Nat.gcd (d : ZMod n).val n := by
        rw [ZMod.val_natCast_of_lt hd_lt, Nat.gcd_eq_left hd_dvd]
      obtain ⟨w, hw_cop_n, hw_eq⟩ := exists_coprime_mul_zmod_eq hn hgcd_d
      have hw_cop_q : Nat.Coprime w Q.card := by
        have : Q.card ∣ n := ⟨P.card, by rw [mul_comm, hPQ]⟩
        exact hw_cop_n.coprime_dvd_right this
      have hvw_cop_q : Nat.Coprime (v * w) Q.card := hcop_v.mul_left hw_cop_q
      let U' := dilateLeft (v * w) U
      have hU' : FullClosure T₀ P Q U' := FullClosure.dilateL hU hvw_cop_q
      let ix' := ((v * w : ℕ) : ZMod n) * ix
      let iy' := ((v * w : ℕ) : ZMod n) * iy
      have hix' : ix' ∈ leftVisible Q U' e := by
        rw [leftVisible_dilateLeft]
        exact Finset.mem_image_of_mem _ hix
      have hiy' : iy' ∈ leftVisible Q U' e := by
        rw [leftVisible_dilateLeft]
        exact Finset.mem_image_of_mem _ hiy
      have hmul := hPLe.mul_coprime_right (hLe_card ▸ hvw_cop_q)
      have hinj := Finset.card_image_iff.mp hmul.2
      have hi'_ne : ix' ≠ iy' := fun h => hi_ne (hinj hix hiy h)
      have hi'_diff : ix' - iy' = ((v * d : ℕ) : ZMod n) := by
        dsimp [ix', iy']
        rw [← mul_sub, Nat.cast_mul, mul_assoc, hw_eq, ← Nat.cast_mul]
      have hvd_ne0 : ((v * d : ℕ) : ZMod n) ≠ 0 := by
        rw [← hi'_diff]
        exact sub_ne_zero.mpr hi'_ne
      have hvd_mod_pos : 0 < (v * d) % n := by
        refine Nat.pos_of_ne_zero fun h0 => hvd_ne0 ?_
        apply ZMod.val_injective n
        rw [ZMod.val_natCast, ZMod.val_zero, h0]
      have hvd_mod_lt : (v * d) % n < n := Nat.mod_lt _ hn
      set d' := Nat.gcd (v * d) n
      have hd'_eq : d' = Nat.gcd ((v * d) % n) n := (gcd_mod_right (v * d) n).symm
      have hd'_lt : d' < n := by
        rw [hd'_eq]
        exact lt_of_le_of_lt (Nat.le_of_dvd hvd_mod_pos (Nat.gcd_dvd_left _ _)) hvd_mod_lt
      refine ⟨hd'_lt, ?_⟩
      by_contra htrue
      have htrue' : maskHasDivisor n (tailDiffMask n T₀ P Q) d' = true := by simpa using htrue
      obtain ⟨_, S, hS, c, j₁, hj₁, j₂, hj₂, _, hgcd_j⟩ :=
        maskHasDivisor_tailDiffMask_iff.mp htrue'
      have hgcd_ij : Nat.gcd (j₁ - j₂).val n = Nat.gcd (ix' - iy').val n := by
        rw [hgcd_j, hi'_diff, ZMod.val_natCast, hd'_eq]
      obtain ⟨u, hu_cop_n, hu_eq⟩ := exists_coprime_mul_zmod_eq hn hgcd_ij
      have hu_cop_p : Nat.Coprime u P.card := coprime_of_coprime_mul (hPQ ▸ hu_cop_n)
      let S' := dilateRight u S
      have hS' : FullClosure T₀ P Q S' := FullClosure.dilateR hS hu_cop_p
      let k₁ := (u : ZMod n) * j₁
      let k₂ := (u : ZMod n) * j₂
      have hk₁ : k₁ ∈ rightVisible P S' c := by
        rw [rightVisible_dilateRight]
        exact Finset.mem_image_of_mem _ hj₁
      have hk₂ : k₂ ∈ rightVisible P S' c := by
        rw [rightVisible_dilateRight]
        exact Finset.mem_image_of_mem _ hj₂
      have hdiff_kj : k₁ - k₂ = ix' - iy' := by
        dsimp [k₁, k₂]
        rw [← mul_sub, hu_eq]
      have htile := (hcordero.2.1 hS' hU' c e).1
      exact hi'_ne (htile.diff_disjoint hk₁ hk₂ hix' hiy' hdiff_kj).2
    rw [adjMask_eq_true_iff hn]
    exact ⟨hr0, hgcd_eq ▸ hadm⟩

private theorem no_conflict_of_isCBC {n : ℕ} {T₀ : List Bayonet.Cell} (hCBC : Bayonet.IsCBC n T₀)
    {P Q : Finset (ZMod n)} (h0P : (0 : ZMod n) ∈ P) (h0Q : (0 : ZMod n) ∈ Q)
    (hPQ_tile : ZModTiling n P Q)
    (hJC_part : ∀ {T : Finset (ZMod n × ZMod n)}, JoinClosure T₀ T → IsRectPartition P Q T)
    (hJC_cross : ∀ {S U : Finset (ZMod n × ZMod n)}, JoinClosure T₀ S → JoinClosure T₀ U →
      ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q U e)) :
    ∀ a ∈ T₀.toFinset, ∀ b ∈ T₀.toFinset, a ≠ b →
      pairConflict n (tailDiffMask n T₀ P Q) a b = false := by
  have hn : 0 < n := isCBC_pos hCBC
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hPQ : P.card * Q.card = n := hPQ_tile.card_mul
  have hcordero := cordero_multiplier_closure hCBC h0P h0Q hPQ_tile hJC_part hJC_cross
  let T_z := toZModTable n T₀
  have hT_z : FullClosure T₀ P Q T_z := FullClosure.ofJoin JoinClosure.base
  rintro ⟨i₁, j₁⟩ ha ⟨i₂, j₂⟩ hb hne
  obtain ⟨hi₁, hj₁, ha_z⟩ := (mem_toFinset_iff_mem_toZModTable hCBC i₁ j₁).mp ha
  obtain ⟨hi₂, hj₂, hb_z⟩ := (mem_toFinset_iff_mem_toZModTable hCBC i₂ j₂).mp hb
  by_contra htrue
  have hpc : pairConflict n (tailDiffMask n T₀ P Q) (i₁, j₁) (i₂, j₂) = true := by
    simpa using htrue
  simp only [pairConflict, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hpc
  rcases hpc with ⟨hi_cond, hj_false⟩
  rcases hi_cond with rfl | hadj_i
  · have hj_ne : j₁ ≠ j₂ := fun h => hne (by rw [h])
    have hj_z_ne : (j₁ : ZMod n) ≠ (j₂ : ZMod n) := by
      intro h
      apply hj_ne
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hj₁, ZMod.val_natCast_of_lt hj₂] at hv
    have hj₁_vis : (j₁ : ZMod n) ∈ rightVisible P T_z (i₁ : ZMod n) :=
      mem_rightVisible.mpr ⟨(i₁ : ZMod n), ha_z, by simpa using h0P⟩
    have hj₂_vis : (j₂ : ZMod n) ∈ rightVisible P T_z (i₁ : ZMod n) :=
      mem_rightVisible.mpr ⟨(i₁ : ZMod n), hb_z, by simpa using h0P⟩
    have hpd : Nat.gcd ((j₁ : ZMod n) - (j₂ : ZMod n)).val n ∈ properDivisors n :=
      gcd_zmod_sub_mem_properDivisors hn hj_z_ne
    have hmd : maskHasDivisor n (tailDiffMask n T₀ P Q)
        (Nat.gcd ((j₁ : ZMod n) - (j₂ : ZMod n)).val n) = true :=
      maskHasDivisor_tailDiffMask_iff.mpr
        ⟨hpd, T_z, hT_z, (i₁ : ZMod n), (j₁ : ZMod n), hj₁_vis, (j₂ : ZMod n), hj₂_vis, hj_z_ne, rfl⟩
    have hj_mod_ne : j₁ % n ≠ j₂ % n := by
      rw [Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂]; exact hj_ne
    have hr0 : modDiff n j₁ j₂ ≠ 0 := mt (modDiff_eq_zero_iff hn).mp hj_mod_ne
    have hgcd_eq : Nat.gcd (modDiff n j₁ j₂) n = Nat.gcd ((j₁ : ZMod n) - (j₂ : ZMod n)).val n := by
      rw [zmod_sub_val_eq_modDiff]
    have hadj_j : adjMask n (tailDiffMask n T₀ P Q) j₁ j₂ = true :=
      (adjMask_eq_true_iff hn).mpr ⟨hr0, hgcd_eq ▸ hmd⟩
    rw [hadj_j] at hj_false
    cases hj_false
  · have hi_ne : i₁ ≠ i₂ := by
      intro h; subst h; rw [adjMask_irrefl] at hadj_i; cases hadj_i
    have hi_z_ne : (i₁ : ZMod n) ≠ (i₂ : ZMod n) := by
      intro h
      apply hi_ne
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hi₁, ZMod.val_natCast_of_lt hi₂] at hv
    have hmd_i := ((adjMask_eq_true_iff hn).mp hadj_i).2
    have hgcd_i_eq : Nat.gcd (modDiff n i₁ i₂) n =
        Nat.gcd ((i₁ : ZMod n) - (i₂ : ZMod n)).val n := by
      rw [zmod_sub_val_eq_modDiff]
    rw [hgcd_i_eq] at hmd_i
    obtain ⟨_, S, hS, c, j₁', hj₁', j₂', hj₂', _, hgcd_j'⟩ :=
      maskHasDivisor_tailDiffMask_iff.mp hmd_i
    obtain ⟨u, hu_cop_n, hu_eq⟩ := exists_coprime_mul_zmod_eq hn hgcd_j'
    have hu_cop_p : Nat.Coprime u P.card := coprime_of_coprime_mul (hPQ ▸ hu_cop_n)
    let S' := dilateRight u S
    have hS' : FullClosure T₀ P Q S' := FullClosure.dilateR hS hu_cop_p
    let k₁ := (u : ZMod n) * j₁'
    let k₂ := (u : ZMod n) * j₂'
    have hk₁ : k₁ ∈ rightVisible P S' c := by
      rw [rightVisible_dilateRight]
      exact Finset.mem_image_of_mem _ hj₁'
    have hk₂ : k₂ ∈ rightVisible P S' c := by
      rw [rightVisible_dilateRight]
      exact Finset.mem_image_of_mem _ hj₂'
    have hk_diff : k₁ - k₂ = (i₁ : ZMod n) - (i₂ : ZMod n) := by
      dsimp [k₁, k₂]
      rw [← mul_sub, hu_eq]
    by_cases hj_eq : j₁ = j₂
    · subst hj_eq
      have hi₁_vis : (i₁ : ZMod n) ∈ leftVisible Q T_z (j₁ : ZMod n) :=
        mem_leftVisible.mpr ⟨(j₁ : ZMod n), ha_z, by simpa using h0Q⟩
      have hi₂_vis : (i₂ : ZMod n) ∈ leftVisible Q T_z (j₁ : ZMod n) :=
        mem_leftVisible.mpr ⟨(j₁ : ZMod n), hb_z, by simpa using h0Q⟩
      have htile := (hcordero.2.1 hS' hT_z c (j₁ : ZMod n)).1
      exact hi_z_ne (htile.diff_disjoint hk₁ hk₂ hi₁_vis hi₂_vis hk_diff).2
    · have hj_z_ne : (j₁ : ZMod n) ≠ (j₂ : ZMod n) := by
        intro h
        apply hj_eq
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt hj₁, ZMod.val_natCast_of_lt hj₂] at hv
      let g : ZMod n := k₁ + (i₂ : ZMod n)
      have hg2 : k₂ + (i₁ : ZMod n) = g := by
        dsimp [g]
        linear_combination -hk_diff
      rcases mem_rightVisible.mp hk₁ with ⟨x₁, hx₁_S', hx₁_P⟩
      rcases mem_rightVisible.mp hk₂ with ⟨x₂, hx₂_S', hx₂_P⟩
      let W := gapJoin S' T_z g
      have hW : FullClosure T₀ P Q W := FullClosure.join hS' hT_z g
      have hj₂_W : (j₂ : ZMod n) ∈ rightVisible P W c := by
        refine mem_rightVisible.mpr ⟨x₁, ?_, hx₁_P⟩
        exact mem_gapJoin.mpr ⟨k₁, (i₂ : ZMod n), hx₁_S', hb_z, rfl⟩
      have hj₁_W : (j₁ : ZMod n) ∈ rightVisible P W c := by
        refine mem_rightVisible.mpr ⟨x₂, ?_, hx₂_P⟩
        exact mem_gapJoin.mpr ⟨k₂, (i₁ : ZMod n), hx₂_S', ha_z, hg2⟩
      have hpd : Nat.gcd ((j₁ : ZMod n) - (j₂ : ZMod n)).val n ∈ properDivisors n :=
        gcd_zmod_sub_mem_properDivisors hn hj_z_ne
      have hmd_j : maskHasDivisor n (tailDiffMask n T₀ P Q)
          (Nat.gcd ((j₁ : ZMod n) - (j₂ : ZMod n)).val n) = true :=
        maskHasDivisor_tailDiffMask_iff.mpr
          ⟨hpd, W, hW, c, (j₁ : ZMod n), hj₁_W, (j₂ : ZMod n), hj₂_W, hj_z_ne, rfl⟩
      have hj_mod_ne : j₁ % n ≠ j₂ % n := by
        rw [Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂]; exact hj_eq
      have hr0 : modDiff n j₁ j₂ ≠ 0 := mt (modDiff_eq_zero_iff hn).mp hj_mod_ne
      have hgcd_j_eq : Nat.gcd (modDiff n j₁ j₂) n =
          Nat.gcd ((j₁ : ZMod n) - (j₂ : ZMod n)).val n := by
        rw [zmod_sub_val_eq_modDiff]
      have hadj_j : adjMask n (tailDiffMask n T₀ P Q) j₁ j₂ = true :=
        (adjMask_eq_true_iff hn).mpr ⟨hr0, hgcd_j_eq ▸ hmd_j⟩
      rw [hadj_j] at hj_false
      cases hj_false

private theorem rect_hit_le_one_of_no_conflict {n mask : ℕ} {T : Finset (ℕ × ℕ)}
    (hno : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → pairConflict n mask a b = false)
    {C I : Finset ℕ} (hC : IsClique n mask C) (hI : IsIndep n mask I) :
    (T.filter (fun cell => cell.1 ∈ C ∧ cell.2 ∈ I)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  rw [Finset.mem_filter] at ha hb
  by_contra hne
  have hc1 : (a.1 == b.1 || adjMask n mask a.1 b.1) = true := by
    by_cases h1 : a.1 = b.1
    · simp [h1]
    · simp [hC.2 a.1 ha.2.1 b.1 hb.2.1 h1]
  have hc2 : adjMask n mask a.2 b.2 = false := by
    by_cases h2 : a.2 = b.2
    · rw [h2]; exact adjMask_irrefl n mask b.2
    · exact hI.2 a.2 ha.2.2 b.2 hb.2.2 h2
  have htrue : pairConflict n mask a b = true := by
    simp [pairConflict, hc1, hc2]
  have hfalse := hno a ha.1 b hb.1 hne
  rw [hfalse] at htrue
  cases htrue

private theorem realizesDivisorGraph_of_no_conflict {n mask p q : ℕ} {T : Finset (ℕ × ℕ)}
    (hpq : p * q = n) (hp_pos : 0 < p) (hq_pos : 0 < q)
    (hbnd : ∀ cell ∈ T, cell.1 < n ∧ cell.2 < n) (hcard : T.card = n)
    (hno : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → pairConflict n mask a b = false) :
    RealizesDivisorGraph n mask p q T := by
  have hn : 0 < n := by rw [← hpq]; exact Nat.mul_pos hp_pos hq_pos
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  refine ⟨hpq, hbnd, hcard, ?_, hno⟩
  intro C hC hCp I hI hIq
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := hC_ne
  obtain ⟨u₀, hu₀⟩ := hI_ne
  have hv₀_lt := hC.1 v₀ hv₀
  have hu₀_lt := hI.1 u₀ hu₀
  let s₀ := (n - u₀) % n
  let t₀ := (n - v₀) % n
  let I_sh := I.image (fun u => (u + s₀) % n)
  let C_sh := C.image (fun v => (v + t₀) % n)
  obtain ⟨hI_sh, hI_sh_card⟩ := hI.translate_mod s₀
  obtain ⟨hC_sh, hC_sh_card⟩ := hC.translate_mod t₀
  have h0_I_sh : 0 ∈ I_sh := by
    refine Finset.mem_image.mpr ⟨u₀, hu₀, ?_⟩
    change (u₀ + (n - u₀) % n) % n = 0
    by_cases h0 : u₀ = 0
    · subst h0; simp
    · have hlt : n - u₀ < n := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le (le_of_lt hu₀_lt), Nat.mod_self]
  have h0_C_sh : 0 ∈ C_sh := by
    refine Finset.mem_image.mpr ⟨v₀, hv₀, ?_⟩
    change (v₀ + (n - v₀) % n) % n = 0
    by_cases h0 : v₀ = 0
    · subst h0; simp
    · have hlt : n - v₀ < n := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le (le_of_lt hv₀_lt), Nat.mod_self]
  let rect : ℕ × ℕ → Finset (ℕ × ℕ) := fun uv =>
    T.filter (fun cell =>
      cell.1 ∈ C.image (fun x => (x + uv.1) % n) ∧
      cell.2 ∈ I.image (fun y => (y + uv.2) % n))
  have hrect_le : ∀ uv ∈ I_sh ×ˢ C_sh, (rect uv).card ≤ 1 := by
    rintro ⟨u, v⟩ _
    exact rect_hit_le_one_of_no_conflict hno (hC.translate_mod u).1 (hI.translate_mod v).1
  have htile1 :=
    (clique_indep_zmodTiling (n := n) hC hI_sh (by rw [hCp, hI_sh_card, hIq, hpq])).1
  have htile2 :=
    (clique_indep_zmodTiling (n := n) hC_sh hI (by rw [hC_sh_card, hCp, hIq, hpq])).1.comm
  have hcover : T ⊆ (I_sh ×ˢ C_sh).biUnion rect := by
    rintro ⟨x, y⟩ hxy
    have hxy_lt := hbnd (x, y) hxy
    obtain ⟨⟨cz, uz⟩, ⟨hcz, huz, hsum1⟩, _⟩ := htile1 (x : ZMod n)
    obtain ⟨⟨iz, vz⟩, ⟨hiz, hvz, hsum2⟩, _⟩ := htile2 (y : ZMod n)
    rcases Finset.mem_image.mp hcz with ⟨c₀, hc₀, rfl⟩
    rcases Finset.mem_image.mp huz with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hiz with ⟨i₀, hi₀, rfl⟩
    rcases Finset.mem_image.mp hvz with ⟨v, hv, rfl⟩
    have hx_eq : (c₀ + u) % n = x := by
      have hcast : ((c₀ + u : ℕ) : ZMod n) = (x : ZMod n) := by push_cast; exact hsum1
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hxy_lt.1] at hval
    have hy_eq : (i₀ + v) % n = y := by
      have hcast : ((i₀ + v : ℕ) : ZMod n) = (y : ZMod n) := by push_cast; exact hsum2
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hxy_lt.2] at hval
    refine Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨hxy, ?_, ?_⟩
    · exact hx_eq ▸ Finset.mem_image_of_mem _ hc₀
    · exact hy_eq ▸ Finset.mem_image_of_mem _ hi₀
  have hsum_ge : n ≤ ∑ uv ∈ I_sh ×ˢ C_sh, (rect uv).card := by
    calc
      n = T.card := hcard.symm
      _ ≤ ((I_sh ×ˢ C_sh).biUnion rect).card := Finset.card_le_card hcover
      _ ≤ ∑ uv ∈ I_sh ×ˢ C_sh, (rect uv).card := Finset.card_biUnion_le
  have hsum_le : ∑ uv ∈ I_sh ×ˢ C_sh, (rect uv).card ≤ ∑ _uv ∈ I_sh ×ˢ C_sh, 1 :=
    Finset.sum_le_sum fun uv huv => hrect_le uv huv
  have hprod_n : (∑ _uv ∈ I_sh ×ˢ C_sh, 1) = n := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product, hI_sh_card, hC_sh_card,
      hIq, hCp, mul_comm, hpq]
  have hsum_eq : ∑ uv ∈ I_sh ×ˢ C_sh, (rect uv).card = ∑ _uv ∈ I_sh ×ˢ C_sh, 1 := by omega
  have h00_mem : (0, 0) ∈ I_sh ×ˢ C_sh := Finset.mem_product.mpr ⟨h0_I_sh, h0_C_sh⟩
  have h00_card : (rect (0, 0)).card = 1 :=
    (Finset.sum_eq_sum_iff_of_le (fun uv huv => hrect_le uv huv)).mp hsum_eq (0, 0) h00_mem
  have hC0 : C.image (fun x => (x + 0) % n) = C := by
    ext x
    simp only [Finset.mem_image, add_zero]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [Nat.mod_eq_of_lt (hC.1 a ha)]
    · intro hx
      exact ⟨x, hx, Nat.mod_eq_of_lt (hC.1 x hx)⟩
  have I0 : I.image (fun y => (y + 0) % n) = I := by
    ext y
    simp only [Finset.mem_image, add_zero]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rwa [Nat.mod_eq_of_lt (hI.1 b hb)]
    · intro hy
      exact ⟨y, hy, Nat.mod_eq_of_lt (hI.1 y hy)⟩
  simpa only [rect, hC0, I0] using h00_card

/-- **Divisor-Graph Reduction Theorem (`shor_and_strong_triangle.tex`, Section 4.1)**:
    For every `n`-CBC `T₀` (`Bayonet.IsCBC n T₀`), there exist a divisor-graph bitmask
    `mask` and factor sizes `p, q` with `p * q = n` such that `T₀.toFinset` realizes
    `(n, mask, p, q)` and `(n, mask, p, q)` satisfies all three `OrderGraphs(n)` pruning
    conditions (`SatisfiesOrderGraphPruning n mask p q`). -/
theorem divisor_graph_reduction {n : ℕ} {T₀ : List Bayonet.Cell} (hCBC : Bayonet.IsCBC n T₀) :
    ∃ mask p q : ℕ,
      RealizesDivisorGraph n mask p q T₀.toFinset ∧
      SatisfiesOrderGraphPruning n mask p q := by
  have hn : 0 < n := isCBC_pos hCBC
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨_, _, P, Q, h0P, h0Q, hPQ_tile, hJC_part, hJC_cross⟩ := lemma_2_common_border hCBC
  let hJC_cross' : ∀ {S U : Finset (ZMod n × ZMod n)},
      JoinClosure T₀ S → JoinClosure T₀ U →
      ∀ c e : ZMod n, ZModTiling n (rightVisible P S c) (leftVisible Q U e) :=
    fun hS hU c e => (hJC_cross hS hU c e).1
  have hPQ : P.card * Q.card = n := hPQ_tile.card_mul
  have hp_pos : 0 < P.card := hPQ_tile.card_pos_left
  have hq_pos : 0 < Q.card := hPQ_tile.card_pos_right
  have hcordero := cordero_multiplier_closure hCBC h0P h0Q hPQ_tile hJC_part hJC_cross'
  let T_z := toZModTable n T₀
  have hT_z : FullClosure T₀ P Q T_z := FullClosure.ofJoin JoinClosure.base
  let mask := tailDiffMask n T₀ P Q
  have hmask_lt : mask < 2 ^ (properDivisors n).length := tailDiffMask_lt n T₀ P Q
  have htail_closed : checkTailMultiplierClosure n mask P.card = true :=
    tailDiffMask_closed hCBC h0P h0Q hPQ_tile hJC_part hJC_cross'
  have hno_conflict : ∀ a ∈ T₀.toFinset, ∀ b ∈ T₀.toFinset, a ≠ b →
      pairConflict n mask a b = false :=
    no_conflict_of_isCBC hCBC h0P h0Q hPQ_tile hJC_part hJC_cross'
  have hbnd : ∀ cell ∈ T₀.toFinset, cell.1 < n ∧ cell.2 < n := by
    intro cell hcell
    exact isCBC_normalized hCBC cell (List.mem_toFinset.mp hcell)
  have hcard : T₀.toFinset.card = n := by
    rw [List.toFinset_card_of_nodup (isCBC_nodup hCBC), isCBC_length hCBC]
  have hreal : RealizesDivisorGraph n mask P.card Q.card T₀.toFinset :=
    realizesDivisorGraph_of_no_conflict hPQ hp_pos hq_pos hbnd hcard hno_conflict
  have hR0_card : (rightVisible P T_z 0).card = P.card := (hcordero.2.1 hT_z hT_z 0 0).2.1
  have hclique_zero : ∃ C : Finset ℕ, IsClique n mask C ∧ C.card = P.card ∧ 0 ∈ C := by
    have hne : (rightVisible P T_z 0).Nonempty := Finset.card_pos.mp (hR0_card ▸ hp_pos)
    obtain ⟨j₀, hj₀⟩ := hne
    have hclq := rightVisible_isClique hn hT_z 0 (-j₀) hR0_card
    refine ⟨_, hclq.1, hclq.2, ?_⟩
    exact Finset.mem_image.mpr ⟨0, Finset.mem_image.mpr ⟨j₀, hj₀, add_neg_cancel j₀⟩, ZMod.val_zero⟩
  have hL0_card : (leftVisible Q T_z 0).card = Q.card := (hcordero.2.1 hT_z hT_z 0 0).2.2
  have hlead_zero : ∃ I : Finset ℕ,
      IsClique n (admissibleLeadMask n mask Q.card) I ∧ I.card = Q.card ∧ 0 ∈ I := by
    have hne : (leftVisible Q T_z 0).Nonempty := Finset.card_pos.mp (hL0_card ▸ hq_pos)
    obtain ⟨i₀, hi₀⟩ := hne
    have hclq := leftVisible_isClique_admissibleLead hCBC h0P h0Q hPQ_tile hJC_part hJC_cross'
      hT_z 0 (-i₀)
    refine ⟨_, hclq.1, hclq.2, ?_⟩
    exact Finset.mem_image.mpr ⟨0, Finset.mem_image.mpr ⟨i₀, hi₀, add_neg_cancel i₀⟩, ZMod.val_zero⟩
  have hpair_clique : ∀ d ∈ properDivisors n, maskHasDivisor n mask d = true →
      ∃ C : Finset ℕ, IsClique n mask C ∧ C.card = P.card ∧ 0 ∈ C ∧ d ∈ C := by
    intro d hd hmd
    obtain ⟨_, S, hS, c, j₁, hj₁, j₂, hj₂, _, hgcd⟩ := maskHasDivisor_tailDiffMask_iff.mp hmd
    have hd_lt : d < n := (mem_properDivisors_iff.mp hd).1
    have hd_dvd : d ∣ n := (mem_properDivisors_iff.mp hd).2.2
    have hgcd_d : Nat.gcd (j₁ - j₂).val n = Nat.gcd (d : ZMod n).val n := by
      rw [hgcd, ZMod.val_natCast_of_lt hd_lt, Nat.gcd_eq_left hd_dvd]
    obtain ⟨u, hu_cop_n, hu_eq⟩ := exists_coprime_mul_zmod_eq hn hgcd_d
    have hu_cop_p : Nat.Coprime u P.card := coprime_of_coprime_mul (hPQ ▸ hu_cop_n)
    let S' := dilateRight u S
    have hS' : FullClosure T₀ P Q S' := FullClosure.dilateR hS hu_cop_p
    let k₁ := (u : ZMod n) * j₁
    let k₂ := (u : ZMod n) * j₂
    have hk₁ : k₁ ∈ rightVisible P S' c := by
      rw [rightVisible_dilateRight]
      exact Finset.mem_image_of_mem _ hj₁
    have hk₂ : k₂ ∈ rightVisible P S' c := by
      rw [rightVisible_dilateRight]
      exact Finset.mem_image_of_mem _ hj₂
    have hk_diff : k₁ - k₂ = (d : ZMod n) := by
      dsimp [k₁, k₂]
      rw [← mul_sub, hu_eq]
    have hRc_card : (rightVisible P S' c).card = P.card := (hcordero.2.1 hS' hT_z c 0).2.1
    have hclq := rightVisible_isClique hn hS' c (-k₂) hRc_card
    refine ⟨_, hclq.1, hclq.2, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_image.mpr ⟨k₂, hk₂, add_neg_cancel k₂⟩, ZMod.val_zero⟩
    · refine Finset.mem_image.mpr ⟨(d : ZMod n), Finset.mem_image.mpr ⟨k₁, hk₁, ?_⟩,
        ZMod.val_natCast_of_lt hd_lt⟩
      rw [← sub_eq_add_neg, hk_diff]
  exact ⟨mask, P.card, Q.card, hreal,
    ⟨hp_pos, hq_pos, hPQ, hmask_lt, htail_closed, hclique_zero, hlead_zero, hpair_clique⟩⟩

private theorem complementMask_involutive {n mask : ℕ}
    (hlt : mask < 2 ^ (properDivisors n).length) :
    complementMask n (complementMask n mask) = mask ∧
      complementMask n mask < 2 ^ (properDivisors n).length := by
  have hall_lt : allClassesMask n < 2 ^ (properDivisors n).length := by
    rw [allClassesMask, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.sub_lt (Nat.pow_pos (by omega)) (by omega)
  have hcomp_lt : complementMask n mask < 2 ^ (properDivisors n).length := by
    rw [complementMask]
    exact Nat.xor_lt_two_pow hall_lt hlt
  have hinv : complementMask n (complementMask n mask) = mask := by
    simp only [complementMask]
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  exact ⟨hinv, hcomp_lt⟩

/-- **Symmetry-Reduced Divisor-Graph Reduction (`mask ≤ complementMask n mask`)**:
    Up to transposing `T₀.toFinset` (`shortCells k` preserved identically), we may assume
    `mask ≤ complementMask n mask` (`mask ≤ allClassesMask n / 2`), and either `(n, mask, p, q)`
    or `(n, complementMask n mask, q, p)` satisfies `SatisfiesOrderGraphPruning`. -/
theorem divisor_graph_reduction_up_to_complement {n : ℕ} {T₀ : List Bayonet.Cell}
    (hCBC : Bayonet.IsCBC n T₀) :
    ∃ mask p q : ℕ, ∃ T : Finset (ℕ × ℕ),
      mask ≤ complementMask n mask ∧
      RealizesDivisorGraph n mask p q T ∧
      (∀ k : ℕ, (shortCells k T).card = (shortCells k T₀.toFinset).card) ∧
      (SatisfiesOrderGraphPruning n mask p q ∨
        SatisfiesOrderGraphPruning n (complementMask n mask) q p) := by
  obtain ⟨mask, p, q, hreal, hprune⟩ := divisor_graph_reduction hCBC
  by_cases hle : mask ≤ complementMask n mask
  · exact ⟨mask, p, q, T₀.toFinset, hle, hreal, fun _ => rfl, Or.inl hprune⟩
  · have hlt_comp : complementMask n mask < mask := Nat.lt_of_not_ge hle
    obtain ⟨hinv, _⟩ := complementMask_involutive hprune.mask_lt
    refine ⟨complementMask n mask, q, p, T₀.toFinset.image Prod.swap, ?_,
      hreal.transpose_complement, fun k => shortCells_image_swap k T₀.toFinset, ?_⟩
    · rw [hinv]
      exact le_of_lt hlt_comp
    · rw [hinv]
      exact Or.inr hprune

end DivisorGraphReduction

#print axioms ShorAndStrongTriangle.divisor_graph_reduction
#print axioms ShorAndStrongTriangle.divisor_graph_reduction_up_to_complement

end ShorAndStrongTriangle
