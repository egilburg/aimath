module

public import CommutativePrefixPowers.BinTrie
public import CommutativePrefixPowers.CodeCriteria

@[expose] public section

set_option autoImplicit false

/-!
# Sections 3–4: The 342-word ternary code `X`, its 331-word comparison `X₀`, and decoding

This module constructs the explicit polynomials `P, H, Q, V, C, R, S` over `Fin 2` (`0 = a`,
`1 = b`) and the ternary codes `X` (342 words, max length 18) and `X₀` (331 words) over
`Fin 3` (`0 = a`, `1 = b`, `2 = z`), verifies all Section 3 norm and overlap identities,
proves unique decipherability of `C`, `X`, and `X₀` via the Section 4 series identities
`R C* P = B* - d` and `S C* P = B* - d - du`, proves that `X` avoids the factor `zdz`
(hence is incomplete), and proves that `X ∪ {zzabzb}` is still a code.
-/

namespace CommutativePrefixPowers

/-! ### 1. Explicit binary polynomials from Section 3 -/

def embed2 : List (Fin 2) → List (Fin 3) :=
  List.map Fin.castSucc

theorem embed2_inj : Function.Injective embed2 :=
  List.map_injective_iff.mpr (Fin.castSucc_injective 2)

theorem embed2_append (u v : List (Fin 2)) :
    embed2 (u ++ v) = embed2 u ++ embed2 v :=
  List.map_append

theorem embed2_no_z (u : List (Fin 2)) : (2 : Fin 3) ∉ embed2 u := by
  intro h
  rcases List.mem_map.mp h with ⟨c, _, hc⟩
  fin_cases c <;> simp at hc

def word_d : List (Fin 2) := [0, 1]
def word_u : List (Fin 2) := [0, 0, 1]
def word_du : List (Fin 2) := [0, 1, 0, 0, 1]

def P_list : List (List (Fin 2)) :=
  [ [], [1, 0], [1, 1], [0, 0, 1], [1, 0, 1],
    [1, 0, 0, 0, 1], [1, 1, 0, 0, 1], [1, 1, 1, 0, 1],
    [1, 0, 1, 0, 0, 1], [1, 0, 1, 1, 0, 1] ]

def H_list : List (List (Fin 2)) :=
  [ [0, 1, 0], [0, 1, 1], [0, 1, 1, 0], [0, 1, 1, 1],
    [1, 0], [1, 1], [1, 1, 0], [1, 1, 1] ]

def P_sparse : List (List (Fin 2) × ℤ) := P_list.map (·, 1)
def D_sparse : List (List (Fin 2) × ℤ) := [([], 1), ([0], -1), ([1], -1)]

def Q_sparse : List (List (Fin 2) × ℤ) :=
  [([], 1), ([0], 1), ([0, 1], 1), ([1], 1), ([0, 1, 0, 0], -1)] ++
    H_list.map fun h => (h ++ [0, 1, 0, 0], 1)

def P_trie : BinTrie ℤ := BinTrie.ofSparse P_sparse
def Q_trie : BinTrie ℤ := BinTrie.ofSparse Q_sparse
def V_trie : BinTrie ℤ := BinTrie.mulSparse D_sparse Q_trie
def PV_trie : BinTrie ℤ := BinTrie.mulSparse P_sparse V_trie
def C_trie : BinTrie ℤ := BinTrie.subZ (BinTrie.singleZ [] 1) PV_trie
def dV_trie : BinTrie ℤ := BinTrie.shiftZ word_d V_trie
def duV_trie : BinTrie ℤ := BinTrie.shiftZ word_du V_trie
def R_trie : BinTrie ℤ := BinTrie.subZ Q_trie dV_trie
def S_trie : BinTrie ℤ := BinTrie.subZ R_trie duV_trie

def P_finset : Finset (List (Fin 2)) := P_list.toFinset
def C_list : List (List (Fin 2)) := C_trie.supportList
def R_list : List (List (Fin 2)) := R_trie.supportList
def S_list : List (List (Fin 2)) := S_trie.supportList
def C_finset : Finset (List (Fin 2)) := C_list.toFinset
def R_finset : Finset (List (Fin 2)) := R_list.toFinset
def S_finset : Finset (List (Fin 2)) := S_list.toFinset

/-! ### 2. Section 3 kernel-verified finite checks -/

theorem sec3_norms :
    BinTrie.dotZ Q_trie Q_trie = 13 ∧
    BinTrie.dotZ V_trie V_trie = 21 ∧
    BinTrie.dotZ Q_trie dV_trie = 6 ∧
    BinTrie.dotZ Q_trie duV_trie = -1 ∧
    BinTrie.dotZ dV_trie duV_trie = -6 ∧
    BinTrie.dotZ PV_trie PV_trie = 112 ∧
    BinTrie.dotZ C_trie C_trie = 111 ∧
    BinTrie.dotZ R_trie R_trie = 22 ∧
    BinTrie.dotZ S_trie S_trie = 33 := by
  decide

theorem sec3_overlap_table :
    BinTrie.dotZ V_trie (BinTrie.shiftZ [0, 0, 1] V_trie) = -6 ∧
    BinTrie.dotZ V_trie (BinTrie.shiftZ [1, 0, 1] V_trie) = -6 ∧
    BinTrie.dotZ V_trie (BinTrie.shiftZ [1] V_trie) = 1 ∧
    BinTrie.dotZ V_trie (BinTrie.shiftZ [1, 0] V_trie) = -4 ∧
    BinTrie.dotZ V_trie (BinTrie.shiftZ [1, 1] V_trie) = -4 ∧
    BinTrie.dotZ V_trie (BinTrie.shiftZ [1, 0, 0, 1] V_trie) = -1 ∧
    BinTrie.dotZ V_trie (BinTrie.shiftZ [1, 1, 0, 1] V_trie) = -1 ∧
    BinTrie.dotZ V_trie (BinTrie.shiftZ [1, 0, 1, 0, 0, 1] V_trie) = 1 ∧
    BinTrie.dotZ V_trie (BinTrie.shiftZ [1, 0, 1, 1, 0, 1] V_trie) = 1 ∧
    BinTrie.dotZ V_trie (BinTrie.shiftZ [1, 0, 0, 0, 1] V_trie) = 0 ∧
    BinTrie.dotZ V_trie (BinTrie.shiftZ [1, 1, 0, 0, 1] V_trie) = 0 ∧
    BinTrie.dotZ V_trie (BinTrie.shiftZ [1, 1, 1, 0, 1] V_trie) = 0 := by
  decide

theorem P_list_nodup : P_list.Nodup := by decide
theorem P_card : P_finset.card = 10 := by decide
theorem C_card : C_finset.card = 111 := by
  rw [C_finset, C_list, List.toFinset_card_of_nodup (BinTrie.nodup_supportList _),
    BinTrie.length_supportList]
  decide
theorem R_card : R_finset.card = 22 := by
  rw [R_finset, R_list, List.toFinset_card_of_nodup (BinTrie.nodup_supportList _),
    BinTrie.length_supportList]
  decide
theorem S_card : S_finset.card = 33 := by
  rw [S_finset, S_list, List.toFinset_card_of_nodup (BinTrie.nodup_supportList _),
    BinTrie.length_supportList]
  decide

theorem C_bit : BinTrie.allZ (fun k => decide (k = 0 ∨ k = 1)) C_trie = true := by decide
theorem R_bit : BinTrie.allZ (fun k => decide (k = 0 ∨ k = 1)) R_trie = true := by decide
theorem S_bit : BinTrie.allZ (fun k => decide (k = 0 ∨ k = 1)) S_trie = true := by decide
theorem P_bit : BinTrie.allZ (fun k => decide (k = 0 ∨ k = 1)) P_trie = true := by decide

theorem C_nil_zero : C_trie.getZ [] = 0 := by decide
theorem R_nil_one : R_trie.getZ [] = 1 := by decide
theorem S_nil_one : S_trie.getZ [] = 1 := by decide
theorem P_nil_one : P_trie.getZ [] = 1 := by decide

theorem C_len_le : ∀ w ∈ C_finset, w.length ≤ 15 := by
  have h : C_list.all (fun w => decide (w.length ≤ 15)) = true := by decide
  intro w hw
  have hmem : w ∈ C_list := List.mem_toFinset.mp hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hmem)

theorem P_len_le : ∀ w ∈ P_finset, w.length ≤ 6 := by
  have h : P_list.all (fun w => decide (w.length ≤ 6)) = true := by decide
  intro w hw
  have hmem : w ∈ P_list := List.mem_toFinset.mp hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hmem)

theorem R_len_le : ∀ w ∈ R_finset, w.length ≤ 11 := by
  have h : R_list.all (fun w => decide (w.length ≤ 11)) = true := by decide
  intro w hw
  have hmem : w ∈ R_list := List.mem_toFinset.mp hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hmem)

theorem S_len_le : ∀ w ∈ S_finset, w.length ≤ 14 := by
  have h : S_list.all (fun w => decide (w.length ≤ 14)) = true := by decide
  intro w hw
  have hmem : w ∈ S_list := List.mem_toFinset.mp hw
  exact of_decide_eq_true (List.all_eq_true.mp h w hmem)

theorem P_has_len_6 : [1, 0, 1, 0, 0, 1] ∈ P_finset := by decide
theorem R_has_len_11 : ∃ w ∈ R_finset, w.length = 11 := by
  have h : R_list.any (fun w => decide (w.length = 11)) = true := by decide
  rcases List.any_eq_true.mp h with ⟨w, hw, hlen⟩
  exact ⟨w, List.mem_toFinset.mpr hw, of_decide_eq_true hlen⟩

theorem C_getZ_eq_wsInd : C_trie.getZ = wsInd C_finset := by
  funext w
  unfold wsInd C_finset C_list
  have hbit := of_decide_eq_true (BinTrie.allZ_spec (p := fun k => decide (k = 0 ∨ k = 1)) rfl C_bit w)
  simp only [List.mem_toFinset, BinTrie.mem_supportList_iff]
  rcases hbit with h0 | h1
  · simp [h0]
  · simp [h1]

theorem R_getZ_eq_wsInd : R_trie.getZ = wsInd R_finset := by
  funext w
  unfold wsInd R_finset R_list
  have hbit := of_decide_eq_true (BinTrie.allZ_spec (p := fun k => decide (k = 0 ∨ k = 1)) rfl R_bit w)
  simp only [List.mem_toFinset, BinTrie.mem_supportList_iff]
  rcases hbit with h0 | h1
  · simp [h0]
  · simp [h1]

theorem S_getZ_eq_wsInd : S_trie.getZ = wsInd S_finset := by
  funext w
  unfold wsInd S_finset S_list
  have hbit := of_decide_eq_true (BinTrie.allZ_spec (p := fun k => decide (k = 0 ∨ k = 1)) rfl S_bit w)
  simp only [List.mem_toFinset, BinTrie.mem_supportList_iff]
  rcases hbit with h0 | h1
  · simp [h0]
  · simp [h1]

theorem P_getZ_eq_wsInd : P_trie.getZ = wsInd P_finset := by
  funext w
  unfold wsInd P_finset
  simp only [List.mem_toFinset]
  have hgen : ∀ (l : List (List (Fin 2))), l.Nodup →
      (l.map fun x => if x = w then (1 : ℤ) else 0).sum = if w ∈ l then 1 else 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨hat, ht⟩
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      by_cases haw : a = w
      · subst haw
        have h0 : (t.map fun x => if x = a then (1 : ℤ) else 0).sum = 0 := by
          rw [ih ht]; simp [hat]
        simp [h0]
      · have hwa : w ≠ a := Ne.symm haw
        simp [haw, hwa, ih ht]
  rw [P_trie, BinTrie.getZ_ofSparse, P_sparse, List.map_map]
  exact hgen P_list P_list_nodup

theorem C_nonempty : ∀ w ∈ C_finset, w ≠ [] := by
  intro w hw h0
  subst h0
  have h1 : wsInd C_finset [] = 1 := by simp [wsInd, hw]
  rw [← C_getZ_eq_wsInd, C_nil_zero] at h1
  omega

theorem nil_mem_R : [] ∈ R_finset := by
  have h : wsInd R_finset [] = 1 := by rw [← R_getZ_eq_wsInd]; exact R_nil_one
  unfold wsInd at h
  split_ifs at h with hm
  · exact hm
  · omega

theorem nil_mem_S : [] ∈ S_finset := by
  have h : wsInd S_finset [] = 1 := by rw [← S_getZ_eq_wsInd]; exact S_nil_one
  unfold wsInd at h
  split_ifs at h with hm
  · exact hm
  · omega

theorem nil_mem_P : [] ∈ P_finset := by decide

/-! ### 3. Bridging `BinTrie.mulSparse` with `wsMul` -/

theorem wsMul_of_mulSparse (l : List (List (Fin 2) × ℤ)) (t : BinTrie ℤ)
    (F : WordSeries (Fin 2)) (hF : ∀ u, F u = (BinTrie.ofSparse l).getZ u) :
    wsMul F t.getZ = (BinTrie.mulSparse l t).getZ := by
  funext w
  rw [BinTrie.getZ_mulSparse]
  unfold wsMul
  have hstep : ∀ (ms : List (List (Fin 2) × ℤ)),
      (∑ i : Fin (w.length + 1),
        (ms.map fun p => if p.1 = w.take i then p.2 else 0).sum * t.getZ (w.drop i)) =
      (ms.map fun p => if p.1 <+: w then p.2 * t.getZ (w.drop p.1.length) else 0).sum := by
    intro ms
    induction ms with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
      congr 1
      by_cases hpref : p.1 <+: w
      · simp only [hpref, ite_true]
        have hle : p.1.length ≤ w.length := hpref.length_le
        let idx : Fin (w.length + 1) := ⟨p.1.length, by omega⟩
        rw [Finset.sum_eq_single idx]
        · have htake : w.take idx = p.1 := by
            obtain ⟨s, rfl⟩ := hpref; exact List.take_left
          simp [htake, idx]
        · intro i _ hi
          have hne : p.1 ≠ w.take i := by
            intro heq
            have hlen := congrArg List.length heq
            have hi_le : i.1 ≤ w.length := Nat.le_of_lt_succ i.2
            rw [List.length_take, Nat.min_eq_left hi_le] at hlen
            exact hi (Fin.ext hlen.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hpref, ite_false]
        apply Finset.sum_eq_zero
        intro i _
        have hne : p.1 ≠ w.take i := fun heq => hpref (heq ▸ List.take_prefix _ _)
        simp [hne]
  have hrewrite : (∑ i : Fin (w.length + 1), F (w.take i) * t.getZ (w.drop i)) =
      ∑ i : Fin (w.length + 1),
        (l.map fun p => if p.1 = w.take i then p.2 else 0).sum * t.getZ (w.drop i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hF (w.take i), BinTrie.getZ_ofSparse]
  rw [hrewrite, hstep l]

theorem binD_eq_ofSparse : ∀ u, binD u = (BinTrie.ofSparse D_sparse).getZ u := by
  intro u
  rw [BinTrie.getZ_ofSparse]
  unfold binD D_sparse
  cases u with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => fin_cases a <;> simp
    | cons b t' => simp

theorem V_eq_wsMul : V_trie.getZ = wsMul binD Q_trie.getZ :=
  (wsMul_of_mulSparse D_sparse Q_trie binD binD_eq_ofSparse).symm

theorem PV_eq_wsMul : PV_trie.getZ = wsMul (wsInd P_finset) V_trie.getZ := by
  rw [← P_getZ_eq_wsInd]
  exact (wsMul_of_mulSparse P_sparse V_trie P_trie.getZ (fun _ => rfl)).symm

theorem one_sub_C_eq_PDQ :
    wsSub wsOne (wsInd C_finset) = wsMul (wsInd P_finset) (wsMul binD Q_trie.getZ) := by
  rw [← V_eq_wsMul, ← PV_eq_wsMul, ← C_getZ_eq_wsInd]
  funext w
  unfold wsSub wsOne C_trie
  rw [BinTrie.getZ_subZ, BinTrie.getZ_singleZ]
  by_cases hw : w = [] <;> simp [hw]

theorem dV_eq_wsMul : dV_trie.getZ = wsMul (wsInd {word_d}) V_trie.getZ := by
  have h1 : wsInd ({word_d} : Finset (List (Fin 2))) = (BinTrie.ofSparse [(word_d, 1)]).getZ := by
    funext u
    rw [BinTrie.getZ_ofSparse]
    unfold wsInd
    by_cases h : word_d = u
    · subst h; simp
    · simp [h, Ne.symm h]
  have h2 := wsMul_of_mulSparse [(word_d, 1)] V_trie (wsInd {word_d}) (fun u => congrFun h1 u)
  rw [h2]
  funext w
  rw [BinTrie.getZ_mulSparse, dV_trie, BinTrie.getZ_shiftZ]
  simp

theorem duV_eq_wsMul : duV_trie.getZ = wsMul (wsInd {word_du}) V_trie.getZ := by
  have h1 : wsInd ({word_du} : Finset (List (Fin 2))) = (BinTrie.ofSparse [(word_du, 1)]).getZ := by
    funext u
    rw [BinTrie.getZ_ofSparse]
    unfold wsInd
    by_cases h : word_du = u
    · subst h; simp
    · simp [h, Ne.symm h]
  have h2 := wsMul_of_mulSparse [(word_du, 1)] V_trie (wsInd {word_du}) (fun u => congrFun h1 u)
  rw [h2]
  funext w
  rw [BinTrie.getZ_mulSparse, duV_trie, BinTrie.getZ_shiftZ]
  simp

/-! ### 4. Section 4 series identities and unique decipherability -/

def C_starSeries : WordSeries (Fin 2) :=
  fun w => (starCount C_finset C_nonempty w : ℤ)

theorem sec4_QCstarP :
    wsMul V_trie.getZ (wsMul C_starSeries (wsInd P_finset)) = wsOne ∧
    wsMul Q_trie.getZ (wsMul C_starSeries (wsInd P_finset)) = binAll := by
  rw [V_eq_wsMul]
  exact binary_factorization_identities C_finset C_nonempty (wsInd P_finset) Q_trie.getZ
    (by simp [wsInd, nil_mem_P]) one_sub_C_eq_PDQ

theorem sec4_RCstarP :
    wsMul (wsInd R_finset) (wsMul C_starSeries (wsInd P_finset)) =
      wsSub binAll (wsInd {word_d}) := by
  rw [← R_getZ_eq_wsInd]
  have hR : R_trie.getZ = wsSub Q_trie.getZ dV_trie.getZ := by
    funext w; exact BinTrie.getZ_subZ Q_trie dV_trie w
  rw [hR, wsSub_mul, sec4_QCstarP.2, dV_eq_wsMul, wsMul_assoc, sec4_QCstarP.1, wsMul_one]

theorem sec4_SCstarP :
    wsMul (wsInd S_finset) (wsMul C_starSeries (wsInd P_finset)) =
      wsSub (wsSub binAll (wsInd {word_d})) (wsInd {word_du}) := by
  rw [← S_getZ_eq_wsInd]
  have hS : S_trie.getZ = wsSub (wsInd R_finset) duV_trie.getZ := by
    funext w; rw [← R_getZ_eq_wsInd]; exact BinTrie.getZ_subZ R_trie duV_trie w
  rw [hS, wsSub_mul, sec4_RCstarP, duV_eq_wsMul, wsMul_assoc, sec4_QCstarP.1, wsMul_one]

private theorem wsMul_le_of_le {A₁ A₂ B₁ B₂ : WordSeries (Fin 2)}
    (hA0 : ∀ w, 0 ≤ A₁ w) (hA : ∀ w, A₁ w ≤ A₂ w)
    (hB0 : ∀ w, 0 ≤ B₂ w) (hB : ∀ w, B₁ w ≤ B₂ w) (w : List (Fin 2)) :
    wsMul A₁ B₁ w ≤ wsMul A₂ B₂ w := by
  unfold wsMul
  apply Finset.sum_le_sum
  intro i _
  have h1 : A₁ (w.take i) * B₁ (w.drop i) ≤ A₁ (w.take i) * B₂ (w.drop i) :=
    mul_le_mul_of_nonneg_left (hB _) (hA0 _)
  have h2 : A₁ (w.take i) * B₂ (w.drop i) ≤ A₂ (w.take i) * B₂ (w.drop i) :=
    mul_le_mul_of_nonneg_right (hA _) (hB0 _)
  exact le_trans h1 h2

private theorem wsInd_nonneg {α : Type*} [DecidableEq α] (A : Finset (List α)) (w : List α) :
    0 ≤ wsInd A w := by
  unfold wsInd; split_ifs <;> omega

private theorem C_starSeries_nonneg (w : List (Fin 2)) : 0 ≤ C_starSeries w :=
  Nat.cast_nonneg _

theorem sec4_RCstarP_le_one (w : List (Fin 2)) :
    wsMul (wsInd R_finset) (wsMul C_starSeries (wsInd P_finset)) w ≤ 1 := by
  rw [sec4_RCstarP]
  unfold wsSub binAll wsInd
  split_ifs <;> omega

theorem sec4_SCstarP_le_one (w : List (Fin 2)) :
    wsMul (wsInd S_finset) (wsMul C_starSeries (wsInd P_finset)) w ≤ 1 := by
  rw [sec4_SCstarP]
  unfold wsSub binAll wsInd
  split_ifs <;> omega

theorem sec4_CstarP_le_one (w : List (Fin 2)) :
    wsMul (wsInd ({[]} : Finset (List (Fin 2)))) (wsMul C_starSeries (wsInd P_finset)) w ≤ 1 := by
  have hle : wsMul (wsInd ({[]} : Finset (List (Fin 2)))) (wsMul C_starSeries (wsInd P_finset)) w ≤
      wsMul (wsInd R_finset) (wsMul C_starSeries (wsInd P_finset)) w := by
    apply wsMul_le_of_le (wsInd_nonneg _) _ _ (fun _ => le_rfl)
    · intro u; unfold wsInd
      by_cases h : u = []
      · subst h; simp [nil_mem_R]
      · simp only [Finset.mem_singleton, h, ite_false]; split_ifs <;> omega
    · intro u; exact Finset.sum_nonneg fun _ _ => mul_nonneg (C_starSeries_nonneg _) (wsInd_nonneg _ _)
  exact le_trans hle (sec4_RCstarP_le_one w)

theorem sec4_RCstar_le_one (w : List (Fin 2)) :
    wsMul (wsInd R_finset) (wsMul C_starSeries (wsInd ({[]} : Finset (List (Fin 2))))) w ≤ 1 := by
  have hle : wsMul (wsInd R_finset) (wsMul C_starSeries (wsInd ({[]} : Finset (List (Fin 2))))) w ≤
      wsMul (wsInd R_finset) (wsMul C_starSeries (wsInd P_finset)) w := by
    apply wsMul_le_of_le (wsInd_nonneg _) (fun _ => le_rfl)
    · intro u; exact Finset.sum_nonneg fun _ _ => mul_nonneg (C_starSeries_nonneg _) (wsInd_nonneg _ _)
    · intro u
      apply wsMul_le_of_le C_starSeries_nonneg (fun _ => le_rfl) (wsInd_nonneg _)
      intro v; unfold wsInd
      by_cases h : v = []
      · subst h; simp [nil_mem_P]
      · simp only [Finset.mem_singleton, h, ite_false]; split_ifs <;> omega
  exact le_trans hle (sec4_RCstarP_le_one w)

theorem sec4_SCstar_le_one (w : List (Fin 2)) :
    wsMul (wsInd S_finset) (wsMul C_starSeries (wsInd ({[]} : Finset (List (Fin 2))))) w ≤ 1 := by
  have hle : wsMul (wsInd S_finset) (wsMul C_starSeries (wsInd ({[]} : Finset (List (Fin 2))))) w ≤
      wsMul (wsInd S_finset) (wsMul C_starSeries (wsInd P_finset)) w := by
    apply wsMul_le_of_le (wsInd_nonneg _) (fun _ => le_rfl)
    · intro u; exact Finset.sum_nonneg fun _ _ => mul_nonneg (C_starSeries_nonneg _) (wsInd_nonneg _ _)
    · intro u
      apply wsMul_le_of_le C_starSeries_nonneg (fun _ => le_rfl) (wsInd_nonneg _)
      intro v; unfold wsInd
      by_cases h : v = []
      · subst h; simp [nil_mem_P]
      · simp only [Finset.mem_singleton, h, ite_false]; split_ifs <;> omega
  exact le_trans hle (sec4_SCstarP_le_one w)

theorem C_isCode : IsCode (C_finset : Set (List (Fin 2))) := by
  apply isCode_of_starCount_le_one C_finset C_nonempty
  intro w
  have h1 : (starCount C_finset C_nonempty w : ℤ) ≤
      wsMul (wsInd ({[]} : Finset (List (Fin 2)))) (wsMul C_starSeries (wsInd P_finset)) w := by
    have hwsOne : wsInd ({[]} : Finset (List (Fin 2))) = wsOne := by
      funext u; simp [wsInd, wsOne]
    rw [hwsOne, wsOne_mul]
    have hle : wsMul C_starSeries wsOne w ≤ wsMul C_starSeries (wsInd P_finset) w := by
      apply wsMul_le_of_le C_starSeries_nonneg (fun _ => le_rfl) (wsInd_nonneg _)
      intro v; unfold wsOne wsInd
      by_cases h : v = []
      · subst h; simp [nil_mem_P]
      · simp only [h, ite_false]; split_ifs <;> omega
    rw [wsMul_one] at hle
    exact hle
  have h2 := sec4_CstarP_le_one w
  omega

/-! ### 5. Marker-splitting construction for `X` and `X₀` -/

def buildMarkedCode (rightSet : List (Fin 2) → Finset (List (Fin 2))) : Finset (List (Fin 3)) :=
  C_finset.image embed2 ∪
    P_finset.biUnion fun p => (rightSet p).image fun q => embed2 p ++ [2] ++ embed2 q

def X_rightSet (p : List (Fin 2)) : Finset (List (Fin 2)) :=
  if p = [] then S_finset else R_finset

def X0_rightSet (_p : List (Fin 2)) : Finset (List (Fin 2)) :=
  R_finset

/-- The 342-word ternary code `X` of Theorem 1. -/
def X_finset : Finset (List (Fin 3)) := buildMarkedCode X_rightSet

/-- The 331-word comparison ternary code `X₀` of Section 6. -/
def X0_finset : Finset (List (Fin 3)) := buildMarkedCode X0_rightSet

private theorem mem_buildMarkedCode_cases (rightSet : List (Fin 2) → Finset (List (Fin 2)))
    {w : List (Fin 3)} (hw : w ∈ buildMarkedCode rightSet) :
    ((2 : Fin 3) ∉ w ∧ ∃ c ∈ C_finset, w = embed2 c) ∨
    (∃ p ∈ P_finset, ∃ q ∈ rightSet p, w = embed2 p ++ [2] ++ embed2 q) := by
  unfold buildMarkedCode at hw
  rcases Finset.mem_union.mp hw with hwC | hwY
  · rcases Finset.mem_image.mp hwC with ⟨c, hc, rfl⟩
    exact Or.inl ⟨embed2_no_z c, c, hc, rfl⟩
  · rcases Finset.mem_biUnion.mp hwY with ⟨p, hp, hwq⟩
    rcases Finset.mem_image.mp hwq with ⟨q, hq, rfl⟩
    exact Or.inr ⟨p, hp, q, hq, rfl⟩

private theorem embed2_split_at_z {a₁ a₂ : List (Fin 2)} {s₁ s₂ : List (Fin 3)}
    (heq : embed2 a₁ ++ [2] ++ s₁ = embed2 a₂ ++ [2] ++ s₂) :
    a₁ = a₂ ∧ s₁ = s₂ := by
  have hprefix : ∀ (u v : List (Fin 2)) (t₁ t₂ : List (Fin 3)),
      embed2 u ++ 2 :: t₁ = embed2 v ++ 2 :: t₂ → u = v ∧ t₁ = t₂ := by
    intro u
    induction u with
    | nil =>
      intro v t₁ t₂ h
      cases v with
      | nil => simpa [embed2] using h
      | cons c cs =>
        simp only [embed2, List.map_nil, List.nil_append, List.map_cons, List.cons_append,
          List.cons.injEq] at h
        exfalso; fin_cases c <;> simp at h
    | cons a us ih =>
      intro v t₁ t₂ h
      cases v with
      | nil =>
        simp only [embed2, List.map_nil, List.nil_append, List.map_cons, List.cons_append,
          List.cons.injEq] at h
        exfalso; fin_cases a <;> simp at h
      | cons b vs =>
        simp only [embed2, List.map_cons, List.cons_append, List.cons.injEq] at h
        have hab : a = b := Fin.castSucc_injective 2 h.1
        subst hab
        obtain ⟨huv, ht⟩ := ih vs t₁ t₂ h.2
        exact ⟨congrArg (List.cons a) huv, ht⟩
  have heq' : embed2 a₁ ++ 2 :: s₁ = embed2 a₂ ++ 2 :: s₂ := by
    simpa [List.append_assoc] using heq
  exact hprefix a₁ a₂ s₁ s₂ heq'

private theorem exists_embed2_of_no_z : ∀ (a : List (Fin 3)), (2 : Fin 3) ∉ a →
    ∃ a' : List (Fin 2), a = embed2 a'
  | [], _ => ⟨[], rfl⟩
  | x :: xs, ha => by
    have hx : x ≠ 2 := fun h => ha (by simp [h])
    have hxs : (2 : Fin 3) ∉ xs := fun h => ha (by simp [h])
    obtain ⟨xs', rfl⟩ := exists_embed2_of_no_z xs hxs
    have hx' : ∃ c : Fin 2, Fin.castSucc c = x := by
      fin_cases x
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact absurd rfl hx
    obtain ⟨c, rfl⟩ := hx'
    exact ⟨c :: xs', rfl⟩

private theorem split_first_z : ∀ (pre : List (Fin 3)), (2 : Fin 3) ∈ pre →
    ∃ (a' : List (Fin 2)) (b : List (Fin 3)), pre = embed2 a' ++ [2] ++ b
  | [], h => by simp at h
  | x :: xs, h => by
    by_cases hx : x = 2
    · subst hx; exact ⟨[], xs, rfl⟩
    · have hxs : (2 : Fin 3) ∈ xs := by
        rcases List.mem_cons.mp h with rfl | h'
        · exact absurd rfl hx
        · exact h'
      obtain ⟨a', b, rfl⟩ := split_first_z xs hxs
      have hx' : ∃ c : Fin 2, Fin.castSucc c = x := by
        fin_cases x
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact absurd rfl hx
      obtain ⟨c, rfl⟩ := hx'
      exact ⟨c :: a', b, rfl⟩

private theorem flatten_embed2_eq {l : List (List (Fin 2))} :
    (l.map embed2).flatten = embed2 l.flatten := by
  induction l with
  | nil => simp [embed2]
  | cons u t ih => simp [embed2_append, ih]

private theorem split_first_marked {rightSet : List (Fin 2) → Finset (List (Fin 2))}
    {l : List (List (Fin 3))} (hl : ∀ w ∈ l, w ∈ buildMarkedCode rightSet) :
    (∃ m : List (List (Fin 2)), (∀ c ∈ m, c ∈ C_finset) ∧ l = m.map embed2) ∨
    (∃ (m : List (List (Fin 2))) (p q : List (Fin 2)) (rest : List (List (Fin 3))),
      (∀ c ∈ m, c ∈ C_finset) ∧ p ∈ P_finset ∧ q ∈ rightSet p ∧
      (∀ w ∈ rest, w ∈ buildMarkedCode rightSet) ∧
      l = m.map embed2 ++ (embed2 p ++ [2] ++ embed2 q) :: rest) := by
  induction l with
  | nil => left; exact ⟨[], by simp, rfl⟩
  | cons w t ih =>
    have hw := hl w (by simp)
    have ht : ∀ x ∈ t, x ∈ buildMarkedCode rightSet := fun x hx => hl x (by simp [hx])
    rcases mem_buildMarkedCode_cases rightSet hw with ⟨_, c, hc, rfl⟩ | ⟨p, hp, q, hq, rfl⟩
    · rcases ih ht with ⟨m, hm, rfl⟩ | ⟨m, p, q, rest, hm, hp, hq, hrest, rfl⟩
      · left
        refine ⟨c :: m, ?_, rfl⟩
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact hc
        · exact hm x hx
      · right
        refine ⟨c :: m, p, q, rest, ?_, hp, hq, hrest, rfl⟩
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact hc
        · exact hm x hx
    · right
      exact ⟨[], p, q, t, by simp, hp, hq, ht, rfl⟩

/-- General unique decipherability theorem for any choice `rightSet p ∈ {R, S}` (covers both
`X` and `X₀`). -/
theorem isCode_buildMarkedCode (rightSet : List (Fin 2) → Finset (List (Fin 2)))
    (hRS : ∀ p ∈ P_finset, rightSet p = R_finset ∨ rightSet p = S_finset) :
    IsCode (buildMarkedCode rightSet : Set (List (Fin 3))) := by
  have hne : ∀ w ∈ (buildMarkedCode rightSet : Set (List (Fin 3))), w ≠ [] := by
    intro w hw
    rcases mem_buildMarkedCode_cases rightSet hw with ⟨_, c, hc, rfl⟩ | ⟨p, _, q, _, rfl⟩
    · intro h0; exact C_nonempty c hc (List.map_eq_nil_iff.mp h0)
    · simp
  have htail_uniq : ∀ (n : ℕ) (p : List (Fin 2)), p ∈ P_finset →
      ∀ (q₁ q₂ : List (Fin 2)) (rest₁ rest₂ : List (List (Fin 3))),
        rest₁.length = n →
        q₁ ∈ rightSet p → q₂ ∈ rightSet p →
        (∀ w ∈ rest₁, w ∈ buildMarkedCode rightSet) →
        (∀ w ∈ rest₂, w ∈ buildMarkedCode rightSet) →
        embed2 q₁ ++ rest₁.flatten = embed2 q₂ ++ rest₂.flatten →
        q₁ = q₂ ∧ rest₁ = rest₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p hp q₁ q₂ rest₁ rest₂ hlen hq₁ hq₂ hr₁ hr₂ hflat
      have hRS_p := hRS p hp
      rcases split_first_marked hr₁ with ⟨m₁, hm₁, rfl⟩ | ⟨m₁, p₁, q₁', t₁, hm₁, hp₁, hq₁', ht₁, rfl⟩
      · rcases split_first_marked hr₂ with ⟨m₂, hm₂, rfl⟩ | ⟨m₂, p₂, q₂', t₂, _, _, _, _, rfl⟩
        · rw [flatten_embed2_eq, flatten_embed2_eq, ← embed2_append, ← embed2_append] at hflat
          have hbin : q₁ ++ m₁.flatten ++ [] = q₂ ++ m₂.flatten ++ [] := by
            simpa using embed2_inj hflat
          have hle_RS : ∀ w,
              wsMul (wsInd (rightSet p))
                (wsMul C_starSeries (wsInd ({[]} : Finset (List (Fin 2))))) w ≤ 1 := by
            rcases hRS_p with hR | hS
            · rw [hR]; exact sec4_RCstar_le_one
            · rw [hS]; exact sec4_SCstar_le_one
          obtain ⟨hq_eq, hm_eq, _⟩ := unique_split_of_mul_starCount_le_one
            (rightSet p) C_finset {[]} C_nonempty C_isCode hle_RS
            hq₁ hq₂ (Finset.mem_singleton_self []) (Finset.mem_singleton_self []) hm₁ hm₂ hbin
          exact ⟨hq_eq, by rw [hm_eq]⟩
        · exfalso
          have hnoz : (2 : Fin 3) ∉ embed2 q₁ ++ (m₁.map embed2).flatten := by
            rw [flatten_embed2_eq, ← embed2_append]; exact embed2_no_z _
          rw [hflat] at hnoz
          exact hnoz (by simp)
      · rcases split_first_marked hr₂ with ⟨m₂, _, rfl⟩ | ⟨m₂, p₂, q₂', t₂, hm₂, hp₂, hq₂', ht₂, rfl⟩
        · exfalso
          have hnoz : (2 : Fin 3) ∉ embed2 q₂ ++ (m₂.map embed2).flatten := by
            rw [flatten_embed2_eq, ← embed2_append]; exact embed2_no_z _
          rw [← hflat] at hnoz
          exact hnoz (by simp)
        · simp only [List.flatten_append, List.flatten_cons, flatten_embed2_eq] at hflat
          have hflat' : embed2 (q₁ ++ m₁.flatten ++ p₁) ++ [2] ++ (embed2 q₁' ++ t₁.flatten) =
              embed2 (q₂ ++ m₂.flatten ++ p₂) ++ [2] ++ (embed2 q₂' ++ t₂.flatten) := by
            simpa [embed2_append, List.append_assoc] using hflat
          obtain ⟨hbin, hrem⟩ := embed2_split_at_z hflat'
          have hle_RSP : ∀ w,
              wsMul (wsInd (rightSet p)) (wsMul C_starSeries (wsInd P_finset)) w ≤ 1 := by
            rcases hRS_p with hR | hS
            · rw [hR]; exact sec4_RCstarP_le_one
            · rw [hS]; exact sec4_SCstarP_le_one
          obtain ⟨hq_eq, hm_eq, hp_eq⟩ := unique_split_of_mul_starCount_le_one
            (rightSet p) C_finset P_finset C_nonempty C_isCode hle_RSP
            hq₁ hq₂ hp₁ hp₂ hm₁ hm₂ hbin
          subst hq_eq; subst hm_eq; subst hp_eq
          have ht₁_lt : t₁.length < n := by
            rw [← hlen, List.length_append, List.length_cons]; omega
          obtain ⟨hq'_eq, ht_eq⟩ := ih t₁.length ht₁_lt p₁ hp₁ q₁' q₂' t₁ t₂ rfl hq₁' hq₂' ht₁ ht₂ hrem
          subst hq'_eq; subst ht_eq
          exact ⟨rfl, rfl⟩
  refine ⟨hne, ?_⟩
  intro l₁ l₂ hl₁ hl₂ hflat
  rcases split_first_marked hl₁ with ⟨m₁, hm₁, rfl⟩ | ⟨m₁, p₁, q₁, t₁, hm₁, hp₁, hq₁, ht₁, rfl⟩
  · rcases split_first_marked hl₂ with ⟨m₂, hm₂, rfl⟩ | ⟨m₂, p₂, q₂, t₂, _, _, _, _, rfl⟩
    · rw [flatten_embed2_eq, flatten_embed2_eq] at hflat
      have hm_eq : m₁ = m₂ := C_isCode.2 m₁ m₂ hm₁ hm₂ (embed2_inj hflat)
      rw [hm_eq]
    · exfalso
      have hnoz : (2 : Fin 3) ∉ (m₁.map embed2).flatten := by
        rw [flatten_embed2_eq]; exact embed2_no_z _
      rw [hflat] at hnoz
      exact hnoz (by simp)
  · rcases split_first_marked hl₂ with ⟨m₂, _, rfl⟩ | ⟨m₂, p₂, q₂, t₂, hm₂, hp₂, hq₂, ht₂, rfl⟩
    · exfalso
      have hnoz : (2 : Fin 3) ∉ (m₂.map embed2).flatten := by
        rw [flatten_embed2_eq]; exact embed2_no_z _
      rw [← hflat] at hnoz
      exact hnoz (by simp)
    · simp only [List.flatten_append, List.flatten_cons, flatten_embed2_eq] at hflat
      have hflat' : embed2 ([] ++ m₁.flatten ++ p₁) ++ [2] ++ (embed2 q₁ ++ t₁.flatten) =
          embed2 ([] ++ m₂.flatten ++ p₂) ++ [2] ++ (embed2 q₂ ++ t₂.flatten) := by
        simpa [embed2_append, List.append_assoc] using hflat
      obtain ⟨hbin, hrem⟩ := embed2_split_at_z hflat'
      obtain ⟨_, hm_eq, hp_eq⟩ := unique_split_of_mul_starCount_le_one
        {[]} C_finset P_finset C_nonempty C_isCode sec4_CstarP_le_one
        (Finset.mem_singleton_self []) (Finset.mem_singleton_self []) hp₁ hp₂ hm₁ hm₂ hbin
      subst hm_eq; subst hp_eq
      obtain ⟨hq_eq, ht_eq⟩ := htail_uniq t₁.length p₁ hp₁ q₁ q₂ t₁ t₂ rfl hq₁ hq₂ ht₁ ht₂ hrem
      subst hq_eq; subst ht_eq
      rfl

theorem X_isCode : IsCode (X_finset : Set (List (Fin 3))) := by
  apply isCode_buildMarkedCode X_rightSet
  intro p _
  unfold X_rightSet
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem X0_isCode : IsCode (X0_finset : Set (List (Fin 3))) :=
  isCode_buildMarkedCode X0_rightSet (fun _ _ => Or.inl rfl)

/-! ### 6. Cardinalities, maximum lengths, incompleteness, and `zzabzb` extension -/

theorem buildMarkedCode_card (rightSet : List (Fin 2) → Finset (List (Fin 2))) :
    (buildMarkedCode rightSet).card = C_finset.card + ∑ p ∈ P_finset, (rightSet p).card := by
  unfold buildMarkedCode
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ embed2_inj, Finset.card_biUnion]
  · congr 1
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.card_image_of_injective]
    intro q₁ q₂ h
    exact embed2_inj (embed2_split_at_z h).2
  · intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases Finset.mem_image.mp hw₁ with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨q₂, _, h⟩
    exact hne (embed2_split_at_z h.symm).1
  · rw [Finset.disjoint_left]
    intro w hwC hwY
    rcases Finset.mem_image.mp hwC with ⟨c, _, rfl⟩
    rcases Finset.mem_biUnion.mp hwY with ⟨p, _, hwq⟩
    rcases Finset.mem_image.mp hwq with ⟨q, _, h⟩
    have hnoz := embed2_no_z c
    rw [← h] at hnoz
    exact hnoz (by simp)

theorem X_card : X_finset.card = 342 := by
  rw [X_finset, buildMarkedCode_card, C_card]
  have hsum : ∑ p ∈ P_finset, (X_rightSet p).card = 231 := by
    rw [← Finset.add_sum_erase P_finset (fun p => (X_rightSet p).card) nil_mem_P]
    have h0 : (X_rightSet []).card = 33 := by simp [X_rightSet, S_card]
    have hrest : ∑ p ∈ P_finset.erase [], (X_rightSet p).card =
        ∑ _p ∈ P_finset.erase [], 22 := by
      apply Finset.sum_congr rfl
      intro p hp
      have hp0 : p ≠ [] := (Finset.mem_erase.mp hp).1
      simp [X_rightSet, hp0, R_card]
    rw [h0, hrest, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem nil_mem_P, P_card]
  omega

theorem X0_card : X0_finset.card = 331 := by
  rw [X0_finset, buildMarkedCode_card, C_card]
  have hsum : ∑ p ∈ P_finset, (X0_rightSet p).card = 220 := by
    simp [X0_rightSet, R_card, P_card]
  omega

theorem X_len_le : ∀ w ∈ X_finset, w.length ≤ 18 := by
  intro w hw
  rcases mem_buildMarkedCode_cases X_rightSet hw with ⟨_, c, hc, rfl⟩ | ⟨p, hp, q, hq, rfl⟩
  · have := C_len_le c hc
    simp only [embed2, List.length_map]; omega
  · simp only [List.length_append, List.length_singleton, embed2, List.length_map]
    unfold X_rightSet at hq
    split_ifs at hq with hp0
    · subst hp0
      have := S_len_le q hq
      simp; omega
    · have hp_le := P_len_le p hp
      have hq_le := R_len_le q hq
      omega

theorem X_has_len_18 : ∃ w ∈ X_finset, w.length = 18 := by
  obtain ⟨q, hqR, hqlen⟩ := R_has_len_11
  let p : List (Fin 2) := [1, 0, 1, 0, 0, 1]
  refine ⟨embed2 p ++ [2] ++ embed2 q, ?_, ?_⟩
  · unfold X_finset buildMarkedCode
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨p, P_has_len_6, ?_⟩
    exact Finset.mem_image.mpr ⟨q, by simp [X_rightSet, p, hqR], rfl⟩
  · simp [embed2, p, hqlen]

/-- Every binary gap between two consecutive occurrences of `z = 2` in `X*` belongs to
`R C* P` or `S C* P`, and therefore can never equal `d = ab = [0, 1]`. -/
theorem X_avoids_zdz :
    ∀ (pre suf : List (Fin 3)) (l : List (List (Fin 3))),
      (∀ w ∈ l, w ∈ (X_finset : Set (List (Fin 3)))) →
      l.flatten ≠ pre ++ [2, 0, 1, 2] ++ suf := by
  have hno_d : ∀ (A : Finset (List (Fin 2))), (A = R_finset ∨ A = S_finset) →
      ∀ (q p : List (Fin 2)) (m : List (List (Fin 2))),
        q ∈ A → p ∈ P_finset → (∀ c ∈ m, c ∈ C_finset) →
        q ++ m.flatten ++ p ≠ word_d := by
    intro A hA q p m hq hp hm heq
    have hge : 1 ≤ wsMul (wsInd A) (wsMul C_starSeries (wsInd P_finset)) word_d := by
      unfold wsMul
      have hq_le : q.length ≤ word_d.length := by rw [← heq]; simp
      let i : Fin (word_d.length + 1) := ⟨q.length, by omega⟩
      have hwd : word_d = q ++ (m.flatten ++ p) := by rw [← heq, List.append_assoc]
      have htake_i : word_d.take i.1 = q := by
        change word_d.take q.length = q; rw [hwd]; exact List.take_left
      have hdrop_i : word_d.drop i.1 = m.flatten ++ p := by
        change word_d.drop q.length = m.flatten ++ p; rw [hwd]; exact List.drop_left
      have hm_le : m.flatten.length ≤ (word_d.drop i).length := by rw [hdrop_i]; simp
      let j : Fin ((word_d.drop i).length + 1) := ⟨m.flatten.length, by omega⟩
      have htake_j : (word_d.drop i).take j.1 = m.flatten := by
        change (word_d.drop i.1).take m.flatten.length = m.flatten
        rw [hdrop_i]; exact List.take_left
      have hdrop_j : (word_d.drop i).drop j.1 = p := by
        change (word_d.drop i.1).drop m.flatten.length = p
        rw [hdrop_i]; exact List.drop_left
      have hinner : 1 ≤ ∑ k : Fin ((word_d.drop i).length + 1),
          C_starSeries ((word_d.drop i).take k) * wsInd P_finset ((word_d.drop i).drop k) := by
        have hsingle := Finset.single_le_sum
          (f := fun k : Fin ((word_d.drop i).length + 1) =>
            C_starSeries ((word_d.drop i).take k) * wsInd P_finset ((word_d.drop i).drop k))
          (fun k _ => mul_nonneg (C_starSeries_nonneg _) (wsInd_nonneg _ _))
          (Finset.mem_univ j)
        rw [htake_j, hdrop_j] at hsingle
        have hpos : (1 : ℤ) ≤ C_starSeries m.flatten := by
          unfold C_starSeries
          exact_mod_cast starCount_pos_of_factorization C_finset C_nonempty m hm
        have hp1 : wsInd P_finset p = 1 := by simp [wsInd, hp]
        rw [hp1, mul_one] at hsingle
        exact le_trans hpos hsingle
      have houter := Finset.single_le_sum
        (f := fun k : Fin (word_d.length + 1) =>
          wsInd A (word_d.take k) *
            ∑ k' : Fin ((word_d.drop k).length + 1),
              C_starSeries ((word_d.drop k).take k') * wsInd P_finset ((word_d.drop k).drop k'))
        (fun k _ => mul_nonneg (wsInd_nonneg _ _)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (C_starSeries_nonneg _) (wsInd_nonneg _ _)))
        (Finset.mem_univ i)
      rw [htake_i] at houter
      have hq1 : wsInd A q = 1 := by simp [wsInd, hq]
      rw [hq1, one_mul] at houter
      exact le_trans hinner houter
    rcases hA with rfl | rfl
    · have h0 : wsMul (wsInd R_finset) (wsMul C_starSeries (wsInd P_finset)) word_d = 0 := by
        rw [sec4_RCstarP]; simp [wsSub, binAll, wsInd]
      omega
    · have h0 : wsMul (wsInd S_finset) (wsMul C_starSeries (wsInd P_finset)) word_d = 0 := by
        rw [sec4_SCstarP]
        have hne_du : word_d ≠ word_du := by decide
        simp [wsSub, binAll, wsInd, hne_du]
      omega
  have htail_avoid : ∀ (n : ℕ) (p q : List (Fin 2)) (l : List (List (Fin 3))),
      l.length = n → p ∈ P_finset → q ∈ X_rightSet p →
      (∀ w ∈ l, w ∈ X_finset) →
      ∀ (pre suf : List (Fin 3)),
        embed2 q ++ l.flatten ≠ pre ++ [2, 0, 1, 2] ++ suf := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p q l hlen hp hq hl pre suf heq
      rcases split_first_marked hl with ⟨m, _, rfl⟩ | ⟨m, p', q', rest, hm, hp', hq', hrest, rfl⟩
      · have hnoz : (2 : Fin 3) ∉ embed2 q ++ (m.map embed2).flatten := by
          rw [flatten_embed2_eq, ← embed2_append]; exact embed2_no_z _
        rw [heq] at hnoz
        exact hnoz (by simp)
      · simp only [List.flatten_append, List.flatten_cons, flatten_embed2_eq] at heq
        have hword : embed2 (q ++ m.flatten ++ p') ++ [2] ++ (embed2 q' ++ rest.flatten) =
            pre ++ [2, 0, 1, 2] ++ suf := by
          simpa [embed2_append, List.append_assoc] using heq
        by_cases hpre_z : (2 : Fin 3) ∈ pre
        · obtain ⟨a', b, rfl⟩ := split_first_z pre hpre_z
          have hword' : embed2 (q ++ m.flatten ++ p') ++ [2] ++ (embed2 q' ++ rest.flatten) =
              embed2 a' ++ [2] ++ (b ++ [2, 0, 1, 2] ++ suf) := by
            simpa [List.append_assoc] using hword
          obtain ⟨_, hrem⟩ := embed2_split_at_z hword'
          have hlt : rest.length < n := by
            rw [← hlen, List.length_append, List.length_cons]; omega
          exact ih rest.length hlt p' q' rest rfl hp' hq' hrest b suf hrem
        · obtain ⟨a', rfl⟩ := exists_embed2_of_no_z pre hpre_z
          have hword' : embed2 (q ++ m.flatten ++ p') ++ [2] ++ (embed2 q' ++ rest.flatten) =
              embed2 a' ++ [2] ++ ([0, 1] ++ [2] ++ suf) := by
            simpa [List.append_assoc] using hword
          obtain ⟨_, hrem⟩ := embed2_split_at_z hword'
          rcases split_first_marked hrest with ⟨m2, _, rfl⟩ | ⟨m2, p2, q2, rest2, hm2, hp2, _, _, rfl⟩
          · have hnoz : (2 : Fin 3) ∉ embed2 q' ++ (m2.map embed2).flatten := by
              rw [flatten_embed2_eq, ← embed2_append]; exact embed2_no_z _
            rw [hrem] at hnoz
            exact hnoz (by simp)
          · simp only [List.flatten_append, List.flatten_cons, flatten_embed2_eq] at hrem
            have hrem' : embed2 (q' ++ m2.flatten ++ p2) ++ [2] ++ (embed2 q2 ++ rest2.flatten) =
                embed2 word_d ++ [2] ++ suf := by
              simpa [word_d, embed2, embed2_append, List.append_assoc] using hrem
            obtain ⟨hd_eq, _⟩ := embed2_split_at_z hrem'
            have hRS' : X_rightSet p' = R_finset ∨ X_rightSet p' = S_finset := by
              unfold X_rightSet; split_ifs
              · exact Or.inr rfl
              · exact Or.inl rfl
            exact hno_d (X_rightSet p') hRS' q' p2 m2 hq' hp2 hm2 hd_eq
  intro pre suf l hl heq
  rcases split_first_marked hl with ⟨m, _, rfl⟩ | ⟨m, p, q, rest, _, hp, hq, hrest, rfl⟩
  · have hnoz : (2 : Fin 3) ∉ (m.map embed2).flatten := by
      rw [flatten_embed2_eq]; exact embed2_no_z _
    rw [heq] at hnoz
    exact hnoz (by simp)
  · simp only [List.flatten_append, List.flatten_cons, flatten_embed2_eq] at heq
    have hword : embed2 (m.flatten ++ p) ++ [2] ++ (embed2 q ++ rest.flatten) =
        pre ++ [2, 0, 1, 2] ++ suf := by
      simpa [embed2_append, List.append_assoc] using heq
    by_cases hpre_z : (2 : Fin 3) ∈ pre
    · obtain ⟨a', b, rfl⟩ := split_first_z pre hpre_z
      have hword' : embed2 (m.flatten ++ p) ++ [2] ++ (embed2 q ++ rest.flatten) =
          embed2 a' ++ [2] ++ (b ++ [2, 0, 1, 2] ++ suf) := by
        simpa [List.append_assoc] using hword
      obtain ⟨_, hrem⟩ := embed2_split_at_z hword'
      exact htail_avoid rest.length p q rest rfl hp hq hrest b suf hrem
    · obtain ⟨a', rfl⟩ := exists_embed2_of_no_z pre hpre_z
      have hword' : embed2 (m.flatten ++ p) ++ [2] ++ (embed2 q ++ rest.flatten) =
          embed2 a' ++ [2] ++ ([0, 1] ++ [2] ++ suf) := by
        simpa [List.append_assoc] using hword
      obtain ⟨_, hrem⟩ := embed2_split_at_z hword'
      rcases split_first_marked hrest with ⟨m2, _, rfl⟩ | ⟨m2, p2, q2, rest2, hm2, hp2, _, _, rfl⟩
      · have hnoz : (2 : Fin 3) ∉ embed2 q ++ (m2.map embed2).flatten := by
          rw [flatten_embed2_eq, ← embed2_append]; exact embed2_no_z _
        rw [hrem] at hnoz
        exact hnoz (by simp)
      · simp only [List.flatten_append, List.flatten_cons, flatten_embed2_eq] at hrem
        have hrem' : embed2 (q ++ m2.flatten ++ p2) ++ [2] ++ (embed2 q2 ++ rest2.flatten) =
            embed2 word_d ++ [2] ++ suf := by
          simpa [word_d, embed2, embed2_append, List.append_assoc] using hrem
        obtain ⟨hd_eq, _⟩ := embed2_split_at_z hrem'
        have hRS' : X_rightSet p = R_finset ∨ X_rightSet p = S_finset := by
          unfold X_rightSet; split_ifs
          · exact Or.inr rfl
          · exact Or.inl rfl
        exact hno_d (X_rightSet p) hRS' q p2 m2 hq hp2 hm2 hd_eq

theorem X_not_complete : ¬ IsCompleteCode (X_finset : Set (List (Fin 3))) := by
  intro hcomp
  obtain ⟨pre, suf, l, hl, hfl⟩ := hcomp.2 [2, 0, 1, 2]
  exact X_avoids_zdz pre suf l hl hfl

def word_zzabzb : List (Fin 3) := [2, 2, 0, 1, 2, 1]

theorem word_zzabzb_not_mem_X : word_zzabzb ∉ X_finset := by
  intro hmem
  have := X_avoids_zdz [2] [1] [word_zzabzb]
    (fun w hw => by rw [List.mem_singleton.mp hw]; exact hmem)
  exact this rfl

theorem word_zzabzb_unbordered : IsUnbordered word_zzabzb := by
  intro p hp_ne hp_ne_u hp_pref hp_suf
  obtain ⟨s, hs⟩ := hp_pref
  obtain ⟨q, hq⟩ := hp_suf
  have hlen : p.length < word_zzabzb.length := by
    have hle : p.length ≤ word_zzabzb.length := by rw [← hs, List.length_append]; omega
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      have hs0 : s = [] := List.length_eq_zero_iff.mp (by
        have := congrArg List.length hs; rw [List.length_append] at this; omega)
      rw [hs0, List.append_nil] at hs
      exact hp_ne_u hs
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp_ne
  have htake : p = word_zzabzb.take p.length := by rw [← hs]; exact List.take_left.symm
  have hdrop : p = word_zzabzb.drop (word_zzabzb.length - p.length) := by
    have hq_len : q.length = word_zzabzb.length - p.length := by
      have := congrArg List.length hq; rw [List.length_append] at this; omega
    rw [← hq_len, ← hq]; exact List.drop_left.symm
  have hEq : word_zzabzb.take p.length = word_zzabzb.drop (word_zzabzb.length - p.length) :=
    htake.symm.trans hdrop
  have h6 : word_zzabzb.length = 6 := rfl
  rw [h6] at hlen hEq
  have hcheck : ∀ k : Fin 6, 0 < k.1 → word_zzabzb.take k.1 ≠ word_zzabzb.drop (6 - k.1) := by
    decide
  exact hcheck ⟨p.length, hlen⟩ hp_pos hEq

theorem X_insert_zzabzb_isCode : IsCode (insert word_zzabzb (X_finset : Set (List (Fin 3)))) := by
  apply isCode_insert_unbordered X_isCode (by decide) word_zzabzb_unbordered
  intro pre suf l hl heq
  have h : l.flatten = (pre ++ [2]) ++ [2, 0, 1, 2] ++ ([1] ++ suf) := by
    simpa [word_zzabzb, List.append_assoc] using heq
  exact X_avoids_zdz (pre ++ [2]) ([1] ++ suf) l hl h

end CommutativePrefixPowers
