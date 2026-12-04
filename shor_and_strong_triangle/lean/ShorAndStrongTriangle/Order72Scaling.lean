import ShorAndStrongTriangle.BayonetWitnesses

/-!
  Scaling of complete bayonet codes (Theorem 6(iv) in `shor_and_strong_triangle.tex`):
  For every `d ≥ 1`, scaling an `n`-CBC `T` to `(d * i + s, d * j)` (`0 ≤ s < d`)
  yields an `(n * d)`-CBC, preserving the phase-graph no-return property and scaling
  short-word counts by at least `d`. Specializing to `Order72.table` gives for every
  `d ≥ 1` a `(72 * d)`-CBC with at least `34 * d` bayonet words of length `≤ 32 * d`.
-/

namespace ShorAndStrongTriangle

open Bayonet

/-- Scale an `n`-CBC `T` by factor `d ≥ 1` into a `(n * d)`-CBC:
    `{(d * i + s, d * j) | (i, j) ∈ T, 0 ≤ s < d}`. -/
def scaleTable (d : Nat) (T : List Bayonet.Cell) : List Bayonet.Cell :=
  T.flatMap fun (i, j) => (List.range d).map fun s => (d * i + s, d * j)

theorem mem_scaleTable {d : Nat} {T : List Cell} {p : Cell} :
    p ∈ scaleTable d T ↔ ∃ q ∈ T, ∃ s < d, p = (d * q.1 + s, d * q.2) := by
  simp only [scaleTable, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨i, j⟩, hq, s, hs, rfl⟩
    exact ⟨(i, j), hq, s, hs, rfl⟩
  · rintro ⟨⟨i, j⟩, hq, s, hs, hp⟩
    exact ⟨(i, j), hq, s, hs, hp.symm⟩

theorem scaleTable_normalized {n d : Nat} (hd : 1 ≤ d) {T : List Cell}
    (hBounds : ∀ p ∈ T, p.1 < n ∧ p.2 < n) :
    ∀ p ∈ scaleTable d T, p.1 < n * d ∧ p.2 < n * d := by
  intro p hp
  rcases mem_scaleTable.mp hp with ⟨⟨i, j⟩, hq, s, hs, rfl⟩
  have ⟨hi, hj⟩ := hBounds (i, j) hq
  dsimp only
  constructor
  · have h1 : d * i + s < d * (i + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have h2 : d * (i + 1) ≤ d * n := Nat.mul_le_mul_left d hi
    rw [Nat.mul_comm n d]
    exact Nat.lt_of_lt_of_le h1 h2
  · rw [Nat.mul_comm n d]
    exact Nat.mul_lt_mul_of_pos_left hj hd

private theorem nodup_flatMap_of {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons]
    have hl' := List.nodup_cons.mp hl
    refine List.nodup_append.mpr ⟨hf a List.mem_cons_self, ih hl'.2 ?_ ?_, ?_⟩
    · intro b hb
      exact hf b (List.mem_cons_of_mem a hb)
    · intro b hb c hc hne
      exact hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hne
    · intro x hxa y hyb hxy
      subst y
      rcases List.mem_flatMap.mp hyb with ⟨b, hb, hxb⟩
      have hne : a ≠ b := fun h => hl'.1 (h ▸ hb)
      exact hdisj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hne x hxa hxb

theorem scaleTable_nodup {d : Nat} {T : List Cell} (hd : 1 ≤ d) (hNodup : T.Nodup) :
    (scaleTable d T).Nodup := by
  unfold scaleTable
  refine nodup_flatMap_of hNodup ?_ ?_
  · rintro ⟨i, j⟩ _
    rw [List.Nodup, List.pairwise_map]
    refine (List.nodup_range).imp ?_
    intro s₁ s₂ hne heq
    apply hne
    have : d * i + s₁ = d * i + s₂ := congrArg Prod.fst heq
    omega
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne ⟨x, y⟩ h₁ h₂
    rcases List.mem_map.mp h₁ with ⟨s₁, hs₁, hxy₁⟩
    rcases List.mem_map.mp h₂ with ⟨s₂, hs₂, hxy₂⟩
    rw [List.mem_range] at hs₁ hs₂
    have hfst : d * i₁ + s₁ = d * i₂ + s₂ := by
      have h1x := congrArg Prod.fst hxy₁
      have h2x := congrArg Prod.fst hxy₂
      omega
    have hsnd : d * j₁ = d * j₂ := by
      have h1y := congrArg Prod.snd hxy₁
      have h2y := congrArg Prod.snd hxy₂
      omega
    have hj : j₁ = j₂ := Nat.mul_left_cancel hd hsnd
    have hi : i₁ = i₂ := by
      rcases Nat.lt_trichotomy i₁ i₂ with hlt | heq | hgt
      · have hmul : d * (i₁ + 1) ≤ d * i₂ := Nat.mul_le_mul_left d hlt
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      · exact heq
      · have hmul : d * (i₂ + 1) ≤ d * i₁ := Nat.mul_le_mul_left d hgt
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
    exact hne (Prod.ext hi hj)

theorem scaleTable_length (d : Nat) (T : List Cell) :
    (scaleTable d T).length = T.length * d := by
  induction T with
  | nil => simp [scaleTable]
  | cons p T ih =>
    rcases p with ⟨i, j⟩
    simp only [scaleTable, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.length_cons] at ih ⊢
    rw [ih, Nat.succ_mul, Nat.add_comm]

private theorem int_mul_emod_mul {d n : Nat} (hd : 0 < d) (a : Int) :
    ((d : Int) * a) % ((n * d : Nat) : Int) = (d : Int) * (a % (n : Int)) := by
  have hdPos : (0 : Int) < (d : Int) := by omega
  have hcast : ((n * d : Nat) : Int) = (d : Int) * (n : Int) := by
    rw [Int.natCast_mul, Int.mul_comm]
  rw [hcast]
  exact Int.mul_emod_mul_of_pos a (n : Int) hdPos

private theorem edge_scaleTable {n d : Nat} (hd : 1 ≤ d) {T : List Cell}
    {x y : Int} (hx : (d : Int) ∣ x) (he : Edge (n * d) (scaleTable d T) x y) :
    (d : Int) ∣ y ∧ Edge n T (x / (d : Int)) (y / (d : Int)) := by
  cases he with
  | @cells p q hp hq hpq =>
    rcases mem_scaleTable.mp hp with ⟨⟨i₁, j₁⟩, hpT, s₁, hs₁, rfl⟩
    rcases mem_scaleTable.mp hq with ⟨⟨i₂, j₂⟩, hqT, s₂, hs₂, rfl⟩
    dsimp only at hpq ⊢
    have hdPos : (0 : Int) < (d : Int) := by omega
    have hdNe : (d : Int) ≠ 0 := by omega
    have hsrc : source (n * d) (d * i₁ + s₁, d * j₁) (d * i₂ + s₂, d * j₂) =
        ((d : Int) * ((i₁ : Int) - i₂) + ((s₁ : Int) - s₂)) % ((n * d : Nat) : Int) := by
      simp only [source, phase, Int.natCast_add, Int.natCast_mul]
      rw [Int.mul_sub]
      congr 1
      omega
    rcases hx with ⟨k, hk⟩
    let u : Int := (d : Int) * ((i₁ : Int) - i₂) + ((s₁ : Int) - s₂)
    let m : Int := ((n * d : Nat) : Int)
    have hm_eq : m = (d : Int) * (n : Int) := by
      simp [m, Int.natCast_mul, Int.mul_comm]
    have hδ : (s₁ : Int) - s₂ = (d : Int) * ((n : Int) * (u / m) + k - ((i₁ : Int) - i₂)) := by
      have hdiv_eq : (d : Int) * ((n : Int) * (u / m)) + (d : Int) * k = u := by
        calc (d : Int) * ((n : Int) * (u / m)) + (d : Int) * k
            = ((d : Int) * (n : Int)) * (u / m) + u % m := by rw [Int.mul_assoc, ← hsrc, hk]
          _ = m * (u / m) + u % m := by rw [← hm_eq]
          _ = u := Int.mul_ediv_add_emod u m
      have hsub := congrArg (fun z : Int => z - (d : Int) * ((i₁ : Int) - i₂)) hdiv_eq
      dsimp only [u] at hsub
      rw [Int.mul_sub, Int.mul_add]
      omega
    let q0 : Int := (n : Int) * (u / m) + k - ((i₁ : Int) - i₂)
    have hq0_zero : q0 = 0 := by
      have hlt1 : -(d : Int) < (d : Int) * q0 := by rw [← hδ]; omega
      have hlt2 : (d : Int) * q0 < (d : Int) := by rw [← hδ]; omega
      rcases Int.lt_trichotomy q0 0 with hneg | heq0 | hpos
      · have hle : q0 ≤ -1 := by omega
        have hmul : (d : Int) * q0 ≤ (d : Int) * (-1) :=
          Int.mul_le_mul_of_nonneg_left hle (by omega)
        have : (d : Int) * (-1) = -(d : Int) := Int.mul_neg_one _
        omega
      · exact heq0
      · have hle : 1 ≤ q0 := by omega
        have hmul : (d : Int) * 1 ≤ (d : Int) * q0 :=
          Int.mul_le_mul_of_nonneg_left hle (by omega)
        have : (d : Int) * 1 = (d : Int) := Int.mul_one _
        omega
    have hs_eq : s₁ = s₂ := by
      have h0 : (s₁ : Int) - s₂ = 0 := by
        rw [hδ]
        change (d : Int) * q0 = 0
        rw [hq0_zero, Int.mul_zero]
      omega
    subst hs_eq
    have hpq' : (i₁, j₁) ≠ (i₂, j₂) := by
      intro heq
      cases heq
      exact hpq rfl
    have hsrc_mul : source (n * d) (d * i₁ + s₁, d * j₁) (d * i₂ + s₁, d * j₂) =
        (d : Int) * source n (i₁, j₁) (i₂, j₂) := by
      have hsub : ((d * i₁ + s₁ : Nat) : Int) - ((d * i₂ + s₁ : Nat) : Int) =
          (d : Int) * ((i₁ : Int) - i₂) := by
        simp only [Int.natCast_add, Int.natCast_mul]
        rw [Int.mul_sub]
        omega
      simp only [source, phase]
      rw [hsub, int_mul_emod_mul hd]
    have htgt_mul : target (n * d) (d * i₁ + s₁, d * j₁) (d * i₂ + s₁, d * j₂) =
        (d : Int) * target n (i₁, j₁) (i₂, j₂) := by
      have hsub : ((d * j₂ : Nat) : Int) - ((d * j₁ : Nat) : Int) =
          (d : Int) * ((j₂ : Int) - j₁) := by
        simp only [Int.natCast_mul]
        rw [Int.mul_sub]
      simp only [target, phase]
      rw [hsub, int_mul_emod_mul hd]
    refine ⟨⟨target n (i₁, j₁) (i₂, j₂), htgt_mul⟩, ?_⟩
    rw [hsrc_mul, htgt_mul, Int.mul_ediv_cancel_left _ hdNe, Int.mul_ediv_cancel_left _ hdNe]
    exact Edge.cells hpT hqT hpq'

private theorem path_scaleTable {n d : Nat} (hd : 1 ≤ d) {T : List Cell}
    {x y : Int} (hx : (d : Int) ∣ x) (hp : Path (n * d) (scaleTable d T) x y) :
    (d : Int) ∣ y ∧ Path n T (x / (d : Int)) (y / (d : Int)) := by
  induction hp with
  | single e =>
    obtain ⟨hy, e'⟩ := edge_scaleTable hd hx e
    exact ⟨hy, .single e'⟩
  | cons e _ ih =>
    obtain ⟨hy, e'⟩ := edge_scaleTable hd hx e
    obtain ⟨hz, rest'⟩ := ih hy
    exact ⟨hz, .cons e' rest'⟩

theorem no_return_scaleTable {n d : Nat} (hd : 1 ≤ d) {T : List Cell}
    (hNoRet : ¬ Bayonet.Path n T 0 0) :
    ¬ Bayonet.Path (n * d) (scaleTable d T) 0 0 := by
  intro hpath
  obtain ⟨_, hret⟩ := path_scaleTable hd (Int.dvd_zero _) hpath
  simp only [Int.zero_ediv] at hret
  exact hNoRet hret

/-- **General CBC scaling lemma**: if `T` is an `n`-CBC (in fact, has `T.length = n`, `T.Nodup`,
    `∀ p ∈ T, p.1 < n ∧ p.2 < n`, and `¬ Bayonet.Path n T 0 0`), then for every `d ≥ 1`,
    `scaleTable d T` is an `(n * d)`-CBC. -/
theorem isCBC_scaleTable {n d : Nat} (hn : 0 < n) (hd : 1 ≤ d) {T : List Bayonet.Cell}
    (hLen : T.length = n) (hNodup : T.Nodup) (hBounds : ∀ p ∈ T, p.1 < n ∧ p.2 < n)
    (hNoRet : ¬ Bayonet.Path n T 0 0) :
    Bayonet.IsCBC (n * d) (scaleTable d T) := by
  have hPos : 0 < n * d := Nat.mul_pos hn hd
  have hNorm := scaleTable_normalized hd hBounds
  have hNodup' := scaleTable_nodup hd hNodup
  have hNoRet' := no_return_scaleTable hd hNoRet
  refine ⟨hPos, hNorm, Bayonet.mixed_words_nodup (n * d) (scaleTable d T) hNodup', ?_, ?_⟩
  · simp [Bayonet.mixedWords, scaleTable_length, hLen]
  · exact Bayonet.literal_ud (n * d) (scaleTable d T) hPos hNorm hNoRet'

/-- Short-cell count lower bound under scaling (without needing `k < n`):
    every `(i, j) ∈ T` with `i + j + 1 ≤ k` yields `d` cells `(d * i + s, d * j)` (`0 ≤ s < d`)
    satisfying `(d * i + s) + (d * j) + 1 ≤ d * (i + j + 1) ≤ d * k`. -/
theorem shortCells_scaleTable_ge (d k : Nat) (T : List Bayonet.Cell) :
    d * (T.filter (fun p => p.1 + p.2 + 1 ≤ k)).length ≤
      ((scaleTable d T).filter (fun p => p.1 + p.2 + 1 ≤ d * k)).length := by
  induction T with
  | nil => simp [scaleTable]
  | cons p T ih =>
    rcases p with ⟨i, j⟩
    have hsplit : scaleTable d ((i, j) :: T) =
        ((List.range d).map fun s => (d * i + s, d * j)) ++ scaleTable d T := rfl
    rw [hsplit, List.filter_append, List.length_append]
    by_cases hshort : i + j + 1 ≤ k
    · have hfilter_cons : ((i, j) :: T).filter (fun p => p.1 + p.2 + 1 ≤ k) =
          (i, j) :: T.filter (fun p => p.1 + p.2 + 1 ≤ k) := by
        simp [hshort]
      rw [hfilter_cons, List.length_cons, Nat.mul_succ]
      have hall : ∀ q ∈ (List.range d).map (fun s => (d * i + s, d * j)),
          decide (q.1 + q.2 + 1 ≤ d * k) = true := by
        intro q hq
        rcases List.mem_map.mp hq with ⟨s, hs, rfl⟩
        rw [List.mem_range] at hs
        apply decide_eq_true
        have h1 : d * i + s + d * j + 1 ≤ d * (i + j + 1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
          omega
        have h2 : d * (i + j + 1) ≤ d * k := Nat.mul_le_mul_left d hshort
        omega
      have hhead : (((List.range d).map fun s => (d * i + s, d * j)).filter
          (fun p => p.1 + p.2 + 1 ≤ d * k)).length = d := by
        rw [List.filter_eq_self.mpr hall, List.length_map, List.length_range]
      rw [hhead, Nat.add_comm d]
      exact Nat.add_le_add_right ih d
    · have hfilter_cons : ((i, j) :: T).filter (fun p => p.1 + p.2 + 1 ≤ k) =
          T.filter (fun p => p.1 + p.2 + 1 ≤ k) := by
        simp [hshort]
      rw [hfilter_cons]
      omega

/-- Short-word count lower bound under scaling when `k < n` (so the unary word `0^n` is above
    the cutoff `k` and `0^(n*d)` is above `d * k`): every short cell of length `≤ k` in `T`
    produces `d` short cells of length `≤ d * k` in `scaleTable d T`. -/
theorem shortLiteral_scaleTable_ge {n d k : Nat} (hd : 1 ≤ d) (hk : k < n)
    (T : List Bayonet.Cell) :
    d * (Bayonet.shortLiteral n T k).length ≤
      (Bayonet.shortLiteral (n * d) (scaleTable d T) (d * k)).length := by
  have hdk : d * k < n * d := by
    rw [Nat.mul_comm n d]
    exact Nat.mul_lt_mul_of_pos_left hk hd
  rw [Bayonet.short_literal_eq n T k hk,
      Bayonet.short_literal_eq (n * d) (scaleTable d T) (d * k) hdk,
      List.length_map, List.length_map]
  exact shortCells_scaleTable_ge d k T

/-- **Theorem 6 (iv)**: For every `d ≥ 1`, there exists a `(72 * d)`-CBC with at least `34 * d`
    bayonet words of length `≤ 32 * d`. -/
theorem theorem_6_scaling (d : Nat) (hd : 1 ≤ d) :
    ∃ T : List Bayonet.Cell, Bayonet.IsCBC (72 * d) T ∧
      34 * d ≤ (Bayonet.shortLiteral (72 * d) T (32 * d)).length := by
  refine ⟨scaleTable d Order72.table, ?_, ?_⟩
  · exact isCBC_scaleTable (by decide) hd Order72.table_count Order72.table_nodup
      Order72.table_normalized Order72.no_return
  · have h := shortLiteral_scaleTable_ge (n := 72) (d := d) (k := 32) hd (by decide) Order72.table
    rw [Order72.short_literal_count] at h
    simpa [Nat.mul_comm] using h

/-- Corollary: for every `d ≥ 1`, there exists a `(72 * d)`-CBC violating the triangle
    bound at cutoff `32 * d` by at least `2 * d`. -/
theorem theorem_6_triangle_violation (d : Nat) (hd : 1 ≤ d) :
    ∃ T : List Bayonet.Cell, Bayonet.IsCBC (72 * d) T ∧
      32 * d < (Bayonet.shortLiteral (72 * d) T (32 * d)).length := by
  obtain ⟨T, hcbc, hcount⟩ := theorem_6_scaling d hd
  exact ⟨T, hcbc, by omega⟩

#print axioms ShorAndStrongTriangle.isCBC_scaleTable
#print axioms ShorAndStrongTriangle.shortLiteral_scaleTable_ge
#print axioms ShorAndStrongTriangle.theorem_6_scaling
#print axioms ShorAndStrongTriangle.theorem_6_triangle_violation

end ShorAndStrongTriangle
