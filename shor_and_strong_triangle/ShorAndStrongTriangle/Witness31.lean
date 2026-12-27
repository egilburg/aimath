module

public import ShorAndStrongTriangle.BayonetWitnesses

/-!
  Kernel-checked binary complete bayonet code at order 72 with 32 codewords
  of length at most 31, witnessing a Strong Triangle violation at k = 31.
-/


@[expose] public section

namespace ShorAndStrongTriangle.Witness31

open Bayonet

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def table : List Cell :=
  [(0, 0), (0, 9), (0, 16), (0, 17), (0, 25), (1, 8), (2, 0), (2, 16), (2, 25),
   (3, 9), (4, 0), (4, 8), (4, 16), (4, 25), (6, 0), (6, 16), (6, 17), (6, 25),
   (10, 17), (12, 17), (15, 9), (16, 8), (18, 9), (19, 8), (21, 9), (22, 8),
   (24, 0), (24, 1), (24, 17), (24, 64), (26, 0), (26, 1), (26, 64),
   (28, 0), (28, 1), (28, 64), (30, 0), (30, 16), (30, 17), (30, 25),
   (33, 9), (34, 8), (34, 17), (36, 9), (36, 17), (37, 8), (39, 9), (40, 8),
   (48, 0), (48, 1), (48, 17), (48, 64), (50, 0), (50, 1), (50, 64),
   (51, 9), (52, 1), (52, 10), (52, 18), (52, 26),
   (54, 0), (54, 9), (54, 17), (54, 40), (54, 49),
   (55, 8), (57, 9), (58, 8), (58, 17), (60, 17), (69, 9), (70, 8)]

theorem table_nodup : table.Nodup := by decide +kernel
theorem table_count : table.length = 72 := by decide +kernel
theorem table_normalized : ∀ p ∈ table, p.1 < 72 ∧ p.2 < 72 := by decide +kernel

def reach : Nat := 0x838182830182830382

def phaseNat (x y : Nat) : Nat := (x + 72 - y) % 72

theorem phase_eq_phaseNat {x y : Nat} (hx : x < 72) (hy : y < 72) :
    phase 72 x y = (phaseNat x y : Int) := by
  unfold phase phaseNat
  omega

def checkAllEdges : Bool :=
  table.all fun p =>
    table.all fun q =>
      if p == q then true
      else
        let sx := phaseNat p.1 q.1
        let ty := phaseNat q.2 p.2
        if sx == 0 || reach.testBit sx then
          ty != 0 && reach.testBit ty
        else true

theorem edge_cert : checkAllEdges = true := by decide +kernel

theorem edge_step {x y : Int} (e : Edge 72 table x y)
    (hx : x = 0 ∨ (0 ≤ x ∧ x < 72 ∧ reach.testBit x.toNat = true)) :
    y ≠ 0 ∧ 0 ≤ y ∧ y < 72 ∧ reach.testBit y.toNat = true := by
  cases e with
  | @cells p q hp hq hne =>
    have hpB := table_normalized p hp
    have hqB := table_normalized q hq
    have hs : source 72 p q = (phaseNat p.1 q.1 : Int) := phase_eq_phaseNat hpB.1 hqB.1
    have ht : target 72 p q = (phaseNat q.2 p.2 : Int) := phase_eq_phaseNat hqB.2 hpB.2
    have hcheck := List.all_eq_true.mp (List.all_eq_true.mp edge_cert p hp) q hq
    have hpq : (p == q) = false := beq_false_of_ne hne
    simp only [hpq, Bool.false_eq_true, ↓reduceIte] at hcheck
    have hcond : (phaseNat p.1 q.1 == 0 || reach.testBit (phaseNat p.1 q.1)) = true := by
      rcases hx with h0 | ⟨_, _, hbit⟩
      · rw [hs] at h0
        have hnat : phaseNat p.1 q.1 = 0 := Int.ofNat.inj h0
        simp [hnat]
      · rw [hs, Int.toNat_natCast] at hbit
        simp [hbit]
    simp only [hcond, ↓reduceIte] at hcheck
    rcases Bool.and_eq_true_iff.mp hcheck with ⟨hty0, htybit⟩
    rw [ht]
    refine ⟨?_, Int.natCast_nonneg _, ?_, ?_⟩
    · intro h0
      have hnat : phaseNat q.2 p.2 = 0 := Int.ofNat.inj h0
      simp [hnat] at hty0
    · exact Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide))
    · simpa using htybit

theorem path_safe {x y : Int} (h : Path 72 table x y)
    (hx : x = 0 ∨ (0 ≤ x ∧ x < 72 ∧ reach.testBit x.toNat = true)) :
    y ≠ 0 ∧ 0 ≤ y ∧ y < 72 ∧ reach.testBit y.toNat = true := by
  induction h with
  | single e => exact edge_step e hx
  | cons e _ ih => exact ih (.inr (edge_step e hx).2)

theorem no_return : ¬ Path 72 table 0 0 := by
  intro h
  exact (path_safe h (.inl rfl)).1 rfl

theorem literal_ud : LiteralUD (dictionary 72 table) :=
  Bayonet.literal_ud 72 table (by decide) table_normalized no_return

theorem mixed_words_count : (mixedWords 72 table).length = 72 := by
  simp [mixedWords, table_count]

theorem complete_bayonet_code : IsCBC 72 table :=
  ⟨by decide, table_normalized, Bayonet.mixed_words_nodup 72 table table_nodup,
    mixed_words_count, literal_ud⟩

def short (cells : List Cell) : List Cell :=
  cells.filter (fun (i, j) => i + j + 1 ≤ 31)

theorem short_count : (short table).length = 32 := by decide +kernel

theorem short_literal_count : (shortLiteral 72 table 31).length = 32 := by
  rw [short_literal_eq _ _ _ (by decide)]
  exact (List.length_map ..).trans short_count

theorem triangle_violation_31 : 31 < (shortLiteral 72 table 31).length := by
  rw [short_literal_count]
  decide

end ShorAndStrongTriangle.Witness31
