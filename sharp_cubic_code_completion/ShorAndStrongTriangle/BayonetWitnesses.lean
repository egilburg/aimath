module

public import Mathlib.Tactic
public import Std

/-!
  Kernel-checked binary complete bayonet codes at orders 72 and 144.
  The finite certificate checks preservation of a gcd class on every
  distinct-cell edge. The synchronized-parse theorem transfers it to
  literal binary unique decipherability.
-/

@[expose] public section

namespace Bayonet

abbrev Cell := Nat × Nat

def phase (n x y : Nat) : Int := ((x : Int) - (y : Int)) % (n : Int)

def source (n : Nat) (p q : Cell) : Int := phase n p.1 q.1
def target (n : Nat) (p q : Cell) : Int := phase n q.2 p.2

inductive Edge (n : Nat) (T : List Cell) : Int → Int → Prop where
  | cells {p q : Cell} :
      p ∈ T → q ∈ T → p ≠ q → Edge n T (source n p q) (target n p q)

inductive Path (n : Nat) (T : List Cell) : Int → Int → Prop where
  | single {x y : Int} : Edge n T x y → Path n T x y
  | cons {x y z : Int} : Edge n T x y → Path n T y z → Path n T x z

inductive Token where
  | unary
  | mixed (p : Cell)
  deriving DecidableEq

def Valid (T : List Cell) (xs : List Token) : Prop :=
  ∀ p, Token.mixed p ∈ xs → p ∈ T

abbrev Word := List Bool

def run (n : Nat) : Word := List.replicate n false

def renderToken (n : Nat) : Token → Word
  | .unary => run n
  | .mixed (i, j) => run i ++ true :: run j

def render (n : Nat) : List Token → Word
  | [] => []
  | x :: xs => renderToken n x ++ render n xs

theorem run_add (m n : Nat) : run (m + n) = run m ++ run n := by
  exact List.replicate_append_replicate.symm

theorem render_append (n : Nat) (xs ys : List Token) :
    render n (xs ++ ys) = render n xs ++ render n ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [render, ih, List.append_assoc]

theorem render_unaries (n k : Nat) :
    render n (List.replicate k .unary) = run (k * n) := by
  induction k with
  | zero => simp [render, run]
  | succ k ih =>
    rw [List.replicate_succ, render, ih, renderToken, ← run_add, Nat.succ_mul, Nat.add_comm n]

theorem render_run (n l k : Nat) :
    run l ++ render n (List.replicate k .unary) = run (l + k * n) := by
  rw [render_unaries, run_add]

theorem render_first (n l k : Nat) (p : Cell) (xs : List Token) :
    run l ++ render n (List.replicate k .unary ++ .mixed p :: xs) =
      run (l + k * n + p.1) ++ true :: (run p.2 ++ render n xs) := by
  rcases p with ⟨i,j⟩
  rw [render_append, render_unaries, render, renderToken]
  simp only [← List.append_assoc, ← run_add, ← Nat.add_assoc]
  simp only [List.append_assoc, List.cons_append]

theorem split_tokens (xs : List Token) :
    (∃ k, xs = List.replicate k .unary) ∨
      (∃ k p xs', xs = List.replicate k .unary ++ .mixed p :: xs') := by
  induction xs with
  | nil => exact .inl ⟨0, rfl⟩
  | cons x xs ih =>
    cases x with
    | mixed p => exact .inr ⟨0, p, xs, rfl⟩
    | unary =>
      rcases ih with ⟨k, hk⟩ | ⟨k, p, xs', hk⟩
      · exact .inl ⟨k + 1, by rw [List.replicate_succ, hk]⟩
      · exact .inr ⟨k + 1, p, xs', by rw [List.replicate_succ, hk]; rfl⟩

theorem first_b_eq {m n : Nat} {xs ys : Word}
    (h : run m ++ true :: xs = run n ++ true :: ys) : m = n ∧ xs = ys := by
  induction m generalizing n with
  | zero => cases n <;> simp_all [run, List.replicate_succ]
  | succ m ih =>
    cases n with
    | zero => simp [run, List.replicate_succ] at h
    | succ n =>
      have h' : run m ++ true :: xs = run n ++ true :: ys := by
        simpa only [run, List.replicate_succ, List.cons_append, List.cons.injEq,
          true_and] using h
      obtain ⟨heq, hrest⟩ := ih h'
      exact ⟨congrArg Nat.succ heq, hrest⟩

theorem first_b_ne_run {m n : Nat} {xs : Word} :
    run m ++ true :: xs ≠ run n := by
  induction m generalizing n with
  | zero =>
    cases n <;> simp [run, List.replicate_succ]
  | succ m ih =>
    cases n with
    | zero => simp [run, List.replicate_succ]
    | succ n =>
      intro h
      apply ih (n := n)
      simpa only [run, List.replicate_succ, List.cons_append, List.cons.injEq,
        true_and] using h


theorem phase_of_first_eq (n : Nat) {l r k m i j : Nat}
    (h : l + k * n + i = r + m * n + j) :
    phase n i j = phase n r l := by
  have h' : ((l + k * n + i : Nat) : Int) = ((r + m * n + j : Nat) : Int) := congrArg Int.ofNat h
  simp only [Int.natCast_add, Int.natCast_mul] at h'
  have h'' : (i : Int) - j + (k : Int) * n = (r : Int) - l + (m : Int) * n := by
    omega
  simpa [phase] using congrArg (fun x : Int => x % (n : Int)) h''

theorem phase_self (n x : Nat) : phase n x x = 0 := by
  simp [phase]

theorem offset_and_count_eq {n l r k m : Nat} (hl : l < n) (hr : r < n)
    (h : l + k * n = r + m * n) : l = r ∧ k = m := by
  have hmod := congrArg (· % n) h
  have hoffset : l = r := by
    simpa [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] using hmod
  subst r
  exact ⟨rfl, Nat.mul_right_cancel (Nat.zero_lt_of_lt hl) (Nat.add_left_cancel h)⟩

-- Reading through a matched pair of b's either preserves identical parsing
-- or contributes one edge between the entering and leaving phases.
theorem synchronize (n : Nat) (T : List Cell)
    (normalized : ∀ p ∈ T, p.1 < n ∧ p.2 < n)
    (xs ys : List Token) (l r : Nat)
    (hl : l < n) (hr : r < n) (hx : Valid T xs) (hy : Valid T ys)
    (h : run l ++ render n xs = run r ++ render n ys) :
    (xs = ys ∧ l = r) ∨ Path n T (phase n r l) 0 := by
  rcases split_tokens xs with ⟨k, rfl⟩ | ⟨k, p, xs', rfl⟩
  · rcases split_tokens ys with ⟨m, rfl⟩ | ⟨m, q, ys', rfl⟩
    · rw [render_run, render_run] at h
      have hlength := congrArg List.length h
      simp only [run, List.length_replicate] at hlength
      obtain ⟨hoffset, hcount⟩ : l = r ∧ k = m := offset_and_count_eq hl hr hlength
      exact .inl ⟨congrArg (fun n => List.replicate n Token.unary) hcount, hoffset⟩
    · rw [render_run, render_first] at h
      exact False.elim (first_b_ne_run h.symm)
  · rcases split_tokens ys with ⟨m, rfl⟩ | ⟨m, q, ys', rfl⟩
    · rw [render_first, render_run] at h
      exact False.elim (first_b_ne_run h)
    · rw [render_first, render_first] at h
      obtain ⟨hfirst, hrest⟩ := first_b_eq h
      have hp : p ∈ T := hx p (by simp)
      have hq : q ∈ T := hy q (by simp)
      have hxs : Valid T xs' := fun t ht => hx t (by simp [ht])
      have hys : Valid T ys' := fun t ht => hy t (by simp [ht])
      have hinput : source n p q = phase n r l := phase_of_first_eq n hfirst
      rcases synchronize n T normalized xs' ys' p.2 q.2
          (normalized p hp).2 (normalized q hq).2 hxs hys hrest with
        ⟨heq, htail⟩ | hpath
      · by_cases hpq : p = q
        · subst q
          obtain ⟨hoffset, hcount⟩ : l = r ∧ k = m := offset_and_count_eq hl hr (Nat.add_right_cancel hfirst)
          exact .inl ⟨by rw [hcount, heq], hoffset⟩
        · right
          have e := Edge.cells (n := n) hp hq hpq
          have hout : target n p q = 0 := by simp [target, htail, phase_self]
          rw [hinput, hout] at e
          exact .single e
      · right
        by_cases hpq : p = q
        · subst q
          have hzero : phase n r l = 0 := by simpa [source, phase_self] using hinput.symm
          simpa [hzero, phase_self] using hpath
        · rw [← hinput]
          exact .cons (.cells hp hq hpq) hpath
termination_by xs.length
decreasing_by
  have heq : xs = List.replicate k Token.unary ++ .mixed p :: xs' := by assumption
  rw [heq]
  simp only [List.length_append, List.length_replicate, List.length_cons]
  omega

def mixedWords (n : Nat) (T : List Cell) : List Word :=
  (T).map (fun p => renderToken n (.mixed p))

def dictionary (n : Nat) (T : List Cell) : List Word :=
  renderToken n .unary :: mixedWords n T

theorem render_eq_flatten (n : Nat) (xs : List Token) :
    render n xs = (xs.map (renderToken n)).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [render, ih]

theorem render_ud (n : Nat) (T : List Cell) (npos : 0 < n)
    (normalized : ∀ p ∈ T, p.1 < n ∧ p.2 < n)
    (no_return : ¬ Path n T 0 0) {xs ys : List Token}
    (hx : Valid T xs) (hy : Valid T ys) (h : render n xs = render n ys) : xs = ys := by
  have hr := synchronize n T normalized xs ys 0 0
    npos npos hx hy (by simpa [run] using h)
  rcases hr with heq | hpath
  · exact heq.1
  · exact (no_return (by simpa [phase_self] using hpath)).elim

theorem parse_as_tokens (n : Nat) (T : List Cell) (xs : List Word)
    (hx : ∀ w ∈ xs, w ∈ dictionary n T) :
    ∃ ts : List Token, Valid T ts ∧ ts.map (renderToken n) = xs := by
  induction xs with
  | nil => exact ⟨[], by simp [Valid], rfl⟩
  | cons w xs ih =>
    obtain ⟨ts, ht, hrs⟩ := ih fun z hz => hx z (List.mem_cons_of_mem w hz)
    have hw := hx w List.mem_cons_self
    rcases List.mem_cons.mp hw with huw | hmw
    · refine ⟨.unary :: ts, ?_, by simp [hrs, huw]⟩
      intro p hp
      simpa using ht p (by simpa using hp)
    · rcases List.mem_map.mp hmw with ⟨p, hp, rfl⟩
      refine ⟨.mixed p :: ts, ?_, by simp [hrs]⟩
      intro q hq
      rcases List.mem_cons.mp hq with heq | hq
      · cases heq
        exact hp
      · exact ht q hq

-- Standard unique decipherability over the literal binary alphabet.
def LiteralUD (dict : List Word) : Prop :=
  ∀ xs ys : List Word, (∀ x ∈ xs, x ∈ dict) → (∀ y ∈ ys, y ∈ dict) →
    xs.flatten = ys.flatten → xs = ys

theorem literal_ud (n : Nat) (T : List Cell) (npos : 0 < n)
    (normalized : ∀ p ∈ T, p.1 < n ∧ p.2 < n)
    (no_return : ¬ Path n T 0 0) : LiteralUD (dictionary n T) := by
  intro xs ys hx hy h
  obtain ⟨ts, ht, rfl⟩ := parse_as_tokens n T xs hx
  obtain ⟨us, hu, rfl⟩ := parse_as_tokens n T ys hy
  rw [← render_eq_flatten, ← render_eq_flatten] at h
  rw [render_ud n T npos normalized no_return ht hu h]

theorem mixed_word_injective (n : Nat) {p q : Cell}
    (h : renderToken n (.mixed p) = renderToken n (.mixed q)) : p = q := by
  obtain ⟨hleft, htail⟩ := first_b_eq h
  exact Prod.ext hleft (by simpa [run] using congrArg List.length htail)

theorem mixed_words_nodup (n : Nat) (T : List Cell) (hn : T.Nodup) : (mixedWords n T).Nodup := by
  rw [mixedWords, List.Nodup, List.pairwise_map]
  exact hn.imp (fun hne he => hne (mixed_word_injective n he))

theorem dictionary_nodup (n : Nat) (T : List Cell) (hn : T.Nodup) : (dictionary n T).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_, mixed_words_nodup n T hn⟩
  intro h
  rcases List.mem_map.mp h with ⟨p, _, he⟩
  exact first_b_ne_run he

theorem mixed_word_length (n : Nat) (p : Cell) :
    (renderToken n (.mixed p)).length = p.1 + p.2 + 1 := by
  simp [renderToken, run]
  omega

def IsCBC (n : Nat) (T : List Cell) : Prop :=
  0 < n ∧
    (∀ p ∈ T, p.1 < n ∧ p.2 < n) ∧
    (mixedWords n T).Nodup ∧ (mixedWords n T).length = n ∧
    LiteralUD (dictionary n T)

def shortLiteral (n : Nat) (T : List Cell) (cutoff : Nat) : List Word :=
  (dictionary n T).filter (fun w => w.length ≤ cutoff)

theorem short_literal_eq (n : Nat) (T : List Cell) (cutoff : Nat) (hc : cutoff < n) :
    shortLiteral n T cutoff = (T.filter (fun p => p.1 + p.2 + 1 ≤ cutoff)).map (fun p => renderToken n (.mixed p)) := by
  simp [shortLiteral, dictionary, mixedWords, List.filter_map,
    renderToken, run, Function.comp_def, Nat.add_assoc, Nat.not_le.mpr hc]



section Rectangles

abbrev Rectangle := List Nat × List Nat

def rectangleCells (r : Rectangle) : List Cell :=
  r.1.flatMap fun i => r.2.map (i, ·)

def Covers (rs : List Rectangle) (p : Cell) : Prop :=
  ∃ r ∈ rs, p.1 ∈ r.1 ∧ p.2 ∈ r.2

theorem rectangle_cover {rs : List Rectangle} {p : Cell} (h : p ∈ rs.flatMap rectangleCells) :
    Covers rs p := by
  rcases List.mem_flatMap.mp h with ⟨r, hr, h⟩
  rcases List.mem_flatMap.mp h with ⟨i, hi, h⟩
  rcases List.mem_map.mp h with ⟨j, hj, rfl⟩
  exact ⟨r, hr, hi, hj⟩

def oriented (reversed : Bool) (p : Cell) : Cell :=
  if reversed then p.swap else p

def srcPhase (n : Nat) (reversed : Bool) (x y : Nat) : Int :=
  if reversed then phase n y x else phase n x y

def dstPhase (n : Nat) (reversed : Bool) (x y : Nat) : Int :=
  if reversed then phase n x y else phase n y x

def directedSource (n : Nat) (reversed : Bool) (p q : Cell) : Int :=
  if reversed then target n p q else source n p q

def directedTarget (n : Nat) (reversed : Bool) (p q : Cell) : Int :=
  if reversed then source n p q else target n p q

theorem directedSource_eq (n : Nat) (reversed : Bool) (p q : Cell) :
    directedSource n reversed p q = srcPhase n reversed (oriented reversed p).1 (oriented reversed q).1 := by
  cases reversed <;> rfl

theorem directedTarget_eq (n : Nat) (reversed : Bool) (p q : Cell) :
    directedTarget n reversed p q = dstPhase n reversed (oriented reversed p).2 (oriented reversed q).2 := by
  cases reversed <;> rfl

theorem oriented_injective (reversed : Bool) {p q : Cell}
    (h : oriented reversed p = oriented reversed q) : p = q := by
  cases reversed
  · exact h
  · simpa [oriented] using congrArg Prod.swap h

theorem oriented_bound {n : Nat} {reversed : Bool} {p : Cell}
    (h : p.1 < n ∧ p.2 < n) : (oriented reversed p).1 < n := by
  cases reversed
  · exact h.1
  · exact h.2

theorem phase_zero_eq {n x y : Nat} (hx : x < n) (hy : y < n)
    (h : phase n x y = 0) : x = y := by
  have hx' : (x : Int) % (n : Int) = x :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have hy' : (y : Int) % (n : Int) = y :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have h' := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h
  rw [hx', hy'] at h'
  exact Int.ofNat.inj h'

theorem src_zero_eq {n : Nat} {reversed : Bool} {x y : Nat} (hx : x < n) (hy : y < n)
    (h : srcPhase n reversed x y = 0) : x = y := by
  cases reversed
  · exact phase_zero_eq hx hy h
  · exact (phase_zero_eq hy hx h).symm
def allPairs (l m : List Nat) (test : Nat → Nat → Bool) : Bool :=
  l.all fun x => m.all (test x)

def anyPair (l m : List Nat) (test : Nat → Nat → Bool) : Bool :=
  l.any fun x => m.any (test x)

theorem allPairs_sound {l m : List Nat} {test : Nat → Nat → Bool}
    {x y : Nat} (h : allPairs l m test = true) (hx : x ∈ l) (hy : y ∈ m) :
    test x y = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy

theorem anyPair_intro {l m : List Nat} {test : Nat → Nat → Bool}
    {x y : Nat} (hx : x ∈ l) (hy : y ∈ m) (h : test x y = true) :
    anyPair l m test = true :=
  List.any_eq_true.mpr ⟨x, hx, List.any_eq_true.mpr ⟨y, hy, h⟩⟩

-- Cartesian factors separate the premises about source coordinates
-- from the conclusions about target coordinates.
def initialRect (n : Nat) (reversed : Bool) (safe : Int → Prop) [DecidablePred safe]
    (r s : Rectangle) : Bool :=
  !(anyPair r.1 s.1 (· == ·)) ||
    allPairs r.2 s.2 fun x y => (x == y) || decide (safe (dstPhase n reversed x y))

def stableRect (n : Nat) (reversed : Bool) (safe : Int → Prop) [DecidablePred safe]
    (r s : Rectangle) : Bool :=
  !(anyPair r.1 s.1 fun x y => decide (safe (srcPhase n reversed x y))) ||
    allPairs r.2 s.2 fun x y => decide (safe (dstPhase n reversed x y))

def checkRectangles (n : Nat) (reversed : Bool) (safe : Int → Prop) [DecidablePred safe]
    (rs : List Rectangle) : Bool :=
  rs.all (fun r => rs.all (fun s => initialRect n reversed safe r s && stableRect n reversed safe r s))

theorem certificate_sound {n : Nat} {T : List Cell} {rs : List Rectangle} {reversed : Bool}
    {safe : Int → Prop} [DecidablePred safe]
    (normalized : ∀ p ∈ T, p.1 < n ∧ p.2 < n)
    (cover : ∀ p ∈ T, Covers rs (oriented reversed p))
    (cert : checkRectangles n reversed safe rs = true) {p q : Cell}
    (hp : p ∈ T) (hq : q ∈ T) (hne : p ≠ q)
    (hin : directedSource n reversed p q = 0 ∨ safe (directedSource n reversed p q)) :
    safe (directedTarget n reversed p q) := by
  rcases cover p hp with ⟨r, hr, hp1, hp2⟩
  rcases cover q hq with ⟨s, hs, hq1, hq2⟩
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp
    (List.all_eq_true.mp cert r hr) s hs)
  rw [directedSource_eq] at hin
  rw [directedTarget_eq]
  rcases hin with hzero | hsafe
  · have heq := src_zero_eq (oriented_bound (normalized p hp)) (oriented_bound (normalized q hq)) hzero
    have hshare := anyPair_intro (test := fun x y => x == y) hp1 hq1 (by
      rw [heq]
      exact beq_self_eq_true' _)
    have hpair : allPairs r.2 s.2
        (fun x y => (x == y) || decide (safe (dstPhase n reversed x y))) = true := by
      simpa only [initialRect, hshare, Bool.not_true, Bool.false_or] using h.1
    have htail : (oriented reversed p).2 ≠ (oriented reversed q).2 :=
      fun ht => hne (oriented_injective reversed (Prod.ext heq ht))
    simpa [htail] using allPairs_sound hpair hp2 hq2
  · have htrigger := anyPair_intro (test := fun x y => decide (safe (srcPhase n reversed x y)))
      hp1 hq1 (by simpa using hsafe)
    have hpair : allPairs r.2 s.2 (fun x y => decide (safe (dstPhase n reversed x y))) = true := by
      simpa only [stableRect, htrigger, Bool.not_true, Bool.false_or] using h.2
    simpa using allPairs_sound hpair hp2 hq2

theorem path_forward {n : Nat} {T : List Cell} {safe : Int → Prop}
    (step : ∀ {x y : Int}, Edge n T x y → (x = 0 ∨ safe x) → safe y)
    {x y : Int} (h : Path n T x y) :
    (x = 0 ∨ safe x) → safe y := by
  induction h with
  | single e => exact step e
  | cons e _ ih => exact fun hx => ih (.inr (step e hx))

theorem path_reverse {n : Nat} {T : List Cell} {safe : Int → Prop}
    (step : ∀ {x y : Int}, Edge n T x y → (y = 0 ∨ safe y) → safe x)
    {x y : Int} (h : Path n T x y) :
    (y = 0 ∨ safe y) → safe x := by
  induction h with
  | single e => exact step e
  | cons e _ ih => exact fun hy => step e (.inr (ih hy))

theorem no_return_of_rectangles {n : Nat} {T : List Cell} {rs : List Rectangle} {reversed : Bool}
    {safe : Int → Prop} [DecidablePred safe]
    (normalized : ∀ p ∈ T, p.1 < n ∧ p.2 < n)
    (cover : ∀ p ∈ T, Covers rs (oriented reversed p))
    (cert : checkRectangles n reversed safe rs = true)
    (bad_zero : ¬ safe 0) : ¬ Path n T 0 0 := by
  intro walk
  apply bad_zero
  cases reversed
  · apply path_forward (safe := safe) ?_ walk (.inl rfl)
    intro x y e hx
    cases e with
    | cells hp hq hne => exact certificate_sound normalized cover cert hp hq hne hx
  · apply path_reverse (safe := safe) ?_ walk (.inl rfl)
    intro x y e hy
    cases e with
    | cells hp hq hne => exact certificate_sound normalized cover cert hp hq hne hy

end Rectangles
end Bayonet

namespace Order144

set_option maxRecDepth 8192
set_option maxHeartbeats 0

open Bayonet

inductive Variant where
  | base
  | rowZero
  | columnOne
  | columnTwo
  deriving DecidableEq

def A : List Nat := [0,4,5,9,32,36,41,68,85,112,117,121]
def B : List Nat := [0,1,5,32,36,37,64,68,81,100,113,117]
def C : List Nat := [0,2,8,10,48,50,56,58,96,98,104,106]
def D : List Nat := [0,3,6,24,54,57,72,75,78,96,126,129]
def E : List Nat := [8,10]

def baseRectangles : List Rectangle :=
  [(A.filter (· != 5), C.filter (fun j => !(E.contains j))),
   (B.filter (· != 5), E),
   ([5], D)]

def baseTable : List Cell :=
  baseRectangles.flatMap rectangleCells

def table : Variant → List Cell
  | .base => baseTable
  | .rowZero => baseTable.map fun (i, j) => (i, j + if i = 0 then 1 else 0)
  | .columnOne => baseTable.map fun (i, j) => (i + (if j = 0 then 1 else 0), j)
  | .columnTwo => baseTable.map fun (i, j) => (i + (if j = 0 then 2 else 0), j)

def short (v : Variant) : List Cell :=
  (table v).filter fun (i, j) => i + j + 1 ≤ 12

def published : Variant → List Cell
  | .base => [(0,0),(0,2),(0,8),(0,10),(1,8),(1,10),(4,0),(4,2),(5,0),(5,3),(5,6),(9,0),(9,2)]
  | .rowZero => [(0,1),(0,3),(0,9),(0,11),(1,8),(1,10),(4,0),(4,2),(5,0),(5,3),(5,6),(9,0),(9,2)]
  | .columnOne => [(0,2),(0,8),(0,10),(1,0),(1,8),(1,10),(4,2),(5,0),(5,3),(5,6),(6,0),(9,2),(10,0)]
  | .columnTwo => [(0,2),(0,8),(0,10),(1,8),(1,10),(2,0),(4,2),(5,3),(5,6),(6,0),(7,0),(9,2),(11,0)]

theorem table_nodup (v : Variant) : (table v).Nodup := by
  cases v <;> decide +kernel

theorem table_count (v : Variant) : (table v).length = 144 := by
  cases v <;> decide +kernel

theorem short_count (v : Variant) : (short v).length = 13 := by
  cases v <;> decide +kernel

theorem short_published (v : Variant) (p : Cell) :
    p ∈ short v ↔ p ∈ published v := by
  have forward : ∀ q ∈ short v, q ∈ published v := by
    cases v <;> decide +kernel
  have backward : ∀ q ∈ published v, q ∈ short v := by
    cases v <;> decide +kernel
  exact ⟨forward p, backward p⟩

theorem table_normalized (v : Variant) :
    ∀ p ∈ table v, p.1 < 144 ∧ p.2 < 144 := by
  cases v <;> decide +kernel


def reverse : Variant → Bool
  | .base | .rowZero => false
  | .columnOne | .columnTwo => true

def safe (v : Variant) (d : Int) : Prop :=
  d ≠ 0 ∧
    Nat.gcd d.toNat 144 ∈
      (if reverse v then [1,4,9,16,36] else [2,3,6,8,18,24,48,72])

instance (v : Variant) : DecidablePred (safe v) := fun d => by
  unfold safe
  infer_instance

def bump (k : Nat) (p : Cell) : Cell :=
  (p.1, p.2 + if p.1 = 0 then k else 0)

def bumpRect (k : Nat) (r : Rectangle) : List Rectangle :=
  [(r.1.filter (· != 0), r.2), (r.1.filter (· == 0), r.2.map (· + k))]

def rectangles : Variant → List Rectangle
  | .base => baseRectangles
  | .rowZero => baseRectangles.flatMap (bumpRect 1)
  | .columnOne => (baseRectangles.map Prod.swap).flatMap (bumpRect 1)
  | .columnTwo => (baseRectangles.map Prod.swap).flatMap (bumpRect 2)

theorem cover_swap {rs : List Rectangle} {p : Cell} (h : Covers rs p) :
    Covers (rs.map Prod.swap) p.swap := by
  rcases h with ⟨r, hr, hi, hj⟩
  exact ⟨r.swap, List.mem_map.mpr ⟨r, hr, rfl⟩, hj, hi⟩

theorem cover_bump {rs : List Rectangle} {p : Cell} (k : Nat) (h : Covers rs p) :
    Covers (rs.flatMap (bumpRect k)) (bump k p) := by
  rcases h with ⟨r, hr, hi, hj⟩
  by_cases hz : p.1 = 0
  · refine ⟨(r.1.filter (· == 0), r.2.map (· + k)), ?_, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨r, hr, by simp [bumpRect]⟩
    · exact List.mem_filter.mpr ⟨hi, by
        change (p.1 == 0) = true
        rw [hz]
        exact beq_self_eq_true' _⟩
    · simp [bump, hz, hj]
  · refine ⟨(r.1.filter (· != 0), r.2), ?_, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨r, hr, by simp [bumpRect]⟩
    · simp [bump, hz, hi]
    · simpa [bump, hz] using hj

theorem rectangles_cover {v : Variant} {p : Cell} (hp : p ∈ table v) :
    Covers (rectangles v) (oriented (reverse v) p) := by
  cases v with
  | base => exact rectangle_cover hp
  | rowZero =>
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact cover_bump 1 (rectangle_cover hq)
  | columnOne =>
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact cover_bump 1 (cover_swap (rectangle_cover hq))
  | columnTwo =>
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact cover_bump 2 (cover_swap (rectangle_cover hq))


theorem certificate (v : Variant) :
    checkRectangles 144 (reverse v) (safe v) (rectangles v) = true := by
  cases v <;> decide +kernel

theorem no_return (v : Variant) : ¬ Path 144 (table v) 0 0 :=
  no_return_of_rectangles (table_normalized v) (fun _ => rectangles_cover) (certificate v)
    (fun h => h.1 rfl)

theorem literal_ud (v : Variant) : LiteralUD (dictionary 144 (table v)) :=
  Bayonet.literal_ud 144 (table v) (by decide) (table_normalized v) (no_return v)

theorem mixed_words_count (v : Variant) : (mixedWords 144 (table v)).length = 144 := by
  simp [mixedWords, table_count]

theorem dictionary_nodup (v : Variant) : (dictionary 144 (table v)).Nodup :=
  Bayonet.dictionary_nodup 144 (table v) (table_nodup v)

theorem short_literal_count (v : Variant) : (shortLiteral 144 (table v) 12).length = 13 := by
  rw [short_literal_eq _ _ _ (by decide)]
  exact (List.length_map ..).trans (short_count v)

theorem short_literal_published (v : Variant) (w : Word) :
    w ∈ shortLiteral 144 (table v) 12 ↔
      w ∈ (published v).map (fun p => renderToken 144 (.mixed p)) := by
  rw [short_literal_eq _ _ _ (by decide)]
  change w ∈ (short v).map _ ↔ w ∈ (published v).map _
  simp only [List.mem_map, short_published]

theorem complete_bayonet_code (v : Variant) : IsCBC 144 (table v) :=
  ⟨by decide, table_normalized v,
    Bayonet.mixed_words_nodup 144 (table v) (table_nodup v),
    mixed_words_count v, literal_ud v⟩

theorem triangle_violation (v : Variant) : 12 < (shortLiteral 144 (table v) 12).length := by
  rw [short_literal_count]
  decide

end Order144

namespace Order72

open Bayonet

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def A : List Nat := [0,2,4,6]

def L : List Nat :=
  A.flatMap fun i => (List.range 3).map fun j => i + 24 * j

def R : List Nat :=
  [0,8,16].flatMap fun i => [0,9].map (i + ·)

def S : List Nat := R.map fun x => (x + 64) % 72

def C : List Nat :=
  (List.range 3).flatMap fun i => (List.range 4).map fun j => (71 + 3 * i + 18 * j) % 72

def rectangles : List Rectangle :=
  [(A, R.filter (fun x => x != 8 && x != 9)),
   (L.filter (fun x => !(A.contains x)), S.filter (fun x => x != 8 && x != 9)),
   (C, [8]),
   (C.map (fun x => (x + 71) % 72), [9])]

def table : List Cell := rectangles.flatMap rectangleCells

theorem table_nodup : table.Nodup := by decide +kernel
theorem table_count : table.length = 72 := by decide +kernel

theorem table_normalized : ∀ p ∈ table, p.1 < 72 ∧ p.2 < 72 := by decide +kernel

def short (cells : List Cell) : List Cell :=
  cells.filter (fun (i, j) => i + j + 1 ≤ 32)

theorem short_rectangle_counts :
    (rectangles.map (fun r => (short (rectangleCells r)).length)) = [16,8,5,5] := by
  decide +kernel

theorem short_count : (short table).length = 34 := by decide +kernel

def safe (d : Int) : Prop := d ≠ 0 ∧ Nat.gcd d.toNat 72 ∈ [1,8,9]

instance : DecidablePred safe := fun d => by
  unfold safe
  infer_instance

theorem certificate : checkRectangles 72 false safe rectangles = true := by
  decide +kernel

theorem no_return : ¬ Path 72 table 0 0 :=
  no_return_of_rectangles table_normalized (fun _ => rectangle_cover) certificate (fun h => h.1 rfl)

theorem literal_ud : LiteralUD (dictionary 72 table) :=
  Bayonet.literal_ud 72 table (by decide) table_normalized no_return

theorem mixed_words_count : (mixedWords 72 table).length = 72 := by
  simp [mixedWords, table_count]

theorem dictionary_nodup : (dictionary 72 table).Nodup :=
  Bayonet.dictionary_nodup 72 table table_nodup

theorem short_literal_count : (shortLiteral 72 table 32).length = 34 := by
  rw [short_literal_eq _ _ _ (by decide)]
  exact (List.length_map ..).trans short_count

theorem complete_bayonet_code : IsCBC 72 table :=
  ⟨by decide, table_normalized, Bayonet.mixed_words_nodup 72 table table_nodup,
    mixed_words_count, literal_ud⟩

theorem triangle_violation : 32 < (shortLiteral 72 table 32).length := by
  rw [short_literal_count]
  decide

end Order72

#print axioms Bayonet.synchronize
#print axioms Bayonet.literal_ud
#print axioms Order144.complete_bayonet_code
#print axioms Order144.literal_ud
#print axioms Order144.no_return
#print axioms Order144.certificate
#print axioms Order144.mixed_words_count
#print axioms Order144.dictionary_nodup
#print axioms Order144.short_literal_count
#print axioms Order144.short_literal_published
#print axioms Order144.triangle_violation
#print axioms Order72.complete_bayonet_code
#print axioms Order72.literal_ud
#print axioms Order72.no_return
#print axioms Order72.certificate
#print axioms Order72.mixed_words_count
#print axioms Order72.dictionary_nodup
#print axioms Order72.short_literal_count
#print axioms Order72.short_rectangle_counts
#print axioms Order72.triangle_violation
