module

public import SyntacticGroupPreimageRanks.Defs
public import SyntacticGroupPreimageRanks.FreeGroupGraph
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace SyntacticGroupPreimageRanks

/-! ## Basic properties of `evalOpt`, `evalWord`, `pMul`, `syntaxMorph`, and `wordToFree` -/

lemma evalOpt_nil {α Q : Type*} (step : Q → α → Option Q) (o : Option Q) :
    evalOpt step o [] = o := rfl

lemma evalOpt_none {α Q : Type*} (step : Q → α → Option Q) (w : List α) :
    evalOpt step none w = none := by
  cases w <;> rfl

lemma evalOpt_append {α Q : Type*} (step : Q → α → Option Q) (o : Option Q) (u v : List α) :
    evalOpt step o (u ++ v) = evalOpt step (evalOpt step o u) v := by
  induction u generalizing o with
  | nil => rfl
  | cons a us ih =>
    cases o with
    | none => simp [evalOpt, evalOpt_none]
    | some q => exact ih (step q a)

lemma pMul_assoc {Q : Type*} (f g h : Q → Option Q) :
    pMul (pMul f g) h = pMul f (pMul g h) := by
  funext q
  simp only [pMul]
  cases f q <;> rfl

lemma pOne_mul {Q : Type*} (f : Q → Option Q) : pMul pOne f = f := by
  funext q; rfl

lemma pMul_one {Q : Type*} (f : Q → Option Q) : pMul f pOne = f := by
  funext q
  simp only [pMul, pOne]
  cases f q <;> rfl

lemma syntaxMorph_nil {α Q : Type*} (A : PartialDetAuto α Q) :
    syntaxMorph A [] = pOne := rfl

lemma syntaxMorph_append {α Q : Type*} (A : PartialDetAuto α Q) (u v : List α) :
    syntaxMorph A (u ++ v) = pMul (syntaxMorph A u) (syntaxMorph A v) := by
  funext q
  simp only [syntaxMorph, evalWord, pMul, evalOpt_append]
  cases evalOpt A.step (some q) u with
  | none => simp [evalOpt_none]
  | some r => rfl

lemma syntaxMorph_cons {α Q : Type*} (A : PartialDetAuto α Q) (a : α) (w : List α) :
    syntaxMorph A (a :: w) = pMul (fun q => A.step q a) (syntaxMorph A w) := by
  funext q
  simp only [syntaxMorph, evalWord, evalOpt, pMul]
  cases A.step q a with
  | none => exact evalOpt_none A.step w
  | some r => rfl

lemma evalWord_append {α Q : Type*} (A : PartialDetAuto α Q) (q : Q) (u v : List α) :
    evalWord A q (u ++ v) = (evalWord A q u).bind (fun r => evalWord A r v) :=
  congrFun (syntaxMorph_append A u v) q

lemma syntaxMorph_wordPow {α Q : Type*} (A : PartialDetAuto α Q) (w : List α) :
    ∀ k : ℕ, syntaxMorph A (wordPow w k) = Nat.rec pOne (fun _ acc => pMul (syntaxMorph A w) acc) k
  | 0 => rfl
  | k + 1 => by
    simp only [wordPow, syntaxMorph_append, syntaxMorph_wordPow A w k]

lemma wordToFree_nil {α : Type*} : wordToFree ([] : List α) = 1 := rfl

lemma wordToFree_append {α : Type*} (u v : List α) :
    wordToFree (u ++ v) = wordToFree u * wordToFree v := by
  simp [wordToFree, List.map_append, List.prod_append]

lemma wordToFree_cons {α : Type*} (a : α) (w : List α) :
    wordToFree (a :: w) = FreeGroup.of a * wordToFree w := by
  simp [wordToFree]

lemma wordToFree_wordPow {α : Type*} (w : List α) :
    ∀ k : ℕ, wordToFree (wordPow w k) = (wordToFree w) ^ k
  | 0 => by simp [wordPow, wordToFree]
  | k + 1 => by simp [wordPow, wordToFree_append, wordToFree_wordPow w k, pow_succ']

lemma wordToFree_replicate {α : Type*} (a : α) (k : ℕ) :
    wordToFree (List.replicate k a) = (FreeGroup.of a) ^ k := by
  induction k with
  | zero => simp [wordToFree]
  | succ k ih =>
    rw [List.replicate_succ, wordToFree_cons, ih, pow_succ']

/-! ## `starSet` basics and prefix-code factorization -/

lemma nil_mem_starSet {α : Type*} (X : Set (List α)) : [] ∈ starSet X :=
  ⟨[], fun _ h => by simp at h, rfl⟩

lemma mem_starSet_of_mem {α : Type*} {X : Set (List α)} {w : List α} (hw : w ∈ X) :
    w ∈ starSet X :=
  ⟨[w], fun u hu => by simp at hu; rwa [hu], by simp⟩

lemma append_mem_starSet {α : Type*} {X : Set (List α)} {u v : List α}
    (hu : u ∈ starSet X) (hv : v ∈ starSet X) : u ++ v ∈ starSet X := by
  obtain ⟨lu, hlu, rfl⟩ := hu
  obtain ⟨lv, hlv, rfl⟩ := hv
  refine ⟨lu ++ lv, fun w hw => ?_, List.flatten_append⟩
  rcases List.mem_append.mp hw with h | h
  · exact hlu w h
  · exact hlv w h

/-- In a prefix code, if `u ∈ X*` and `u ++ v ∈ X*`, then `v ∈ X*`. -/
lemma prefixCode_star_right_cancel {α : Type*} {X : Set (List α)}
    (hcode : IsPrefixCode X) {u v : List α}
    (hu : u ∈ starSet X) (huv : u ++ v ∈ starSet X) : v ∈ starSet X := by
  obtain ⟨lu, hlu, rfl⟩ := hu
  induction lu generalizing v with
  | nil => simpa using huv
  | cons x xs ih =>
    obtain ⟨lv, hlv, hflat⟩ := huv
    cases lv with
    | nil =>
      simp only [List.flatten_nil] at hflat
      have hxne : x ≠ [] := hcode.1 x (hlu x (List.mem_cons_self ..))
      have : x ++ (xs.flatten ++ v) = [] := by simpa [List.append_assoc] using hflat.symm
      exact (hxne (List.append_eq_nil_iff.mp this).1).elim
    | cons y ys =>
      have hx : x ∈ X := hlu x (List.mem_cons_self ..)
      have hy : y ∈ X := hlv y (List.mem_cons_self ..)
      have heq : x ++ (xs.flatten ++ v) = y ++ ys.flatten := by
        simpa [List.append_assoc] using hflat.symm
      have hxy : x = y := by
        rcases List.append_eq_append_iff.mp heq with ⟨c, h1, _⟩ | ⟨c, h1, _⟩
        · exact (hcode.2 x hx y hy ⟨c, h1.symm⟩)
        · exact (hcode.2 y hy x hx ⟨c, h1.symm⟩).symm
      subst hxy
      have htail : xs.flatten ++ v = ys.flatten := List.append_cancel_left heq
      exact ih (fun w hw => hlu w (List.mem_cons_of_mem x hw))
        ⟨ys, fun w hw => hlv w (List.mem_cons_of_mem x hw), htail.symm⟩

/-- The finite set of all proper prefixes of codewords in `X`. -/
def properPrefixes {α : Type*} [DecidableEq α] (X : Finset (List α)) : Finset (List α) :=
  X.biUnion fun x => (Finset.range x.length).image fun k => x.take k

lemma mem_properPrefixes_iff {α : Type*} [DecidableEq α] {X : Finset (List α)} {p : List α} :
    p ∈ properPrefixes X ↔ ∃ x ∈ X, p <+: x ∧ p.length < x.length := by
  simp only [properPrefixes, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨x, hx, k, hk, rfl⟩
    refine ⟨x, hx, List.take_prefix k x, ?_⟩
    rw [List.length_take, Nat.min_eq_left hk.le]
    exact hk
  · rintro ⟨x, hx, ⟨t, hxt⟩, hlt⟩
    refine ⟨x, hx, p.length, hlt, ?_⟩
    rw [← hxt]
    simp

lemma nil_mem_properPrefixes {α : Type*} [DecidableEq α] {X : Finset (List α)}
    (hXne : X.Nonempty) (hcode : IsPrefixCode (X : Set (List α))) :
    [] ∈ properPrefixes X := by
  obtain ⟨x, hx⟩ := hXne
  refine mem_properPrefixes_iff.mpr ⟨x, hx, List.nil_prefix, ?_⟩
  exact List.length_pos_of_ne_nil (hcode.1 x hx)

lemma prefixCode_disjoint_properPrefixes {α : Type*} [DecidableEq α] {X : Finset (List α)}
    (hcode : IsPrefixCode (X : Set (List α))) :
    Disjoint (properPrefixes X) X := by
  rw [Finset.disjoint_left]
  intro p hp hX
  obtain ⟨x, hx, hpx, hlt⟩ := mem_properPrefixes_iff.mp hp
  have heq : p = x := hcode.2 p hX x hx hpx
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

lemma prefixCode_extend_mem_properPrefixes_or_X {α : Type*} [DecidableEq α]
    {X : Finset (List α)} (hcode : IsPrefixCode (X : Set (List α)))
    {p : List α} {a : α} {v : List α}
    (hp : p ∈ properPrefixes X) (hmem : p ++ (a :: v) ∈ starSet (X : Set (List α))) :
    p ++ [a] ∈ properPrefixes X ∨ p ++ [a] ∈ X := by
  obtain ⟨x, hx, hpx, hpx_lt⟩ := mem_properPrefixes_iff.mp hp
  obtain ⟨l, hl, hflat⟩ := hmem
  cases l with
  | nil =>
    simp at hflat
  | cons y ys =>
    have hy : y ∈ X := hl y (List.mem_cons_self ..)
    have hpy_or_yp : y <+: p ∨ p <+: y := by
      have h1 : y <+: p ++ (a :: v) := ⟨ys.flatten, hflat⟩
      have h2 : p <+: p ++ (a :: v) := ⟨a :: v, rfl⟩
      exact List.prefix_or_prefix_of_prefix h1 h2
    have hpy : p <+: y := by
      rcases hpy_or_yp with hyp | hpy
      · have hyx : y <+: x := hyp.trans hpx
        have heq : y = x := hcode.2 y hy x hx hyx
        rw [heq] at hyp
        have hle : x.length ≤ p.length := hyp.length_le
        omega
      · exact hpy
    have hlen_lt : p.length < y.length := by
      by_contra hge
      have hlen_eq : p.length = y.length := Nat.le_antisymm hpy.length_le (Nat.le_of_not_lt hge)
      obtain ⟨t, ht⟩ := hpy
      have ht_nil : t = [] := by
        have hlen := congrArg List.length ht
        rw [List.length_append] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      rw [ht_nil, List.append_nil] at ht
      have heq : y = x := hcode.2 y hy x hx (ht ▸ hpx)
      rw [ht, heq] at hpx_lt
      exact Nat.lt_irrefl _ hpx_lt
    obtain ⟨t, ht⟩ := hpy
    have hflat' : p ++ (a :: v) = p ++ (t ++ ys.flatten) := by
      calc p ++ (a :: v) = y ++ ys.flatten := hflat.symm
        _ = (p ++ t) ++ ys.flatten := by rw [ht]
        _ = p ++ (t ++ ys.flatten) := List.append_assoc p t ys.flatten
    have htv : a :: v = t ++ ys.flatten := List.append_cancel_left hflat'
    cases t with
    | nil =>
      rw [List.append_nil] at ht
      have := congrArg List.length ht
      omega
    | cons b bs =>
      have hba : b = a := by
        simp only [List.cons_append, List.cons.injEq] at htv
        exact htv.1.symm
      rw [hba] at ht
      have hpa_pref : p ++ [a] <+: y := ⟨bs, by rw [← ht]; simp [List.append_assoc]⟩
      by_cases hlen : (p ++ [a]).length < y.length
      · left; exact mem_properPrefixes_iff.mpr ⟨y, hy, hpa_pref, hlen⟩
      · right
        obtain ⟨r, hr⟩ := hpa_pref
        have hr_nil : r = [] := by
          have hrl := congrArg List.length hr
          rw [List.length_append] at hrl
          exact List.eq_nil_of_length_eq_zero (by omega)
        rw [hr_nil, List.append_nil] at hr
        rwa [hr]

/-- Transition function of the canonical proper-prefix decoder of `X`. -/
def prefixStep {α : Type*} [DecidableEq α] (X : Finset (List α))
    (p : properPrefixes X) (a : α) : Option (properPrefixes X) :=
  if _hX : p.1 ++ [a] ∈ X then
    -- Since `p ∈ properPrefixes X`, `X` is nonempty and `[] ∈ properPrefixes X`
    if h0 : [] ∈ properPrefixes X then some ⟨[], h0⟩ else none
  else if hP : p.1 ++ [a] ∈ properPrefixes X then
    some ⟨p.1 ++ [a], hP⟩
  else none

/-- The canonical proper-prefix decoder of a nonempty finite prefix code `X`. -/
def prefixDecoder {α : Type*} [DecidableEq α] (X : Finset (List α))
    (hXne : X.Nonempty) (hcode : IsPrefixCode (X : Set (List α))) :
    PartialDetAuto α (properPrefixes X) where
  step := prefixStep X
  start := ⟨[], nil_mem_properPrefixes hXne hcode⟩
  accept p := p.1 = []

lemma prefixDecoder_eval_of_mem_proper {α : Type*} [DecidableEq α] (X : Finset (List α))
    (hXne : X.Nonempty) (hcode : IsPrefixCode (X : Set (List α)))
    (p : properPrefixes X) :
    evalWord (prefixDecoder X hXne hcode) (prefixDecoder X hXne hcode).start p.1 = some p := by
  have hgen : ∀ (w : List α) (hw : w ∈ properPrefixes X),
      evalWord (prefixDecoder X hXne hcode) (prefixDecoder X hXne hcode).start w = some ⟨w, hw⟩ := by
    intro w
    induction w using List.reverseRecOn with
    | nil => intro hw; rfl
    | append_singleton u a ih =>
      intro hw
      obtain ⟨x, hx, ⟨t, hxt⟩, hlt⟩ := mem_properPrefixes_iff.mp hw
      have hu : u ∈ properPrefixes X :=
        mem_properPrefixes_iff.mpr ⟨x, hx, ⟨a :: t, by simpa [List.append_assoc] using hxt⟩,
          by simp at hlt ⊢; omega⟩
      have hnotX : u ++ [a] ∉ X := Finset.disjoint_left.mp (prefixCode_disjoint_properPrefixes hcode) hw
      rw [evalWord_append, ih hu]
      simp [evalWord, evalOpt, prefixDecoder, prefixStep, hnotX, hw]
  exact hgen p.1 p.2

lemma prefixDecoder_coacc {α : Type*} [DecidableEq α] (X : Finset (List α))
    (hXne : X.Nonempty) (hcode : IsPrefixCode (X : Set (List α)))
    (p : properPrefixes X) :
    ∃ v : List α, acceptsFrom (prefixDecoder X hXne hcode) p v := by
  obtain ⟨x, hx, ⟨t, hxt⟩, hlt⟩ := mem_properPrefixes_iff.mp p.2
  refine ⟨t, (prefixDecoder X hXne hcode).start, ?_, rfl⟩
  have h0 : [] ∈ properPrefixes X := nil_mem_properPrefixes hXne hcode
  have hgen : ∀ (u r : List α) (hu : u ∈ properPrefixes X),
      u ++ r ∈ X →
      evalWord (prefixDecoder X hXne hcode) ⟨u, hu⟩ r = some ⟨[], h0⟩ := by
    intro u r
    induction r generalizing u with
    | nil =>
      intro hu hr
      simp at hr
      exact (Finset.disjoint_left.mp (prefixCode_disjoint_properPrefixes hcode) hu hr).elim
    | cons a rs ih =>
      intro hu hr
      cases rs with
      | nil =>
        have hX : u ++ [a] ∈ X := by simpa using hr
        simp [evalWord, evalOpt, prefixDecoder, prefixStep, hX, h0]
      | cons b bs =>
        have hP : u ++ [a] ∈ properPrefixes X :=
          mem_properPrefixes_iff.mpr ⟨u ++ (a :: b :: bs), hr,
            ⟨b :: bs, by simp [List.append_assoc]⟩, by simp⟩
        have hnotX : u ++ [a] ∉ X :=
          Finset.disjoint_left.mp (prefixCode_disjoint_properPrefixes hcode) hP
        change evalOpt (prefixStep X) (prefixStep X ⟨u, hu⟩ a) (b :: bs) = some ⟨[], h0⟩
        rw [show prefixStep X ⟨u, hu⟩ a = some ⟨u ++ [a], hP⟩ by
          simp [prefixStep, hnotX, hP]]
        exact ih (u ++ [a]) hP (by simpa [List.append_assoc] using hr)
  exact hgen p.1 t p.2 (by rwa [hxt])

lemma prefixDecoder_eval_star_inv {α : Type*} [DecidableEq α] (X : Finset (List α))
    (hXne : X.Nonempty) (hcode : IsPrefixCode (X : Set (List α)))
    (p : properPrefixes X) (w : List α) (q : properPrefixes X)
    (heval : evalWord (prefixDecoder X hXne hcode) p w = some q) :
    ∃ s ∈ starSet (X : Set (List α)), p.1 ++ w = s ++ q.1 := by
  have h0 : [] ∈ properPrefixes X := nil_mem_properPrefixes hXne hcode
  induction w generalizing p with
  | nil =>
    simp [evalWord, evalOpt] at heval
    subst heval
    exact ⟨[], nil_mem_starSet _, by simp⟩
  | cons a ws ih =>
    change evalOpt (prefixStep X) (prefixStep X p a) ws = some q at heval
    by_cases hX : p.1 ++ [a] ∈ X
    · rw [show prefixStep X p a = some ⟨[], h0⟩ by simp [prefixStep, hX, h0]] at heval
      obtain ⟨s, hs, hsq⟩ := ih ⟨[], h0⟩ heval
      refine ⟨(p.1 ++ [a]) ++ s, append_mem_starSet (mem_starSet_of_mem hX) hs, ?_⟩
      simp only [List.append_assoc, List.singleton_append, List.nil_append] at hsq ⊢
      exact congrArg (p.1 ++ a :: ·) hsq
    · by_cases hP : p.1 ++ [a] ∈ properPrefixes X
      · rw [show prefixStep X p a = some ⟨p.1 ++ [a], hP⟩ by simp [prefixStep, hX, hP]] at heval
        obtain ⟨s, hs, hsq⟩ := ih ⟨p.1 ++ [a], hP⟩ heval
        refine ⟨s, hs, ?_⟩
        simpa [List.append_assoc] using hsq
      · rw [show prefixStep X p a = none by simp [prefixStep, hX, hP], evalOpt_none] at heval
        exact nomatch heval

lemma prefixDecoder_eval_of_codeword {α : Type*} [DecidableEq α] (X : Finset (List α))
    (hXne : X.Nonempty) (hcode : IsPrefixCode (X : Set (List α)))
    {x : List α} (hx : x ∈ X) :
    evalWord (prefixDecoder X hXne hcode) (prefixDecoder X hXne hcode).start x =
      some (prefixDecoder X hXne hcode).start := by
  have h0 : [] ∈ properPrefixes X := nil_mem_properPrefixes hXne hcode
  have hgen : ∀ (u r : List α) (hu : u ∈ properPrefixes X), u ++ r = x →
      evalWord (prefixDecoder X hXne hcode) ⟨u, hu⟩ r = some ⟨[], h0⟩ := by
    intro u r
    induction r generalizing u with
    | nil =>
      intro hu hr; simp at hr; subst hr
      exact (Finset.disjoint_left.mp (prefixCode_disjoint_properPrefixes hcode) hu hx).elim
    | cons a rs ih =>
      intro hu hr
      cases rs with
      | nil =>
        have hX' : u ++ [a] ∈ X := by simpa [hr] using hx
        simp [evalWord, evalOpt, prefixDecoder, prefixStep, hX', h0]
      | cons b bs =>
        have hP : u ++ [a] ∈ properPrefixes X :=
          mem_properPrefixes_iff.mpr ⟨x, hx, ⟨b :: bs, by rw [← hr]; simp [List.append_assoc]⟩,
            by rw [← hr]; simp⟩
        have hnotX : u ++ [a] ∉ X :=
          Finset.disjoint_left.mp (prefixCode_disjoint_properPrefixes hcode) hP
        change evalOpt (prefixStep X) (prefixStep X ⟨u, hu⟩ a) (b :: bs) = some ⟨[], h0⟩
        rw [show prefixStep X ⟨u, hu⟩ a = some ⟨u ++ [a], hP⟩ by simp [prefixStep, hnotX, hP]]
        exact ih (u ++ [a]) hP (by simpa [List.append_assoc] using hr)
  exact hgen [] x h0 (by simp)

lemma prefixDecoder_recognizes {α : Type*} [DecidableEq α] (X : Finset (List α))
    (hXne : X.Nonempty) (hcode : IsPrefixCode (X : Set (List α))) (w : List α) :
    acceptsFrom (prefixDecoder X hXne hcode) (prefixDecoder X hXne hcode).start w ↔
      w ∈ starSet (X : Set (List α)) := by
  constructor
  · rintro ⟨qf, hqf, hacc⟩
    obtain ⟨s, hs, hsq⟩ := prefixDecoder_eval_star_inv X hXne hcode _ w qf hqf
    change qf.1 = [] at hacc
    rw [hacc, List.append_nil] at hsq
    change [] ++ w = s at hsq
    rw [List.nil_append] at hsq
    rwa [hsq]
  · rintro ⟨l, hl, rfl⟩
    refine ⟨(prefixDecoder X hXne hcode).start, ?_, rfl⟩
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatten_cons, evalWord_append,
        prefixDecoder_eval_of_codeword X hXne hcode (hl x (List.mem_cons_self ..)),
        Option.bind_some]
      exact ih (fun u hu => hl u (List.mem_cons_of_mem x hu))

/-- Outgoing degree of a state `q` in a partial deterministic automaton. -/
noncomputable def outDeg {α Q : Type*} [Fintype α] (A : PartialDetAuto α Q) (q : Q) : ℕ :=
  letI := Classical.decPred (fun a : α => (A.step q a).isSome)
  (Finset.univ.filter fun a : α => (A.step q a).isSome).card

/-- Double counting in the proper-prefix tree: `∑_{p ∈ P(X)} (deg⁺(p) - 1) = |X| - 1`. -/
theorem prefixDecoder_branch_sum {α : Type*} [Fintype α] [DecidableEq α]
    (X : Finset (List α)) (hXne : X.Nonempty) (hcode : IsPrefixCode (X : Set (List α))) :
    ∑ p : properPrefixes X, (outDeg (prefixDecoder X hXne hcode) p - 1) = X.card - 1 := by
  classical
  have h0 : [] ∈ properPrefixes X := nil_mem_properPrefixes hXne hcode
  let P := properPrefixes X
  have hdisj : Disjoint P X := prefixCode_disjoint_properPrefixes hcode
  let U : Finset (List α) := P ∪ X
  -- Every state has outDeg ≥ 1 (by coaccessibility)
  have hdeg_pos : ∀ p : P, 1 ≤ outDeg (prefixDecoder X hXne hcode) p := by
    intro p
    obtain ⟨x, hx, ⟨t, hxt⟩, hlt⟩ := mem_properPrefixes_iff.mp p.2
    cases t with
    | nil =>
      rw [List.append_nil] at hxt; subst hxt; omega
    | cons a as =>
      have hsome : ((prefixDecoder X hXne hcode).step p a).isSome = true := by
        cases as with
        | nil =>
          have hX' : p.1 ++ [a] ∈ X := by simpa [hxt] using hx
          simp [prefixDecoder, prefixStep, hX', h0]
        | cons b bs =>
          have hP' : p.1 ++ [a] ∈ P :=
            mem_properPrefixes_iff.mpr ⟨x, hx, ⟨b :: bs, by rw [← hxt]; simp [List.append_assoc]⟩,
              by rw [← hxt]; simp⟩
          have hnotX : p.1 ++ [a] ∉ X := Finset.disjoint_left.mp hdisj hP'
          simp [prefixDecoder, prefixStep, hnotX, show p.1 ++ [a] ∈ properPrefixes X from hP']
      exact Finset.card_pos.mpr ⟨a, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hsome⟩
  -- Bijection between enabled edges `(p, a)` and `U.erase []`
  let edges : Finset (P × α) :=
    Finset.univ.filter fun e => ((prefixDecoder X hXne hcode).step e.1 e.2).isSome
  have hbij : edges.card = (U.erase []).card := by
    refine Finset.card_bij (fun e _ => e.1.1 ++ [e.2]) ?_ ?_ ?_
    · intro e he
      have hsome := (Finset.mem_filter.mp he).2
      rw [Finset.mem_erase]
      refine ⟨by simp, ?_⟩
      unfold prefixDecoder prefixStep at hsome
      dsimp at hsome
      by_cases hX' : e.1.1 ++ [e.2] ∈ X
      · exact Finset.mem_union_right P hX'
      · by_cases hP' : e.1.1 ++ [e.2] ∈ P
        · exact Finset.mem_union_left X hP'
        · have hnotP : e.1.1 ++ [e.2] ∉ properPrefixes X := hP'
          simp [hX', hnotP] at hsome
    · intro e₁ _ e₂ _ heq
      have hsplit := List.append_inj_right' heq (by simp)
      have hleft := List.append_inj_left' heq (by simp)
      simp only [List.singleton_inj] at hsplit
      exact Prod.ext (Subtype.ext hleft) hsplit
    · intro w hw
      rw [Finset.mem_erase] at hw
      obtain ⟨hwne, hwU⟩ := hw
      have ⟨u, a, hua⟩ : ∃ u a, u ++ [a] = w :=
        ⟨w.dropLast, w.getLast hwne, List.dropLast_append_getLast hwne⟩
      subst hua
      have huP : u ∈ P := by
        rcases Finset.mem_union.mp hwU with hP' | hX'
        · obtain ⟨x, hx, ⟨t, hxt⟩, hlt⟩ := mem_properPrefixes_iff.mp hP'
          exact mem_properPrefixes_iff.mpr ⟨x, hx, ⟨a :: t, by simpa [List.append_assoc] using hxt⟩,
            by simp at hlt ⊢; omega⟩
        · exact mem_properPrefixes_iff.mpr ⟨u ++ [a], hX', ⟨[a], rfl⟩, by simp⟩
      have hsome : ((prefixDecoder X hXne hcode).step ⟨u, huP⟩ a).isSome = true := by
        rcases Finset.mem_union.mp hwU with hP' | hX'
        · have hnotX : u ++ [a] ∉ X := Finset.disjoint_left.mp hdisj hP'
          simp [prefixDecoder, prefixStep, hnotX, show u ++ [a] ∈ properPrefixes X from hP']
        · simp [prefixDecoder, prefixStep, hX', h0]
      exact ⟨(⟨u, huP⟩, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsome⟩, rfl⟩
  have hsum_edges : ∑ p : P, outDeg (prefixDecoder X hXne hcode) p = edges.card := by
    let fiber : P → Finset (P × α) := fun p =>
      (Finset.univ.filter fun a : α => ((prefixDecoder X hXne hcode).step p a).isSome).map
        ⟨fun a => (p, a), Prod.mk_right_injective p⟩
    have : edges = Finset.univ.biUnion fiber := by
      ext ⟨p, a⟩
      simp [edges, fiber]
    rw [this, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [fiber]
      rw [Finset.card_map]
      unfold outDeg
      congr 1
      ext a; simp
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun, fiber]
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at h1 h2
      obtain ⟨a₁, _, rfl⟩ := h1
      obtain ⟨a₂, _, h2eq⟩ := h2
      exact hne (congrArg Prod.fst h2eq).symm
  have hcard_U : (U.erase []).card = P.card + X.card - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_union_left X h0), Finset.card_union_of_disjoint hdisj]
  have hsub_sum : ∑ p : P, (outDeg (prefixDecoder X hXne hcode) p - 1) + P.card =
      ∑ p : P, outDeg (prefixDecoder X hXne hcode) p := by
    calc ∑ p : P, (outDeg (prefixDecoder X hXne hcode) p - 1) + P.card
        = ∑ p : P, (outDeg (prefixDecoder X hXne hcode) p - 1) + ∑ _p : P, 1 := by
          simp
      _ = ∑ p : P, (outDeg (prefixDecoder X hXne hcode) p - 1 + 1) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ p : P, outDeg (prefixDecoder X hXne hcode) p :=
          Finset.sum_congr rfl fun p _ => Nat.sub_add_cancel (hdeg_pos p)
  rw [hsum_edges, hbij, hcard_U] at hsub_sum
  have hPpos : 1 ≤ P.card := Finset.card_pos.mpr ⟨[], h0⟩
  have hXpos : 1 ≤ X.card := Finset.card_pos.mpr hXne
  change ∑ p : P, (outDeg (prefixDecoder X hXne hcode) p - 1) = X.card - 1
  omega

/-! ## Any trim minimal decoder for `X*` is finite, has unique accept state, and satisfies `∑ c_q ≤ |X| - 1` -/

/-- Any state `q` of a trim minimal decoder `A` for a finite prefix code `X*` is reached
by some proper prefix `p ∈ properPrefixes X`, and `A.accept q ↔ q = A.start`. -/
theorem trimMinimal_of_prefixCode_props {α Q : Type*} [Fintype α] [DecidableEq α]
    (X : Finset (List α)) (hXne : X.Nonempty) (hcode : IsPrefixCode (X : Set (List α)))
    (A : PartialDetAuto α Q) (htrim : IsTrimMinimalFor A (X : Set (List α))) :
    (∀ q : Q, A.accept q ↔ q = A.start) ∧
    (∀ p : properPrefixes X, (evalWord A A.start p.1).isSome = true) ∧
    (∀ q : Q, ∃ p : properPrefixes X, evalWord A A.start p.1 = some q) ∧
    Finite Q ∧
    (∀ q : Q, 1 ≤ outDeg A q) ∧
    (∀ [Fintype Q], ∑ q : Q, (outDeg A q - 1) ≤ X.card - 1) := by
  classical
  have ⟨hacc, hcoacc, hrec, hmin⟩ := htrim
  -- 1. Every accepting state equals `A.start`
  have huniq_acc : ∀ q : Q, A.accept q ↔ q = A.start := by
    intro q
    constructor
    · intro hq
      obtain ⟨u, hu⟩ := hacc q
      have huX : u ∈ starSet (X : Set (List α)) := (hrec u).mp ⟨q, hu, hq⟩
      refine hmin q A.start fun v => ?_
      have hv_eq : acceptsFrom A q v ↔ u ++ v ∈ starSet (X : Set (List α)) := by
        rw [← hrec (u ++ v)]
        simp [acceptsFrom, evalWord_append, hu]
      have hs_eq : acceptsFrom A A.start v ↔ v ∈ starSet (X : Set (List α)) := hrec v
      rw [hv_eq, hs_eq]
      exact ⟨prefixCode_star_right_cancel hcode huX, append_mem_starSet huX⟩
    · rintro rfl
      have : acceptsFrom A A.start [] := (hrec []).mpr (nil_mem_starSet _)
      obtain ⟨qf, hqf, haccf⟩ := this
      simp [evalWord, evalOpt] at hqf
      rwa [hqf]
  -- 2. Every proper prefix is defined in `A` from `A.start`
  have hpref_def : ∀ p : properPrefixes X, (evalWord A A.start p.1).isSome = true := by
    intro p
    obtain ⟨x, hx, ⟨t, hxt⟩, _⟩ := mem_properPrefixes_iff.mp p.2
    have hx_acc : acceptsFrom A A.start x := (hrec x).mpr (mem_starSet_of_mem hx)
    obtain ⟨qf, hqf, _⟩ := hx_acc
    rw [← hxt, evalWord_append] at hqf
    cases hp_eval : evalWord A A.start p.1 with
    | none => rw [hp_eval] at hqf; simp at hqf
    | some r => rfl
  -- 3. Map `π : properPrefixes X → Q`
  let π : properPrefixes X → Q := fun p =>
    (evalWord A A.start p.1).get (hpref_def p)
  have hπ_eval : ∀ p : properPrefixes X, evalWord A A.start p.1 = some (π p) := fun p =>
    (Option.some_get (hpref_def p)).symm
  -- 4. Surjectivity of `π`: strip `X*` prefixes using `prefixDecoder`
  have hπ_surj : ∀ q : Q, ∃ p : properPrefixes X, evalWord A A.start p.1 = some q := by
    intro q
    obtain ⟨u, hu⟩ := hacc q
    obtain ⟨v, qf, hqv, haccf⟩ := hcoacc q
    have huvX : u ++ v ∈ starSet (X : Set (List α)) :=
      (hrec (u ++ v)).mp ⟨qf, by simp [evalWord_append, hu, hqv], haccf⟩
    obtain ⟨qP, hqP_eval, _⟩ := (prefixDecoder_recognizes X hXne hcode (u ++ v)).mpr huvX
    rw [evalWord_append] at hqP_eval
    cases hp : evalWord (prefixDecoder X hXne hcode) (prefixDecoder X hXne hcode).start u with
    | none => rw [hp] at hqP_eval; simp at hqP_eval
    | some p =>
      obtain ⟨s, hs, hsq⟩ := prefixDecoder_eval_star_inv X hXne hcode _ u p hp
      change [] ++ u = s ++ p.1 at hsq
      rw [List.nil_append] at hsq
      have hs_eval : evalWord A A.start s = some A.start := by
        obtain ⟨qf', hqf', haccf'⟩ := (hrec s).mpr hs
        rw [(huniq_acc qf').mp haccf'] at hqf'
        exact hqf'
      rw [hsq, evalWord_append, hs_eval, Option.bind_some] at hu
      exact ⟨p, hu⟩
  -- 5. Finiteness of `Q`
  have hfinQ : Finite Q := by
    have hsurj : Function.Surjective π := fun q => by
      obtain ⟨p, hp⟩ := hπ_surj q
      refine ⟨p, ?_⟩
      have := (hπ_eval p).symm.trans hp
      exact Option.some.inj this
    exact Finite.of_surjective π hsurj
  -- 6. Enabled letters agree along `π`
  have hstep_iff : ∀ (p : properPrefixes X) (a : α),
      (A.step (π p) a).isSome = ((prefixDecoder X hXne hcode).step p a).isSome := by
    intro p a
    apply Bool.eq_iff_iff.mpr
    simp only [Option.isSome_iff_exists]
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨v, qf, hqv, haccf⟩ := hcoacc q
      have hmem : p.1 ++ (a :: v) ∈ starSet (X : Set (List α)) := by
        refine (hrec _).mp ⟨qf, ?_, haccf⟩
        rw [evalWord_append, hπ_eval p, Option.bind_some]
        change evalOpt A.step (A.step (π p) a) v = some qf
        rw [hq]
        exact hqv
      rcases prefixCode_extend_mem_properPrefixes_or_X hcode p.2 hmem with hP' | hX'
      · have hnotX : p.1 ++ [a] ∉ X :=
          Finset.disjoint_left.mp (prefixCode_disjoint_properPrefixes hcode) hP'
        exact ⟨⟨p.1 ++ [a], hP'⟩, by simp [prefixDecoder, prefixStep, hnotX, hP']⟩
      · exact ⟨(prefixDecoder X hXne hcode).start, by
          simp [prefixDecoder, prefixStep, hX', nil_mem_properPrefixes hXne hcode]⟩
    · rintro ⟨p', hp'⟩
      obtain ⟨v, qf, hqv, haccf⟩ := prefixDecoder_coacc X hXne hcode p'
      have hmem : p.1 ++ (a :: v) ∈ starSet (X : Set (List α)) := by
        refine (prefixDecoder_recognizes X hXne hcode _).mp ⟨qf, ?_, haccf⟩
        rw [evalWord_append, prefixDecoder_eval_of_mem_proper X hXne hcode p, Option.bind_some]
        change evalOpt (prefixStep X) (prefixStep X p a) v = some qf
        change prefixStep X p a = some p' at hp'
        rw [hp']
        exact hqv
      obtain ⟨qf', hqf', _⟩ := (hrec _).mpr hmem
      rw [evalWord_append, hπ_eval p, Option.bind_some] at hqf'
      change evalOpt A.step (A.step (π p) a) v = some qf' at hqf'
      cases hs : A.step (π p) a with
      | none => rw [hs, evalOpt_none] at hqf'; exact nomatch hqf'
      | some r => exact ⟨r, rfl⟩
  have hdeg_eq : ∀ p : properPrefixes X,
      outDeg A (π p) = outDeg (prefixDecoder X hXne hcode) p := by
    intro p
    unfold outDeg
    congr 1
    ext a
    simp [hstep_iff p a]
  -- 7. Every state has `outDeg ≥ 1`
  have hdeg_pos' : ∀ q : Q, 1 ≤ outDeg A q := by
    intro q
    obtain ⟨p, hp⟩ := hπ_surj q
    have hq_eq : π p = q := Option.some.inj ((hπ_eval p).symm.trans hp)
    rw [← hq_eq, hdeg_eq p]
    obtain ⟨x, hx, ⟨t, hxt⟩, hlt⟩ := mem_properPrefixes_iff.mp p.2
    cases t with
    | nil => rw [List.append_nil] at hxt; subst hxt; omega
    | cons a as =>
      have h0 : [] ∈ properPrefixes X := nil_mem_properPrefixes hXne hcode
      have hsome : ((prefixDecoder X hXne hcode).step p a).isSome = true := by
        cases as with
        | nil =>
          have hX' : p.1 ++ [a] ∈ X := by simpa [hxt] using hx
          simp [prefixDecoder, prefixStep, hX', h0]
        | cons b bs =>
          have hP' : p.1 ++ [a] ∈ properPrefixes X :=
            mem_properPrefixes_iff.mpr ⟨x, hx, ⟨b :: bs, by rw [← hxt]; simp [List.append_assoc]⟩,
              by rw [← hxt]; simp⟩
          have hnotX : p.1 ++ [a] ∉ X :=
            Finset.disjoint_left.mp (prefixCode_disjoint_properPrefixes hcode) hP'
          simp [prefixDecoder, prefixStep, hnotX, hP']
      exact Finset.card_pos.mpr ⟨a, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hsome⟩
  refine ⟨huniq_acc, hpref_def, hπ_surj, hfinQ, hdeg_pos', ?_⟩
  intro _
  choose s hs using fun q : Q => show ∃ p : properPrefixes X, π p = q from by
    obtain ⟨p, hp⟩ := hπ_surj q
    exact ⟨p, Option.some.inj ((hπ_eval p).symm.trans hp)⟩
  have hsinj : Function.Injective s := fun q₁ q₂ h => by
    have := congrArg π h
    rwa [hs q₁, hs q₂] at this
  calc ∑ q : Q, (outDeg A q - 1)
      = ∑ q : Q, (outDeg (prefixDecoder X hXne hcode) (s q) - 1) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← hs q, hdeg_eq (s q), hs q]
    _ = ∑ p ∈ Finset.univ.image s, (outDeg (prefixDecoder X hXne hcode) p - 1) := by
        rw [Finset.sum_image (fun q₁ _ q₂ _ h => hsinj h)]
    _ ≤ ∑ p : properPrefixes X, (outDeg (prefixDecoder X hXne hcode) p - 1) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = X.card - 1 := prefixDecoder_branch_sum X hXne hcode

/-- Existence of a finite trim minimal partial deterministic automaton recognizing `X*`. -/
theorem exists_trimMinimalFor {α : Type*} [Fintype α] [DecidableEq α]
    (X : Finset (List α)) (hXne : X.Nonempty) (hcode : IsPrefixCode (X : Set (List α))) :
    ∃ (Q : Type) (_ : Fintype Q) (A : PartialDetAuto α Q),
      IsTrimMinimalFor A (X : Set (List α)) := by
  classical
  let P := prefixDecoder X hXne hcode
  let r : Setoid (properPrefixes X) :=
    { r := fun p q => ∀ v : List α, acceptsFrom P p v ↔ acceptsFrom P q v
      iseqv := ⟨fun _ _ => Iff.rfl, fun h v => (h v).symm, fun h₁ h₂ v => (h₁ v).trans (h₂ v)⟩ }
  let Qmin := Quotient r
  have hstep_compat : ∀ {p q : properPrefixes X}, r.r p q → ∀ a : α,
      Option.map (Quotient.mk r) (P.step p a) = Option.map (Quotient.mk r) (P.step q a) := by
    intro p q hpq a
    cases hp : P.step p a with
    | none =>
      cases hq : P.step q a with
      | none => rfl
      | some q' =>
        obtain ⟨v, hv⟩ := prefixDecoder_coacc X hXne hcode q'
        have haccq : acceptsFrom P q (a :: v) := by
          obtain ⟨qf, hqf, haccf⟩ := hv
          exact ⟨qf, by change evalOpt P.step (P.step q a) v = some qf; rw [hq]; exact hqf, haccf⟩
        obtain ⟨qf, hqf, _⟩ := (hpq (a :: v)).mpr haccq
        change evalOpt P.step (P.step p a) v = some qf at hqf
        rw [hp, evalOpt_none] at hqf
        exact nomatch hqf
    | some p' =>
      cases hq : P.step q a with
      | none =>
        obtain ⟨v, hv⟩ := prefixDecoder_coacc X hXne hcode p'
        have haccp : acceptsFrom P p (a :: v) := by
          obtain ⟨qf, hqf, haccf⟩ := hv
          exact ⟨qf, by change evalOpt P.step (P.step p a) v = some qf; rw [hp]; exact hqf, haccf⟩
        obtain ⟨qf, hqf, _⟩ := (hpq (a :: v)).mp haccp
        change evalOpt P.step (P.step q a) v = some qf at hqf
        rw [hq, evalOpt_none] at hqf
        exact nomatch hqf
      | some q' =>
        simp only [Option.map_some, Option.some.injEq]
        refine Quotient.sound fun v => ?_
        have h1 : acceptsFrom P p' v ↔ acceptsFrom P p (a :: v) := by
          simp [acceptsFrom, evalWord, evalOpt, hp]
        have h2 : acceptsFrom P q' v ↔ acceptsFrom P q (a :: v) := by
          simp [acceptsFrom, evalWord, evalOpt, hq]
        rw [h1, h2]
        exact hpq (a :: v)
  let Amin : PartialDetAuto α Qmin :=
    { step := fun c a => Quotient.liftOn c (fun p => Option.map (Quotient.mk r) (P.step p a))
        (fun _ _ h => hstep_compat h a)
      start := Quotient.mk r P.start
      accept := fun c => Quotient.liftOn c (fun p => P.accept p)
        (fun p q h => propext (by
          have := h []
          simpa [acceptsFrom, evalWord, evalOpt] using this)) }
  have heval_map : ∀ (p : properPrefixes X) (w : List α),
      evalWord Amin (Quotient.mk r p) w = Option.map (Quotient.mk r) (evalWord P p w) := by
    intro p w
    induction w generalizing p with
    | nil => rfl
    | cons a ws ih =>
      change evalOpt Amin.step (Option.map (Quotient.mk r) (P.step p a)) ws =
        Option.map (Quotient.mk r) (evalOpt P.step (P.step p a) ws)
      cases P.step p a with
      | none => simp [evalOpt_none]
      | some p' => exact ih p'
  have hacc_iff : ∀ (p : properPrefixes X) (w : List α),
      acceptsFrom Amin (Quotient.mk r p) w ↔ acceptsFrom P p w := by
    intro p w
    simp only [acceptsFrom, heval_map]
    constructor
    · rintro ⟨qf, hqf, haccf⟩
      cases h : evalWord P p w with
      | none => rw [h] at hqf; simp at hqf
      | some pf =>
        rw [h] at hqf
        simp only [Option.map_some, Option.some.injEq] at hqf
        rw [← hqf] at haccf
        exact ⟨pf, rfl, haccf⟩
    · rintro ⟨pf, hpf, haccf⟩
      exact ⟨Quotient.mk r pf, by rw [hpf]; rfl, haccf⟩
  have : Fintype Qmin := Fintype.ofFinite _
  let eFin : Qmin ≃ Fin (Fintype.card Qmin) := Fintype.equivFin Qmin
  let Afin : PartialDetAuto α (Fin (Fintype.card Qmin)) :=
    { step := fun i a => Option.map eFin (Amin.step (eFin.symm i) a)
      start := eFin Amin.start
      accept := fun i => Amin.accept (eFin.symm i) }
  have heval_fin : ∀ (c : Qmin) (w : List α),
      evalWord Afin (eFin c) w = Option.map eFin (evalWord Amin c w) := by
    intro c w
    induction w generalizing c with
    | nil => rfl
    | cons a ws ih =>
      change evalOpt Afin.step (Option.map eFin (Amin.step (eFin.symm (eFin c)) a)) ws =
        Option.map eFin (evalOpt Amin.step (Amin.step c a) ws)
      rw [eFin.symm_apply_apply]
      cases Amin.step c a with
      | none => simp [evalOpt_none]
      | some c' => exact ih c'
  have hacc_fin : ∀ (c : Qmin) (w : List α),
      acceptsFrom Afin (eFin c) w ↔ acceptsFrom Amin c w := by
    intro c w
    simp only [acceptsFrom, heval_fin]
    constructor
    · rintro ⟨qf, hqf, haccf⟩
      cases h : evalWord Amin c w with
      | none => rw [h] at hqf; simp at hqf
      | some cf =>
        rw [h] at hqf
        simp only [Option.map_some, Option.some.injEq] at hqf
        rw [← hqf] at haccf
        exact ⟨cf, rfl, by simpa [Afin] using haccf⟩
    · rintro ⟨cf, hcf, haccf⟩
      exact ⟨eFin cf, by rw [hcf]; rfl, by simpa [Afin] using haccf⟩
  refine ⟨Fin (Fintype.card Qmin), inferInstance, Afin, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi : i = eFin (eFin.symm i) := (eFin.apply_symm_apply i).symm
    rw [hi]
    refine Quotient.inductionOn (eFin.symm i) fun p => ⟨p.1, ?_⟩
    rw [heval_fin, heval_map, prefixDecoder_eval_of_mem_proper X hXne hcode p]; rfl
  · intro i
    have hi : i = eFin (eFin.symm i) := (eFin.apply_symm_apply i).symm
    rw [hi]
    refine Quotient.inductionOn (eFin.symm i) fun p => ?_
    obtain ⟨v, hv⟩ := prefixDecoder_coacc X hXne hcode p
    exact ⟨v, (hacc_fin _ v).mpr ((hacc_iff p v).mpr hv)⟩
  · intro w
    exact (hacc_fin _ w).trans ((hacc_iff P.start w).trans (prefixDecoder_recognizes X hXne hcode w))
  · intro i₁ i₂ h
    have heq : eFin.symm i₁ = eFin.symm i₂ := by
      have hi1 : eFin (eFin.symm i₁) = i₁ := eFin.apply_symm_apply i₁
      have hi2 : eFin (eFin.symm i₂) = i₂ := eFin.apply_symm_apply i₂
      have h' : ∀ v, acceptsFrom Amin (eFin.symm i₁) v ↔ acceptsFrom Amin (eFin.symm i₂) v := fun v => by
        rw [← hacc_fin (eFin.symm i₁) v, ← hacc_fin (eFin.symm i₂) v, hi1, hi2]
        exact h v
      revert h'
      refine Quotient.inductionOn₂ (eFin.symm i₁) (eFin.symm i₂) fun p q hpq => ?_
      exact Quotient.sound fun v => by
        rw [← hacc_iff p v, ← hacc_iff q v]
        exact hpq v
    exact eFin.symm.injective heq

/-! ## Section 1: Syntactic congruence and faithful local action -/

/-- The transition monoid of a trim minimal partial deterministic automaton for `X*`
is canonically the syntactic monoid of `X*`. -/
theorem syntaxMorph_eq_iff {α Q : Type*} (A : PartialDetAuto α Q) (X : Set (List α))
    (htrim : IsTrimMinimalFor A X) (u v : List α) :
    syntaxMorph A u = syntaxMorph A v ↔
      ∀ x y : List α, x ++ u ++ y ∈ starSet X ↔ x ++ v ++ y ∈ starSet X := by
  have ⟨hacc, hcoacc, hrec, hmin⟩ := htrim
  constructor
  · intro heq x y
    rw [← hrec (x ++ u ++ y), ← hrec (x ++ v ++ y)]
    simp only [acceptsFrom, List.append_assoc, evalWord_append]
    cases evalWord A A.start x with
    | none => simp
    | some q =>
      simp only [Option.bind_some]
      have : evalWord A q u = evalWord A q v := congrFun heq q
      rw [this]
  · intro hctx
    classical
    funext q
    obtain ⟨x, hx⟩ := hacc q
    have hacc_eq : ∀ y : List α,
        ((evalWord A q u).bind (fun r => if acceptsFrom A r y then some () else none)) =
        ((evalWord A q v).bind (fun r => if acceptsFrom A r y then some () else none)) := by
      intro y
      have := hctx x y
      rw [← hrec (x ++ u ++ y), ← hrec (x ++ v ++ y)] at this
      simp only [acceptsFrom, List.append_assoc, evalWord_append, hx, Option.bind_some] at this
      cases hu : evalWord A q u with
      | none =>
        cases hv : evalWord A q v with
        | none => rfl
        | some rv =>
          simp only [hu, hv, Option.bind_none, Option.bind_some] at this
          have hno : ¬ acceptsFrom A rv y := fun h => by
            obtain ⟨qf, hqf⟩ := this.mpr h; exact nomatch hqf
          simp [hno]
      | some ru =>
        cases hv : evalWord A q v with
        | none =>
          simp only [hu, hv, Option.bind_none, Option.bind_some] at this
          have hno : ¬ acceptsFrom A ru y := fun h => by
            obtain ⟨qf, hqf⟩ := this.mp h; exact nomatch hqf
          simp [hno]
        | some rv =>
          simp only [hu, hv, Option.bind_some] at this ⊢
          by_cases h : acceptsFrom A ru y
          · have h' : acceptsFrom A rv y := this.mp h
            simp [h, h']
          · have h' : ¬ acceptsFrom A rv y := fun hv' => h (this.mpr hv')
            simp [h, h']
    change evalWord A q u = evalWord A q v
    cases hu : evalWord A q u with
    | none =>
      cases hv : evalWord A q v with
      | none => rfl
      | some rv =>
        obtain ⟨y, hy⟩ := hcoacc rv
        have := hacc_eq y
        rw [hu, hv] at this
        simp [hy] at this
    | some ru =>
      cases hv : evalWord A q v with
      | none =>
        obtain ⟨y, hy⟩ := hcoacc ru
        have := hacc_eq y
        rw [hu, hv] at this
        simp [hy] at this
      | some rv =>
        congr 1
        refine hmin ru rv fun y => ?_
        have := hacc_eq y
        rw [hu, hv] at this
        simp only [Option.bind_some] at this
        by_cases h : acceptsFrom A ru y
        · simp [h] at this
          exact ⟨fun _ => by by_contra hn; simp [hn] at this, fun _ => h⟩
        · simp [h] at this
          exact ⟨fun h' => (h h').elim, fun h' => (this h').elim⟩

lemma pIm_eq_fix {Q : Type*} {e : Q → Option Q} (hidem : pMul e e = e) (q : Q) :
    e q = some q ↔ q ∈ pIm e := by
  constructor
  · intro h; exact ⟨q, h⟩
  · rintro ⟨p, hp⟩
    have := congrFun hidem p
    simp [pMul, hp] at this
    exact this

lemma inMaxSubgroup_restrict_unique_perm {α Q : Type*} {A : PartialDetAuto α Q}
    {e h : Q → Option Q} (he : IsIdempotent A e) (hh : InMaxSubgroup A e h) :
    ∃! σ : Equiv.Perm (pIm e), ∀ q : pIm e, h q.1 = some (σ q).1 := by
  obtain ⟨_, h1, h2, h', _, h1', h2', hhh', hh'h⟩ := hh
  have hdom : ∀ q : pIm e, ∃ r : pIm e, h q.1 = some r.1 := by
    intro q
    have hq : e q.1 = some q.1 := (pIm_eq_fix he.2 q.1).mpr q.2
    have hcomp := congrFun hhh' q.1
    rw [hq] at hcomp
    simp only [pMul] at hcomp
    cases hr : h q.1 with
    | none => rw [hr] at hcomp; simp at hcomp
    | some r =>
      have he_r : e r = some r := by
        have := congrFun h2 q.1
        simpa [pMul, hr] using this
      exact ⟨⟨r, (pIm_eq_fix he.2 r).mp he_r⟩, rfl⟩
  have hdom' : ∀ q : pIm e, ∃ r : pIm e, h' q.1 = some r.1 := by
    intro q
    have hq : e q.1 = some q.1 := (pIm_eq_fix he.2 q.1).mpr q.2
    have hcomp := congrFun hh'h q.1
    rw [hq] at hcomp
    simp only [pMul] at hcomp
    cases hr : h' q.1 with
    | none => rw [hr] at hcomp; simp at hcomp
    | some r =>
      have he_r : e r = some r := by
        have := congrFun h2' q.1
        simpa [pMul, hr] using this
      exact ⟨⟨r, (pIm_eq_fix he.2 r).mp he_r⟩, rfl⟩
  choose f hf using hdom
  choose g hg using hdom'
  let σ : Equiv.Perm (pIm e) :=
    { toFun := f
      invFun := g
      left_inv := fun q => by
        apply Subtype.ext
        have hcomp := congrFun hhh' q.1
        rw [(pIm_eq_fix he.2 q.1).mpr q.2] at hcomp
        simp only [pMul, hf q, Option.bind_some, hg (f q)] at hcomp
        exact Option.some.inj hcomp
      right_inv := fun q => by
        apply Subtype.ext
        have hcomp := congrFun hh'h q.1
        rw [(pIm_eq_fix he.2 q.1).mpr q.2] at hcomp
        simp only [pMul, hg q, Option.bind_some, hf (g q)] at hcomp
        exact Option.some.inj hcomp }
  refine ⟨σ, hf, fun τ hτ => ?_⟩
  ext q
  exact Option.some.inj ((hτ q).symm.trans (hf q))

lemma inMaxSubgroup_faithful {α Q : Type*} {A : PartialDetAuto α Q}
    {e h₁ h₂ : Q → Option Q} (_he : IsIdempotent A e)
    (hh₁ : InMaxSubgroup A e h₁) (hh₂ : InMaxSubgroup A e h₂)
    (hagree : ∀ q : pIm e, h₁ q.1 = h₂ q.1) : h₁ = h₂ := by
  funext p
  have he1 := congrFun hh₁.2.1 p
  have he2 := congrFun hh₂.2.1 p
  simp only [pMul] at he1 he2
  rw [← he1, ← he2]
  cases hp : e p with
  | none => rfl
  | some q => exact hagree ⟨q, p, hp⟩

lemma maxSubgroupPermSet_group_laws {α Q : Type*} {A : PartialDetAuto α Q}
    {e : Q → Option Q} (he : IsIdempotent A e) :
    1 ∈ maxSubgroupPermSet A e ∧
    ∀ σ τ : Equiv.Perm (pIm e),
      σ ∈ maxSubgroupPermSet A e → τ ∈ maxSubgroupPermSet A e →
        σ * τ ∈ maxSubgroupPermSet A e ∧ σ⁻¹ ∈ maxSubgroupPermSet A e := by
  refine ⟨⟨e, ⟨he.1, he.2, he.2, e, he.1, he.2, he.2, he.2, he.2⟩,
    fun q => (pIm_eq_fix he.2 q.1).mpr q.2⟩, ?_⟩
  rintro σ τ ⟨hσ, ⟨⟨wσ, hwσ⟩, hσ1, hσ2, hσ', hwσ', hσ'1, hσ'2, hσr, hσl⟩, hσact⟩
    ⟨hτ, ⟨⟨wτ, hwτ⟩, hτ1, hτ2, hτ', hwτ', hτ'1, hτ'2, hτr, hτl⟩, hτact⟩
  constructor
  · -- Note: `Equiv.Perm.mul_apply : (σ * τ) q = σ (τ q)`, so word order is `wτ ++ wσ`!
    refine ⟨pMul hτ hσ, ⟨⟨wτ ++ wσ, by rw [syntaxMorph_append, hwτ, hwσ]⟩,
      by rw [← pMul_assoc, hτ1], by rw [pMul_assoc, hσ2],
      pMul hσ' hτ', ?_, by rw [← pMul_assoc, hσ'1], by rw [pMul_assoc, hτ'2], ?_, ?_⟩, ?_⟩
    · obtain ⟨wσ', hwσ'e⟩ := hwσ'
      obtain ⟨wτ', hwτ'e⟩ := hwτ'
      exact ⟨wσ' ++ wτ', by rw [syntaxMorph_append, hwσ'e, hwτ'e]⟩
    · calc pMul (pMul hτ hσ) (pMul hσ' hτ')
          = pMul hτ (pMul (pMul hσ hσ') hτ') := by simp [pMul_assoc]
        _ = pMul hτ (pMul e hτ') := by rw [hσr]
        _ = pMul hτ hτ' := by rw [hτ'1]
        _ = e := hτr
    · calc pMul (pMul hσ' hτ') (pMul hτ hσ)
          = pMul hσ' (pMul (pMul hτ' hτ) hσ) := by simp [pMul_assoc]
        _ = pMul hσ' (pMul e hσ) := by rw [hτl]
        _ = pMul hσ' hσ := by rw [hσ1]
        _ = e := hσl
    · intro q
      simp [pMul, hτact q, hσact (τ q), Equiv.Perm.mul_apply]
  · refine ⟨hσ', ⟨hwσ', hσ'1, hσ'2, hσ, ⟨wσ, hwσ⟩, hσ1, hσ2, hσl, hσr⟩, ?_⟩
    intro q
    have hcomp := congrFun hσr (σ⁻¹ q).1
    rw [(pIm_eq_fix he.2 (σ⁻¹ q).1).mpr (σ⁻¹ q).2] at hcomp
    simp only [pMul, hσact (σ⁻¹ q), Option.bind_some] at hcomp
    simpa using hcomp

/-! ## `d`-subset graph and the Loop Lemma for `K_H` -/

/-- A word `w` with `syntaxMorph A w` permuting `pIm e` satisfies
`InMaxSubgroup A e (pMul (pMul e (syntaxMorph A w)) e)`, and `wordToFree w ∈ K_G`
when `1 ∈ G` and that permutation lies in `G`. -/
theorem perm_word_mem_preimageSubgroup' {α Q : Type*} {A : PartialDetAuto α Q}
    {e : Q → Option Q} (he : IsIdempotent A e) (hfin : (pIm e).Finite)
    {G : Set (Equiv.Perm (pIm e))} (h1G : (1 : Equiv.Perm (pIm e)) ∈ G)
    {w : List α} {σ : Equiv.Perm (pIm e)} (hσ : σ ∈ G)
    (hact : ∀ q : pIm e, syntaxMorph A w q.1 = some (σ q).1) :
    InMaxSubgroup A e (pMul (pMul e (syntaxMorph A w)) e) ∧
    wordToFree w ∈ preimageSubgroup A e G := by
  classical
  have : Fintype (pIm e) := hfin.fintype
  have h1 : ∀ q : pIm e, pMul (pMul e (syntaxMorph A w)) e q.1 = some (σ q).1 := by
    intro q
    simp [pMul, (pIm_eq_fix he.2 q.1).mpr q.2, hact q, (pIm_eq_fix he.2 (σ q).1).mpr (σ q).2]
  have hpow_act : ∀ k : ℕ, ∀ q : pIm e,
      syntaxMorph A (wordPow w k) q.1 = some ((σ ^ k) q).1 := by
    intro k
    induction k with
    | zero => intro q; rfl
    | succ k ih =>
      intro q
      simp [wordPow, syntaxMorph_append, pMul, hact q, ih (σ q), pow_succ]
  have hord : 0 < orderOf σ := orderOf_pos σ
  have hpow_one : σ ^ orderOf σ = 1 := pow_orderOf_eq_one σ
  obtain ⟨z, hz⟩ := he.1
  let h := pMul (pMul e (syntaxMorph A w)) e
  let w' := wordPow w (orderOf σ - 1)
  let h' := pMul (pMul e (syntaxMorph A w')) e
  have h1' : ∀ q : pIm e, h' q.1 = some ((σ ^ (orderOf σ - 1)) q).1 := by
    intro q
    dsimp only [h', w', pMul]
    rw [(pIm_eq_fix he.2 q.1).mpr q.2, Option.bind_some, hpow_act (orderOf σ - 1) q,
      Option.bind_some, (pIm_eq_fix he.2 ((σ ^ (orderOf σ - 1)) q).1).mpr ((σ ^ (orderOf σ - 1)) q).2]
  have hh_mem : InMaxSubgroup A e h := by
    refine ⟨⟨z ++ w ++ z, by rw [syntaxMorph_append, syntaxMorph_append, hz]⟩,
      by dsimp only [h]; rw [← pMul_assoc, ← pMul_assoc, he.2],
      by dsimp only [h]; rw [pMul_assoc, he.2],
      h', ⟨z ++ w' ++ z, by rw [syntaxMorph_append, syntaxMorph_append, hz]⟩,
      by dsimp only [h']; rw [← pMul_assoc, ← pMul_assoc, he.2],
      by dsimp only [h']; rw [pMul_assoc, he.2], ?_, ?_⟩
    · funext p
      dsimp only [pMul]
      have hhe : h p = (e p).bind h := by
        have := congrFun (show pMul e h = h by dsimp only [h]; rw [← pMul_assoc, ← pMul_assoc, he.2]) p
        exact this.symm
      rw [hhe]
      cases hp : e p with
      | none => rfl
      | some q =>
        have hq : q ∈ pIm e := ⟨p, hp⟩
        change (h q).bind h' = some q
        rw [show h q = some (σ ⟨q, hq⟩).1 from h1 ⟨q, hq⟩, Option.bind_some, h1' (σ ⟨q, hq⟩)]
        have hσpow : (σ ^ (orderOf σ - 1)) (σ ⟨q, hq⟩) = ⟨q, hq⟩ := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hord, hpow_one]; rfl
        rw [hσpow]
    · funext p
      dsimp only [pMul]
      have hh'e : h' p = (e p).bind h' := by
        have := congrFun (show pMul e h' = h' by dsimp only [h']; rw [← pMul_assoc, ← pMul_assoc, he.2]) p
        exact this.symm
      rw [hh'e]
      cases hp : e p with
      | none => rfl
      | some q =>
        have hq : q ∈ pIm e := ⟨p, hp⟩
        change (h' q).bind h = some q
        rw [h1' ⟨q, hq⟩, Option.bind_some]
        rw [show h ((σ ^ (orderOf σ - 1)) ⟨q, hq⟩).1 = some (σ ((σ ^ (orderOf σ - 1)) ⟨q, hq⟩)).1 from
          h1 ((σ ^ (orderOf σ - 1)) ⟨q, hq⟩)]
        have hσpow : σ ((σ ^ (orderOf σ - 1)) ⟨q, hq⟩) = ⟨q, hq⟩ := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hord, hpow_one]; rfl
        rw [hσpow]
  refine ⟨hh_mem, ?_⟩
  have hzwz_eq : syntaxMorph A (z ++ w ++ z) = h := by
    dsimp only [h]; rw [syntaxMorph_append, syntaxMorph_append, hz]
  have hzwz : wordToFree (z ++ w ++ z) ∈ preimageSubgroup A e G :=
    Subgroup.subset_closure ⟨z ++ w ++ z, rfl, σ, hσ,
      by rwa [hzwz_eq],
      by intro q; rw [hzwz_eq]; exact h1 q⟩
  have hz_mem : wordToFree z ∈ preimageSubgroup A e G :=
    Subgroup.subset_closure ⟨z, rfl, 1, h1G,
      by rw [hz]; exact ⟨he.1, he.2, he.2, e, he.1, he.2, he.2, he.2, he.2⟩,
      by intro q; rw [hz]; exact (pIm_eq_fix he.2 q.1).mpr q.2⟩
  have hmul := Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.inv_mem _ hz_mem) hzwz)
    (Subgroup.inv_mem _ hz_mem)
  simpa [wordToFree_append, mul_assoc] using hmul

/-- Image of a finite set of states under a letter `a`, when `a` is defined and
injective on `J`. -/
def stepSet {α Q : Type*} [DecidableEq Q] (A : PartialDetAuto α Q) (J : Finset Q) (a : α) :
    Option (Finset Q) :=
  if h : (∀ q ∈ J, (A.step q a).isSome) ∧
      (∀ q₁ ∈ J, ∀ q₂ ∈ J, A.step q₁ a = A.step q₂ a → q₁ = q₂) then
    some (J.attach.image fun q => (A.step q.1 a).get (h.1 q.1 q.2))
  else none

lemma stepSet_some_iff {α Q : Type*} [DecidableEq Q] (A : PartialDetAuto α Q)
    (J K : Finset Q) (a : α) :
    stepSet A J a = some K ↔
      (∀ q ∈ J, ∃ r ∈ K, A.step q a = some r) ∧
      (∀ r ∈ K, ∃ q ∈ J, A.step q a = some r) ∧
      (∀ q₁ ∈ J, ∀ q₂ ∈ J, A.step q₁ a = A.step q₂ a → q₁ = q₂) := by
  unfold stepSet
  split_ifs with h
  · constructor
    · intro heq
      have hK := Option.some.inj heq
      subst hK
      refine ⟨fun q hq => ⟨(A.step q a).get (h.1 q hq),
        Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩,
        (Option.some_get _).symm⟩,
        fun r hr => ?_, h.2⟩
      obtain ⟨⟨q, hq⟩, _, rfl⟩ := Finset.mem_image.mp hr
      exact ⟨q, hq, (Option.some_get _).symm⟩
    · rintro ⟨h1, h2, h3⟩
      congr 1
      ext r
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨r', hr', hstep⟩ := h1 q hq
        have : (A.step q a).get (h.1 q hq) = r' := by
          exact Option.some.inj ((Option.some_get _).trans hstep)
        rwa [this]
      · intro hr
        obtain ⟨q, hq, hstep⟩ := h2 r hr
        exact ⟨q, hq, Option.some.inj ((Option.some_get _).trans hstep)⟩
  · constructor
    · intro heq; exact nomatch heq
    · rintro ⟨h1, _, h3⟩
      refine (h ⟨fun q hq => ?_, h3⟩).elim
      obtain ⟨r, _, hstep⟩ := h1 q hq
      simp [hstep]

/-- Word reachability in the `d`-subset graph (defined and injective at every step). -/
def subsetReach {α Q : Type*} [DecidableEq Q] (A : PartialDetAuto α Q) :
    Finset Q → List α → Finset Q → Prop
  | J, [], K => J = K
  | J, a :: w, K => ∃ M : Finset Q, stepSet A J a = some M ∧ subsetReach A M w K

lemma subsetReach_card {α Q : Type*} [DecidableEq Q] (A : PartialDetAuto α Q)
    {J K : Finset Q} {w : List α} (h : subsetReach A J w K) : J.card = K.card := by
  induction w generalizing J with
  | nil => rw [h]
  | cons a ws ih =>
    obtain ⟨M, hstep, hrest⟩ := h
    have hcard : J.card = M.card := by
      unfold stepSet at hstep
      split_ifs at hstep with hd
      have hM := Option.some.inj hstep
      subst hM
      rw [Finset.card_image_of_injective]
      · exact (Finset.card_attach (s := J)).symm
      · intro q₁ q₂ heq
        apply Subtype.ext
        exact hd.2 q₁.1 q₁.2 q₂.1 q₂.2 ((Option.some_get _).symm.trans (congrArg some heq |>.trans (Option.some_get _)))
    exact hcard.trans (ih hrest)

lemma subsetReach_of_bij {α Q : Type*} [DecidableEq Q] (A : PartialDetAuto α Q)
    {J K : Finset Q} {w : List α}
    (hdef : ∀ q ∈ J, ∃ r ∈ K, evalWord A q w = some r)
    (hinj : ∀ q₁ ∈ J, ∀ q₂ ∈ J, evalWord A q₁ w = evalWord A q₂ w → q₁ = q₂)
    (hcard : J.card = K.card) :
    subsetReach A J w K := by
  induction w generalizing J with
  | nil =>
    have hsub : J ⊆ K := fun q hq => by
      obtain ⟨r, hr, hreq⟩ := hdef q hq
      simp [evalWord, evalOpt] at hreq
      rwa [hreq]
    exact Finset.eq_of_subset_of_card_le hsub hcard.ge
  | cons a ws ih =>
    have hda : ∀ q ∈ J, (A.step q a).isSome := fun q hq => by
      obtain ⟨r, _, hreq⟩ := hdef q hq
      change evalOpt A.step (A.step q a) ws = some r at hreq
      cases hs : A.step q a with
      | none => rw [hs, evalOpt_none] at hreq; exact nomatch hreq
      | some _ => rfl
    have hia : ∀ q₁ ∈ J, ∀ q₂ ∈ J, A.step q₁ a = A.step q₂ a → q₁ = q₂ := fun q₁ hq₁ q₂ hq₂ heq =>
      hinj q₁ hq₁ q₂ hq₂ (by
        change evalOpt A.step (A.step q₁ a) ws = evalOpt A.step (A.step q₂ a) ws
        rw [heq])
    let M : Finset Q := J.attach.image fun q => (A.step q.1 a).get (hda q.1 q.2)
    have hstep : stepSet A J a = some M := by
      unfold stepSet
      rw [dite_eq_left ⟨hda, hia⟩]
    have hMcard : M.card = J.card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro q₁ q₂ heq
        apply Subtype.ext
        exact hia q₁.1 q₁.2 q₂.1 q₂.2 ((Option.some_get _).symm.trans ((congrArg some heq).trans (Option.some_get _)))
    refine ⟨M, hstep, ih ?_ ?_ (hMcard.trans hcard)⟩
    · intro m hm
      obtain ⟨⟨q, hq⟩, _, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨r, hr, hreq⟩ := hdef q hq
      change evalOpt A.step (A.step q a) ws = some r at hreq
      rw [← Option.some_get (hda q hq)] at hreq
      exact ⟨r, hr, hreq⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      obtain ⟨⟨q₁, hq₁⟩, _, rfl⟩ := Finset.mem_image.mp hm₁
      obtain ⟨⟨q₂, hq₂⟩, _, rfl⟩ := Finset.mem_image.mp hm₂
      have hfull : evalWord A q₁ (a :: ws) = evalWord A q₂ (a :: ws) := by
        change evalOpt A.step (A.step q₁ a) ws = evalOpt A.step (A.step q₂ a) ws
        rw [← Option.some_get (hda q₁ hq₁), ← Option.some_get (hda q₂ hq₂)]
        exact heq
      have hqeq := hinj q₁ hq₁ q₂ hq₂ hfull
      subst hqeq
      rfl

lemma subsetReach_to_bij {α Q : Type*} [DecidableEq Q] (A : PartialDetAuto α Q)
    {J K : Finset Q} {w : List α} (h : subsetReach A J w K) :
    (∀ q ∈ J, ∃ r ∈ K, evalWord A q w = some r) ∧
    (∀ q₁ ∈ J, ∀ q₂ ∈ J, evalWord A q₁ w = evalWord A q₂ w → q₁ = q₂) := by
  induction w generalizing J with
  | nil =>
    rw [h]
    exact ⟨fun q hq => ⟨q, hq, rfl⟩, fun q₁ _ q₂ _ heq => Option.some.inj heq⟩
  | cons a ws ih =>
    obtain ⟨M, hstep, hrest⟩ := h
    obtain ⟨h1, _, h3⟩ := (stepSet_some_iff A J M a).mp hstep
    obtain ⟨hr1, hr2⟩ := ih hrest
    constructor
    · intro q hq
      obtain ⟨m, hm, hqm⟩ := h1 q hq
      obtain ⟨r, hr, hmr⟩ := hr1 m hm
      exact ⟨r, hr, by change evalOpt A.step (A.step q a) ws = some r; rw [hqm]; exact hmr⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      obtain ⟨m₁, hm₁, hqm₁⟩ := h1 q₁ hq₁
      obtain ⟨m₂, hm₂, hqm₂⟩ := h1 q₂ hq₂
      change evalOpt A.step (A.step q₁ a) ws = evalOpt A.step (A.step q₂ a) ws at heq
      rw [hqm₁, hqm₂] at heq
      have hmeq : m₁ = m₂ := hr2 m₁ hm₁ m₂ hm₂ heq
      subst hmeq
      exact h3 q₁ hq₁ q₂ hq₂ (hqm₁.trans hqm₂.symm)

/-- Strongly connected component `C` of `I` in the `d`-subset graph of `A`. -/
def subsetSCCVerts {α Q : Type*} [DecidableEq Q] (A : PartialDetAuto α Q) (I : Finset Q) :
    Type _ :=
  {J : Finset Q // (∃ w : List α, subsetReach A I w J) ∧ (∃ w : List α, subsetReach A J w I)}

/-- Edges of `C`: pairs `(J, a)` with `J ∈ C` and `stepSet A J a` landing in `C`. -/
def subsetSCCEdges {α Q : Type*} [DecidableEq Q] (A : PartialDetAuto α Q) (I : Finset Q) :
    Type _ :=
  {p : subsetSCCVerts A I × α // ∃ K : subsetSCCVerts A I, stepSet A p.1.1 p.2 = some K.1}

/-- The directed labeled graph `C` on the strongly connected component of `I`. -/
noncomputable def subsetSCCGraph {α Q : Type*} [DecidableEq Q]
    (A : PartialDetAuto α Q) (I : Finset Q) :
    LabeledGraph (subsetSCCVerts A I) (subsetSCCEdges A I) α where
  src e := e.1.1
  dst e := Classical.choose e.2
  label e := e.1.2
  base := ⟨I, ⟨[], rfl⟩, ⟨[], rfl⟩⟩

lemma subsetSCCGraph_isStronglyConnected {α Q : Type*} [DecidableEq Q]
    (A : PartialDetAuto α Q) (I : Finset Q) :
    IsStronglyConnected (subsetSCCGraph A I) := by
  have hreach_dir : ∀ (J K : subsetSCCVerts A I) (w : List α),
      subsetReach A J.1 w K.1 →
      ∃ dw : List (DirEdge (subsetSCCEdges A I)), IsDirWalk (subsetSCCGraph A I) J dw K := by
    intro J K w hw
    induction w generalizing J with
    | nil =>
      have : J = K := Subtype.ext hw
      subst this
      exact ⟨[], rfl, fun _ h => by simp at h⟩
    | cons a ws ih =>
      obtain ⟨M, hstep, hrest⟩ := hw
      have hM : (∃ u, subsetReach A I u M) ∧ (∃ v, subsetReach A M v I) := by
        obtain ⟨u, hu⟩ := J.2.1
        obtain ⟨v, hv⟩ := K.2.2
        have hcomp : ∀ {X Y Z : Finset Q} {p q : List α},
            subsetReach A X p Y → subsetReach A Y q Z → subsetReach A X (p ++ q) Z := by
          intro X Y Z p q hp hq
          induction p generalizing X with
          | nil => rw [hp]; exact hq
          | cons b bs ihb =>
            obtain ⟨N, hs, hr⟩ := hp
            exact ⟨N, hs, ihb hr⟩
        exact ⟨⟨u ++ [a], hcomp hu ⟨M, hstep, rfl⟩⟩, ⟨ws ++ v, hcomp hrest hv⟩⟩
      let Mv : subsetSCCVerts A I := ⟨M, hM⟩
      let e : subsetSCCEdges A I := ⟨(J, a), ⟨Mv, hstep⟩⟩
      have hdst : (subsetSCCGraph A I).dst e = Mv := by
        apply Subtype.ext
        have hch : stepSet A J.1 a = some ((Classical.choose e.2).1) := Classical.choose_spec e.2
        exact Option.some.inj (hch.symm.trans hstep)
      obtain ⟨dw, hdw⟩ := ih Mv hrest
      refine ⟨(e, true) :: dw, ⟨rfl, ?_⟩, ?_⟩
      · simpa [dirDst, hdst] using hdw.1
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hmem
        · rfl
        · exact hdw.2 d hmem
  intro J K
  obtain ⟨u, hu⟩ := J.2.2
  obtain ⟨v, hv⟩ := K.2.1
  obtain ⟨dw₁, hdw₁⟩ := hreach_dir J (subsetSCCGraph A I).base u hu
  obtain ⟨dw₂, hdw₂⟩ := hreach_dir (subsetSCCGraph A I).base K v hv
  exact ⟨dw₁ ++ dw₂, isDirWalk_append _ hdw₁ hdw₂⟩

/-- **Loop lemma**: in `subsetSCCGraph A I`, the directed-loop subgroup at `I` equals
`maxPreimageSubgroup A e`. -/
theorem subsetSCCGraph_dirLoopSubgroup_eq {α Q : Type*} [DecidableEq Q]
    (A : PartialDetAuto α Q) (e : Q → Option Q) (he : IsIdempotent A e)
    (I : Finset Q) (hI : (I : Set Q) = pIm e) :
    dirLoopSubgroup (subsetSCCGraph A I) = maxPreimageSubgroup A e := by
  have hfin : (pIm e).Finite := hI ▸ I.finite_toSet
  have hmemI : ∀ q : Q, q ∈ I ↔ q ∈ pIm e := fun q => by
    rw [← Finset.mem_coe, hI]
  have h1H : (1 : Equiv.Perm (pIm e)) ∈ maxSubgroupPermSet A e :=
    (maxSubgroupPermSet_group_laws he).1
  have hwalk_word : ∀ (J K : subsetSCCVerts A I) (dw : List (DirEdge (subsetSCCEdges A I))),
      IsDirWalk (subsetSCCGraph A I) J dw K →
      ∃ w : List α, wordToFree w = walkLabel (subsetSCCGraph A I) dw ∧ subsetReach A J.1 w K.1 := by
    intro J K dw hdw
    induction dw generalizing J with
    | nil =>
      rw [hdw.1]
      exact ⟨[], rfl, rfl⟩
    | cons d ds ih =>
      have hd_true : d.2 = true := hdw.2 d (List.mem_cons_self ..)
      have hsrc : d.1.1.1 = J := by
        have := hdw.1.1; simpa [dirSrc, hd_true, subsetSCCGraph] using this
      let M := (subsetSCCGraph A I).dst d.1
      have hdst : M = dirDst (subsetSCCGraph A I) d := by simp [dirDst, hd_true, M]
      obtain ⟨ws, hws_lbl, hws_r⟩ := ih M ⟨hdst ▸ hdw.1.2, fun x hx => hdw.2 x (List.mem_cons_of_mem d hx)⟩
      refine ⟨d.1.1.2 :: ws, ?_, ?_⟩
      · simp [wordToFree_cons, walkLabel, dirLabel, hd_true, subsetSCCGraph, hws_lbl]
      · refine ⟨M.1, ?_, hws_r⟩
        have hch : stepSet A d.1.1.1.1 d.1.1.2 = some M.1 := Classical.choose_spec d.1.2
        rwa [congrArg Subtype.val hsrc] at hch
  apply le_antisymm
  · refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨dw, hdw, rfl⟩
    obtain ⟨w, hwl, hr⟩ := hwalk_word _ _ dw hdw
    obtain ⟨hdef, hinj⟩ := subsetReach_to_bij A hr
    have hq_def : ∀ q : pIm e, (evalWord A q.1 w).isSome = true := fun q => by
      obtain ⟨r, _, hreq⟩ := hdef q.1 ((hmemI q.1).mpr q.2)
      simp [hreq]
    let f : pIm e → pIm e := fun q =>
      ⟨(evalWord A q.1 w).get (hq_def q), by
        obtain ⟨r, hrI, hreq⟩ := hdef q.1 ((hmemI q.1).mpr q.2)
        have heq : (evalWord A q.1 w).get (hq_def q) = r :=
          Option.some.inj ((Option.some_get _).trans hreq)
        rw [heq]; exact (hmemI r).mp hrI⟩
    have hbij : Function.Bijective f := by
      have : Fintype (pIm e) := hfin.fintype
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro q₁ q₂ heq
      apply Subtype.ext
      have hval : (evalWord A q₁.1 w).get (hq_def q₁) = (evalWord A q₂.1 w).get (hq_def q₂) :=
        congrArg Subtype.val heq
      exact hinj q₁.1 ((hmemI q₁.1).mpr q₁.2) q₂.1 ((hmemI q₂.1).mpr q₂.2)
        ((Option.some_get _).symm.trans ((congrArg some hval).trans (Option.some_get _)))
    let σ : Equiv.Perm (pIm e) := Equiv.ofBijective f hbij
    have hact : ∀ q : pIm e, syntaxMorph A w q.1 = some (σ q).1 := fun q =>
      (Option.some_get _).symm
    have hσ_mem : σ ∈ maxSubgroupPermSet A e :=
      ⟨pMul (pMul e (syntaxMorph A w)) e,
        (perm_word_mem_preimageSubgroup' he hfin (Set.mem_univ 1) (Set.mem_univ σ) hact).1,
        fun q => by
          simp [pMul, (pIm_eq_fix he.2 q.1).mpr q.2, hact q,
            (pIm_eq_fix he.2 (σ q).1).mpr (σ q).2]⟩
    obtain ⟨_, hw_mem⟩ := perm_word_mem_preimageSubgroup' he hfin h1H hσ_mem hact
    rwa [← hwl]
  · refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨w, rfl, σ, _, _, hact⟩
    have hr : subsetReach A I w I :=
      subsetReach_of_bij A
        (fun q hq =>
          ⟨(σ ⟨q, (hmemI q).mp hq⟩).1,
            (hmemI _).mpr (σ ⟨q, (hmemI q).mp hq⟩).2,
            hact ⟨q, (hmemI q).mp hq⟩⟩)
        (fun q₁ hq₁ q₂ hq₂ heq => by
          have ha₁ : evalWord A q₁ w = some (σ ⟨q₁, (hmemI q₁).mp hq₁⟩).1 :=
            hact ⟨q₁, (hmemI q₁).mp hq₁⟩
          have ha₂ : evalWord A q₂ w = some (σ ⟨q₂, (hmemI q₂).mp hq₂⟩).1 :=
            hact ⟨q₂, (hmemI q₂).mp hq₂⟩
          rw [ha₁, ha₂] at heq
          have : σ ⟨q₁, (hmemI q₁).mp hq₁⟩ = σ ⟨q₂, (hmemI q₂).mp hq₂⟩ :=
            Subtype.ext (Option.some.inj heq)
          exact congrArg Subtype.val (σ.injective this))
        rfl
    have hdir : ∀ (J K : subsetSCCVerts A I) (u : List α),
        subsetReach A J.1 u K.1 →
        ∃ dw : List (DirEdge (subsetSCCEdges A I)),
          IsDirWalk (subsetSCCGraph A I) J dw K ∧ walkLabel (subsetSCCGraph A I) dw = wordToFree u := by
      intro J K u hu
      induction u generalizing J with
      | nil =>
        have : J = K := Subtype.ext hu
        subst this
        exact ⟨[], ⟨rfl, fun _ h => by simp at h⟩, rfl⟩
      | cons a us ih =>
        obtain ⟨M, hstep, hrest⟩ := hu
        have hM : (∃ p, subsetReach A I p M) ∧ (∃ q, subsetReach A M q I) := by
          obtain ⟨p, hp⟩ := J.2.1
          obtain ⟨q, hq⟩ := K.2.2
          have hcomp : ∀ {X Y Z : Finset Q} {p' q' : List α},
              subsetReach A X p' Y → subsetReach A Y q' Z → subsetReach A X (p' ++ q') Z := by
            intro X Y Z p' q' hp' hq'
            induction p' generalizing X with
            | nil => rw [hp']; exact hq'
            | cons b bs ihb =>
              obtain ⟨N, hs, hr'⟩ := hp'
              exact ⟨N, hs, ihb hr'⟩
          exact ⟨⟨p ++ [a], hcomp hp ⟨M, hstep, rfl⟩⟩, ⟨us ++ q, hcomp hrest hq⟩⟩
        let Mv : subsetSCCVerts A I := ⟨M, hM⟩
        let ed : subsetSCCEdges A I := ⟨(J, a), ⟨Mv, hstep⟩⟩
        have hdst : (subsetSCCGraph A I).dst ed = Mv := by
          apply Subtype.ext
          have hch : stepSet A J.1 a = some ((Classical.choose ed.2).1) := Classical.choose_spec ed.2
          exact Option.some.inj (hch.symm.trans hstep)
        obtain ⟨dw, hdw, hlbl⟩ := ih Mv hrest
        refine ⟨(ed, true) :: dw, ⟨⟨rfl, by simpa [dirDst, hdst] using hdw.1⟩, fun d hd => ?_⟩, ?_⟩
        · rcases List.mem_cons.mp hd with rfl | hmem
          · rfl
          · exact hdw.2 d hmem
        · change dirLabel (subsetSCCGraph A I) (ed, true) * walkLabel (subsetSCCGraph A I) dw =
            wordToFree (a :: us)
          rw [hlbl, wordToFree_cons]
          rfl
    obtain ⟨dw, hdw, hlbl⟩ := hdir (subsetSCCGraph A I).base (subsetSCCGraph A I).base w hr
    exact Subgroup.subset_closure ⟨dw, hdw, hlbl⟩

end SyntacticGroupPreimageRanks
