import ComplexityFMCInclusion.LocalCertCore

set_option Elab.async false
set_option autoImplicit false

namespace ComplexityFMCInclusion

/-!
# Fast Pure-Kernel Local Profile Certificate Verifier

Provides `checkProfileFast` and its complete soundness proof `checkProfileFast_sound`,
matching the exact conclusion of `LocalCertCore.checkProfile_sound` while avoiding:
1. 305-bit GMP integer encoding and comparison sorting (`sortDedupByCode`)
2. Quadratic `ValTrie` construction for `P⁻ × Q`
3. Repeated full trie reversals via `E × Q` split counting (`countSplit`)
-/

/-- Compact radix trie on alphabet `ℕ`. -/
inductive FastTrie : Type
  | empty : FastTrie
  | node (mem : Bool) (children : List (ℕ × FastTrie)) : FastTrie

def FastTrie.getChild (a : ℕ) : List (ℕ × FastTrie) → FastTrie
  | [] => .empty
  | (k, t) :: rest => if Nat.beq k a then t else FastTrie.getChild a rest

def FastTrie.insertCh (a : ℕ) (insSub : FastTrie → FastTrie) :
    List (ℕ × FastTrie) → List (ℕ × FastTrie)
  | [] => [(a, insSub .empty)]
  | (k, t) :: rest =>
    if Nat.beq k a then (k, insSub t) :: rest
    else (k, t) :: FastTrie.insertCh a insSub rest

def FastTrie.insert : List ℕ → FastTrie → FastTrie
  | [], .empty => .node true []
  | [], .node _ ch => .node true ch
  | a :: w, .empty => .node false [(a, FastTrie.insert w .empty)]
  | a :: w, .node m ch => .node m (FastTrie.insertCh a (FastTrie.insert w) ch)

def FastTrie.insertChainHere (c : ℕ) : ℕ → FastTrie → FastTrie
  | 0, t => t
  | 1, .empty => .node true []
  | 1, .node _ ch => .node true ch
  | n + 1, .empty => .node true [(c, FastTrie.insertChainHere c n .empty)]
  | n + 1, .node _ ch => .node true (FastTrie.insertCh c (FastTrie.insertChainHere c n) ch)

def FastTrie.insertChain (c n : ℕ) : List ℕ → FastTrie → FastTrie
  | [], t => FastTrie.insertChainHere c n t
  | a :: w, .empty => .node false [(a, FastTrie.insertChain c n w .empty)]
  | a :: w, .node m ch => .node m (FastTrie.insertCh a (FastTrie.insertChain c n w) ch)

def FastTrie.insertAt (f : FastTrie → FastTrie) : List ℕ → FastTrie → FastTrie
  | [], t => f t
  | a :: w, .empty => .node false [(a, FastTrie.insertAt f w .empty)]
  | a :: w, .node m ch => .node m (FastTrie.insertCh a (FastTrie.insertAt f w) ch)

def FastTrie.step : FastTrie → ℕ → FastTrie
  | .empty, _ => .empty
  | .node _ ch, a => FastTrie.getChild a ch

def FastTrie.isMem : FastTrie → Bool
  | .empty => false
  | .node m _ => m

def FastTrie.mem : FastTrie → List ℕ → Bool
  | t, [] => t.isMem
  | t, a :: rest => (t.step a).mem rest

def FastTrie.walk : FastTrie → List ℕ → FastTrie
  | t, [] => t
  | t, a :: rest => (t.step a).walk rest

/-! ## Fast gate descriptors and word generators -/

structure FastGate where
  b₁ : Bool
  b₂ : Bool
  b₃ : Bool
  x₁ : ℕ
  x₂ : ℕ
  x₃ : ℕ
  c : ℕ
  s : ℕ
  t : ℕ
  l1 : ℕ
  l2 : ℕ
  l3 : ℕ
  r1 : ℕ
  r2 : ℕ
  r3 : ℕ

def mkFastGates (pCnt qCnt idx : ℕ) : List GateProfile → List FastGate
  | [] => []
  | g :: rest =>
    let base := 2 + pCnt + qCnt + 9 * idx
    { b₁ := g.b₁, b₂ := g.b₂, b₃ := g.b₃
      x₁ := if g.b₁ then 2 + g.v₁ else 2 + pCnt + g.v₁
      x₂ := if g.b₂ then 2 + g.v₂ else 2 + pCnt + g.v₂
      x₃ := if g.b₃ then 2 + g.v₃ else 2 + pCnt + g.v₃
      c := base, s := base + 1, t := base + 2
      l1 := base + 3, l2 := base + 4, l3 := base + 5
      r1 := base + 6, r2 := base + 7, r3 := base + 8 } :: mkFastGates pCnt qCnt (idx + 1) rest

def repN : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | n + 1, a, acc => repN n a (a :: acc)

def insertLocalP (g : FastGate) (t : FastTrie) : FastTrie :=
  match g.b₁, g.b₂, g.b₃ with
  | false, false, false => FastTrie.insertChain g.c 5 [] t
  | true,  false, true  => FastTrie.insertChain g.c 10 [] t
  | true,  true,  false => FastTrie.insertChain g.c 15 [] t
  | false, false, true  =>
    let t := FastTrie.insertChain g.c 5 [] t
    FastTrie.insertChain g.c 5 (repN 15 g.c []) t
  | false, true,  false =>
    let t := FastTrie.insertChain g.c 5 [] t
    let t := FastTrie.insertChain g.c 5 (repN 10 g.c []) t
    let t := FastTrie.insertChain g.c 5 (repN 20 g.c []) t
    FastTrie.insertChain g.c 5 [g.l3, g.c, g.c, g.c, g.c, g.c] t
  | true,  true,  true  => FastTrie.insertChain g.c 30 [] t
  | _, _, _ => t

def insertSlotP1 (b : Bool) (x l r c d : ℕ) (t : FastTrie) : FastTrie :=
  if b then
    let t := FastTrie.insertChain c d [x, l] t
    FastTrie.insert (repN d c [r]) t
  else t

def insertSlotP (g : FastGate) (t : FastTrie) : FastTrie :=
  let t := insertSlotP1 g.b₁ g.x₁ g.l1 g.r1 g.c 5 t
  let t := insertSlotP1 g.b₂ g.x₂ g.l2 g.r2 g.c 10 t
  insertSlotP1 g.b₃ g.x₃ g.l3 g.r3 g.c 15 t

def fastAnnH (b₁ b₂ b₃ : Bool) : ℕ :=
  match b₁, b₂, b₃ with
  | false, false, false => 4
  | true,  false, true  => 9
  | true,  true,  false => 14
  | false, false, true  => 4
  | false, true,  false => 4
  | _,     _,     _     => 0

def insertExtAt (fgates : List FastGate) (last : Option ℕ) (sub : FastTrie) : FastTrie :=
  fgates.foldl (fun t g =>
    let ann := fastAnnH g.b₁ g.b₂ g.b₃
    let t :=
      if Nat.beq ann 0 then t
      else match last with
        | some c => if Nat.beq c g.c then t else FastTrie.insertChain g.c ann [g.c] t
        | none => FastTrie.insertChain g.c ann [g.c] t
    let t := if !g.b₁ then FastTrie.insertChain g.c 5 [g.l1] t else t
    let t := if !g.b₂ then FastTrie.insertChain g.c 10 [g.l2] t else t
    if !g.b₃ then FastTrie.insertChain g.c 15 [g.l3] t else t) sub

def insertExt (fgates : List FastGate) (t : FastTrie) (u : List ℕ) : FastTrie :=
  FastTrie.insertAt (insertExtAt fgates u.getLast?) u t

def insertLocalQRev (g : FastGate) (t : FastTrie) : FastTrie :=
  match g.b₁, g.b₂, g.b₃ with
  | false, false, false =>
    [5, 10, 15, 20, 25].foldl (fun t' k => FastTrie.insert (repN k g.c []) t') (FastTrie.insert [g.t, g.c] t)
  | true,  false, true  =>
    [10, 20].foldl (fun t' k => FastTrie.insert (repN k g.c []) t') (FastTrie.insert (g.r3 :: repN 5 g.c []) t)
  | true,  true,  false => FastTrie.insert (repN 15 g.c []) t
  | false, false, true  =>
    [5, 10].foldl (fun t' k => FastTrie.insert (repN k g.c []) t') (FastTrie.insert [g.t, g.c] t)
  | false, true,  false =>
    FastTrie.insert [g.t, g.c] (FastTrie.insert (repN 5 g.c []) t)
  | _, _, _ => t

def insertSlotQRev1 (b : Bool) (x l r c d : ℕ) (t : FastTrie) : FastTrie :=
  if !b then
    let t := FastTrie.insertChain c d [x, r] t
    FastTrie.insert (repN d c [l]) t
  else t

def insertSlotQRev (g : FastGate) (t : FastTrie) : FastTrie :=
  let t := insertSlotQRev1 g.b₁ g.x₁ g.l1 g.r1 g.c 5 t
  let t := insertSlotQRev1 g.b₂ g.x₂ g.l2 g.r2 g.c 10 t
  insertSlotQRev1 g.b₃ g.x₃ g.l3 g.r3 g.c 15 t

def fastLocalE (g : FastGate) : List (List ℕ) :=
  match g.b₁, g.b₂, g.b₃ with
  | true,  false, true  => [repN 15 g.c [g.r3]]
  | false, false, true  => [repN 15 g.c []]
  | false, true,  false => [repN 10 g.c [], repN 20 g.c [], g.l3 :: repN 5 g.c []]
  | _, _, _ => []

def fastLocalQPairs (g : FastGate) : List (List ℕ × List ℕ) :=
  match g.b₁, g.b₂, g.b₃ with
  | false, false, false =>
    [5, 10, 15, 20, 25].map (fun k => let w := repN k g.c []; (w, w)) ++ [([g.c, g.t], [g.t, g.c])]
  | true,  false, true  =>
    [10, 20].map (fun k => let w := repN k g.c []; (w, w)) ++ [(repN 5 g.c [g.r3], g.r3 :: repN 5 g.c [])]
  | true,  true,  false => [let w := repN 15 g.c []; (w, w)]
  | false, false, true  =>
    [5, 10].map (fun k => let w := repN k g.c []; (w, w)) ++ [([g.c, g.t], [g.t, g.c])]
  | false, true,  false => [(repN 5 g.c [], repN 5 g.c []), ([g.c, g.t], [g.t, g.c])]
  | _, _, _ => []

def fastSlotQPair1GoRev (x r c : ℕ) : ℕ → List ℕ → List ℕ → List (List ℕ × List ℕ)
  | 0, _, _ => []
  | k + 1, fwd, revC => (fwd, x :: r :: revC) :: fastSlotQPair1GoRev x r c k (c :: fwd) (c :: revC)

def fastSlotQPair1 (b : Bool) (x l r c d : ℕ) : List (List ℕ × List ℕ) :=
  if !b then
    fastSlotQPair1GoRev x r c d [r, x] [] ++ [(l :: repN d c [], repN d c [l])]
  else []

def fastSlotQPairs (g : FastGate) : List (List ℕ × List ℕ) :=
  fastSlotQPair1 g.b₁ g.x₁ g.l1 g.r1 g.c 5 ++
  fastSlotQPair1 g.b₂ g.x₂ g.l2 g.r2 g.c 10 ++
  fastSlotQPair1 g.b₃ g.x₃ g.l3 g.r3 g.c 15

def fastClausePairs (g : FastGate) : List (List ℕ × List ℕ) :=
  let c30 := repN 30 g.c []
  let c5 := repN 5 g.c []
  let c10 := repN 10 g.c []
  let c15 := repN 15 g.c []
  [ (c30, c30),
    ([g.s], [g.s]),
    ([g.c, g.c, g.s], [g.s, g.c, g.c]),
    ([g.t], [g.t]),
    ([g.c, g.c, g.c, g.t], [g.t, g.c, g.c, g.c]),
    (repN 6 g.c [g.t], g.t :: repN 6 g.c []),
    ([g.l1], [g.l1]),
    (g.x₁ :: g.l1 :: c5, repN 5 g.c [g.l1, g.x₁]),
    ([g.r1], [g.r1]),
    (repN 5 g.c [g.r1, g.x₁], g.x₁ :: g.r1 :: c5),
    ([g.l2], [g.l2]),
    (g.x₂ :: g.l2 :: c10, repN 10 g.c [g.l2, g.x₂]),
    ([g.r2], [g.r2]),
    (repN 10 g.c [g.r2, g.x₂], g.x₂ :: g.r2 :: c10),
    ([g.l3], [g.l3]),
    (g.x₃ :: g.l3 :: c15, repN 15 g.c [g.l3, g.x₃]),
    ([g.r3], [g.r3]),
    (repN 15 g.c [g.r3, g.x₃], g.x₃ :: g.r3 :: c15) ]

/-! ## Fast B·Q and Neg counting engine -/

def qFlagsFastAux : FastTrie → List Bool → List ℕ → (ℕ × List Bool)
  | _, acc, [] => (0, acc)
  | t, acc, a :: rest =>
    match t.step a with
    | .empty =>
      match rest with
      | [] => (0, false :: acc)
      | _ :: _ => (rest.length, acc)
    | nextT => qFlagsFastAux nextT (nextT.isMem :: acc) rest

def qFlagsFull : FastTrie → List Bool → List ℕ → (FastTrie × List Bool)
  | t, acc, [] => (t, acc)
  | t, acc, a :: rest =>
    let nextT := t.step a
    qFlagsFull nextT (nextT.isMem :: acc) rest

def skipWalk (prevInP : Bool) (tP tE : FastTrie) : ℕ → List ℕ → (Bool × FastTrie × FastTrie × List ℕ)
  | 0, w => (prevInP, tP, tE, w)
  | _, [] => (false, .empty, .empty, [])
  | k + 1, a :: w =>
    match tP, prevInP, tE with
    | .empty, false, .empty => (false, .empty, .empty, [])
    | _, _, _ =>
      let nextP := tP.step a
      let nextE := tE.step a
      skipWalk nextP.isMem nextP nextE k w

def countFastLoop (prevInP : Bool) (tP tE : FastTrie) :
    List ℕ → List Bool → ℕ → ℕ → (ℕ × ℕ)
  | [], _, bq, neg => (bq, neg)
  | _, [], bq, neg => (bq, neg)
  | a :: rest, q :: qs, bq, neg =>
    match tP, prevInP, tE with
    | .empty, false, .empty => (bq, neg)
    | _, _, _ =>
      let nextP := tP.step a
      let curInP := nextP.isMem
      let nextE := tE.step a
      let curInE := nextE.isMem
      let bq' := if !curInP && prevInP && q then bq + 1 else bq
      let neg' := if curInE && q then neg + 1 else neg
      countFastLoop curInP nextP nextE rest qs bq' neg'

def countFastWithRev (tP tQrev tE : FastTrie) (w revW : List ℕ) : ℕ × ℕ :=
  match w with
  | [] => (0, 0)
  | _ :: _ =>
    let (skip, qf) := qFlagsFastAux tQrev [tQrev.isMem] revW
    match skip with
    | 0 =>
      match qf with
      | [] => (0, 0)
      | q0 :: qs =>
        let initNeg := if q0 then 1 else 0
        countFastLoop tP.isMem tP tE w qs 0 initNeg
    | _ + 1 =>
      let (prevInP, tP', tE', w') := skipWalk tP.isMem tP tE skip w
      countFastLoop prevInP tP' tE' w' qf 0 0

structure QInfo where
  word : List ℕ
  revWord : List ℕ
  endQ : FastTrie
  flagsTail : List Bool
  q0 : Bool

def mkQInfo (tQrev : FastTrie) (p : List ℕ × List ℕ) : QInfo :=
  let (endQ, qf) := qFlagsFull tQrev [tQrev.isMem] p.2
  match qf with
  | [] => ⟨p.1, p.2, endQ, [], false⟩
  | q0 :: qs => ⟨p.1, p.2, endQ, qs, q0⟩

structure UInfo where
  word : List ℕ
  revWord : List ℕ
  inP : Bool
  isB : Bool
  inE : Bool
  tP : FastTrie
  tE : FastTrie

def walkPEAux (prevInP : Bool) (cP cE : FastTrie) : List ℕ → Bool × Bool × Bool × FastTrie × FastTrie
  | [] => (cP.isMem, false, cE.isMem, cP, cE)
  | [a] =>
    let nP := cP.step a
    let nE := cE.step a
    let mP := nP.isMem
    (mP, !mP && prevInP, nE.isMem, nP, nE)
  | a :: rest =>
    let nP := cP.step a
    let nE := cE.step a
    walkPEAux nP.isMem nP nE rest

def mkUInfo (tP tE : FastTrie) (u : List ℕ) : UInfo :=
  let (inP, isB, inE, tPu, tEu) := walkPEAux tP.isMem tP tE u
  ⟨u, u.reverse, inP, isB, inE, tPu, tEu⟩

def countSplit (tP tE : FastTrie) (ui : UInfo) (qi : QInfo) : ℕ × ℕ :=
  let dead :=
    match ui.revWord with
    | [] => false
    | a :: _ =>
      match qi.endQ with
      | .empty => true
      | .node _ ch => match FastTrie.getChild a ch with | .empty => true | _ => false
  if dead then
    let bq0 := if ui.isB && qi.q0 then 1 else 0
    let neg0 := if ui.inE && qi.q0 then 1 else 0
    countFastLoop ui.inP ui.tP ui.tE qi.word qi.flagsTail bq0 neg0
  else
    let (skip, qf) := qFlagsFastAux qi.endQ (qi.q0 :: qi.flagsTail) ui.revWord
    match skip with
    | 0 =>
      match qf with
      | [] => (0, 0)
      | q0 :: qs =>
        let initNeg := if q0 then 1 else 0
        countFastLoop tP.isMem tP tE (ui.word ++ qi.word) qs 0 initNeg
    | _ + 1 =>
      let (prevInP, tP', tE', w') := skipWalk tP.isMem tP tE skip (ui.word ++ qi.word)
      countFastLoop prevInP tP' tE' w' qf 0 0

def listStartsWith : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => Nat.beq a b && listStartsWith as bs

def collisionPairsAux (tP : FastTrie) (qInfos : List QInfo) :
    Bool → FastTrie → List ℕ → List ℕ → List (List ℕ × QInfo)
  | _, _, _, [] => []
  | _, _, _, [_] => []
  | prevInP, tCur, revPref, a :: rest =>
    let nextT := tCur.step a
    let curInP := nextT.isMem
    let revPref' := a :: revPref
    let here :=
      if !curInP && prevInP then
        let first := revPref'.reverse
        qInfos.filterMap fun qi =>
          if listStartsWith rest qi.word then some (first, qi) else none
      else []
    here ++ collisionPairsAux tP qInfos curInP nextT revPref' rest

def collisionPairsFromPole (tP : FastTrie) (qInfos : List QInfo) (pole : List ℕ) :
    List (List ℕ × QInfo) :=
  collisionPairsAux tP qInfos tP.isMem tP [] pole

/-- Fast pure-kernel certificate verifier for a `ProfileSpec`. -/
def checkOkW (trieP trieQrev trieE : FastTrie) (E_words : List (List ℕ))
    (Q_nonempty_pairs : List (List ℕ × List ℕ)) : Bool :=
  match E_words with
  | [] =>
    Q_nonempty_pairs.all fun (w, rw) =>
      let (bq, neg) := countFastWithRev trieP trieQrev trieE w rw
      Nat.beq bq neg || Nat.beq bq (neg + 1)
  | _ :: _ =>
    let Q_pairs := ([], []) :: Q_nonempty_pairs
    let qInfos := Q_pairs.map (mkQInfo trieQrev)
    let eInfos := E_words.map (mkUInfo trieP trieE)
    let okQ := qInfos.tail.all fun qi =>
      let initNeg := if qi.q0 then 1 else 0
      let (bq, neg) := countFastLoop trieP.isMem trieP trieE qi.word qi.flagsTail 0 initNeg
      Nat.beq bq neg || Nat.beq bq (neg + 1)
    let okEQ := eInfos.all fun ui =>
      qInfos.all fun qi =>
        let (bq, neg) := countSplit trieP trieE ui qi
        Nat.beq bq neg || Nat.beq bq (neg + 1)
    let collPairs := E_words.flatMap (collisionPairsFromPole trieP qInfos)
    let okC := collPairs.all fun (first, qi) =>
      let ui := mkUInfo trieP trieE first
      let (bq, neg) := countSplit trieP trieE ui qi
      Nat.beq bq neg || Nat.beq bq (neg + 1)
    okQ && okEQ && okC

def checkOkD (trieP trieQrev trieE : FastTrie) (D_pairs : List (List ℕ × List ℕ)) : Bool :=
  D_pairs.all fun (w, rw) =>
    let (bq, neg) := countFastWithRev trieP trieQrev trieE w rw
    Nat.beq bq (neg + 1)

def checkProfileFast (prof : ProfileSpec) : Bool :=
  if !prof.gates.all (fun g => validRowBool g.b₁ g.b₂ g.b₃) then false
  else
    let pCnt := prof.pClassCount
    let qCnt := prof.qClassCount
    let fgates := mkFastGates pCnt qCnt 0 prof.gates
    let v1Words := [0] :: (List.range pCnt).map (fun k => [2 + k])
    let v0Words := [1] :: (List.range qCnt).map (fun k => [2 + pCnt + k])
    let E_words := fgates.flatMap fastLocalE
    let trieP := fgates.foldl (fun t g => insertSlotP g (insertLocalP g t)) (FastTrie.insert [] .empty)
    let trieP := v1Words.foldl (fun t w => FastTrie.insert w t) trieP
    let trieP := E_words.foldl (insertExt fgates) trieP
    let trieQrev := fgates.foldl (fun t g => insertSlotQRev g (insertLocalQRev g t)) (FastTrie.insert [] .empty)
    let trieQrev := v0Words.foldl (fun t w => FastTrie.insert w t) trieQrev
    let trieE := E_words.foldl (fun t w => FastTrie.insert w t) .empty
    let Q_nonempty_pairs :=
      v0Words.map (fun w => (w, w)) ++
      fgates.flatMap (fun g => fastLocalQPairs g ++ fastSlotQPairs g)
    let okW := checkOkW trieP trieQrev trieE E_words Q_nonempty_pairs
    let D_pairs :=
      [([0, 0], [0, 0]), ([1, 1], [1, 1]), ([0, 1], [1, 0]), ([0, 0, 1], [1, 0, 0])] ++
      (v1Words ++ v0Words).map (fun w => let ww := w ++ w; (ww, ww)) ++
      fgates.flatMap fastClausePairs
    let okD := checkOkD trieP trieQrev trieE D_pairs
    okW && okD

/-! ## Section 1: `FastTrie` membership algebra -/

section FastTrieLemmas

private theorem nat_beq_eq_decide (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b
  · have hne : a ≠ b := fun he => by subst he; simp_all
    simp [hne]
  · exact (decide_eq_true (Nat.beq_eq.mp h)).symm

@[simp]
theorem FastTrie.step_empty (a : ℕ) : FastTrie.empty.step a = .empty := rfl

@[simp]
theorem FastTrie.mem_empty : ∀ x : List ℕ, FastTrie.empty.mem x = false
  | [] => rfl
  | _ :: x => FastTrie.mem_empty x

@[simp]
theorem FastTrie.walk_nil (t : FastTrie) : t.walk [] = t := rfl

@[simp]
theorem FastTrie.walk_cons (t : FastTrie) (a : ℕ) (w : List ℕ) :
    t.walk (a :: w) = (t.step a).walk w := rfl

@[simp]
theorem FastTrie.walk_empty : ∀ x : List ℕ, FastTrie.empty.walk x = .empty
  | [] => rfl
  | _ :: x => FastTrie.walk_empty x

theorem FastTrie.walk_append (t : FastTrie) : ∀ u v : List ℕ, t.walk (u ++ v) = (t.walk u).walk v
  | [], _ => rfl
  | a :: u, v => FastTrie.walk_append (t.step a) u v

theorem FastTrie.mem_eq_isMem_walk (t : FastTrie) : ∀ x : List ℕ, t.mem x = (t.walk x).isMem
  | [] => rfl
  | a :: x => FastTrie.mem_eq_isMem_walk (t.step a) x

theorem FastTrie.mem_append (t : FastTrie) (u v : List ℕ) :
    t.mem (u ++ v) = (t.walk u).mem v := by
  rw [FastTrie.mem_eq_isMem_walk, FastTrie.walk_append, ← FastTrie.mem_eq_isMem_walk]

theorem FastTrie.isMem_walk (t : FastTrie) (x : List ℕ) : (t.walk x).isMem = t.mem x :=
  (FastTrie.mem_eq_isMem_walk t x).symm

theorem FastTrie.getChild_insertCh (a b : ℕ) (f : FastTrie → FastTrie) :
    ∀ ch : List (ℕ × FastTrie),
      FastTrie.getChild b (FastTrie.insertCh a f ch) =
        if b = a then f (FastTrie.getChild a ch) else FastTrie.getChild b ch
  | [] => by
    simp only [FastTrie.insertCh, FastTrie.getChild, nat_beq_eq_decide]
    by_cases h : b = a
    · subst h; simp
    · have hne : a ≠ b := Ne.symm h
      simp [h, hne]
  | (k, t) :: rest => by
    simp only [FastTrie.insertCh, nat_beq_eq_decide]
    by_cases hka : k = a <;> by_cases hkb : k = b
    · have hba : b = a := hkb.symm.trans hka
      simp [FastTrie.getChild, hka, hba]
    · have hba : b ≠ a := fun hb => hkb (hka.trans hb.symm)
      simp [FastTrie.getChild, nat_beq_eq_decide, hka, hba, Ne.symm hba]
    · have hba : b ≠ a := fun hb => hka (hkb.trans hb)
      simp [FastTrie.getChild, hkb, hba]
    · simp only [hka, decide_false, Bool.false_eq_true, ↓reduceIte, FastTrie.getChild,
        nat_beq_eq_decide, hkb]
      exact FastTrie.getChild_insertCh a b f rest

theorem FastTrie.mem_insert_iff :
    ∀ (w x : List ℕ) (t : FastTrie),
      (t.insert w).mem x = true ↔ t.mem x = true ∨ x = w
  | [], x, t => by
    cases t <;> cases x with
    | nil => simp [FastTrie.insert, FastTrie.mem, FastTrie.isMem]
    | cons a x => simp [FastTrie.insert, FastTrie.mem, FastTrie.step, FastTrie.getChild]
  | a :: w, x, t => by
    cases x with
    | nil =>
      cases t <;> simp [FastTrie.insert, FastTrie.mem, FastTrie.isMem]
    | cons b x =>
      cases t with
      | empty =>
        simp only [FastTrie.insert, FastTrie.mem, FastTrie.step, FastTrie.getChild,
          nat_beq_eq_decide, FastTrie.mem_empty, Bool.false_eq_true, false_or]
        by_cases hba : b = a
        · subst hba
          simpa using FastTrie.mem_insert_iff w x .empty
        · have hab : a ≠ b := Ne.symm hba
          simp [hab, hba]
      | node m ch =>
        simp only [FastTrie.insert, FastTrie.mem, FastTrie.step, FastTrie.getChild_insertCh]
        by_cases hba : b = a
        · subst hba
          simpa using FastTrie.mem_insert_iff w x (FastTrie.getChild b ch)
        · simp [hba]

theorem FastTrie.mem_insertChainHere_iff (c : ℕ) :
    ∀ (n : ℕ) (t : FastTrie) (x : List ℕ),
      (t.insertChainHere c n).mem x = true ↔
        t.mem x = true ∨ ∃ k, k < n ∧ x = List.replicate k c
  | 0, t, x => by simp [FastTrie.insertChainHere]
  | 1, t, x => by
    cases t <;> cases x with
    | nil => simp [FastTrie.insertChainHere, FastTrie.mem, FastTrie.isMem]
    | cons b x =>
      constructor
      · intro h; left; simp only [FastTrie.insertChainHere, FastTrie.mem, FastTrie.step, FastTrie.getChild] at h; exact h
      · rintro (h | ⟨k, hk, heq⟩)
        · simp only [FastTrie.insertChainHere, FastTrie.mem, FastTrie.step, FastTrie.getChild]; exact h
        · have hk0 : k = 0 := Nat.lt_one_iff.mp hk
          subst hk0; simp at heq
  | n + 2, t, x => by
    cases x with
    | nil =>
      cases t <;> simp [FastTrie.insertChainHere, FastTrie.mem, FastTrie.isMem]
    | cons b x =>
      have hrep : (∃ k, k < n + 2 ∧ b :: x = List.replicate k c) ↔
          (b = c ∧ ∃ k, k < n + 1 ∧ x = List.replicate k c) := by
        constructor
        · rintro ⟨k, hk, heq⟩
          cases k with
          | zero => simp at heq
          | succ k =>
            simp [List.replicate_succ] at heq
            exact ⟨heq.1, k, Nat.lt_of_succ_lt_succ hk, heq.2⟩
        · rintro ⟨rfl, k, hk, rfl⟩
          exact ⟨k + 1, Nat.succ_lt_succ hk, rfl⟩
      cases t with
      | empty =>
        simp only [FastTrie.insertChainHere, FastTrie.mem, FastTrie.step, FastTrie.getChild,
          nat_beq_eq_decide, FastTrie.mem_empty, Bool.false_eq_true, false_or]
        by_cases hbc : b = c
        · subst hbc
          have ih := FastTrie.mem_insertChainHere_iff b (n + 1) .empty x
          simp only [FastTrie.mem_empty, Bool.false_eq_true, false_or] at ih
          simp [ih, hrep]
        · have hcb : c ≠ b := Ne.symm hbc
          simp [hcb, hbc, hrep]
      | node m ch =>
        simp only [FastTrie.insertChainHere, FastTrie.mem, FastTrie.step, FastTrie.getChild_insertCh]
        by_cases hbc : b = c
        · subst hbc
          have ih := FastTrie.mem_insertChainHere_iff b (n + 1) (FastTrie.getChild b ch) x
          simp [ih, hrep]
        · simp [hbc, hrep]

theorem FastTrie.mem_insertChain_iff (c n : ℕ) :
    ∀ (w x : List ℕ) (t : FastTrie),
      (t.insertChain c n w).mem x = true ↔
        t.mem x = true ∨ ∃ k, k < n ∧ x = w ++ List.replicate k c
  | [], x, t => by
    simpa [FastTrie.insertChain] using FastTrie.mem_insertChainHere_iff c n t x
  | a :: w, x, t => by
    cases x with
    | nil =>
      cases t <;> simp [FastTrie.insertChain, FastTrie.mem, FastTrie.isMem]
    | cons b x =>
      cases t with
      | empty =>
        simp only [FastTrie.insertChain, FastTrie.mem, FastTrie.step, FastTrie.getChild,
          nat_beq_eq_decide, FastTrie.mem_empty, Bool.false_eq_true, false_or]
        by_cases hba : b = a
        · subst hba
          have ih := FastTrie.mem_insertChain_iff c n w x .empty
          simp only [FastTrie.mem_empty, Bool.false_eq_true, false_or] at ih
          simp [ih]
        · have hab : a ≠ b := Ne.symm hba
          simp [hab, hba]
      | node m ch =>
        simp only [FastTrie.insertChain, FastTrie.mem, FastTrie.step, FastTrie.getChild_insertCh]
        by_cases hba : b = a
        · subst hba
          simpa using FastTrie.mem_insertChain_iff c n w x (FastTrie.getChild b ch)
        · simp [hba]

theorem FastTrie.mem_insertAt_iff (f : FastTrie → FastTrie)
    (hf : ∀ sub x, (f sub).mem x = true ↔ sub.mem x = true ∨ (f .empty).mem x = true) :
    ∀ (u x : List ℕ) (t : FastTrie),
      (t.insertAt f u).mem x = true ↔
        t.mem x = true ∨ (u <+: x ∧ (f .empty).mem (x.drop u.length) = true)
  | [], x, t => by
    simpa [FastTrie.insertAt, List.nil_prefix] using hf t x
  | a :: u, x, t => by
    cases x with
    | nil =>
      cases t <;> simp [FastTrie.insertAt, FastTrie.mem, FastTrie.isMem]
    | cons b x =>
      cases t with
      | empty =>
        simp only [FastTrie.insertAt, FastTrie.mem, FastTrie.step, FastTrie.getChild,
          nat_beq_eq_decide, FastTrie.mem_empty, Bool.false_eq_true, false_or]
        by_cases hba : b = a
        · subst hba
          have ih := FastTrie.mem_insertAt_iff f hf u x .empty
          simp only [FastTrie.mem_empty, Bool.false_eq_true, false_or] at ih
          simp [ih, List.cons_prefix_cons]
        · have hab : a ≠ b := Ne.symm hba
          simp [hab, List.cons_prefix_cons]
      | node m ch =>
        simp only [FastTrie.insertAt, FastTrie.mem, FastTrie.step, FastTrie.getChild_insertCh]
        by_cases hba : b = a
        · subst hba
          simpa [List.cons_prefix_cons] using FastTrie.mem_insertAt_iff f hf u x (FastTrie.getChild b ch)
        · simp [hba, Ne.symm hba, List.cons_prefix_cons]

theorem FastTrie.foldl_mem_iff {α : Type*} (L : List α) (P : α → List ℕ → Prop)
    (f : FastTrie → α → FastTrie)
    (hf : ∀ t a x, (f t a).mem x = true ↔ t.mem x = true ∨ P a x) :
    ∀ (t₀ : FastTrie) (x : List ℕ),
      (L.foldl f t₀).mem x = true ↔ t₀.mem x = true ∨ ∃ a ∈ L, P a x := by
  induction L with
  | nil => intro t₀ x; simp
  | cons a L ih =>
    intro t₀ x
    simp only [List.foldl_cons, ih, hf]
    constructor
    · rintro ((ht | ha) | ⟨b, hb, hP⟩)
      · exact Or.inl ht
      · exact Or.inr ⟨a, List.mem_cons_self, ha⟩
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hP⟩
    · rintro (ht | ⟨b, hb, hP⟩)
      · exact Or.inl (Or.inl ht)
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact Or.inl (Or.inr hP)
        · exact Or.inr ⟨b, hb, hP⟩

end FastTrieLemmas

/-! ## Section 2: `ProfileSpec.toGateSystem` algebra and trie correctness -/

section ProfileAlgebra

private theorem forall₂_mem_right {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, R a b
  | _, _, .nil, _, ha => absurd ha List.not_mem_nil
  | _, _, .cons h hr, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hab⟩ := forall₂_mem_right hr a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

private theorem forall₂_mem_left {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil, _, hb => absurd hb List.not_mem_nil
  | _, _, .cons h hr, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, hab⟩ := forall₂_mem_left hr b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hab⟩

theorem repN_eq (n a : ℕ) (acc : List ℕ) :
    repN n a acc = List.replicate n a ++ acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    simp [repN, ih, List.replicate_succ', List.append_assoc]

@[simp]
theorem repN_nil (n a : ℕ) : repN n a [] = List.replicate n a := by
  rw [repN_eq, List.append_nil]

theorem foldl_max_succ_le : ∀ (L : List ℕ) (init : ℕ), init ≤ L.foldl (fun acc v => max acc (v + 1)) init
  | [], _ => Nat.le_refl _
  | v :: L, init =>
    Nat.le_trans (Nat.le_max_left init (v + 1)) (foldl_max_succ_le L (max init (v + 1)))

theorem mem_foldl_max_succ_lt : ∀ (L : List ℕ) (init v : ℕ),
    v ∈ L → v + 1 ≤ L.foldl (fun acc x => max acc (x + 1)) init
  | [], _, _, hv => absurd hv List.not_mem_nil
  | x :: L, init, v, hv => by
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact Nat.le_trans (Nat.le_max_right init (v + 1)) (foldl_max_succ_le L _)
    · exact mem_foldl_max_succ_lt L _ v hv

theorem pVar_lt_pClassCount (prof : ProfileSpec) {g : GateProfile} (hg : g ∈ prof.gates)
    {v : ℕ} (hv : v ∈ g.pVars) : v < prof.pClassCount := by
  have hvmem : v ∈ prof.gates.flatMap GateProfile.pVars := List.mem_flatMap.mpr ⟨g, hg, hv⟩
  exact mem_foldl_max_succ_lt _ 0 v hvmem

theorem qVar_lt_qClassCount (prof : ProfileSpec) {g : GateProfile} (hg : g ∈ prof.gates)
    {v : ℕ} (hv : v ∈ g.qVars) : v < prof.qClassCount := by
  have hvmem : v ∈ prof.gates.flatMap GateProfile.qVars := List.mem_flatMap.mpr ⟨g, hg, hv⟩
  exact mem_foldl_max_succ_lt _ 0 v hvmem

theorem toFin_val_of_lt (prof : ProfileSpec) {k : ℕ} (hk : k < prof.alphabetSize) :
    (prof.toFin k).val = k := by
  simp [ProfileSpec.toFin, hk]

theorem localGateLetter_toNat_lt (l : LocalGateLetter) : l.toNat < 9 := by
  cases l <;> decide

structure GateCorr {A : ℕ} (fg : FastGate) (gs : GateSpec (Fin A)) : Prop where
  b₁ : fg.b₁ = gs.b₁
  b₂ : fg.b₂ = gs.b₂
  b₃ : fg.b₃ = gs.b₃
  x₁ : fg.x₁ = gs.x₁.val
  x₂ : fg.x₂ = gs.x₂.val
  x₃ : fg.x₃ = gs.x₃.val
  c  : fg.c  = (gs.letter .c).val
  s  : fg.s  = (gs.letter .s).val
  t  : fg.t  = (gs.letter .t).val
  l1 : fg.l1 = (gs.letter .l1).val
  l2 : fg.l2 = (gs.letter .l2).val
  l3 : fg.l3 = (gs.letter .l3).val
  r1 : fg.r1 = (gs.letter .r1).val
  r2 : fg.r2 = (gs.letter .r2).val
  r3 : fg.r3 = (gs.letter .r3).val

theorem GateCorr.slotVal {A : ℕ} {fg : FastGate} {gs : GateSpec (Fin A)} (hc : GateCorr fg gs) :
    (gs.slotVal 0 = fg.b₁) ∧ (gs.slotVal 1 = fg.b₂) ∧ (gs.slotVal 2 = fg.b₃) :=
  ⟨hc.b₁.symm, hc.b₂.symm, hc.b₃.symm⟩

theorem mkFastGates_corr (prof : ProfileSpec) :
    ∀ (idx : ℕ) (xs : List GateProfile),
      idx + xs.length ≤ prof.gates.length →
      (∀ g ∈ xs, g ∈ prof.gates) →
      List.Forall₂ GateCorr
        (mkFastGates prof.pClassCount prof.qClassCount idx xs)
        ((listEnumFrom idx xs).map (fun p => prof.gateSpecFin p.1 p.2))
  | _, [], _, _ => List.Forall₂.nil
  | idx, g :: xs, hlen, hsub => by
    have hg : g ∈ prof.gates := hsub g (by simp)
    have hidx : idx < prof.gates.length := by simp at hlen; omega
    have hlt_x₁ : (if g.b₁ then 2 + g.v₁ else 2 + prof.pClassCount + g.v₁) < prof.alphabetSize := by
      unfold ProfileSpec.alphabetSize
      cases hb : g.b₁
      · have hq : g.v₁ < prof.qClassCount := qVar_lt_qClassCount prof hg (by simp [GateProfile.qVars, hb])
        simp; omega
      · have hp : g.v₁ < prof.pClassCount := pVar_lt_pClassCount prof hg (by simp [GateProfile.pVars, hb])
        simp; omega
    have hlt_x₂ : (if g.b₂ then 2 + g.v₂ else 2 + prof.pClassCount + g.v₂) < prof.alphabetSize := by
      unfold ProfileSpec.alphabetSize
      cases hb : g.b₂
      · have hq : g.v₂ < prof.qClassCount := qVar_lt_qClassCount prof hg (by simp [GateProfile.qVars, hb])
        simp; omega
      · have hp : g.v₂ < prof.pClassCount := pVar_lt_pClassCount prof hg (by simp [GateProfile.pVars, hb])
        simp; omega
    have hlt_x₃ : (if g.b₃ then 2 + g.v₃ else 2 + prof.pClassCount + g.v₃) < prof.alphabetSize := by
      unfold ProfileSpec.alphabetSize
      cases hb : g.b₃
      · have hq : g.v₃ < prof.qClassCount := qVar_lt_qClassCount prof hg (by simp [GateProfile.qVars, hb])
        simp; omega
      · have hp : g.v₃ < prof.pClassCount := pVar_lt_pClassCount prof hg (by simp [GateProfile.pVars, hb])
        simp; omega
    have hlt_l : ∀ l : LocalGateLetter,
        2 + prof.pClassCount + prof.qClassCount + 9 * idx + l.toNat < prof.alphabetSize := by
      intro l
      have hl := localGateLetter_toNat_lt l
      unfold ProfileSpec.alphabetSize
      omega
    let base := 2 + prof.pClassCount + prof.qClassCount + 9 * idx
    let fg : FastGate :=
      { b₁ := g.b₁, b₂ := g.b₂, b₃ := g.b₃
        x₁ := if g.b₁ then 2 + g.v₁ else 2 + prof.pClassCount + g.v₁
        x₂ := if g.b₂ then 2 + g.v₂ else 2 + prof.pClassCount + g.v₂
        x₃ := if g.b₃ then 2 + g.v₃ else 2 + prof.pClassCount + g.v₃
        c := base, s := base + 1, t := base + 2
        l1 := base + 3, l2 := base + 4, l3 := base + 5
        r1 := base + 6, r2 := base + 7, r3 := base + 8 }
    have hcorr : GateCorr fg (prof.gateSpecFin idx g) := by
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (toFin_val_of_lt prof hlt_x₁).symm
      · exact (toFin_val_of_lt prof hlt_x₂).symm
      · exact (toFin_val_of_lt prof hlt_x₃).symm
      · simpa [fg, base, ProfileSpec.gateSpecFin, LocalGateLetter.toNat] using
          (toFin_val_of_lt prof (hlt_l .c)).symm
      · simpa [fg, base, ProfileSpec.gateSpecFin, LocalGateLetter.toNat] using
          (toFin_val_of_lt prof (hlt_l .s)).symm
      · simpa [fg, base, ProfileSpec.gateSpecFin, LocalGateLetter.toNat] using
          (toFin_val_of_lt prof (hlt_l .t)).symm
      · simpa [fg, base, ProfileSpec.gateSpecFin, LocalGateLetter.toNat] using
          (toFin_val_of_lt prof (hlt_l .l1)).symm
      · simpa [fg, base, ProfileSpec.gateSpecFin, LocalGateLetter.toNat] using
          (toFin_val_of_lt prof (hlt_l .l2)).symm
      · simpa [fg, base, ProfileSpec.gateSpecFin, LocalGateLetter.toNat] using
          (toFin_val_of_lt prof (hlt_l .l3)).symm
      · simpa [fg, base, ProfileSpec.gateSpecFin, LocalGateLetter.toNat] using
          (toFin_val_of_lt prof (hlt_l .r1)).symm
      · simpa [fg, base, ProfileSpec.gateSpecFin, LocalGateLetter.toNat] using
          (toFin_val_of_lt prof (hlt_l .r2)).symm
      · simpa [fg, base, ProfileSpec.gateSpecFin, LocalGateLetter.toNat] using
          (toFin_val_of_lt prof (hlt_l .r3)).symm
    have hrest : idx + 1 + xs.length ≤ prof.gates.length := by simp at hlen; omega
    have hsub' : ∀ g' ∈ xs, g' ∈ prof.gates := fun g' hg' => hsub g' (by simp [hg'])
    simpa [mkFastGates, listEnumFrom] using
      List.Forall₂.cons hcorr (mkFastGates_corr prof (idx + 1) xs hrest hsub')

private theorem exists_lt_5_add (base : ℕ) (x : List ℕ) (c : ℕ) :
    (∃ k, k < 5 ∧ x = List.replicate base c ++ List.replicate k c) ↔
      (∃ i ∈ [base, base + 1, base + 2, base + 3, base + 4], x = List.replicate i c) := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← List.replicate_add]
    refine ⟨base + k, ?_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · rintro ⟨i, hi, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by omega, by simp⟩
    · exact ⟨1, by omega, by rw [← List.replicate_add]⟩
    · exact ⟨2, by omega, by rw [← List.replicate_add]⟩
    · exact ⟨3, by omega, by rw [← List.replicate_add]⟩
    · exact ⟨4, by omega, by rw [← List.replicate_add]⟩

private theorem finRange3_flatMap {α : Type*} (f : Fin 3 → List α) :
    (List.finRange 3).flatMap f = f 0 ++ f 1 ++ f 2 := by
  simp [List.finRange_succ, List.finRange_zero, List.append_assoc]

theorem insertLocalP_mem_iff {A : ℕ} {fg : FastGate} {gs : GateSpec (Fin A)}
    (hc : GateCorr fg gs) (hval : validRowBool gs.b₁ gs.b₂ gs.b₃ = true)
    (t : FastTrie) (x : List ℕ) :
    (insertLocalP fg t).mem x = true ↔
      t.mem x = true ∨ x ∈ gs.localPWords.map (List.map Fin.val) := by
  have hb1 := hc.b₁; have hb2 := hc.b₂; have hb3 := hc.b₃
  have hgc := hc.c; have hgl3 := hc.l3
  cases h1 : gs.b₁ <;> cases h2 : gs.b₂ <;> cases h3 : gs.b₃
  · -- f f f
    simp only [insertLocalP, hb1, hb2, hb3, h1, h2, h3, FastTrie.mem_insertChain_iff,
      GateSpec.localPWords, rowLocalP, rowPcExps, List.map_map, Function.comp_def, hgc,
      List.nil_append, List.mem_map, List.mem_range, List.map_replicate, eq_comm (a := x)]
  · -- f f t
    simp only [insertLocalP, hb1, hb2, hb3, h1, h2, h3, FastTrie.mem_insertChain_iff,
      repN_nil, GateSpec.localPWords, rowLocalP, rowPcExps, List.map_map, Function.comp_def,
      List.nil_append, List.map_append, List.mem_append, List.mem_map, List.mem_range,
      List.map_replicate, ← hgc]
    rw [exists_lt_5_add 15 x fg.c]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by rcases h with ⟨k, hk, rfl⟩; exact ⟨k, hk, by simp [hgc]⟩))
      · exact Or.inr (Or.inr (by rcases h with ⟨i, hi, rfl⟩; exact ⟨i, hi, by simp [hgc]⟩))
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (by rcases h with ⟨k, hk, rfl⟩; exact ⟨k, hk, by simp [hgc]⟩))
      · exact Or.inr (by rcases h with ⟨i, hi, rfl⟩; exact ⟨i, hi, by simp [hgc]⟩)
  · -- f t f
    simp only [insertLocalP, hb1, hb2, hb3, h1, h2, h3, FastTrie.mem_insertChain_iff,
      repN_nil, GateSpec.localPWords, rowLocalP, rowPcExps, List.map_append,
      List.map_cons, List.map_nil, List.map_map, Function.comp_def, List.map_replicate,
      List.nil_append, ← hgc, ← hgl3]
    have hl3 : (∃ k, k < 5 ∧ x = [fg.l3, fg.c, fg.c, fg.c, fg.c, fg.c] ++ List.replicate k fg.c) ↔
        x = fg.l3 :: List.replicate 5 fg.c ∨
        x = fg.l3 :: List.replicate 6 fg.c ∨
        x = fg.l3 :: List.replicate 7 fg.c ∨
        x = fg.l3 :: List.replicate 8 fg.c ∨
        x = fg.l3 :: List.replicate 9 fg.c := by
      constructor
      · rintro ⟨k, hk, rfl⟩; interval_cases k <;> simp
      · intro hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
        · exact ⟨3, by omega, rfl⟩
        · exact ⟨4, by omega, rfl⟩
    have hadd5 : ∀ base, (∃ k, k < 5 ∧ x = List.replicate base fg.c ++ List.replicate k fg.c) ↔
        x = List.replicate base fg.c ∨ x = List.replicate (base + 1) fg.c ∨
        x = List.replicate (base + 2) fg.c ∨ x = List.replicate (base + 3) fg.c ∨
        x = List.replicate (base + 4) fg.c := by
      intro base
      rw [exists_lt_5_add]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨i, hi, rfl⟩; rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp
      · intro hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact ⟨base, Or.inl rfl, rfl⟩
        · exact ⟨base + 1, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨base + 2, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨base + 3, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
        · exact ⟨base + 4, Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
    rw [hl3, hadd5 10, hadd5 20]
    simp [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false, eq_comm (a := x), or_assoc]
  · -- f t t
    simp [validRowBool, h1, h2, h3] at hval
  · -- t f f
    simp [validRowBool, h1, h2, h3] at hval
  · -- t f t
    simp only [insertLocalP, hb1, hb2, hb3, h1, h2, h3, FastTrie.mem_insertChain_iff,
      GateSpec.localPWords, rowLocalP, rowPcExps, List.map_map, Function.comp_def, hgc,
      List.nil_append, List.mem_map, List.mem_range, List.map_replicate, eq_comm (a := x)]
  · -- t t f
    simp only [insertLocalP, hb1, hb2, hb3, h1, h2, h3, FastTrie.mem_insertChain_iff,
      GateSpec.localPWords, rowLocalP, rowPcExps, List.map_map, Function.comp_def, hgc,
      List.nil_append, List.mem_map, List.mem_range, List.map_replicate, eq_comm (a := x)]
  · -- t t t
    simp only [insertLocalP, hb1, hb2, hb3, h1, h2, h3, FastTrie.mem_insertChain_iff,
      GateSpec.localPWords, rowLocalP, rowPcExps, List.map_map, Function.comp_def, hgc,
      List.nil_append, List.mem_map, List.mem_range, List.map_replicate, eq_comm (a := x)]

theorem insertSlotP1_mem_iff (b : Bool) (x l r c d : ℕ) (t : FastTrie) (z : List ℕ) :
    (insertSlotP1 b x l r c d t).mem z = true ↔
      t.mem z = true ∨
        (b = true ∧ ((∃ k, k < d ∧ z = [x, l] ++ List.replicate k c) ∨ z = List.replicate d c ++ [r])) := by
  cases b
  · simp [insertSlotP1]
  · simp only [insertSlotP1, ↓reduceIte, FastTrie.mem_insert_iff, FastTrie.mem_insertChain_iff,
      repN_eq, true_and]
    rw [or_assoc]

theorem insertSlotP_mem_iff {A : ℕ} {fg : FastGate} {gs : GateSpec (Fin A)}
    (hc : GateCorr fg gs) (t : FastTrie) (z : List ℕ) :
    (insertSlotP fg t).mem z = true ↔
      t.mem z = true ∨ z ∈ gs.slotPWords.map (List.map Fin.val) := by
  simp only [insertSlotP, insertSlotP1_mem_iff]
  have ⟨hd0, hd1, hd2⟩ : slotDist 0 = 5 ∧ slotDist 1 = 10 ∧ slotDist 2 = 15 := ⟨rfl, rfl, rfl⟩
  simp only [GateSpec.slotPWords, finRange3_flatMap, GateSpec.slotVal,
    GateSpec.slotVar, GateSpec.slotL, GateSpec.slotR, hd0, hd1, hd2, ← hc.b₁, ← hc.b₂, ← hc.b₃]
  cases fg.b₁ <;> cases fg.b₂ <;> cases fg.b₃ <;>
    simp [List.map_append, List.map_map, Function.comp_def, ← hc.x₁, ← hc.x₂, ← hc.x₃,
      ← hc.l1, ← hc.l2, ← hc.l3, ← hc.r1, ← hc.r2, ← hc.r3, ← hc.c,
      eq_comm (a := z), or_assoc]

private theorem foldl_insert_repN_mem_iff (L : List ℕ) (c : ℕ) (t₀ : FastTrie) (x : List ℕ) :
    (L.foldl (fun t' k => FastTrie.insert (repN k c []) t') t₀).mem x = true ↔
      t₀.mem x = true ∨ ∃ k ∈ L, x = List.replicate k c :=
  FastTrie.foldl_mem_iff L (fun k z => z = List.replicate k c)
    (fun t' k => FastTrie.insert (repN k c []) t')
    (fun t' k z => by simpa [repN_nil] using FastTrie.mem_insert_iff (repN k c []) z t') t₀ x

theorem insertLocalQRev_mem_iff {A : ℕ} {fg : FastGate} {gs : GateSpec (Fin A)}
    (hc : GateCorr fg gs) (hval : validRowBool gs.b₁ gs.b₂ gs.b₃ = true)
    (t : FastTrie) (x : List ℕ) :
    (insertLocalQRev fg t).mem x = true ↔
      t.mem x = true ∨ ∃ w ∈ gs.localQWords, w ≠ [] ∧ (w.map Fin.val).reverse = x := by
  have hb1 := hc.b₁; have hb2 := hc.b₂; have hb3 := hc.b₃
  have hgc := hc.c; have hgt := hc.t; have hgr3 := hc.r3
  cases h1 : gs.b₁ <;> cases h2 : gs.b₂ <;> cases h3 : gs.b₃
  · -- f f f
    simp only [insertLocalQRev, hb1, hb2, hb3, h1, h2, h3, foldl_insert_repN_mem_iff,
      FastTrie.mem_insert_iff]
    simp only [GateSpec.localQWords, rowLocalQ, rowQcExps, h1, h2, h3,
      List.map_append, List.map_cons, List.map_nil, List.map_replicate,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    simp [← hgc, ← hgt]
    simp only [eq_comm (a := x), or_assoc]
    tauto
  · -- f f t
    simp only [insertLocalQRev, hb1, hb2, hb3, h1, h2, h3, foldl_insert_repN_mem_iff,
      FastTrie.mem_insert_iff]
    simp only [GateSpec.localQWords, rowLocalQ, rowQcExps, h1, h2, h3,
      List.map_append, List.map_cons, List.map_nil, List.map_replicate,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    simp [← hgc, ← hgt]
    simp only [eq_comm (a := x), or_assoc]
    tauto
  · -- f t f
    simp only [insertLocalQRev, hb1, hb2, hb3, h1, h2, h3, FastTrie.mem_insert_iff, repN_nil]
    simp only [GateSpec.localQWords, rowLocalQ, rowQcExps, h1, h2, h3,
      List.map_append, List.map_cons, List.map_nil, List.map_replicate,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    simp [← hgc, ← hgt]
    simp only [eq_comm (a := x), or_assoc]
  · -- f t t
    simp [validRowBool, h1, h2, h3] at hval
  · -- t f f
    simp [validRowBool, h1, h2, h3] at hval
  · -- t f t
    simp only [insertLocalQRev, hb1, hb2, hb3, h1, h2, h3, foldl_insert_repN_mem_iff]
    simp only [FastTrie.mem_insert_iff, repN_nil, GateSpec.localQWords, rowLocalQ, rowQcExps,
      h1, h2, h3, List.map_append, List.map_cons, List.map_nil, List.map_replicate,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    simp [← hgc, ← hgr3]
    simp only [eq_comm (a := x), or_assoc]
    tauto
  · -- t t f
    simp only [insertLocalQRev, hb1, hb2, hb3, h1, h2, h3, FastTrie.mem_insert_iff, repN_nil]
    simp only [GateSpec.localQWords, rowLocalQ, rowQcExps, h1, h2, h3,
      List.map_cons, List.map_nil, List.map_replicate, List.mem_cons, List.not_mem_nil, or_false]
    simp [← hgc]
    simp only [eq_comm (a := x)]
  · -- t t t
    simp only [insertLocalQRev, hb1, hb2, hb3, h1, h2, h3]
    simp [GateSpec.localQWords, rowLocalQ, rowQcExps, h1, h2, h3]

theorem insertSlotQRev1_mem_iff (b : Bool) (x l r c d : ℕ) (t : FastTrie) (z : List ℕ) :
    (insertSlotQRev1 b x l r c d t).mem z = true ↔
      t.mem z = true ∨
        (b = false ∧ ((∃ k, k < d ∧ z = [x, r] ++ List.replicate k c) ∨ z = List.replicate d c ++ [l])) := by
  cases b
  · simp only [insertSlotQRev1, Bool.not_false, ↓reduceIte, FastTrie.mem_insert_iff,
      FastTrie.mem_insertChain_iff, repN_eq, true_and]
    rw [or_assoc]
  · simp [insertSlotQRev1]

theorem insertSlotQRev_mem_iff {A : ℕ} {fg : FastGate} {gs : GateSpec (Fin A)}
    (hc : GateCorr fg gs) (t : FastTrie) (z : List ℕ) :
    (insertSlotQRev fg t).mem z = true ↔
      t.mem z = true ∨ ∃ w ∈ gs.slotQWords, (w.map Fin.val).reverse = z := by
  simp only [insertSlotQRev, insertSlotQRev1_mem_iff]
  have hex : (∃ w ∈ gs.slotQWords, (w.map Fin.val).reverse = z) ↔
      z ∈ gs.slotQWords.map (fun w => (w.map Fin.val).reverse) := by
    simp [eq_comm]
  rw [hex]
  have ⟨hd0, hd1, hd2⟩ : slotDist 0 = 5 ∧ slotDist 1 = 10 ∧ slotDist 2 = 15 := ⟨rfl, rfl, rfl⟩
  simp only [GateSpec.slotQWords, finRange3_flatMap, GateSpec.slotVal,
    GateSpec.slotVar, GateSpec.slotL, GateSpec.slotR, hd0, hd1, hd2, ← hc.b₁, ← hc.b₂, ← hc.b₃]
  cases fg.b₁ <;> cases fg.b₂ <;> cases fg.b₃ <;>
    simp [List.map_append, List.map_map, Function.comp_def, ← hc.x₁, ← hc.x₂, ← hc.x₃,
      ← hc.l1, ← hc.l2, ← hc.l3, ← hc.r1, ← hc.r2, ← hc.r3, ← hc.c,
      eq_comm (a := z), or_assoc]

theorem fastLocalE_eq {A : ℕ} {fg : FastGate} {gs : GateSpec (Fin A)}
    (hc : GateCorr fg gs) (hval : validRowBool gs.b₁ gs.b₂ gs.b₃ = true) :
    fastLocalE fg = gs.localEWords.map (List.map Fin.val) := by
  cases h1 : gs.b₁ <;> cases h2 : gs.b₂ <;> cases h3 : gs.b₃
  · simp [fastLocalE, GateSpec.localEWords, rowLocalE, hc.b₁, hc.b₂, hc.b₃, h1, h2, h3]
  · simp [fastLocalE, GateSpec.localEWords, rowLocalE, hc.b₁, hc.b₂, hc.b₃, h1, h2, h3, hc.c]
  · simp [fastLocalE, GateSpec.localEWords, rowLocalE, hc.b₁, hc.b₂, hc.b₃, h1, h2, h3, hc.c, hc.l3]
  · simp [validRowBool, h1, h2, h3] at hval
  · simp [validRowBool, h1, h2, h3] at hval
  · simp [fastLocalE, GateSpec.localEWords, rowLocalE, hc.b₁, hc.b₂, hc.b₃, h1, h2, h3,
      repN_eq, List.replicate, hc.c, hc.r3]
  · simp [fastLocalE, GateSpec.localEWords, rowLocalE, hc.b₁, hc.b₂, hc.b₃, h1, h2, h3]
  · simp [fastLocalE, GateSpec.localEWords, rowLocalE, hc.b₁, hc.b₂, hc.b₃, h1, h2, h3]

theorem fastAnnH_eq (b₁ b₂ b₃ : Bool) (hval : validRowBool b₁ b₂ b₃ = true) :
    fastAnnH b₁ b₂ b₃ = rowAnnH b₁ b₂ b₃ - 1 := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> simp_all [validRowBool, fastAnnH, rowAnnH]

private def extStepPred (g : FastGate) (last : Option ℕ) (r : List ℕ) : Prop :=
  (last ≠ some g.c ∧ ∃ k, k < fastAnnH g.b₁ g.b₂ g.b₃ ∧ r = [g.c] ++ List.replicate k g.c) ∨
  (g.b₁ = false ∧ ∃ k, k < 5 ∧ r = [g.l1] ++ List.replicate k g.c) ∨
  (g.b₂ = false ∧ ∃ k, k < 10 ∧ r = [g.l2] ++ List.replicate k g.c) ∨
  (g.b₃ = false ∧ ∃ k, k < 15 ∧ r = [g.l3] ++ List.replicate k g.c)

private theorem insertExtAt_step_mem_iff (g : FastGate) (last : Option ℕ) (t : FastTrie) (r : List ℕ) :
    (let ann := fastAnnH g.b₁ g.b₂ g.b₃
     let t :=
       if Nat.beq ann 0 then t
       else match last with
         | some c => if Nat.beq c g.c then t else FastTrie.insertChain g.c ann [g.c] t
         | none => FastTrie.insertChain g.c ann [g.c] t
     let t := if !g.b₁ then FastTrie.insertChain g.c 5 [g.l1] t else t
     let t := if !g.b₂ then FastTrie.insertChain g.c 10 [g.l2] t else t
     if !g.b₃ then FastTrie.insertChain g.c 15 [g.l3] t else t).mem r = true ↔
      t.mem r = true ∨ extStepPred g last r := by
  dsimp only
  have hann : (if Nat.beq (fastAnnH g.b₁ g.b₂ g.b₃) 0 then t
      else match last with
        | some c => if Nat.beq c g.c then t else FastTrie.insertChain g.c (fastAnnH g.b₁ g.b₂ g.b₃) [g.c] t
        | none => FastTrie.insertChain g.c (fastAnnH g.b₁ g.b₂ g.b₃) [g.c] t).mem r = true ↔
      t.mem r = true ∨ (last ≠ some g.c ∧ ∃ k, k < fastAnnH g.b₁ g.b₂ g.b₃ ∧ r = [g.c] ++ List.replicate k g.c) := by
    by_cases ha0 : fastAnnH g.b₁ g.b₂ g.b₃ = 0
    · simp [ha0]
    · simp only [nat_beq_eq_decide, ha0, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases last with
      | none => simp [FastTrie.mem_insertChain_iff]
      | some c =>
        by_cases hcg : c = g.c
        · simp [hcg]
        · simp [hcg, FastTrie.mem_insertChain_iff]
  have hb1 : ∀ t1 : FastTrie,
      (if !g.b₁ then FastTrie.insertChain g.c 5 [g.l1] t1 else t1).mem r = true ↔
        t1.mem r = true ∨ (g.b₁ = false ∧ ∃ k, k < 5 ∧ r = [g.l1] ++ List.replicate k g.c) := by
    intro t1; cases g.b₁ <;> simp [FastTrie.mem_insertChain_iff]
  have hb2 : ∀ t1 : FastTrie,
      (if !g.b₂ then FastTrie.insertChain g.c 10 [g.l2] t1 else t1).mem r = true ↔
        t1.mem r = true ∨ (g.b₂ = false ∧ ∃ k, k < 10 ∧ r = [g.l2] ++ List.replicate k g.c) := by
    intro t1; cases g.b₂ <;> simp [FastTrie.mem_insertChain_iff]
  have hb3 : ∀ t1 : FastTrie,
      (if !g.b₃ then FastTrie.insertChain g.c 15 [g.l3] t1 else t1).mem r = true ↔
        t1.mem r = true ∨ (g.b₃ = false ∧ ∃ k, k < 15 ∧ r = [g.l3] ++ List.replicate k g.c) := by
    intro t1; cases g.b₃ <;> simp [FastTrie.mem_insertChain_iff]
  rw [hb3, hb2, hb1, hann]
  unfold extStepPred
  constructor
  · rintro ((((h | h) | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · rintro (h | h | h | h | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem insertExtAt_mem_iff (fgates : List FastGate) (last : Option ℕ) (sub : FastTrie) (r : List ℕ) :
    (insertExtAt fgates last sub).mem r = true ↔
      sub.mem r = true ∨ ∃ g ∈ fgates, extStepPred g last r :=
  FastTrie.foldl_mem_iff fgates (fun g x => extStepPred g last x) _
    (fun t g x => insertExtAt_step_mem_iff g last t x) sub r

theorem insertExt_mem_iff (fgates : List FastGate) (t : FastTrie) (u x : List ℕ) :
    (insertExt fgates t u).mem x = true ↔
      t.mem x = true ∨ (u <+: x ∧ ∃ g ∈ fgates, extStepPred g u.getLast? (x.drop u.length)) := by
  have hsub : ∀ sub r, (insertExtAt fgates u.getLast? sub).mem r = true ↔
      sub.mem r = true ∨ (insertExtAt fgates u.getLast? .empty).mem r = true := by
    intro sub r
    simp [insertExtAt_mem_iff, FastTrie.mem_empty]
  rw [insertExt, FastTrie.mem_insertAt_iff _ hsub, insertExtAt_mem_iff, FastTrie.mem_empty]
  simp

private theorem listEnumFrom_mem_right {α : Type*} :
    ∀ (idx : ℕ) (xs : List α) {j : ℕ} {g : α},
      (j, g) ∈ listEnumFrom idx xs → g ∈ xs
  | _, [], _, _, h => by simp [listEnumFrom] at h
  | idx, x :: xs, j, g, h => by
    simp only [listEnumFrom, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩ | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (listEnumFrom_mem_right (idx + 1) xs h)

private theorem validRow_gates_of_prof (prof : ProfileSpec)
    (hrows : prof.gates.all (fun g => validRowBool g.b₁ g.b₂ g.b₃) = true) :
    ∀ gs ∈ prof.toGateSystem.gates, validRowBool gs.b₁ gs.b₂ gs.b₃ = true := by
  intro gs hgs
  simp only [ProfileSpec.toGateSystem, List.mem_map] at hgs
  obtain ⟨⟨j, gp⟩, hjp, rfl⟩ := hgs
  have hgp := listEnumFrom_mem_right 0 prof.gates hjp
  exact (List.all_eq_true.mp hrows) gp hgp

private theorem flatMap_fastLocalE_eq {A : ℕ} :
    ∀ {fgs : List FastGate} {gss : List (GateSpec (Fin A))},
      List.Forall₂ GateCorr fgs gss →
      (∀ gs ∈ gss, validRowBool gs.b₁ gs.b₂ gs.b₃ = true) →
      fgs.flatMap fastLocalE = (gss.flatMap GateSpec.localEWords).map (List.map Fin.val)
  | [], [], .nil, _ => rfl
  | _ :: _, gs :: gss', .cons hc hrest, hval => by
    have hvg := hval gs List.mem_cons_self
    have hrest_v : ∀ g' ∈ gss', validRowBool g'.b₁ g'.b₂ g'.b₃ = true :=
      fun g' hg' => hval g' (List.mem_cons_of_mem _ hg')
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, fastLocalE_eq hc hvg,
      flatMap_fastLocalE_eq hrest hrest_v]

theorem trie_correctness (prof : ProfileSpec)
    (hrows : prof.gates.all (fun g => validRowBool g.b₁ g.b₂ g.b₃) = true) :
    let pCnt := prof.pClassCount
    let qCnt := prof.qClassCount
    let fgates := mkFastGates pCnt qCnt 0 prof.gates
    let v1Words := [0] :: (List.range pCnt).map (fun k => [2 + k])
    let v0Words := [1] :: (List.range qCnt).map (fun k => [2 + pCnt + k])
    let E_words := fgates.flatMap fastLocalE
    let trieP := fgates.foldl (fun t g => insertSlotP g (insertLocalP g t)) (FastTrie.insert [] .empty)
    let trieP := v1Words.foldl (fun t w => FastTrie.insert w t) trieP
    let trieP := E_words.foldl (insertExt fgates) trieP
    let trieQrev := fgates.foldl (fun t g => insertSlotQRev g (insertLocalQRev g t)) (FastTrie.insert [] .empty)
    let trieQrev := v0Words.foldl (fun t w => FastTrie.insert w t) trieQrev
    let trieE := E_words.foldl (fun t w => FastTrie.insert w t) .empty
    let sys := prof.toGateSystem
    (∀ x, trieP.mem x = true ↔ ∃ u ∈ sys.P, u.map Fin.val = x) ∧
    (∀ x, trieQrev.mem x = true ↔ ∃ v ∈ sys.Q, (v.map Fin.val).reverse = x) ∧
    (∀ x, trieE.mem x = true ↔ ∃ u ∈ sys.E, u.map Fin.val = x) ∧
    (E_words = (sys.gates.flatMap GateSpec.localEWords).map (List.map Fin.val)) := by
  intro pCnt qCnt fgates v1Words v0Words E_words trieP0 trieP1 trieP trieQ0 trieQrev trieE sys
  have hval_sys : sys.Valid := prof.toGateSystem_valid hrows
  have hval_gates := validRow_gates_of_prof prof hrows
  have hcorr : List.Forall₂ GateCorr fgates sys.gates := by
    simpa [sys, ProfileSpec.toGateSystem, fgates, pCnt, qCnt] using
      mkFastGates_corr prof 0 prof.gates (by omega) (fun _ h => h)
  have hE_eq : E_words = (sys.gates.flatMap GateSpec.localEWords).map (List.map Fin.val) :=
    flatMap_fastLocalE_eq hcorr hval_gates
  have hE_fin : ∀ x, trieE.mem x = true ↔ ∃ u ∈ sys.E, u.map Fin.val = x := by
    intro x
    have hfold := FastTrie.foldl_mem_iff E_words (fun w z => z = w) (fun t w => FastTrie.insert w t)
      (fun t w z => FastTrie.mem_insert_iff w z t) .empty x
    rw [hfold, FastTrie.mem_empty]
    simp only [Bool.false_eq_true, false_or, hE_eq, sys.E_eq_localE hval_sys,
      List.mem_map, List.mem_flatMap, List.mem_toFinset]
    constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u.map Fin.val, ⟨u, hu, rfl⟩, rfl⟩
  have hv1_mem : ∀ x, (x ∈ v1Words) ↔ ∃ v ∈ sys.V₁, [v.val] = x := by
    intro x
    simp only [v1Words, sys, ProfileSpec.toGateSystem, List.mem_toFinset, List.mem_map,
      List.mem_cons, List.mem_range]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · have h0 : 0 < prof.alphabetSize := by unfold ProfileSpec.alphabetSize; omega
        exact ⟨prof.toFin 0, ⟨0, Or.inl rfl, rfl⟩, by simp [toFin_val_of_lt prof h0]⟩
      · have hk' : 2 + k < prof.alphabetSize := by unfold ProfileSpec.alphabetSize; omega
        exact ⟨prof.toFin (2 + k), ⟨2 + k, Or.inr ⟨k, hk, rfl⟩, rfl⟩,
          by simp [toFin_val_of_lt prof hk']⟩
    · rintro ⟨v, ⟨k, (rfl | ⟨m, hm, rfl⟩), rfl⟩, rfl⟩
      · have h0 : 0 < prof.alphabetSize := by unfold ProfileSpec.alphabetSize; omega
        left; simp [toFin_val_of_lt prof h0]
      · have hm' : 2 + m < prof.alphabetSize := by unfold ProfileSpec.alphabetSize; omega
        right; exact ⟨m, hm, by simp [toFin_val_of_lt prof hm']⟩
  have hv0_mem : ∀ x, (x ∈ v0Words) ↔ ∃ v ∈ sys.V₀, [v.val] = x := by
    intro x
    simp only [v0Words, sys, ProfileSpec.toGateSystem, List.mem_toFinset, List.mem_map,
      List.mem_cons, List.mem_range]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · have h1 : 1 < prof.alphabetSize := by unfold ProfileSpec.alphabetSize; omega
        exact ⟨prof.toFin 1, ⟨1, Or.inl rfl, rfl⟩, by simp [toFin_val_of_lt prof h1]⟩
      · have hk' : 2 + pCnt + k < prof.alphabetSize := by unfold ProfileSpec.alphabetSize; omega
        exact ⟨prof.toFin (2 + pCnt + k), ⟨2 + pCnt + k, Or.inr ⟨k, hk, rfl⟩, rfl⟩,
          by simp [toFin_val_of_lt prof hk']⟩
    · rintro ⟨v, ⟨k, (rfl | ⟨m, hm, rfl⟩), rfl⟩, rfl⟩
      · have h1 : 1 < prof.alphabetSize := by unfold ProfileSpec.alphabetSize; omega
        left; simp [toFin_val_of_lt prof h1]
      · have hm' : 2 + pCnt + m < prof.alphabetSize := by unfold ProfileSpec.alphabetSize; omega
        right; exact ⟨m, hm, by dsimp only [pCnt]; rw [toFin_val_of_lt prof hm']⟩
  have hQ_mem : ∀ x, trieQrev.mem x = true ↔ ∃ v ∈ sys.Q, (v.map Fin.val).reverse = x := by
    intro x
    have hstepQ : ∀ (fgs : List FastGate) (gss : List (GateSpec (Fin prof.alphabetSize))),
        List.Forall₂ GateCorr fgs gss →
        (∀ gs ∈ gss, validRowBool gs.b₁ gs.b₂ gs.b₃ = true) →
        ∀ t₀ z, (fgs.foldl (fun t g => insertSlotQRev g (insertLocalQRev g t)) t₀).mem z = true ↔
          t₀.mem z = true ∨ ∃ gs ∈ gss, ∃ w ∈ gs.localQWords ++ gs.slotQWords,
            (w.map Fin.val).reverse = z ∧ w ≠ [] := by
      intro fgs gss hfg hgv t₀ z
      induction hfg generalizing t₀ with
      | nil => simp
      | @cons fg gs fgs' gss' h1 hrest ih =>
        have hg1 := hgv gs List.mem_cons_self
        have hgrest : ∀ g' ∈ gss', validRowBool g'.b₁ g'.b₂ g'.b₃ = true :=
          fun g' hg' => hgv g' (List.mem_cons_of_mem _ hg')
        rw [List.foldl_cons, ih hgrest, insertSlotQRev_mem_iff h1, insertLocalQRev_mem_iff h1 hg1]
        have hslot_ne : ∀ w ∈ gs.slotQWords, w ≠ [] := by
          intro w hw
          simp only [GateSpec.slotQWords, List.mem_flatMap, List.mem_finRange] at hw
          rcases hw with ⟨i, _, hi⟩
          split_ifs at hi with hif
          · simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with ⟨t, _, rfl⟩ | rfl <;> simp
          · simp at hi
        constructor
        · rintro (((ht | ⟨w, hw, hne, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨gs', hgs', w, hw, rfl, hne⟩)
          · exact Or.inl ht
          · exact Or.inr ⟨gs, List.mem_cons_self, w, List.mem_append_left _ hw, rfl, hne⟩
          · exact Or.inr ⟨gs, List.mem_cons_self, w, List.mem_append_right _ hw, rfl, hslot_ne w hw⟩
          · exact Or.inr ⟨gs', List.mem_cons_of_mem _ hgs', w, hw, rfl, hne⟩
        · rintro (ht | ⟨gs', hgs', w, hw, rfl, hne⟩)
          · exact Or.inl (Or.inl (Or.inl ht))
          · rcases List.mem_cons.mp hgs' with rfl | hgs'
            · rcases List.mem_append.mp hw with hw | hw
              · exact Or.inl (Or.inl (Or.inr ⟨w, hw, hne, rfl⟩))
              · exact Or.inl (Or.inr ⟨w, hw, rfl⟩)
            · exact Or.inr ⟨gs', hgs', w, hw, rfl, hne⟩
    have hfold0 := hstepQ fgates sys.gates hcorr hval_gates (FastTrie.insert [] .empty) x
    have hfold1 := FastTrie.foldl_mem_iff v0Words (fun w z => z = w) (fun t w => FastTrie.insert w t)
      (fun t w z => FastTrie.mem_insert_iff w z t) trieQ0 x
    have hq0 : trieQ0.mem x = true ↔ x = [] ∨ ∃ gs ∈ sys.gates,
        ∃ w ∈ gs.localQWords ++ gs.slotQWords, (w.map Fin.val).reverse = x ∧ w ≠ [] := by
      simpa [trieQ0, FastTrie.mem_insert_iff, FastTrie.mem_empty] using hfold0
    have hqrev : trieQrev.mem x = true ↔ x = [] ∨
        (∃ gs ∈ sys.gates, ∃ w ∈ gs.localQWords ++ gs.slotQWords, (w.map Fin.val).reverse = x ∧ w ≠ []) ∨
        ∃ w ∈ v0Words, x = w := by
      rw [show trieQrev = v0Words.foldl (fun t w => FastTrie.insert w t) trieQ0 from rfl, hfold1, hq0, or_assoc]
    rw [hqrev]
    constructor
    · rintro (rfl | ⟨gs, hgs, w, hw, rfl, _⟩ | ⟨w, hw, rfl⟩)
      · exact ⟨[], sys.mem_Q_nil, rfl⟩
      · refine ⟨w, ?_, rfl⟩
        simp only [GateSystem.Q, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
        right; exact ⟨gs, hgs, hw⟩
      · obtain ⟨v, hv, rfl⟩ := (hv0_mem x).mp hw
        refine ⟨[v], ?_, by simp⟩
        simp only [GateSystem.Q, Finset.mem_union, Finset.mem_insert, Finset.mem_image]
        left; right; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      simp only [GateSystem.Q, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
        List.mem_toFinset, List.mem_flatMap] at hv
      rcases hv with (rfl | ⟨a, ha, rfl⟩) | ⟨gs, hgs, hw⟩
      · left; rfl
      · right; right; exact ⟨[a.val], (hv0_mem [a.val]).mpr ⟨a, ha, rfl⟩, rfl⟩
      · by_cases hvne : v = []
        · subst hvne; left; rfl
        · right; left; exact ⟨gs, hgs, v, hw, rfl, hvne⟩
  have hP_mem : ∀ x, trieP.mem x = true ↔ ∃ u ∈ sys.P, u.map Fin.val = x := by
    intro x
    have hstepP : ∀ (fgs : List FastGate) (gss : List (GateSpec (Fin prof.alphabetSize))),
        List.Forall₂ GateCorr fgs gss →
        (∀ gs ∈ gss, validRowBool gs.b₁ gs.b₂ gs.b₃ = true) →
        ∀ t₀ z, (fgs.foldl (fun t g => insertSlotP g (insertLocalP g t)) t₀).mem z = true ↔
          t₀.mem z = true ∨ ∃ gs ∈ gss, ∃ w ∈ gs.localPWords ++ gs.slotPWords,
            w.map Fin.val = z := by
      intro fgs gss hfg hgv t₀ z
      induction hfg generalizing t₀ with
      | nil => simp
      | @cons fg gs fgs' gss' h1 hrest ih =>
        have hg1 := hgv gs List.mem_cons_self
        have hgrest : ∀ g' ∈ gss', validRowBool g'.b₁ g'.b₂ g'.b₃ = true :=
          fun g' hg' => hgv g' (List.mem_cons_of_mem _ hg')
        rw [List.foldl_cons, ih hgrest, insertSlotP_mem_iff h1, insertLocalP_mem_iff h1 hg1]
        simp only [List.mem_map, List.mem_append]
        constructor
        · rintro (((ht | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨gs', hgs', w, hw, rfl⟩)
          · exact Or.inl ht
          · exact Or.inr ⟨gs, List.mem_cons_self, w, Or.inl hw, rfl⟩
          · exact Or.inr ⟨gs, List.mem_cons_self, w, Or.inr hw, rfl⟩
          · exact Or.inr ⟨gs', List.mem_cons_of_mem _ hgs', w, hw, rfl⟩
        · rintro (ht | ⟨gs', hgs', w, hw, rfl⟩)
          · exact Or.inl (Or.inl (Or.inl ht))
          · rcases List.mem_cons.mp hgs' with rfl | hgs'
            · rcases hw with hw | hw
              · exact Or.inl (Or.inl (Or.inr ⟨w, hw, rfl⟩))
              · exact Or.inl (Or.inr ⟨w, hw, rfl⟩)
            · exact Or.inr ⟨gs', hgs', w, hw, rfl⟩
    have hfold0 := hstepP fgates sys.gates hcorr hval_gates (FastTrie.insert [] .empty) x
    have hfold1 := FastTrie.foldl_mem_iff v1Words (fun w z => z = w) (fun t w => FastTrie.insert w t)
      (fun t w z => FastTrie.mem_insert_iff w z t) trieP0 x
    have hfold2 := FastTrie.foldl_mem_iff E_words
      (fun u z => u <+: z ∧ ∃ g ∈ fgates, extStepPred g u.getLast? (z.drop u.length))
      (insertExt fgates) (fun t u z => insertExt_mem_iff fgates t u z) trieP1 x
    have hP1 : trieP1.mem x = true ↔ x = [] ∨
        (∃ gs ∈ sys.gates, ∃ w ∈ gs.localPWords ++ gs.slotPWords, w.map Fin.val = x) ∨
        ∃ w ∈ v1Words, x = w := by
      have h0' : trieP0.mem x = true ↔ x = [] ∨ ∃ gs ∈ sys.gates,
          ∃ w ∈ gs.localPWords ++ gs.slotPWords, w.map Fin.val = x := by
        simpa [trieP0, FastTrie.mem_insert_iff, FastTrie.mem_empty] using hfold0
      rw [show trieP1 = v1Words.foldl (fun t w => FastTrie.insert w t) trieP0 from rfl, hfold1, h0', or_assoc]
    have hP1_iff_P0 : trieP1.mem x = true ↔ ∃ u ∈ sys.P₀, u.map Fin.val = x := by
      rw [hP1]
      constructor
      · rintro (rfl | ⟨gs, hgs, w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        · exact ⟨[], by simp [GateSystem.P₀], rfl⟩
        · refine ⟨w, ?_, rfl⟩
          simp only [GateSystem.P₀, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
          right; exact ⟨gs, hgs, hw⟩
        · obtain ⟨v, hv, rfl⟩ := (hv1_mem x).mp hw
          exact ⟨[v], by simp [GateSystem.P₀, hv], rfl⟩
      · rintro ⟨u, hu, rfl⟩
        simp only [GateSystem.P₀, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
          List.mem_toFinset, List.mem_flatMap] at hu
        rcases hu with (rfl | ⟨a, ha, rfl⟩) | ⟨gs, hgs, hw⟩
        · left; rfl
        · right; right; exact ⟨[a.val], (hv1_mem [a.val]).mpr ⟨a, ha, rfl⟩, rfl⟩
        · right; left; exact ⟨gs, hgs, u, hw, rfl⟩
    have hext : ∀ (u : List (Fin prof.alphabetSize)) (z : List ℕ),
        (u.map Fin.val <+: z ∧ ∃ g ∈ fgates,
          extStepPred g (u.map Fin.val).getLast? (z.drop (u.map Fin.val).length)) ↔
        ∃ w ∈ sys.extWordsFrom u, w.map Fin.val = z := by
      intro u z
      have hdrop : (u.map Fin.val).length = u.length := List.length_map _
      have hext_g : ∀ fg gs, GateCorr fg gs → validRowBool gs.b₁ gs.b₂ gs.b₃ = true →
          ∀ r, extStepPred fg (u.map Fin.val).getLast? r ↔
            ∃ s ∈ ((if u.getLast? != some (gs.letter .c) then
                (List.range (rowAnnH gs.b₁ gs.b₂ gs.b₃ - 1)).map
                  (fun k => List.replicate (k + 1) (gs.letter .c)) else []) ++
              (List.finRange 3).flatMap fun i =>
                if !gs.slotVal i then
                  (List.range (slotDist i)).map fun t =>
                    [gs.letter (GateSpec.slotL i)] ++ List.replicate t (gs.letter .c)
                else []), s.map Fin.val = r := by
        intro fg gs hcg hvg r
        have hann := fastAnnH_eq fg.b₁ fg.b₂ fg.b₃ (by simpa [hcg.b₁, hcg.b₂, hcg.b₃] using hvg)
        have hlast : ((u.map Fin.val).getLast? ≠ some fg.c) ↔
            (u.getLast? != some (gs.letter .c)) = true := by
          rw [List.getLast?_map]
          cases hlu : u.getLast? with
          | none => simp
          | some a =>
            simp only [Option.map_some, ne_eq, Option.some.injEq, bne_iff_ne]
            rw [hcg.c]
            exact not_congr Fin.val_inj
        have ⟨hd0, hd1, hd2⟩ : slotDist 0 = 5 ∧ slotDist 1 = 10 ∧ slotDist 2 = 15 := ⟨rfl, rfl, rfl⟩
        simp only [extStepPred, finRange3_flatMap, GateSpec.slotVal,
          GateSpec.slotL, hd0, hd1, hd2]
        rw [hlast, hann]
        simp only [← hcg.b₁, ← hcg.b₂, ← hcg.b₃]
        constructor
        · rintro (⟨h1, k, hk, rfl⟩ | ⟨h1, k, hk, rfl⟩ | ⟨h1, k, hk, rfl⟩ | ⟨h1, k, hk, rfl⟩)
          · refine ⟨List.replicate (k + 1) (gs.letter .c), List.mem_append_left _ ?_, ?_⟩
            · simp only [h1, ↓reduceIte, List.mem_map, List.mem_range]
              exact ⟨k, by simpa [hcg.b₁, hcg.b₂, hcg.b₃] using hk, rfl⟩
            · simp [List.replicate_succ, hcg.c]
          · refine ⟨[gs.letter .l1] ++ List.replicate k (gs.letter .c),
              List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ ?_)), ?_⟩
            · simp only [h1, Bool.not_false, ↓reduceIte, List.mem_map, List.mem_range]
              exact ⟨k, hk, rfl⟩
            · simp [hcg.l1, hcg.c]
          · refine ⟨[gs.letter .l2] ++ List.replicate k (gs.letter .c),
              List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ ?_)), ?_⟩
            · simp only [h1, Bool.not_false, ↓reduceIte, List.mem_map, List.mem_range]
              exact ⟨k, hk, rfl⟩
            · simp [hcg.l2, hcg.c]
          · refine ⟨[gs.letter .l3] ++ List.replicate k (gs.letter .c),
              List.mem_append_right _ (List.mem_append_right _ ?_), ?_⟩
            · simp only [h1, Bool.not_false, ↓reduceIte, List.mem_map, List.mem_range]
              exact ⟨k, hk, rfl⟩
            · simp [hcg.l3, hcg.c]
        · rintro ⟨s, hs, rfl⟩
          rcases List.mem_append.mp hs with hs | hs
          · left
            split_ifs at hs with hif
            · simp only [List.mem_map, List.mem_range] at hs
              rcases hs with ⟨k, hk, rfl⟩
              refine ⟨hif, k, ?_, ?_⟩
              · simpa [hcg.b₁, hcg.b₂, hcg.b₃] using hk
              · simp [List.replicate_succ, hcg.c]
            · simp at hs
          · rcases List.mem_append.mp hs with hs12 | hs3
            · rcases List.mem_append.mp hs12 with hs1' | hs2'
              · right; left
                split_ifs at hs1' with hif
                · rcases List.mem_map.mp hs1' with ⟨k, hk, rfl⟩
                  exact ⟨by simpa using hif, k, List.mem_range.mp hk, by simp [hcg.l1, hcg.c]⟩
                · simp at hs1'
              · right; right; left
                split_ifs at hs2' with hif
                · rcases List.mem_map.mp hs2' with ⟨k, hk, rfl⟩
                  exact ⟨by simpa using hif, k, List.mem_range.mp hk, by simp [hcg.l2, hcg.c]⟩
                · simp at hs2'
            · right; right; right
              split_ifs at hs3 with hif
              · rcases List.mem_map.mp hs3 with ⟨k, hk, rfl⟩
                exact ⟨by simpa using hif, k, List.mem_range.mp hk, by simp [hcg.l3, hcg.c]⟩
              · simp at hs3
      constructor
      · rintro ⟨hpref, fg, hfg, he⟩
        obtain ⟨gs, hgs, hcg⟩ := forall₂_mem_right hcorr fg hfg
        have hvg := hval_gates gs hgs
        obtain ⟨s, hs, hsr⟩ := (hext_g fg gs hcg hvg (z.drop (u.map Fin.val).length)).mp he
        refine ⟨u ++ s, ?_, ?_⟩
        · simp only [GateSystem.extWordsFrom, List.mem_flatMap]
          refine ⟨gs, hgs, ?_⟩
          simp only [List.mem_append, List.mem_flatMap, List.mem_finRange] at hs ⊢
          rcases hs with h1 | h2
          · left
            split_ifs at h1 with hif
            · simp only [List.mem_map, List.mem_range] at h1
              rcases h1 with ⟨k, hk, rfl⟩
              simp [hif, hk]
            · simp at h1
          · right
            rcases h2 with ⟨i, _, hi⟩
            refine ⟨i, trivial, ?_⟩
            split_ifs at hi with hif
            · simp only [List.mem_map, List.mem_range] at hi
              rcases hi with ⟨k, hk, rfl⟩
              simp [hif, hk]
            · simp at hi
        · rw [List.map_append, hsr]
          obtain ⟨r, hr⟩ := hpref
          rw [← hr]
          simp
      · rintro ⟨w, hw, rfl⟩
        simp only [GateSystem.extWordsFrom, List.mem_flatMap] at hw
        rcases hw with ⟨gs, hgs, hw⟩
        obtain ⟨fg, hfg, hcg⟩ := forall₂_mem_left hcorr gs hgs
        have hvg := hval_gates gs hgs
        have hpref : u.map Fin.val <+: w.map Fin.val := by
          rcases List.mem_append.mp hw with hw1 | hw2
          · split_ifs at hw1 with hif
            · rcases List.mem_map.mp hw1 with ⟨k, _, rfl⟩
              simp [List.map_append]
            · simp at hw1
          · rcases List.mem_flatMap.mp hw2 with ⟨i, _, hi⟩
            split_ifs at hi with hif
            · rcases List.mem_map.mp hi with ⟨k, _, rfl⟩
              simp [List.map_append]
            · simp at hi
        refine ⟨hpref, fg, hfg, (hext_g fg gs hcg hvg _).mpr ?_⟩
        rcases List.mem_append.mp hw with hw1 | hw2
        · split_ifs at hw1 with hif
          · rcases List.mem_map.mp hw1 with ⟨k, hk, rfl⟩
            refine ⟨List.replicate (k + 1) (gs.letter .c), List.mem_append_left _ ?_, ?_⟩
            · simp [hif, List.mem_range.mp hk]
            · simp [List.map_append, hdrop]
          · simp at hw1
        · rcases List.mem_flatMap.mp hw2 with ⟨i, _, hi⟩
          split_ifs at hi with hif
          · rcases List.mem_map.mp hi with ⟨k, hk, rfl⟩
            refine ⟨[gs.letter (GateSpec.slotL i)] ++ List.replicate k (gs.letter .c),
              List.mem_append_right _ ?_, ?_⟩
            · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [hif, List.mem_range.mp hk]⟩
            · simp [List.map_append, hdrop]
          · simp at hi
    rw [show trieP = E_words.foldl (insertExt fgates) trieP1 from rfl, hfold2, hP1_iff_P0]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨un, hun, hpref, hfg⟩)
      · exact ⟨u, Finset.mem_union_left _ hu, rfl⟩
      · have hmem_e : trieE.mem un = true := by
          have := FastTrie.foldl_mem_iff E_words (fun w z => z = w) (fun t w => FastTrie.insert w t)
            (fun t w z => FastTrie.mem_insert_iff w z t) .empty un
          rw [FastTrie.mem_empty] at this
          exact this.mpr (Or.inr ⟨un, hun, rfl⟩)
        obtain ⟨u, huE, rfl⟩ := (hE_fin un).mp hmem_e
        obtain ⟨w, hw, hwmap⟩ := (hext u x).mp ⟨hpref, hfg⟩
        refine ⟨w, Finset.mem_union_right _ ?_, hwmap⟩
        exact Finset.mem_biUnion.mpr ⟨u, huE, List.mem_toFinset.mpr hw⟩
    · rintro ⟨w, hw, rfl⟩
      simp only [GateSystem.P, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset] at hw
      rcases hw with hw | ⟨u, huE, hw⟩
      · exact Or.inl ⟨w, hw, rfl⟩
      · right
        have hu_trie : trieE.mem (u.map Fin.val) = true := (hE_fin _).mpr ⟨u, huE, rfl⟩
        have hfold_e := FastTrie.foldl_mem_iff E_words (fun w z => z = w) (fun t w => FastTrie.insert w t)
          (fun t w z => FastTrie.mem_insert_iff w z t) .empty (u.map Fin.val)
        rw [hfold_e, FastTrie.mem_empty] at hu_trie
        rcases hu_trie with hbot | ⟨un, hun, heq⟩
        · cases hbot
        · subst heq
          exact ⟨u.map Fin.val, hun, (hext u (w.map Fin.val)).mpr ⟨w, hw, rfl⟩⟩
  exact ⟨hP_mem, hQ_mem, hE_fin, hE_eq⟩

theorem mem_Q_nonempty_pairs (prof : ProfileSpec)
    (_hrows : prof.gates.all (fun g => validRowBool g.b₁ g.b₂ g.b₃) = true) :
    let fgates := mkFastGates prof.pClassCount prof.qClassCount 0 prof.gates
    let v0Words := [1] :: (List.range prof.qClassCount).map (fun k => [2 + prof.pClassCount + k])
    let Q_nonempty_pairs :=
      v0Words.map (fun w => (w, w)) ++
      fgates.flatMap (fun g => fastLocalQPairs g ++ fastSlotQPairs g)
    (∀ p ∈ Q_nonempty_pairs, p.1 ≠ [] ∧ p.2 = p.1.reverse) ∧
    (∀ v ∈ prof.toGateSystem.Q, v ≠ [] →
      (v.map Fin.val, (v.map Fin.val).reverse) ∈ Q_nonempty_pairs) := by
  intro fgates v0Words Q_nonempty_pairs
  have hcorr : List.Forall₂ GateCorr fgates prof.toGateSystem.gates := by
    simpa [ProfileSpec.toGateSystem, fgates] using
      mkFastGates_corr prof 0 prof.gates (by omega) (fun _ h => h)
  have hgoRev_spec : ∀ d x l r c, ∀ k < d,
      (List.replicate k c ++ [r, x], [x, r] ++ List.replicate k c) ∈ fastSlotQPair1 false x l r c d := by
    intro d x l r c k hk
    simp only [fastSlotQPair1, Bool.not_false, ↓reduceIte, List.mem_append]
    left
    have hgo : ∀ m a fwd revC,
        fwd = List.replicate a c ++ [r, x] → revC = List.replicate a c →
        ∀ j, a + j = k → j < m →
          (List.replicate k c ++ [r, x], [x, r] ++ List.replicate k c) ∈
            fastSlotQPair1GoRev x r c m fwd revC := by
      intro m
      induction m with
      | zero => intro _ _ _ _ _ j _ hj; omega
      | succ m ih =>
        intro a fwd revC hfwd hrev j haj hj
        cases j with
        | zero =>
          simp only [Nat.add_zero] at haj
          subst haj; rw [hfwd, hrev]
          exact List.mem_cons_self
        | succ j =>
          simp only [fastSlotQPair1GoRev, List.mem_cons]
          right
          refine ih (a + 1) (c :: fwd) (c :: revC) ?_ ?_ j (by omega) (by omega)
          · rw [hfwd, List.replicate_succ]; simp
          · rw [hrev, List.replicate_succ]
    exact hgo d 0 [r, x] [] rfl rfl k (by omega) hk
  have hfg_rev : ∀ g ∈ fgates,
      (∀ p ∈ fastLocalQPairs g, p.1 ≠ [] ∧ p.2 = p.1.reverse) ∧
      (∀ p ∈ fastSlotQPairs g, p.1 ≠ [] ∧ p.2 = p.1.reverse) := by
    intro g _
    constructor
    · intro p hp
      cases h1 : g.b₁ <;> cases h2 : g.b₂ <;> cases h3 : g.b₃ <;>
        simp only [fastLocalQPairs, h1, h2, h3, List.mem_append, List.mem_map, List.mem_cons,
          List.not_mem_nil, or_false] at hp
      · rcases hp with ⟨k, hk, rfl⟩ | rfl
        · rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [repN_eq]
        · simp
      · rcases hp with ⟨k, hk, rfl⟩ | rfl
        · rcases hk with rfl | rfl <;> simp [repN_eq]
        · simp
      · rcases hp with rfl | rfl <;> simp [repN_eq]
      · rcases hp with ⟨k, hk, rfl⟩ | rfl
        · rcases hk with rfl | rfl <;> simp [repN_eq]
        · simp [repN_eq]
      · rcases hp with rfl; simp [repN_eq]
    · have hslot : ∀ b x l r c d, ∀ p ∈ fastSlotQPair1 b x l r c d, p.1 ≠ [] ∧ p.2 = p.1.reverse := by
        intro b x l r c d p hp
        cases b
        · simp only [fastSlotQPair1, Bool.not_false, ↓reduceIte, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hp
          have hgo : ∀ m a fwd revC, fwd ≠ [] → fwd.reverse = x :: r :: revC →
              revC = List.replicate a c →
              ∀ p ∈ fastSlotQPair1GoRev x r c m fwd revC, p.1 ≠ [] ∧ p.2 = p.1.reverse := by
            intro m
            induction m with
            | zero => intro a fwd revC _ _ _ p hp'; simp [fastSlotQPair1GoRev] at hp'
            | succ m ih =>
              intro a fwd revC hne hrev hrep p hp'
              simp only [fastSlotQPair1GoRev, List.mem_cons] at hp'
              rcases hp' with rfl | hp'
              · exact ⟨hne, hrev.symm⟩
              · refine ih (a + 1) (c :: fwd) (c :: revC) (by simp) ?_
                  (by rw [hrep, List.replicate_succ]) p hp'
                rw [List.reverse_cons, hrev, hrep]
                simp only [List.cons_append]
                rw [← List.replicate_succ', List.replicate_succ]
          rcases hp with hp | rfl
          · exact hgo d 0 [r, x] [] (by simp) (by simp) rfl p hp
          · simp [repN_eq]
        · simp [fastSlotQPair1] at hp
      simp only [fastSlotQPairs, List.mem_append]
      rintro p ((hp | hp) | hp)
      · exact hslot _ _ _ _ _ _ p hp
      · exact hslot _ _ _ _ _ _ p hp
      · exact hslot _ _ _ _ _ _ p hp
  constructor
  · intro p hp
    simp only [Q_nonempty_pairs, List.mem_append, List.mem_map, List.mem_flatMap] at hp
    rcases hp with ⟨w, hw, rfl⟩ | ⟨g, hg, hp⟩
    · simp only [v0Words, List.mem_cons, List.mem_map, List.mem_range] at hw
      rcases hw with rfl | ⟨k, _, rfl⟩ <;> simp
    · rcases hp with hp | hp
      · exact (hfg_rev g hg).1 p hp
      · exact (hfg_rev g hg).2 p hp
  · intro v hv hvne
    simp only [ProfileSpec.toGateSystem, GateSystem.Q, Finset.mem_union, Finset.mem_insert,
      Finset.mem_image, List.mem_toFinset, List.mem_flatMap] at hv
    rcases hv with (rfl | ⟨a, hu, rfl⟩) | ⟨gs, hgs, hv⟩
    · exact absurd rfl hvne
    · simp only [List.mem_map, List.mem_cons, List.mem_range] at hu
      apply List.mem_append_left
      rcases hu with ⟨k, (rfl | ⟨m, hm, rfl⟩), rfl⟩
      · have h1 : 1 < prof.alphabetSize := by unfold ProfileSpec.alphabetSize; omega
        exact List.mem_map.mpr ⟨[1], List.mem_cons_self, by simp [toFin_val_of_lt prof h1]⟩
      · have hm' : 2 + prof.pClassCount + m < prof.alphabetSize := by
          unfold ProfileSpec.alphabetSize; omega
        exact List.mem_map.mpr ⟨[2 + prof.pClassCount + m],
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩),
          by simp [toFin_val_of_lt prof hm']⟩
    · apply List.mem_append_right
      obtain ⟨fg, hfg, hcorr_g⟩ := forall₂_mem_left hcorr gs hgs
      refine List.mem_flatMap.mpr ⟨fg, hfg, List.mem_append.mpr ?_⟩
      rcases List.mem_append.mp hv with hv | hv
      · left
        have hb1 := hcorr_g.b₁; have hb2 := hcorr_g.b₂; have hb3 := hcorr_g.b₃
        have hgc := hcorr_g.c; have hgt := hcorr_g.t; have hgr3 := hcorr_g.r3
        cases h1 : gs.b₁ <;> cases h2 : gs.b₂ <;> cases h3 : gs.b₃ <;>
          simp only [GateSpec.localQWords, rowLocalQ, rowQcExps, h1, h2, h3, List.map_append,
            List.map_cons, List.map_nil, List.map_replicate,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
        · rcases hv with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl
          · exact absurd rfl hvne
          all_goals simp [fastLocalQPairs, hb1, hb2, hb3, h1, h2, h3, hgc, hgt, repN_eq]
        · rcases hv with (rfl | rfl | rfl) | rfl
          · exact absurd rfl hvne
          all_goals simp [fastLocalQPairs, hb1, hb2, hb3, h1, h2, h3, hgc, hgt, repN_eq]
        · rcases hv with (rfl | rfl) | rfl
          · exact absurd rfl hvne
          all_goals simp [fastLocalQPairs, hb1, hb2, hb3, h1, h2, h3, hgc, hgt, repN_eq]
        · rcases hv with (rfl | rfl | rfl) | rfl
          · exact absurd rfl hvne
          all_goals simp [fastLocalQPairs, hb1, hb2, hb3, h1, h2, h3, hgc, hgr3, repN_eq]
        · rcases hv with rfl | rfl
          · exact absurd rfl hvne
          · simp [fastLocalQPairs, hb1, hb2, hb3, h1, h2, h3, hgc, repN_eq]
        · subst hv; exact absurd rfl hvne
      · right
        have ⟨hs0, hs1, hs2⟩ := hcorr_g.slotVal
        simp only [GateSpec.slotQWords, finRange3_flatMap, List.mem_append] at hv
        simp only [fastSlotQPairs, List.mem_append]
        rcases hv with (h0 | h1) | h2
        · left; left
          split_ifs at h0 with hif
          · have hfb : fg.b₁ = false := by rw [← hs0]; simpa using hif
            simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false] at h0
            rcases h0 with ⟨k, hk, rfl⟩ | rfl
            · simpa [hfb, hcorr_g.x₁, hcorr_g.r1, hcorr_g.c, GateSpec.slotR, GateSpec.slotVar,
                slotDist, List.map_append] using hgoRev_spec 5 fg.x₁ fg.l1 fg.r1 fg.c k hk
            · simp only [fastSlotQPair1, hfb, Bool.not_false, ↓reduceIte, List.mem_append,
                List.mem_cons, List.not_mem_nil, or_false]
              right; simp [hcorr_g.l1, hcorr_g.c, GateSpec.slotL, slotDist, repN_eq]
          · simp at h0
        · left; right
          split_ifs at h1 with hif
          · have hfb : fg.b₂ = false := by rw [← hs1]; simpa using hif
            simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false] at h1
            rcases h1 with ⟨k, hk, rfl⟩ | rfl
            · simpa [hfb, hcorr_g.x₂, hcorr_g.r2, hcorr_g.c, GateSpec.slotR, GateSpec.slotVar,
                slotDist, List.map_append] using hgoRev_spec 10 fg.x₂ fg.l2 fg.r2 fg.c k hk
            · simp only [fastSlotQPair1, hfb, Bool.not_false, ↓reduceIte, List.mem_append,
                List.mem_cons, List.not_mem_nil, or_false]
              right; simp [hcorr_g.l2, hcorr_g.c, GateSpec.slotL, slotDist, repN_eq]
          · simp at h1
        · right
          split_ifs at h2 with hif
          · have hfb : fg.b₃ = false := by rw [← hs2]; simpa using hif
            simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
              List.not_mem_nil, or_false] at h2
            rcases h2 with ⟨k, hk, rfl⟩ | rfl
            · simpa [hfb, hcorr_g.x₃, hcorr_g.r3, hcorr_g.c, GateSpec.slotR, GateSpec.slotVar,
                slotDist, List.map_append] using hgoRev_spec 15 fg.x₃ fg.l3 fg.r3 fg.c k hk
            · simp only [fastSlotQPair1, hfb, Bool.not_false, ↓reduceIte, List.mem_append,
                List.mem_cons, List.not_mem_nil, or_false]
              right; simp [hcorr_g.l3, hcorr_g.c, GateSpec.slotL, slotDist, repN_eq]
          · simp at h2

theorem mem_D_pairs (prof : ProfileSpec) :
    let pCnt := prof.pClassCount
    let qCnt := prof.qClassCount
    let fgates := mkFastGates pCnt qCnt 0 prof.gates
    let v1Words := [0] :: (List.range pCnt).map (fun k => [2 + k])
    let v0Words := [1] :: (List.range qCnt).map (fun k => [2 + pCnt + k])
    let D_pairs :=
      [([0, 0], [0, 0]), ([1, 1], [1, 1]), ([0, 1], [1, 0]), ([0, 0, 1], [1, 0, 0])] ++
      (v1Words ++ v0Words).map (fun w => let ww := w ++ w; (ww, ww)) ++
      fgates.flatMap fastClausePairs
    (∀ p ∈ D_pairs, p.1 ≠ [] ∧ p.2 = p.1.reverse) ∧
    (∀ w ∈ prof.toGateSystem.D,
      (w.map Fin.val, (w.map Fin.val).reverse) ∈ D_pairs) := by
  intro pCnt qCnt fgates v1Words v0Words D_pairs
  have hcorr : List.Forall₂ GateCorr fgates prof.toGateSystem.gates := by
    simpa [ProfileSpec.toGateSystem, fgates] using
      mkFastGates_corr prof 0 prof.gates (by omega) (fun _ h => h)
  constructor
  · intro p hp
    simp only [D_pairs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap] at hp
    rcases hp with ((rfl | rfl | rfl | rfl) | ⟨w, hw, rfl⟩) | ⟨g, _, hp⟩
    · simp
    · simp
    · simp
    · simp
    · simp only [v1Words, v0Words, List.mem_cons, List.mem_map, List.mem_range] at hw
      rcases hw with (rfl | ⟨k, _, rfl⟩) | (rfl | ⟨k, _, rfl⟩) <;> simp
    · simp only [fastClausePairs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [repN_eq]
  · intro w hw
    have h0 : 0 < prof.alphabetSize := by unfold ProfileSpec.alphabetSize; omega
    have h1 : 1 < prof.alphabetSize := by unfold ProfileSpec.alphabetSize; omega
    simp only [GateSystem.D, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, List.mem_toFinset, List.mem_flatMap] at hw
    rcases hw with ((rfl | rfl | rfl | rfl) | ⟨v, hv, rfl⟩) | ⟨gs, hgs, hw⟩
    · apply List.mem_append_left; apply List.mem_append_left
      simp [ProfileSpec.toGateSystem, toFin_val_of_lt prof h0]
    · apply List.mem_append_left; apply List.mem_append_left
      simp [ProfileSpec.toGateSystem, toFin_val_of_lt prof h1]
    · apply List.mem_append_left; apply List.mem_append_left
      simp [ProfileSpec.toGateSystem, toFin_val_of_lt prof h0, toFin_val_of_lt prof h1]
    · apply List.mem_append_left; apply List.mem_append_left
      simp [ProfileSpec.toGateSystem, toFin_val_of_lt prof h0, toFin_val_of_lt prof h1]
    · apply List.mem_append_left; apply List.mem_append_right
      simp only [ProfileSpec.toGateSystem, List.mem_toFinset, List.mem_map, List.mem_cons,
        List.mem_range] at hv
      rcases hv with ⟨k, (rfl | ⟨m, hm, rfl⟩), rfl⟩ | ⟨k, (rfl | ⟨m, hm, rfl⟩), rfl⟩
      · exact List.mem_map.mpr ⟨[0], List.mem_append_left _ List.mem_cons_self,
          by simp [toFin_val_of_lt prof h0]⟩
      · have hm' : 2 + m < prof.alphabetSize := by unfold ProfileSpec.alphabetSize; omega
        exact List.mem_map.mpr ⟨[2 + m],
          List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)),
          by simp [toFin_val_of_lt prof hm']⟩
      · exact List.mem_map.mpr ⟨[1], List.mem_append_right _ List.mem_cons_self,
          by simp [toFin_val_of_lt prof h1]⟩
      · have hm' : 2 + pCnt + m < prof.alphabetSize := by unfold ProfileSpec.alphabetSize; omega
        exact List.mem_map.mpr ⟨[2 + pCnt + m],
          List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)),
          by simp [toFin_val_of_lt prof hm', pCnt]⟩
    · apply List.mem_append_right
      obtain ⟨fg, hfg, hcg⟩ := forall₂_mem_left hcorr gs hgs
      refine List.mem_flatMap.mpr ⟨fg, hfg, ?_⟩
      simp only [GateSpec.clauseWordList, finRange3_flatMap, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      have hsd : slotDist 0 = 5 ∧ slotDist 1 = 10 ∧ slotDist 2 = 15 := ⟨rfl, rfl, rfl⟩
      simp only [GateSpec.slotL, GateSpec.slotR, GateSpec.slotVar, hsd] at hw
      rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl) | ((hw | hw) | hw)
      · simp [fastClausePairs, hcg.c, repN_eq]
      · simp [fastClausePairs, hcg.s]
      · simp [fastClausePairs, hcg.c, hcg.s]
      · simp [fastClausePairs, hcg.t]
      · simp [fastClausePairs, hcg.c, hcg.t]
      · simp [fastClausePairs, hcg.c, hcg.t, repN_eq]
      · rcases hw with rfl | rfl | rfl | rfl <;>
          simp [fastClausePairs, hcg.l1, hcg.x₁, hcg.r1, hcg.c, repN_eq]
      · rcases hw with rfl | rfl | rfl | rfl <;>
          simp [fastClausePairs, hcg.l2, hcg.x₂, hcg.r2, hcg.c, repN_eq]
      · rcases hw with rfl | rfl | rfl | rfl <;>
          simp [fastClausePairs, hcg.l3, hcg.x₃, hcg.r3, hcg.c, repN_eq]

end ProfileAlgebra

/-! ## Section 3: Counting engine correctness -/

section CountingEngine

def qFlagsSpec : FastTrie → List ℕ → List Bool
  | _, [] => []
  | t, a :: rest => qFlagsSpec (t.step a) rest ++ [(t.step a).isMem]

def qFlagsList (tQrev : FastTrie) : List ℕ → List Bool
  | [] => []
  | _ :: rest => tQrev.mem rest.reverse :: qFlagsList tQrev rest

def refCountExact (tP tQrev tE : FastTrie) (pref : List ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | a :: rest =>
    let pref' := pref ++ [a]
    let curInP := tP.mem pref'
    let prevInP := tP.mem pref
    let curInE := tE.mem pref'
    let q := tQrev.mem rest.reverse
    let (rbq, rneg) := refCountExact tP tQrev tE pref' rest
    ((if !curInP && prevInP && q then 1 else 0) + rbq,
     (if curInE && q then 1 else 0) + rneg)

theorem qFlagsFull_eq (t : FastTrie) :
    ∀ (acc : List Bool) (revW : List ℕ),
      qFlagsFull t acc revW = (t.walk revW, qFlagsSpec t revW ++ acc)
  | acc, [] => rfl
  | acc, a :: rest => by
    simp only [qFlagsFull, qFlagsSpec, FastTrie.walk_cons]
    rw [qFlagsFull_eq (t.step a) ((t.step a).isMem :: acc) rest]
    simp

theorem qFlagsSpec_append (t : FastTrie) :
    ∀ u v : List ℕ,
      qFlagsSpec t (u ++ v) = qFlagsSpec (t.walk u) v ++ qFlagsSpec t u
  | [], _ => by simp [qFlagsSpec]
  | a :: u, v => by
    simp only [List.cons_append, qFlagsSpec, FastTrie.walk_cons, qFlagsSpec_append (t.step a) u v,
      List.append_assoc]

theorem qFlagsSpec_reverse (tQrev : FastTrie) :
    ∀ w : List ℕ,
      qFlagsSpec tQrev w.reverse ++ [tQrev.isMem] = tQrev.mem w.reverse :: qFlagsList tQrev w
  | [] => rfl
  | a :: rest => by
    have hstep : ((tQrev.walk rest.reverse).step a).isMem = tQrev.mem (rest.reverse ++ [a]) := by
      rw [FastTrie.mem_append]; rfl
    rw [List.reverse_cons, qFlagsSpec_append]
    simp only [qFlagsSpec, List.nil_append, List.singleton_append, hstep, qFlagsList]
    exact congrArg (tQrev.mem (rest.reverse ++ [a]) :: ·) (qFlagsSpec_reverse tQrev rest)

theorem qFlagsList_drop (tQrev : FastTrie) :
    ∀ (k : ℕ) (w : List ℕ),
      (qFlagsList tQrev w).drop k = qFlagsList tQrev (w.drop k)
  | 0, _ => rfl
  | k + 1, [] => rfl
  | k + 1, _ :: rest => by simpa [qFlagsList] using qFlagsList_drop tQrev k rest

theorem qFlagsSpec_empty :
    ∀ (revW : List ℕ),
      qFlagsSpec .empty revW = List.replicate revW.length false
  | [] => rfl
  | _ :: rest => by
    simp [qFlagsSpec, qFlagsSpec_empty rest, FastTrie.isMem, List.replicate_succ']

theorem qFlagsFastAux_spec :
    ∀ (t : FastTrie) (acc : List Bool) (revW : List ℕ),
      let res := qFlagsFastAux t acc revW
      (res.1 = 0 ∧ res.2 = qFlagsSpec t revW ++ acc) ∨
      (0 < res.1 ∧ res.1 < revW.length ∧
        List.replicate (res.1 + 1) false ++ res.2 = qFlagsSpec t revW ++ acc)
  | t, acc, [] => Or.inl ⟨rfl, rfl⟩
  | t, acc, a :: rest => by
    simp only [qFlagsFastAux]
    cases hs : t.step a with
    | empty =>
      cases rest with
      | nil =>
        left
        simp [qFlagsSpec, hs, FastTrie.isMem]
      | cons b rest' =>
        right
        refine ⟨Nat.zero_lt_succ _, Nat.lt_succ_self _, ?_⟩
        simp only [qFlagsSpec, hs, FastTrie.step_empty, qFlagsSpec_empty, FastTrie.isMem,
          List.length_cons, List.replicate_succ', List.append_assoc]
    | node m ch =>
      have ih := qFlagsFastAux_spec (.node m ch) ((FastTrie.node m ch).isMem :: acc) rest
      simp only at ih
      rcases ih with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · left
        exact ⟨h1, by simpa [qFlagsSpec, hs, List.append_assoc] using h2⟩
      · right
        refine ⟨h1, Nat.lt_succ_of_lt h2, ?_⟩
        simpa [qFlagsSpec, hs, List.append_assoc] using h3

private theorem refCountExact_stop_empty (tP tQrev tE : FastTrie) :
    ∀ pref w : List ℕ, tP.mem pref = false → tP.walk pref = .empty → tE.walk pref = .empty →
      refCountExact tP tQrev tE pref w = (0, 0)
  | _, [], _, _, _ => rfl
  | pref, b :: bs, hm, hpW, heW => by
    have hm' : tP.mem (pref ++ [b]) = false := by rw [FastTrie.mem_append, hpW]; rfl
    have hpW' : tP.walk (pref ++ [b]) = .empty := by rw [FastTrie.walk_append, hpW]; rfl
    have heW' : tE.walk (pref ++ [b]) = .empty := by rw [FastTrie.walk_append, heW]; rfl
    have hce' : tE.mem (pref ++ [b]) = false := by rw [FastTrie.mem_append, heW]; rfl
    simp [refCountExact, hm, hm', hce', refCountExact_stop_empty tP tQrev tE (pref ++ [b]) bs hm' hpW' heW']

theorem countFastLoop_eq_refCount (tP tQrev tE : FastTrie) :
    ∀ (pref w : List ℕ) (prevInP : Bool) (cP cE : FastTrie) (bq neg : ℕ),
      prevInP = tP.mem pref →
      cP = tP.walk pref →
      cE = tE.walk pref →
      countFastLoop prevInP cP cE w (qFlagsList tQrev w) bq neg =
        (bq + (refCountExact tP tQrev tE pref w).1,
         neg + (refCountExact tP tQrev tE pref w).2)
  | _, [], _, _, _, bq, neg, _, _, _ => by
    simp [countFastLoop, refCountExact]
  | pref, a :: rest, prevInP, cP, cE, bq, neg, hp, hcp, hce => by
    have hcurP : (cP.step a).isMem = tP.mem (pref ++ [a]) := by
      rw [hcp, FastTrie.mem_append]; rfl
    have hcurE : (cE.step a).isMem = tE.mem (pref ++ [a]) := by
      rw [hce, FastTrie.mem_append]; rfl
    have hwalkP : cP.step a = tP.walk (pref ++ [a]) := by
      rw [hcp, FastTrie.walk_append]; rfl
    have hwalkE : cE.step a = tE.walk (pref ++ [a]) := by
      rw [hce, FastTrie.walk_append]; rfl
    have hstep_branch :
        countFastLoop (cP.step a).isMem (cP.step a) (cE.step a) rest (qFlagsList tQrev rest)
          (if !(cP.step a).isMem && prevInP && tQrev.mem rest.reverse then bq + 1 else bq)
          (if (cE.step a).isMem && tQrev.mem rest.reverse then neg + 1 else neg) =
        (bq + (refCountExact tP tQrev tE pref (a :: rest)).1,
         neg + (refCountExact tP tQrev tE pref (a :: rest)).2) := by
      have ih := countFastLoop_eq_refCount tP tQrev tE (pref ++ [a]) rest
        (cP.step a).isMem (cP.step a) (cE.step a)
        (if !(cP.step a).isMem && prevInP && tQrev.mem rest.reverse then bq + 1 else bq)
        (if (cE.step a).isMem && tQrev.mem rest.reverse then neg + 1 else neg)
        hcurP hwalkP hwalkE
      rw [ih]
      simp only [refCountExact, ← hcurP, ← hp, ← hcurE]
      cases (cP.step a).isMem <;> cases prevInP <;> cases (cE.step a).isMem <;>
        cases tQrev.mem rest.reverse <;> simp [Nat.add_assoc]
    cases hcp_k : cP <;> cases hp_k : prevInP <;> cases hce_k : cE
    · simp only [countFastLoop, qFlagsList]
      rw [refCountExact_stop_empty tP tQrev tE pref (a :: rest)
        (by rw [← hp, hp_k]) (by rw [← hcp, hcp_k]) (by rw [← hce, hce_k])]
      simp
    all_goals
      simpa [countFastLoop, qFlagsList, hcp_k, hp_k, hce_k] using hstep_branch

theorem refCountExact_drop_of_false_q (tP tQrev tE : FastTrie) :
    ∀ (k : ℕ) (pref w : List ℕ) (qf : List Bool),
      qFlagsList tQrev w = List.replicate k false ++ qf →
      refCountExact tP tQrev tE pref w =
        refCountExact tP tQrev tE (pref ++ w.take k) (w.drop k)
  | 0, pref, w, _, _ => by simp
  | k + 1, pref, [], qf, hq => by simp [qFlagsList] at hq
  | k + 1, pref, a :: rest, qf, hq => by
    simp only [qFlagsList, List.replicate_succ, List.cons_append] at hq
    injection hq with hq0 hqrest
    have ih := refCountExact_drop_of_false_q tP tQrev tE k (pref ++ [a]) rest qf hqrest
    simp only [refCountExact, hq0, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    simpa [List.take_succ_cons, List.drop_succ_cons, List.append_assoc] using ih

theorem skipWalk_countFastLoop (tP tQrev tE : FastTrie) :
    ∀ (k : ℕ) (pref w : List ℕ) (prevInP : Bool) (cP cE : FastTrie) (qf : List Bool),
      k ≤ w.length →
      prevInP = tP.mem pref →
      cP = tP.walk pref →
      cE = tE.walk pref →
      qf = qFlagsList tQrev (w.drop k) →
      (let (p', cP', cE', w') := skipWalk prevInP cP cE k w
       countFastLoop p' cP' cE' w' qf 0 0 =
         refCountExact tP tQrev tE (pref ++ w.take k) (w.drop k))
  | 0, pref, w, prevInP, cP, cE, qf, _, hp, hcp, hce, hqf => by
    simp only [skipWalk, List.drop_zero] at *
    rw [hqf, countFastLoop_eq_refCount tP tQrev tE pref w prevInP cP cE 0 0 hp hcp hce]
    simp
  | k + 1, pref, [], _, _, _, _, hle, _, _, _, _ => by simp at hle
  | k + 1, pref, a :: rest, prevInP, cP, cE, qf, hle, hp, hcp, hce, hqf => by
    have hcurP : (cP.step a).isMem = tP.mem (pref ++ [a]) := by
      rw [hcp, FastTrie.mem_append]; rfl
    have hwalkP : cP.step a = tP.walk (pref ++ [a]) := by
      rw [hcp, FastTrie.walk_append]; rfl
    have hwalkE : cE.step a = tE.walk (pref ++ [a]) := by
      rw [hce, FastTrie.walk_append]; rfl
    have hstep_branch := skipWalk_countFastLoop tP tQrev tE k (pref ++ [a]) rest
      (cP.step a).isMem (cP.step a) (cE.step a) qf (by simp at hle; omega)
      hcurP hwalkP hwalkE (by simpa [List.drop_succ_cons] using hqf)
    cases hcp_k : cP <;> cases hp_k : prevInP <;> cases hce_k : cE
    · have hp_f : tP.mem pref = false := by rw [← hp, hp_k]
      have hcp_e : tP.walk pref = .empty := by rw [← hcp, hcp_k]
      have hce_e : tE.walk pref = .empty := by rw [← hce, hce_k]
      have hp_take : tP.mem (pref ++ a :: rest.take k) = false := by
        rw [FastTrie.mem_append, hcp_e, FastTrie.mem_empty]
      have hcp_take : tP.walk (pref ++ a :: rest.take k) = .empty := by
        rw [FastTrie.walk_append, hcp_e, FastTrie.walk_empty]
      have hce_take : tE.walk (pref ++ a :: rest.take k) = .empty := by
        rw [FastTrie.walk_append, hce_e, FastTrie.walk_empty]
      simp only [skipWalk, countFastLoop, List.take_succ_cons, List.drop_succ_cons]
      exact (refCountExact_stop_empty tP tQrev tE _ _ hp_take hcp_take hce_take).symm
    all_goals
      simpa [skipWalk, hcp_k, hp_k, hce_k, List.take_succ_cons, List.drop_succ_cons,
        List.append_assoc] using hstep_branch

theorem countFastWithRev_eq_refCount (tP tQrev tE : FastTrie) (w : List ℕ) (hw : w ≠ []) :
    countFastWithRev tP tQrev tE w w.reverse =
      ((refCountExact tP tQrev tE [] w).1,
       (if tQrev.mem w.reverse then 1 else 0) + (refCountExact tP tQrev tE [] w).2) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a rest =>
    simp only [countFastWithRev]
    have hspec := qFlagsFastAux_spec tQrev [tQrev.isMem] (a :: rest).reverse
    rw [qFlagsSpec_reverse] at hspec
    cases hskip : (qFlagsFastAux tQrev [tQrev.isMem] (a :: rest).reverse).1 with
    | zero =>
      rcases hspec with ⟨_, hqf⟩ | ⟨h0, _⟩
      · rw [hqf]
        simp only [qFlagsList]
        have hloop := countFastLoop_eq_refCount tP tQrev tE [] (a :: rest) tP.isMem tP tE 0
          (if tQrev.mem (a :: rest).reverse then 1 else 0) rfl rfl rfl
        simpa [qFlagsList] using hloop
      · omega
    | succ s =>
      rcases hspec with ⟨h0, _⟩ | ⟨_, hlen, hqf⟩
      · omega
      · rw [hskip] at hlen hqf
        have hlen' : s + 1 < (a :: rest).length := by simpa using hlen
        rw [List.replicate_succ, List.cons_append, List.cons.injEq] at hqf
        rcases hqf with ⟨hq0, hqlist⟩
        have hq0' : tQrev.mem (a :: rest).reverse = false := hq0.symm
        have hqdrop : (qFlagsFastAux tQrev [tQrev.isMem] (a :: rest).reverse).2 =
            qFlagsList tQrev ((a :: rest).drop (s + 1)) := by
          rw [← qFlagsList_drop, ← hqlist]
          simp
        have hdrop := refCountExact_drop_of_false_q tP tQrev tE (s + 1) [] (a :: rest)
          (qFlagsFastAux tQrev [tQrev.isMem] (a :: rest).reverse).2 hqlist.symm
        have hsw := skipWalk_countFastLoop tP tQrev tE (s + 1) [] (a :: rest) tP.isMem tP tE
          (qFlagsFastAux tQrev [tQrev.isMem] (a :: rest).reverse).2 (Nat.le_of_lt hlen')
          rfl rfl rfl hqdrop
        rw [hq0', if_neg (by decide), Nat.zero_add, hdrop]
        simpa using hsw

theorem walkPEAux_spec (tP tE : FastTrie) :
    ∀ (u pref : List ℕ) (prevInP : Bool) (cP cE : FastTrie),
      u ≠ [] →
      prevInP = tP.mem pref →
      cP = tP.walk pref →
      cE = tE.walk pref →
      walkPEAux prevInP cP cE u =
        (tP.mem (pref ++ u),
         !(tP.mem (pref ++ u)) && tP.mem (pref ++ u.dropLast),
         tE.mem (pref ++ u),
         tP.walk (pref ++ u),
         tE.walk (pref ++ u))
  | [], _, _, _, _, hne, _, _, _ => absurd rfl hne
  | [a], pref, prevInP, cP, cE, _, hp, hcp, hce => by
    simp only [walkPEAux, List.dropLast_singleton, List.append_nil]
    have h1 : (cP.step a).isMem = tP.mem (pref ++ [a]) := by
      rw [hcp, FastTrie.mem_append]; rfl
    have h2 : (cE.step a).isMem = tE.mem (pref ++ [a]) := by
      rw [hce, FastTrie.mem_append]; rfl
    have hwp : cP.step a = tP.walk (pref ++ [a]) := by rw [hcp, FastTrie.walk_append]; rfl
    have hwe : cE.step a = tE.walk (pref ++ [a]) := by rw [hce, FastTrie.walk_append]; rfl
    rw [h1, h2, ← hp, hwp, hwe]
  | a :: b :: rest, pref, prevInP, cP, cE, _, hp, hcp, hce => by
    simp only [walkPEAux]
    have hcurP : (cP.step a).isMem = tP.mem (pref ++ [a]) := by
      rw [hcp, FastTrie.mem_append]; rfl
    have ih := walkPEAux_spec tP tE (b :: rest) (pref ++ [a]) (cP.step a).isMem (cP.step a) (cE.step a)
      (by simp) hcurP (by rw [hcp, FastTrie.walk_append]; rfl) (by rw [hce, FastTrie.walk_append]; rfl)
    simpa [List.dropLast_cons_of_ne_nil (by simp : b :: rest ≠ []), List.append_assoc] using ih

theorem countSplit_eq_refCount (tP tQrev tE : FastTrie) (u q : List ℕ) (hu : u ≠ []) :
    let ui := mkUInfo tP tE u
    let qi := mkQInfo tQrev (q, q.reverse)
    countSplit tP tE ui qi =
      ((refCountExact tP tQrev tE [] (u ++ q)).1,
       (if tQrev.mem (u ++ q).reverse then 1 else 0) + (refCountExact tP tQrev tE [] (u ++ q)).2) := by
  intro ui qi
  have hqi_full := qFlagsFull_eq tQrev [tQrev.isMem] q.reverse
  rw [qFlagsSpec_reverse] at hqi_full
  have hqi : qi.word = q ∧ qi.endQ = tQrev.walk q.reverse ∧ qi.q0 = tQrev.mem q.reverse ∧
      qi.flagsTail = qFlagsList tQrev q := by
    simp [qi, mkQInfo, hqi_full]
  have hui : ui.word = u ∧ ui.revWord = u.reverse ∧
      ui.inP = tP.mem u ∧ ui.isB = (!(tP.mem u) && tP.mem u.dropLast) ∧
      ui.inE = tE.mem u ∧ ui.tP = tP.walk u ∧ ui.tE = tE.walk u := by
    have hw := walkPEAux_spec tP tE u [] tP.isMem tP tE hu rfl rfl rfl
    simp [ui, mkUInfo, hw]
  simp only [countSplit, hui.2.1]
  cases hu_rev : u.reverse with
  | nil =>
    have : u = [] := List.reverse_eq_nil_iff.mp hu_rev
    exact absurd this hu
  | cons a revRest =>
    dsimp only
    have hdead_iff : (match qi.endQ with
        | .empty => true
        | .node _ ch => match FastTrie.getChild a ch with | .empty => true | _ => false) = true ↔
        qi.endQ.step a = .empty := by
      cases qi.endQ with
      | empty => simp [FastTrie.step]
      | node m ch =>
        simp only [FastTrie.step]
        cases FastTrie.getChild a ch <;> simp
    by_cases hdead : (match qi.endQ with
        | .empty => true
        | .node _ ch => match FastTrie.getChild a ch with | .empty => true | _ => false) = true
    · simp only [hdead, ↓reduceIte]
      have hstep_e : qi.endQ.step a = .empty := hdead_iff.mp hdead
      have hmem_false : ∀ v : List ℕ, v ≠ [] → v.reverse.head? = some a →
          tQrev.mem (v ++ q).reverse = false := by
        intro v hv hhd
        cases hvrev : v.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.mp hvrev) hv
        | cons b bs =>
          rw [hvrev] at hhd
          simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          rw [List.reverse_append, hvrev, FastTrie.mem_append, ← hqi.2.1]
          simp [FastTrie.mem, hstep_e]
      have href_split : ∀ pref v : List ℕ, v ≠ [] → v.reverse.head? = some a →
          refCountExact tP tQrev tE pref (v ++ q) =
            ((if !(tP.mem (pref ++ v)) && tP.mem (pref ++ v.dropLast) && tQrev.mem q.reverse then 1 else 0) +
              (refCountExact tP tQrev tE (pref ++ v) q).1,
             (if tE.mem (pref ++ v) && tQrev.mem q.reverse then 1 else 0) +
              (refCountExact tP tQrev tE (pref ++ v) q).2) := by
        intro pref v hv hhd
        induction v generalizing pref with
        | nil => exact absurd rfl hv
        | cons x xs ih =>
          cases xs with
          | nil =>
            simp only [List.cons_append, List.nil_append, refCountExact, List.dropLast_singleton,
              List.append_nil]
          | cons y ys =>
            have hne' : y :: ys ≠ [] := by simp
            have hhd' : (y :: ys).reverse.head? = some a := by
              rw [List.reverse_cons] at hhd
              cases hrev' : (y :: ys).reverse with
              | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev') hne'
              | cons z zs =>
                simp only [List.head?_append, List.head?_cons] at hhd
                simpa [hrev'] using hhd
            have hq0 : tQrev.mem ((y :: ys) ++ q).reverse = false := hmem_false (y :: ys) hne' hhd'
            have ih' := ih (pref ++ [x]) hne' hhd'
            rw [List.cons_append, refCountExact, hq0]
            simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            rw [ih']
            simp [List.dropLast_cons_of_ne_nil hne', List.append_assoc]
      have hhead : u.reverse.head? = some a := by simp [hu_rev]
      have hq_nil : tQrev.mem (u ++ q).reverse = false := hmem_false u hu hhead
      have hloop := countFastLoop_eq_refCount tP tQrev tE u q
        ui.inP ui.tP ui.tE
        (if ui.isB && qi.q0 then 1 else 0) (if ui.inE && qi.q0 then 1 else 0)
        hui.2.2.1 hui.2.2.2.2.2.1 hui.2.2.2.2.2.2
      rw [hqi.1, hqi.2.2.2, hloop, hq_nil, show (if false = true then 1 else 0) = 0 from rfl, Nat.zero_add]
      have hrs := href_split [] u hu hhead
      simp only [List.nil_append] at hrs
      rw [hrs, hui.2.2.2.1, hui.2.2.2.2.1, hqi.2.2.1]
    · have hdead_f : (match qi.endQ with
          | .empty => true
          | .node _ ch => match FastTrie.getChild a ch with | .empty => true | _ => false) = false :=
        Bool.eq_false_iff.mpr hdead
      simp only [hdead_f, Bool.false_eq_true, ↓reduceIte]
      have hspec := qFlagsFastAux_spec qi.endQ (qi.q0 :: qi.flagsTail) u.reverse
      have hconcat : qFlagsSpec qi.endQ u.reverse ++ (qi.q0 :: qi.flagsTail) =
          tQrev.mem (u ++ q).reverse :: qFlagsList tQrev (u ++ q) := by
        rw [hqi.2.2.1, hqi.2.2.2, ← qFlagsSpec_reverse tQrev q, hqi.2.1]
        have heq : (u ++ q).reverse = q.reverse ++ u.reverse := List.reverse_append
        rw [← qFlagsSpec_reverse tQrev (u ++ q), heq, qFlagsSpec_append, List.append_assoc]
      rw [hconcat] at hspec
      rw [← hu_rev]
      cases hskip : (qFlagsFastAux qi.endQ (qi.q0 :: qi.flagsTail) u.reverse).1 with
      | zero =>
        rcases hspec with ⟨_, hqf⟩ | ⟨h0, _⟩
        · rw [hqf]
          have hloop := countFastLoop_eq_refCount tP tQrev tE [] (u ++ q) tP.isMem tP tE 0
            (if tQrev.mem (u ++ q).reverse then 1 else 0) rfl rfl rfl
          simpa [hui.1, hqi.1] using hloop
        · omega
      | succ s =>
        rcases hspec with ⟨h0, _⟩ | ⟨_, hlen, hqf⟩
        · omega
        · rw [hskip] at hlen hqf
          have hlen' : s + 1 < (u ++ q).length := by
            have : s + 1 < u.length := by simpa using hlen
            simp; omega
          rw [List.replicate_succ, List.cons_append, List.cons.injEq] at hqf
          rcases hqf with ⟨hq0, hqlist⟩
          have hq0' : tQrev.mem (u ++ q).reverse = false := hq0.symm
          have hqdrop : (qFlagsFastAux qi.endQ (qi.q0 :: qi.flagsTail) u.reverse).2 =
              qFlagsList tQrev ((u ++ q).drop (s + 1)) := by
            rw [← qFlagsList_drop, ← hqlist]
            simp
          have hdrop := refCountExact_drop_of_false_q tP tQrev tE (s + 1) [] (u ++ q)
            (qFlagsFastAux qi.endQ (qi.q0 :: qi.flagsTail) u.reverse).2 hqlist.symm
          have hsw := skipWalk_countFastLoop tP tQrev tE (s + 1) [] (u ++ q) tP.isMem tP tE
            (qFlagsFastAux qi.endQ (qi.q0 :: qi.flagsTail) u.reverse).2 (Nat.le_of_lt hlen')
            rfl rfl rfl hqdrop
          rw [hq0', if_neg (by decide), Nat.zero_add, hdrop]
          simpa [hui.1, hqi.1] using hsw

theorem take_succ_dropLast {α : Type*} :
    ∀ (k : ℕ) (w : List α), k < w.length → (w.take (k + 1)).dropLast = w.take k
  | _, [], h => absurd h (Nat.not_lt_zero _)
  | 0, _ :: _, _ => rfl
  | k + 1, _ :: w, h => by
    have hk : k < w.length := Nat.lt_of_succ_lt_succ h
    have htake : w.take (k + 1) ≠ [] := by
      cases w with
      | nil => simp at hk
      | cons _ _ => simp
    simp [List.take_succ_cons, List.dropLast_cons_of_ne_nil htake, take_succ_dropLast k w hk]

private def countRangeBool (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | lo, len + 1 => (if f lo then 1 else 0) + countRangeBool f (lo + 1) len

private theorem sum_fin_eq_countRangeBool (f : ℕ → Bool) :
    ∀ (m lo : ℕ), (∑ i : Fin m, if f (lo + i.val) = true then 1 else 0) = countRangeBool f lo m
  | 0, lo => by simp [countRangeBool]
  | m + 1, lo => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, countRangeBool]
    have h := sum_fin_eq_countRangeBool f m (lo + 1)
    congr 1
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Nat.add_assoc, Nat.add_comm 1 i.val]

theorem refCountExact_eq_series {A : ℕ} (sys : GateSystem (Fin A))
    (hval : sys.Valid)
    (tP tQrev tE : FastTrie)
    (htP : ∀ x, tP.mem x = true ↔ ∃ u ∈ sys.P, u.map Fin.val = x)
    (htQ : ∀ x, tQrev.mem x = true ↔ ∃ v ∈ sys.Q, (v.map Fin.val).reverse = x)
    (htE : ∀ x, tE.mem x = true ↔ ∃ u ∈ sys.E, u.map Fin.val = x)
    (w : List (Fin A)) (hw : w ≠ []) :
    (refCountExact tP tQrev tE [] (w.map Fin.val)).1 = (bqSeries sys.P sys.Q).coeff w ∧
    (if tQrev.mem (w.map Fin.val).reverse then 1 else 0) +
      (refCountExact tP tQrev tE [] (w.map Fin.val)).2 = (negSeries sys.P sys.Q).coeff w := by
  classical
  have hP_fin : ∀ u : List (Fin A), tP.mem (u.map Fin.val) = true ↔ u ∈ sys.P := by
    intro u; rw [htP]
    exact ⟨fun ⟨u', hu', he⟩ => (List.map_injective_iff.mpr Fin.val_injective he) ▸ hu',
           fun hu => ⟨u, hu, rfl⟩⟩
  have hQ_fin : ∀ v : List (Fin A), tQrev.mem (v.map Fin.val).reverse = true ↔ v ∈ sys.Q := by
    intro v; rw [htQ]
    constructor
    · rintro ⟨v', hv', he⟩
      have he' := List.reverse_injective he
      exact (List.map_injective_iff.mpr Fin.val_injective he') ▸ hv'
    · intro hv; exact ⟨v, hv, rfl⟩
  have hE_fin : ∀ u : List (Fin A), tE.mem (u.map Fin.val) = true ↔ u ∈ sys.E := by
    intro u; rw [htE]
    exact ⟨fun ⟨u', hu', he⟩ => (List.map_injective_iff.mpr Fin.val_injective he) ▸ hu',
           fun hu => ⟨u, hu, rfl⟩⟩
  let fbq : ℕ → Bool := fun k =>
    !(tP.mem ((w.take (k + 1)).map Fin.val)) &&
     tP.mem ((w.take k).map Fin.val) &&
     tQrev.mem ((w.drop (k + 1)).map Fin.val).reverse
  let fneg : ℕ → Bool := fun k =>
     tE.mem ((w.take (k + 1)).map Fin.val) &&
     tQrev.mem ((w.drop (k + 1)).map Fin.val).reverse
  have href_aux : ∀ (k : ℕ) (hk : k ≤ w.length),
      refCountExact tP tQrev tE ((w.take k).map Fin.val) ((w.drop k).map Fin.val) =
        (countRangeBool fbq k (w.length - k), countRangeBool fneg k (w.length - k)) := by
    intro k hk
    have hrem : ∃ m, m = w.length - k := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ := hrem
    induction m generalizing k with
    | zero =>
      have hk_eq : k = w.length := by omega
      subst hk_eq
      simp [List.drop_length, refCountExact, countRangeBool]
    | succ m ih =>
      have hlt : k < w.length := by omega
      have hdrop : w.drop k = w[k] :: w.drop (k + 1) := List.drop_eq_getElem_cons hlt
      have htake1 : w.take (k + 1) = w.take k ++ [w[k]] := List.take_succ_eq_append_getElem hlt
      have ih' := ih (k + 1) (by omega) (by omega)
      rw [hdrop, List.map_cons, show w.length - k = (w.length - (k + 1)) + 1 from by omega]
      simp only [refCountExact, countRangeBool]
      have hpref' : (w.take k).map Fin.val ++ [w[k].val] = (w.take (k + 1)).map Fin.val := by
        rw [htake1, List.map_append]; rfl
      rw [hpref', ih']
  have href0 := href_aux 0 (Nat.zero_le _)
  simp only [List.take_zero, List.drop_zero, List.map_nil, Nat.sub_zero] at href0
  rw [bqSeries_coeff_eq_card, negSeries_coeff_eq sys.mem_Q_nil]
  have hre : reentrySet sys.P = sys.E := sys.reentrySet_P_eq_E hval
  have h_bq_eq : (refCountExact tP tQrev tE [] (w.map Fin.val)).1 =
      (Finset.univ.filter fun i : Fin (w.length + 1) =>
        w.take i.val ∈ borderSet sys.P ∧ w.drop i.val ∈ sys.Q).card := by
    rw [href0, ← sum_fin_eq_countRangeBool fbq w.length 0]
    simp only [Nat.zero_add]
    have hcard : (Finset.univ.filter fun i : Fin (w.length + 1) =>
        w.take i.val ∈ borderSet sys.P ∧ w.drop i.val ∈ sys.Q).card =
        ∑ i : Fin (w.length + 1), if w.take i.val ∈ borderSet sys.P ∧ w.drop i.val ∈ sys.Q then 1 else 0 := by
      rw [Finset.card_filter]
    rw [hcard, Fin.sum_univ_succ]
    have h0 : ¬ (w.take 0 ∈ borderSet sys.P ∧ w.drop 0 ∈ sys.Q) := by
      rintro ⟨hb, _⟩
      exact ((mem_borderSet.mp hb).1) rfl
    rw [Fin.val_zero, if_neg h0, Nat.zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.val < w.length := i.isLt
    have htake_ne : w.take (i.val + 1) ≠ [] := by
      cases w with
      | nil => simp at hi
      | cons _ _ => simp
    have hiff : (w.take (i.val + 1) ∈ borderSet sys.P ∧ w.drop (i.val + 1) ∈ sys.Q) ↔
        fbq i.val = true := by
      rw [mem_borderSet, take_succ_dropLast i.val w hi]
      simp only [fbq, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hP_fin, hQ_fin]
      exact ⟨fun ⟨⟨_, h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, h3⟩,
             fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨htake_ne, h1, h2⟩, h3⟩⟩
    simp [Fin.val_succ, hiff]
  have h_neg_eq : (if tQrev.mem (w.map Fin.val).reverse then 1 else 0) +
      (refCountExact tP tQrev tE [] (w.map Fin.val)).2 =
      (if w ∈ sys.Q ∧ w ≠ [] then 1 else 0) +
        (Finset.univ.filter fun i : Fin (w.length + 1) =>
          w.take i.val ∈ reentrySet sys.P ∧ w.drop i.val ∈ sys.Q).card := by
    have hq_w : tQrev.mem (w.map Fin.val).reverse = true ↔ w ∈ sys.Q ∧ w ≠ [] := by
      rw [hQ_fin]; exact ⟨fun h => ⟨h, hw⟩, fun h => h.1⟩
    rw [href0, ← sum_fin_eq_countRangeBool fneg w.length 0]
    simp only [Nat.zero_add]
    have hcard : (Finset.univ.filter fun i : Fin (w.length + 1) =>
        w.take i.val ∈ reentrySet sys.P ∧ w.drop i.val ∈ sys.Q).card =
        ∑ i : Fin (w.length + 1),
          if w.take i.val ∈ reentrySet sys.P ∧ w.drop i.val ∈ sys.Q then 1 else 0 := by
      rw [Finset.card_filter]
    rw [hcard, Fin.sum_univ_succ]
    have h0 : ¬ (w.take 0 ∈ reentrySet sys.P ∧ w.drop 0 ∈ sys.Q) := by
      rintro ⟨hr, _⟩
      exact (mem_reentrySet.mp hr).2.1 rfl
    rw [Fin.val_zero, if_neg h0, Nat.zero_add]
    congr 1
    · simp [hq_w]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hiff : (w.take (i.val + 1) ∈ reentrySet sys.P ∧ w.drop (i.val + 1) ∈ sys.Q) ↔
          fneg i.val = true := by
        rw [hre]
        simp only [fneg, Bool.and_eq_true, hE_fin, hQ_fin]
      simp [Fin.val_succ, hiff]
  exact ⟨by exact_mod_cast h_bq_eq, by exact_mod_cast h_neg_eq⟩

end CountingEngine

/-! ## Section 4: Collisions and main soundness theorem -/

section MainSoundness

private theorem nat_beq_eq_decide' (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  cases h : Nat.beq a b
  · have hne : a ≠ b := fun he => by subst he; simp_all
    simp [hne]
  · exact (decide_eq_true (Nat.beq_eq.mp h)).symm

theorem listStartsWith_iff : ∀ a b : List ℕ, listStartsWith a b = true ↔ a <+: b
  | [], _ => by simp [listStartsWith]
  | _ :: _, [] => by simp [listStartsWith]
  | a :: as, b :: bs => by
    simp [listStartsWith, nat_beq_eq_decide', List.cons_prefix_cons, listStartsWith_iff as bs]

theorem collisionPairsFromPole_spec {A : ℕ} (sys : GateSystem (Fin A))
    (tP tQrev : FastTrie)
    (htP : ∀ x, tP.mem x = true ↔ ∃ u ∈ sys.P, u.map Fin.val = x)
    (qInfos : List QInfo)
    (hqInfos : ∀ q₁ ∈ sys.Q, mkQInfo tQrev (q₁.map Fin.val, (q₁.map Fin.val).reverse) ∈ qInfos)
    (pole : List (Fin A)) (i : ℕ) (hi1 : 1 ≤ i) (hil : i < pole.length)
    (hb : pole.take i ∈ borderSet sys.P)
    {q₁ : List (Fin A)} (hq1 : q₁ ∈ sys.Q) (hpref : pole.drop i <+: q₁) :
    ((pole.take i).map Fin.val, mkQInfo tQrev (q₁.map Fin.val, (q₁.map Fin.val).reverse)) ∈
      collisionPairsFromPole tP qInfos (pole.map Fin.val) := by
  have hP_fin : ∀ u : List (Fin A), tP.mem (u.map Fin.val) = true ↔ u ∈ sys.P := by
    intro u; rw [htP]
    exact ⟨fun ⟨u', hu', he⟩ => (List.map_injective_iff.mpr Fin.val_injective he) ▸ hu',
           fun hu => ⟨u, hu, rfl⟩⟩
  have hgo : ∀ (n k : ℕ) (revPref : List ℕ) (suff : List (Fin A)),
      n = i - k →
      k = revPref.length →
      revPref.reverse = (pole.take k).map Fin.val →
      suff = pole.drop k →
      k < i →
      ((pole.take i).map Fin.val, mkQInfo tQrev (q₁.map Fin.val, (q₁.map Fin.val).reverse)) ∈
        collisionPairsAux tP qInfos (tP.mem revPref.reverse) (tP.walk revPref.reverse) revPref
          (suff.map Fin.val) := by
    intro n
    induction n
    · intro k _ _ hn _ _ _ hki; omega
    rename_i n ih
    intro k revPref suff hn hk hrev hsuff hki
    have hk_lt : k < pole.length := Nat.lt_trans hki hil
    have hsuff_eq : suff = pole[k] :: pole.drop (k + 1) := by
      rw [hsuff, List.drop_eq_getElem_cons hk_lt]
    rw [hsuff_eq, List.map_cons]
    cases hdrop1 : pole.drop (k + 1) with
    | nil =>
      have hk1 : pole.length ≤ k + 1 := List.drop_eq_nil_iff.mp hdrop1
      omega
    | cons b bs =>
      rw [List.map_cons]
      simp only [collisionPairsAux, List.mem_append]
      by_cases hkeq : k + 1 = i
      · left
        have hb_mem := mem_borderSet.mp hb
        have hdropLast : (pole.take i).dropLast = pole.take k := by
          rw [← hkeq]
          exact take_succ_dropLast k pole (by omega)
        have hcur_false : (tP.walk revPref.reverse |>.step pole[k].val).isMem = false := by
          have hmem_step : (tP.walk revPref.reverse |>.step pole[k].val).isMem =
              tP.mem (revPref.reverse ++ [pole[k].val]) := by
            rw [FastTrie.mem_append]; rfl
          rw [hmem_step, hrev]
          have htake1 : (pole.take k).map Fin.val ++ [pole[k].val] = (pole.take i).map Fin.val := by
            rw [← hkeq, List.take_succ_eq_append_getElem hk_lt, List.map_append]; rfl
          rw [htake1]
          exact Bool.eq_false_iff.mpr (by rw [ne_eq, hP_fin]; exact hb_mem.2.1)
        have hprev_true : tP.mem revPref.reverse = true := by
          rw [hrev, ← hdropLast, hP_fin]
          exact hb_mem.2.2
        simp only [hcur_false, Bool.not_false, hprev_true, Bool.and_self, ↓reduceIte,
          List.mem_filterMap]
        refine ⟨mkQInfo tQrev (q₁.map Fin.val, (q₁.map Fin.val).reverse), hqInfos q₁ hq1, ?_⟩
        have htake1_fin : (pole[k].val :: revPref).reverse = (pole.take i).map Fin.val := by
          rw [List.reverse_cons, hrev, ← hkeq, List.take_succ_eq_append_getElem hk_lt, List.map_append]
          rfl
        have hstarts : listStartsWith ((b :: bs).map Fin.val) (q₁.map Fin.val) = true := by
          rw [listStartsWith_iff]
          have hdrop_i : pole.drop i = b :: bs := by rw [← hkeq, hdrop1]
          rw [← hdrop_i]
          exact hpref.map Fin.val
        have hqi_word : (mkQInfo tQrev (q₁.map Fin.val, (q₁.map Fin.val).reverse)).word =
            q₁.map Fin.val := by
          simp only [mkQInfo]
          cases (qFlagsFull tQrev [tQrev.isMem] (q₁.map Fin.val).reverse).2 <;> rfl
        rw [hqi_word, ← List.map_cons, hstarts, if_pos rfl, htake1_fin]
      · right
        have hstep := ih (k + 1) (pole[k].val :: revPref) (pole.drop (k + 1))
          (by omega)
          (by simp [hk])
          (by rw [List.reverse_cons, hrev, List.take_succ_eq_append_getElem hk_lt, List.map_append]; rfl)
          rfl (by omega)
        have hmem_eq : (tP.walk revPref.reverse |>.step pole[k].val).isMem =
            tP.mem (pole[k].val :: revPref).reverse := by
          rw [List.reverse_cons, FastTrie.mem_append]; rfl
        have hwalk_eq : (tP.walk revPref.reverse |>.step pole[k].val) =
            tP.walk (pole[k].val :: revPref).reverse := by
          rw [List.reverse_cons, FastTrie.walk_append]; rfl
        rw [hmem_eq, hwalk_eq]
        simpa [hdrop1] using hstep
  simpa [collisionPairsFromPole, FastTrie.mem] using hgo i 0 [] pole rfl rfl rfl rfl hi1

private theorem series_eq_zero_or_one_of_nat {A : Type*} [Fintype A] [DecidableEq A]
    (P Q : Finset (List A)) (w : List A)
    (bq neg : ℕ) (hP0 : [] ∈ P) (hbq : (bq : ℤ) = (bqSeries P Q).coeff w)
    (hneg : (neg : ℤ) = (negSeries P Q).coeff w)
    (hok : (Nat.beq bq neg || Nat.beq bq (neg + 1)) = true) :
    (additiveSeries P Q).coeff w = 0 ∨ (additiveSeries P Q).coeff w = 1 := by
  rw [additiveSeries_eq_bqSeries_sub_negSeries hP0, ReutenauerFactorization.sub_coeff, ← hbq, ← hneg]
  simp only [Bool.or_eq_true, Nat.beq_eq] at hok
  rcases hok with rfl | rfl <;> [left; right] <;> omega

private theorem series_eq_one_of_nat {A : Type*} [Fintype A] [DecidableEq A]
    (P Q : Finset (List A)) (w : List A)
    (bq neg : ℕ) (hP0 : [] ∈ P) (hbq : (bq : ℤ) = (bqSeries P Q).coeff w)
    (hneg : (neg : ℤ) = (negSeries P Q).coeff w)
    (hok : Nat.beq bq (neg + 1) = true) :
    (additiveSeries P Q).coeff w = 1 := by
  rw [additiveSeries_eq_bqSeries_sub_negSeries hP0, ReutenauerFactorization.sub_coeff, ← hbq, ← hneg]
  have h := Nat.beq_eq.mp hok
  subst h
  omega

private theorem checkProfileFast_sound_core {A : ℕ} (sys : GateSystem (Fin A))
    (hval : sys.Valid) (hre : reentrySet sys.P = sys.E)
    (hE_sys : sys.E = (sys.gates.flatMap GateSpec.localEWords).toFinset)
    (trieP trieQrev trieE : FastTrie)
    (E_words : List (List ℕ))
    (Q_nonempty_pairs D_pairs : List (List ℕ × List ℕ))
    (htP : ∀ x, trieP.mem x = true ↔ ∃ u ∈ sys.P, u.map Fin.val = x)
    (htQ : ∀ x, trieQrev.mem x = true ↔ ∃ v ∈ sys.Q, (v.map Fin.val).reverse = x)
    (htE : ∀ x, trieE.mem x = true ↔ ∃ u ∈ sys.E, u.map Fin.val = x)
    (hE_eq : E_words = (sys.gates.flatMap GateSpec.localEWords).map (List.map Fin.val))
    (hQ_mem : ∀ v ∈ sys.Q, v ≠ [] →
      (v.map Fin.val, (v.map Fin.val).reverse) ∈ Q_nonempty_pairs)
    (hD_rev : ∀ p ∈ D_pairs, p.1 ≠ [] ∧ p.2 = p.1.reverse)
    (hD_mem : ∀ w ∈ sys.D, (w.map Fin.val, (w.map Fin.val).reverse) ∈ D_pairs)
    (hokW : checkOkW trieP trieQrev trieE E_words Q_nonempty_pairs = true)
    (hokD : checkOkD trieP trieQrev trieE D_pairs = true) :
    sys.Valid ∧
    reentrySet sys.P = sys.E ∧
    (∀ w : List (Fin A),
      (additiveSeries sys.P sys.Q).coeff w = 0 ∨ (additiveSeries sys.P sys.Q).coeff w = 1) ∧
    (additiveSeries sys.P sys.Q).coeff [] = 0 ∧
    (∀ w ∈ sys.D, (additiveSeries sys.P sys.Q).coeff w = 1) ∧
    (∀ w : List (Fin A),
      (additiveSeries sys.P sys.Q).coeff w ≠ 0 → w.length ≤ 61) ∧
    (additiveSeries sys.P sys.Q).IsPoly := by
  have hW : ∀ w : List (Fin A),
      (w ∈ sys.Q ∧ w ≠ []) ∨ (∃ u ∈ reentrySet sys.P, ∃ q ∈ sys.Q, u ++ q = w) ∨
      IsCollision sys.P sys.Q w →
      (additiveSeries sys.P sys.Q).coeff w = 0 ∨ (additiveSeries sys.P sys.Q).coeff w = 1 := by
    intro w hw
    cases hEcase : E_words with
    | nil =>
      have hE_empty : sys.E = ∅ := by
        rw [hE_sys, Finset.eq_empty_iff_forall_notMem]
        intro u hu
        rw [List.mem_toFinset] at hu
        have hmem : u.map Fin.val ∈ E_words := by
          rw [hE_eq]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
        rw [hEcase] at hmem
        exact List.not_mem_nil hmem
      rcases hw with ⟨hq, hne⟩ | ⟨u, hu, _⟩ | ⟨pole, _, _, hpole, _⟩
      · have hpair := hQ_mem w hq hne
        have hokW' : (Q_nonempty_pairs.all fun (w, rw) =>
            let (bq, neg) := countFastWithRev trieP trieQrev trieE w rw
            Nat.beq bq neg || Nat.beq bq (neg + 1)) = true := by
          rw [checkOkW.eq_def, hEcase] at hokW
          exact hokW
        have hok_w := (List.all_eq_true.mp hokW') _ hpair
        dsimp only at hok_w
        have hcnt := countFastWithRev_eq_refCount trieP trieQrev trieE (w.map Fin.val) (by simp [hne])
        have hser := refCountExact_eq_series sys hval trieP trieQrev trieE htP htQ htE w hne
        rw [hcnt] at hok_w
        dsimp only at hok_w
        exact series_eq_zero_or_one_of_nat sys.P sys.Q w _ _ sys.mem_P_nil hser.1
          (by push_cast; exact hser.2) hok_w
      · rw [hre, hE_empty] at hu; exact absurd hu (Finset.notMem_empty _)
      · rw [hre, hE_empty] at hpole; exact absurd hpole (Finset.notMem_empty _)
    | cons e0 es0 =>
      let Q_pairs := ([], []) :: Q_nonempty_pairs
      let qInfos := Q_pairs.map (mkQInfo trieQrev)
      have hokW' :
          (qInfos.tail.all (fun qi =>
            let initNeg := if qi.q0 then 1 else 0
            let (bq, neg) := countFastLoop trieP.isMem trieP trieE qi.word qi.flagsTail 0 initNeg
            Nat.beq bq neg || Nat.beq bq (neg + 1))) = true ∧
          ((E_words.map (mkUInfo trieP trieE)).all (fun ui =>
            qInfos.all fun qi =>
              let (bq, neg) := countSplit trieP trieE ui qi
              Nat.beq bq neg || Nat.beq bq (neg + 1))) = true ∧
          ((E_words.flatMap (collisionPairsFromPole trieP qInfos)).all (fun (first, qi) =>
            let ui := mkUInfo trieP trieE first
            let (bq, neg) := countSplit trieP trieE ui qi
            Nat.beq bq neg || Nat.beq bq (neg + 1))) = true := by
        rw [checkOkW.eq_def, hEcase] at hokW
        simp only [Bool.and_eq_true, ← hEcase] at hokW
        exact ⟨hokW.1.1, hokW.1.2, hokW.2⟩
      obtain ⟨hokQ, hokEQ, hokC⟩ := hokW'
      have hQ_all : ∀ v ∈ sys.Q, mkQInfo trieQrev (v.map Fin.val, (v.map Fin.val).reverse) ∈ qInfos := by
        intro v hv
        apply List.mem_map.mpr
        refine ⟨(v.map Fin.val, (v.map Fin.val).reverse), ?_, rfl⟩
        by_cases hvne : v = []
        · subst hvne; simp [Q_pairs]
        · exact List.mem_cons_of_mem _ (hQ_mem v hv hvne)
      rcases hw with ⟨hq, hne⟩ | ⟨u, hu, q, hq, rfl⟩ | ⟨pole, i, q₁, hpole, hi1, hil, hb, hq1, hpref, rfl⟩
      · have hpair := hQ_mem w hq hne
        have hqi_mem : mkQInfo trieQrev (w.map Fin.val, (w.map Fin.val).reverse) ∈ qInfos.tail := by
          simp only [qInfos, Q_pairs, List.map_cons, List.tail_cons]
          exact List.mem_map.mpr ⟨_, hpair, rfl⟩
        have hok_q := (List.all_eq_true.mp hokQ) _ hqi_mem
        have hfull := qFlagsFull_eq trieQrev [trieQrev.isMem] (w.map Fin.val).reverse
        rw [qFlagsSpec_reverse] at hfull
        have hloop := countFastLoop_eq_refCount trieP trieQrev trieE [] (w.map Fin.val)
          trieP.isMem trieP trieE 0 (if trieQrev.mem (w.map Fin.val).reverse then 1 else 0) rfl rfl rfl
        have hser := refCountExact_eq_series sys hval trieP trieQrev trieE htP htQ htE w hne
        simp only [mkQInfo, hfull] at hok_q
        rw [hloop] at hok_q
        dsimp only at hok_q
        rw [Nat.zero_add] at hok_q
        exact series_eq_zero_or_one_of_nat sys.P sys.Q w _ _ sys.mem_P_nil hser.1
          (by push_cast; exact hser.2) hok_q
      · have hu_ne : u ≠ [] := (mem_reentrySet.mp hu).2.1
        rw [hre, hE_sys, List.mem_toFinset] at hu
        have hu_mem : u.map Fin.val ∈ E_words := by
          rw [hE_eq]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
        have hu_ne_nat : u.map Fin.val ≠ [] := by simp [hu_ne]
        have hne : u ++ q ≠ [] := by simp [hu_ne]
        have hui_mem : mkUInfo trieP trieE (u.map Fin.val) ∈ E_words.map (mkUInfo trieP trieE) :=
          List.mem_map.mpr ⟨u.map Fin.val, hu_mem, rfl⟩
        have hqi_mem := hQ_all q hq
        have hok_eq := (List.all_eq_true.mp (List.all_eq_true.mp hokEQ _ hui_mem)) _ hqi_mem
        dsimp only at hok_eq
        have hsplit := countSplit_eq_refCount trieP trieQrev trieE (u.map Fin.val) (q.map Fin.val) hu_ne_nat
        have hser := refCountExact_eq_series sys hval trieP trieQrev trieE htP htQ htE (u ++ q) hne
        rw [List.map_append] at hser
        rw [hsplit] at hok_eq
        exact series_eq_zero_or_one_of_nat sys.P sys.Q (u ++ q) _ _ sys.mem_P_nil hser.1
          (by push_cast; exact hser.2) hok_eq
      · have hpole_re : pole ∈ sys.E := hre ▸ hpole
        rw [hE_sys, List.mem_toFinset] at hpole_re
        have hpole_mem : pole.map Fin.val ∈ E_words := by
          rw [hE_eq]; exact List.mem_map.mpr ⟨pole, hpole_re, rfl⟩
        have hcoll := collisionPairsFromPole_spec sys trieP trieQrev htP qInfos hQ_all
          pole i hi1 hil hb hq1 hpref
        have hpair_mem : ((pole.take i).map Fin.val,
            mkQInfo trieQrev (q₁.map Fin.val, (q₁.map Fin.val).reverse)) ∈
            E_words.flatMap (collisionPairsFromPole trieP qInfos) :=
          List.mem_flatMap.mpr ⟨pole.map Fin.val, hpole_mem, hcoll⟩
        have hok_c := (List.all_eq_true.mp hokC) _ hpair_mem
        dsimp only at hok_c
        have htake_ne : pole.take i ≠ [] := by
          cases i with
          | zero => omega
          | succ m =>
            cases pole with
            | nil => simp at hil
            | cons _ _ => simp
        have htake_ne_nat : (pole.take i).map Fin.val ≠ [] := by
          intro h; exact htake_ne (List.map_eq_nil_iff.mp h)
        have hne : pole.take i ++ q₁ ≠ [] := by simp [htake_ne]
        have hsplit := countSplit_eq_refCount trieP trieQrev trieE
          ((pole.take i).map Fin.val) (q₁.map Fin.val) htake_ne_nat
        have hser := refCountExact_eq_series sys hval trieP trieQrev trieE htP htQ htE
          (pole.take i ++ q₁) hne
        rw [List.map_append] at hser
        rw [hsplit] at hok_c
        exact series_eq_zero_or_one_of_nat sys.P sys.Q (pole.take i ++ q₁) _ _ sys.mem_P_nil hser.1
          (by push_cast; exact hser.2) hok_c
  have hchar : ∀ w : List (Fin A),
      (additiveSeries sys.P sys.Q).coeff w = 0 ∨ (additiveSeries sys.P sys.Q).coeff w = 1 :=
    additiveSeries_char_of_local_checks sys.mem_P_nil sys.mem_Q_nil hW
  have hnil : (additiveSeries sys.P sys.Q).coeff [] = 0 :=
    additiveSeries_coeff_nil sys.mem_P_nil sys.mem_Q_nil
  have hD : ∀ w ∈ sys.D, (additiveSeries sys.P sys.Q).coeff w = 1 := by
    intro w hw
    have hpair := hD_mem w hw
    rw [checkOkD] at hokD
    have hok_d := (List.all_eq_true.mp hokD) _ hpair
    dsimp only at hok_d
    have hne : w ≠ [] := by
      intro he; rw [he] at hpair
      have h1 := (hD_rev _ hpair).1
      exact h1 rfl
    have hcnt := countFastWithRev_eq_refCount trieP trieQrev trieE (w.map Fin.val) (by simp [hne])
    have hser := refCountExact_eq_series sys hval trieP trieQrev trieE htP htQ htE w hne
    rw [hcnt] at hok_d
    dsimp only at hok_d
    exact series_eq_one_of_nat sys.P sys.Q w _ _ sys.mem_P_nil hser.1
      (by push_cast; exact hser.2) hok_d
  have hlen61 : ∀ w : List (Fin A),
      (additiveSeries sys.P sys.Q).coeff w ≠ 0 → w.length ≤ 61 :=
    fun _ hw => sys.additiveSeries_length_le_61 hval hw
  have hpoly : (additiveSeries sys.P sys.Q).IsPoly :=
    additiveSeries_isPoly sys.P sys.Q
  exact ⟨hval, hre, hchar, hnil, hD, hlen61, hpoly⟩

/-- Main soundness theorem for `checkProfileFast`, with the exact same conclusion as
`LocalCertCore.checkProfile_sound`. -/
theorem checkProfileFast_sound (prof : ProfileSpec) (hok : checkProfileFast prof = true) :
    let sys := prof.toGateSystem
    sys.Valid ∧
    reentrySet sys.P = sys.E ∧
    (∀ w : List (Fin prof.alphabetSize),
      (additiveSeries sys.P sys.Q).coeff w = 0 ∨ (additiveSeries sys.P sys.Q).coeff w = 1) ∧
    (additiveSeries sys.P sys.Q).coeff [] = 0 ∧
    (∀ w ∈ sys.D, (additiveSeries sys.P sys.Q).coeff w = 1) ∧
    (∀ w : List (Fin prof.alphabetSize),
      (additiveSeries sys.P sys.Q).coeff w ≠ 0 → w.length ≤ 61) ∧
    (additiveSeries sys.P sys.Q).IsPoly := by
  classical
  dsimp only
  have hrows : prof.gates.all (fun g => validRowBool g.b₁ g.b₂ g.b₃) = true := by
    by_cases h : prof.gates.all (fun g => validRowBool g.b₁ g.b₂ g.b₃) = true
    · exact h
    · have hf : prof.gates.all (fun g => validRowBool g.b₁ g.b₂ g.b₃) = false :=
        Bool.eq_false_iff.mpr h
      simp [checkProfileFast, hf] at hok
  let pCnt := prof.pClassCount
  let qCnt := prof.qClassCount
  let fgates := mkFastGates pCnt qCnt 0 prof.gates
  let v1Words := [0] :: (List.range pCnt).map (fun k => [2 + k])
  let v0Words := [1] :: (List.range qCnt).map (fun k => [2 + pCnt + k])
  let E_words := fgates.flatMap fastLocalE
  let trieP := fgates.foldl (fun t g => insertSlotP g (insertLocalP g t)) (FastTrie.insert [] .empty)
  let trieP := v1Words.foldl (fun t w => FastTrie.insert w t) trieP
  let trieP := E_words.foldl (insertExt fgates) trieP
  let trieQrev := fgates.foldl (fun t g => insertSlotQRev g (insertLocalQRev g t)) (FastTrie.insert [] .empty)
  let trieQrev := v0Words.foldl (fun t w => FastTrie.insert w t) trieQrev
  let trieE := E_words.foldl (fun t w => FastTrie.insert w t) .empty
  let Q_nonempty_pairs :=
    v0Words.map (fun w => (w, w)) ++
    fgates.flatMap (fun g => fastLocalQPairs g ++ fastSlotQPairs g)
  let okW := checkOkW trieP trieQrev trieE E_words Q_nonempty_pairs
  let D_pairs :=
    [([0, 0], [0, 0]), ([1, 1], [1, 1]), ([0, 1], [1, 0]), ([0, 0, 1], [1, 0, 0])] ++
    (v1Words ++ v0Words).map (fun w => let ww := w ++ w; (ww, ww)) ++
    fgates.flatMap fastClausePairs
  let okD := checkOkD trieP trieQrev trieE D_pairs
  have hok_split : okW = true ∧ okD = true := by
    rw [checkProfileFast] at hok
    simp only [hrows, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
    exact hok
  obtain ⟨hokW, hokD⟩ := hok_split
  set sys := prof.toGateSystem
  have hval : sys.Valid := prof.toGateSystem_valid hrows
  have hre : reentrySet sys.P = sys.E := sys.reentrySet_P_eq_E hval
  have htc := trie_correctness prof hrows
  have hQp := mem_Q_nonempty_pairs prof hrows
  have hDp := mem_D_pairs prof
  exact checkProfileFast_sound_core sys hval hre (sys.E_eq_localE hval)
    trieP trieQrev trieE E_words Q_nonempty_pairs D_pairs
    htc.1 htc.2.1 htc.2.2.1 htc.2.2.2 hQp.2 hDp.1 hDp.2 hokW hokD

theorem checkSliceFast_sound (L : List ProfileSpec) (h : L.all checkProfileFast = true) :
    ∀ prof ∈ L,
      let sys := prof.toGateSystem
      sys.Valid ∧
      reentrySet sys.P = sys.E ∧
      (∀ w : List (Fin prof.alphabetSize),
        (additiveSeries sys.P sys.Q).coeff w = 0 ∨ (additiveSeries sys.P sys.Q).coeff w = 1) ∧
      (additiveSeries sys.P sys.Q).coeff [] = 0 ∧
      (∀ w ∈ sys.D, (additiveSeries sys.P sys.Q).coeff w = 1) ∧
      (∀ w : List (Fin prof.alphabetSize),
        (additiveSeries sys.P sys.Q).coeff w ≠ 0 → w.length ≤ 61) ∧
      (additiveSeries sys.P sys.Q).IsPoly :=
  fun prof hmem => checkProfileFast_sound prof ((List.all_eq_true.mp h) prof hmem)

theorem mem_drop_split {α : Type*} (L : List α) (a b : ℕ) {x : α}
    (hx : x ∈ L.drop a) :
    x ∈ (L.drop a).take b ∨ x ∈ L.drop (a + b) := by
  have h := List.take_append_drop b (L.drop a)
  rw [List.drop_drop] at h
  rw [← h, List.mem_append] at hx
  simpa [Nat.add_comm] using hx

end MainSoundness

end ComplexityFMCInclusion
