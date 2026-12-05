import ComplexityFMCInclusion.CookLevinMicro
import ComplexityFMCInclusion.CookLevinCNF

/-!
# Source NP-Hardness Reductions (`ComplexityFMCInclusion`)

Genuine `Turing.FinTM2` polynomial-time many-one reductions (`PolyManyOneReducible`) from
`ThreeSATLanguage` to both exact source encodings in `TM2Algorithms`:

1. **`threeSAT_to_nae3sat : PolyManyOneReducible ThreeSATLanguage NAE3SATLanguage`**:
   Introduces a global dummy variable `z` and one auxiliary variable `y_j` per 3-SAT clause
   `(l₁, l₂, l₃)`, splitting it into the two NAE-3 clauses `(l₁, l₂, y_j)` and `(¬y_j, l₃, z)`.
2. **`threeSAT_to_graph3Colorable : PolyManyOneReducible ThreeSATLanguage Graph3ColorableLanguage`**:
   Uses the 3-vertex palette `{0 = T, 1 = F, 2 = B}`, literal pairs `(x_v, ¬x_v)` connected to
   `2`, and a 5-vertex, 11-edge OR-gadget per 3-SAT clause whose ordered edges `(a < b)` are
   unconditionally `Nodup` even with repeated literals.
-/

set_option autoImplicit false

namespace ComplexityFMCInclusion

/-! ## Shared List & Encoding Helpers -/

section Helpers

private theorem encodeList_length_ge_len (L : List (List Bool)) :
    L.length ≤ (encodeList L).length := by
  rw [encodeList_length]
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem finRange_flatMap_eq_range_flatMap {α : Type*} (m : ℕ)
    (f : Fin m → List α) (g : ℕ → List α) (h : ∀ j : Fin m, f j = g j.val) :
    (List.finRange m).flatMap f = (List.range m).flatMap g := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_map, List.flatMap_map]
    congr 1
    · exact h 0
    · exact ih (fun j => f j.succ) (fun k => g k.succ) (fun j => h j.succ)

private theorem listCons_two_eq (a b : List Bool) :
    listCons a (listCons b listNil) = encodeList [a, b] := rfl

private theorem listCons_three_eq (a b c : List Bool) :
    listCons a (listCons b (listCons c listNil)) = encodeList [a, b, c] := rfl

private theorem listCons_eleven_eq (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : List Bool) :
    listCons a1 (listCons a2 (listCons a3 (listCons a4 (listCons a5
      (listCons a6 (listCons a7 (listCons a8 (listCons a9
        (listCons a10 (listCons a11 listNil)))))))))) =
      encodeList [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] := rfl

end Helpers

/-! ## Section 1: `ThreeSATLanguage ≤ₚ NAE3SATLanguage` -/

section ThreeSATToNAE3SAT

/-- Mathematical reduction from `ThreeSATInst` to `NAE3SATInst`:
adds global dummy variable `z = n` and per-clause auxiliary variable `y_j = n + 1 + j`,
splitting `(l₁, l₂, l₃)` into `(l₁, l₂, y_j)` and `(¬y_j, l₃, z)`. -/
def threeSATToNAE3SAT (Φ : ThreeSATInst) : NAE3SATInst where
  numVars := Φ.numVars + 1 + Φ.clauses.length
  clauses := (List.finRange Φ.clauses.length).flatMap fun j =>
    let cl := Φ.clauses[j]
    let lift (l : Fin Φ.numVars × Bool) : Fin (Φ.numVars + 1 + Φ.clauses.length) × Bool :=
      (⟨l.1.val, by omega⟩, l.2)
    let yTrue : Fin (Φ.numVars + 1 + Φ.clauses.length) × Bool :=
      (⟨Φ.numVars + 1 + j.val, by omega⟩, true)
    let yFalse : Fin (Φ.numVars + 1 + Φ.clauses.length) × Bool :=
      (⟨Φ.numVars + 1 + j.val, by omega⟩, false)
    let zTrue : Fin (Φ.numVars + 1 + Φ.clauses.length) × Bool :=
      (⟨Φ.numVars, by omega⟩, true)
    [(lift cl.1, lift cl.2.1, yTrue), (yFalse, lift cl.2.2, zTrue)]

private theorem evalLit_xor {n m : ℕ} (val' : Fin m → Bool) (z : Bool)
    (hm : n < m) (l : Fin n × Bool) :
    evalLit (fun i : Fin n => xor (val' ⟨i.val, by omega⟩) z) l =
      xor (evalLit val' (⟨l.1.val, by omega⟩, l.2)) z := by
  rcases l with ⟨v, b⟩
  cases b
  · simp only [evalLit, Bool.false_eq_true, ↓reduceIte]
    cases val' ⟨v.val, by omega⟩ <;> cases z <;> rfl
  · simp only [evalLit, ↓reduceIte]

private theorem mem_threeSATToNAE3SAT_clauses (Φ : ThreeSATInst)
    (cl : (Fin (Φ.numVars + 1 + Φ.clauses.length) × Bool) ×
      (Fin (Φ.numVars + 1 + Φ.clauses.length) × Bool) ×
      (Fin (Φ.numVars + 1 + Φ.clauses.length) × Bool)) :
    cl ∈ (threeSATToNAE3SAT Φ).clauses ↔
      ∃ j : Fin Φ.clauses.length,
        cl = ((⟨Φ.clauses[j].1.1.val, by omega⟩, Φ.clauses[j].1.2),
              (⟨Φ.clauses[j].2.1.1.val, by omega⟩, Φ.clauses[j].2.1.2),
              (⟨Φ.numVars + 1 + j.val, by omega⟩, true)) ∨
        cl = ((⟨Φ.numVars + 1 + j.val, by omega⟩, false),
              (⟨Φ.clauses[j].2.2.1.val, by omega⟩, Φ.clauses[j].2.2.2),
              (⟨Φ.numVars, by omega⟩, true)) := by
  change cl ∈ (List.finRange Φ.clauses.length).flatMap (fun j =>
    let cl := Φ.clauses[j]
    let lift (l : Fin Φ.numVars × Bool) : Fin (Φ.numVars + 1 + Φ.clauses.length) × Bool :=
      (⟨l.1.val, by omega⟩, l.2)
    let yTrue : Fin (Φ.numVars + 1 + Φ.clauses.length) × Bool :=
      (⟨Φ.numVars + 1 + j.val, by omega⟩, true)
    let yFalse : Fin (Φ.numVars + 1 + Φ.clauses.length) × Bool :=
      (⟨Φ.numVars + 1 + j.val, by omega⟩, false)
    let zTrue : Fin (Φ.numVars + 1 + Φ.clauses.length) × Bool :=
      (⟨Φ.numVars, by omega⟩, true)
    [(lift cl.1, lift cl.2.1, yTrue), (yFalse, lift cl.2.2, zTrue)]) ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j, _, hj⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨j, List.mem_finRange j, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hj

private theorem nae2_sat (a b c y z : Bool)
    (h1 : ¬(a = b ∧ b = y)) (h2 : ¬((!y) = c ∧ c = z)) :
    xor a z = true ∨ xor b z = true ∨ xor c z = true := by
  revert a b c y z h1 h2
  decide

/-- Exact satisfiability equivalence for `threeSATToNAE3SAT`. -/
theorem threeSATToNAE3SAT_iff (Φ : ThreeSATInst) :
    Φ.Satisfiable ↔ (threeSATToNAE3SAT Φ).Satisfiable := by
  have hnum : (threeSATToNAE3SAT Φ).numVars = Φ.numVars + 1 + Φ.clauses.length := rfl
  constructor
  · rintro ⟨val, hval⟩
    let val' : Fin (threeSATToNAE3SAT Φ).numVars → Bool := fun k =>
      if hk : k.val < Φ.numVars then val ⟨k.val, hk⟩
      else if k.val = Φ.numVars then false
      else
        let j := k.val - (Φ.numVars + 1)
        if hj : j < Φ.clauses.length then
          !(evalLit val Φ.clauses[j].1 || evalLit val Φ.clauses[j].2.1)
        else false
    refine ⟨val', fun cl hcl => ?_⟩
    rcases (mem_threeSATToNAE3SAT_clauses Φ cl).mp hcl with ⟨j, rfl | rfl⟩
    · have h1 : evalLit val' ((⟨Φ.clauses[j].1.1.val, by omega⟩ : Fin (threeSATToNAE3SAT Φ).numVars),
          Φ.clauses[j].1.2) = evalLit val Φ.clauses[j].1 := by
        simp only [evalLit, val', Φ.clauses[j].1.1.isLt, ↓reduceDIte]
      have h2 : evalLit val' ((⟨Φ.clauses[j].2.1.1.val, by omega⟩ : Fin (threeSATToNAE3SAT Φ).numVars),
          Φ.clauses[j].2.1.2) = evalLit val Φ.clauses[j].2.1 := by
        simp only [evalLit, val', Φ.clauses[j].2.1.1.isLt, ↓reduceDIte]
      have hy : evalLit val' ((⟨Φ.numVars + 1 + j.val, by omega⟩ : Fin (threeSATToNAE3SAT Φ).numVars),
          true) = !(evalLit val Φ.clauses[j].1 || evalLit val Φ.clauses[j].2.1) := by
        have hlt : ¬(Φ.numVars + 1 + j.val < Φ.numVars) := by omega
        have hne : Φ.numVars + 1 + j.val ≠ Φ.numVars := by omega
        have hsub : Φ.numVars + 1 + j.val - (Φ.numVars + 1) = j.val := by omega
        simp only [evalLit, ↓reduceIte, val', hlt, ↓reduceDIte, hne, hsub, j.isLt]
        rfl
      dsimp only
      erw [h1, h2, hy]
      cases evalLit val Φ.clauses[j].1 <;> cases evalLit val Φ.clauses[j].2.1 <;> simp
    · have h3 : evalLit val' ((⟨Φ.clauses[j].2.2.1.val, by omega⟩ : Fin (threeSATToNAE3SAT Φ).numVars),
          Φ.clauses[j].2.2.2) = evalLit val Φ.clauses[j].2.2 := by
        simp only [evalLit, val', Φ.clauses[j].2.2.1.isLt, ↓reduceDIte]
      have hy : evalLit val' ((⟨Φ.numVars + 1 + j.val, by omega⟩ : Fin (threeSATToNAE3SAT Φ).numVars),
          false) = (evalLit val Φ.clauses[j].1 || evalLit val Φ.clauses[j].2.1) := by
        have hlt : ¬(Φ.numVars + 1 + j.val < Φ.numVars) := by omega
        have hne : Φ.numVars + 1 + j.val ≠ Φ.numVars := by omega
        have hsub : Φ.numVars + 1 + j.val - (Φ.numVars + 1) = j.val := by omega
        simp only [evalLit, Bool.false_eq_true, ↓reduceIte, val', hlt, ↓reduceDIte, hne, hsub, j.isLt]
        simp
      have hz : evalLit val' ((⟨Φ.numVars, by omega⟩ : Fin (threeSATToNAE3SAT Φ).numVars),
          true) = false := by
        have hlt : ¬(Φ.numVars < Φ.numVars) := by omega
        simp only [evalLit, ↓reduceIte, val', hlt, ↓reduceDIte]
      have hsat := hval Φ.clauses[j] (List.getElem_mem _)
      dsimp only
      erw [hy, h3, hz]
      cases h1 : evalLit val Φ.clauses[j].1 <;>
        cases h2 : evalLit val Φ.clauses[j].2.1 <;>
        cases h3' : evalLit val Φ.clauses[j].2.2 <;>
        simp_all
  · rintro ⟨val', hval'⟩
    dsimp only [threeSATToNAE3SAT] at val' hval'
    let z : Bool := val' ⟨Φ.numVars, by omega⟩
    let val : Fin Φ.numVars → Bool := fun i => xor (val' ⟨i.val, by omega⟩) z
    refine ⟨val, fun cl hcl => ?_⟩
    rcases List.mem_iff_getElem.mp hcl with ⟨j, hj, rfl⟩
    let jFin : Fin Φ.clauses.length := ⟨j, hj⟩
    have hc1 := hval' _ ((mem_threeSATToNAE3SAT_clauses Φ _).mpr ⟨jFin, Or.inl rfl⟩)
    have hc2 := hval' _ ((mem_threeSATToNAE3SAT_clauses Φ _).mpr ⟨jFin, Or.inr rfl⟩)
    dsimp only at hc1 hc2
    have h1 := evalLit_xor val' z (by omega) Φ.clauses[jFin].1
    have h2 := evalLit_xor val' z (by omega) Φ.clauses[jFin].2.1
    have h3 := evalLit_xor val' z (by omega) Φ.clauses[jFin].2.2
    have hyT : evalLit val' (⟨Φ.numVars + 1 + jFin.val, by omega⟩, true) =
        val' ⟨Φ.numVars + 1 + jFin.val, by omega⟩ := rfl
    have hyF : evalLit val' (⟨Φ.numVars + 1 + jFin.val, by omega⟩, false) =
        !(val' ⟨Φ.numVars + 1 + jFin.val, by omega⟩) := rfl
    have hzT : evalLit val' (⟨Φ.numVars, by omega⟩, true) = z := rfl
    rw [hyT] at hc1
    rw [hyF, hzT] at hc2
    change evalLit val Φ.clauses[jFin].1 = true ∨
      evalLit val Φ.clauses[jFin].2.1 = true ∨
      evalLit val Φ.clauses[jFin].2.2 = true
    rw [h1, h2, h3]
    exact nae2_sat _ _ _ _ _ hc1 hc2

private noncomputable def threeSATToNAE3SATClauseBits (q : List Bool) : List Bool :=
  let env := pairFst q
  let uVars := pairFst env
  let clsBits := pairSnd env
  let jBits := pairSnd q
  let cl := listGetNat clsBits jBits
  let l1 := pairFst cl
  let l2 := pairFst (pairSnd cl)
  let l3 := pairSnd (pairSnd cl)
  let nBits := unaryToNat uVars
  let yBits := natAdd (natAdd nBits [true]) jBits
  let yTrue := encodePair yBits [true]
  let yFalse := encodePair yBits [false]
  let zTrue := encodePair nBits [true]
  let c1 := encodePair l1 (encodePair l2 yTrue)
  let c2 := encodePair yFalse (encodePair l3 zTrue)
  listCons c1 (listCons c2 listNil)

private theorem isPolyTimeFn_threeSATToNAE3SATClauseBits :
    IsPolyTimeFn threeSATToNAE3SATClauseBits := by
  have henv := IsPolyTimeFn.fst
  have huVars := henv.comp IsPolyTimeFn.fst
  have hcls := henv.comp IsPolyTimeFn.snd
  have hj := IsPolyTimeFn.snd
  have hcl := hcls.listGetNat hj
  have hl1 := hcl.comp IsPolyTimeFn.fst
  have hl2 := (hcl.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst
  have hl3 := (hcl.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd
  have hn := huVars.unaryToNat
  have hy := (hn.natAdd (IsPolyTimeFn.const [true])).natAdd hj
  have hyT := hy.pair (IsPolyTimeFn.const [true])
  have hyF := hy.pair (IsPolyTimeFn.const [false])
  have hzT := hn.pair (IsPolyTimeFn.const [true])
  have hc1 := hl1.pair (hl2.pair hyT)
  have hc2 := hyF.pair (hl3.pair hzT)
  exact hc1.listCons (hc2.listCons isPolyTimeFn_listNil)

/-- Polynomial-time `FinTM2` reduction map from `ThreeSATLanguage` to `NAE3SATLanguage`. -/
noncomputable def threeSATToNAE3SATMap (x : List Bool) : List Bool :=
  if isValidThreeSAT x then
    let uVars := pairFst x
    let clsBits := pairSnd x
    let uM := natToUnaryBounded (encodePair clsBits (listLength clsBits))
    let uVars' := uVars ++ [true] ++ uM
    let outCls := listFlatMapWithEnv threeSATToNAE3SATClauseBits (encodePair x (natRangeUnary uM))
    encodePair uVars' outCls
  else []

theorem isPolyTimeFn_threeSATToNAE3SATMap : IsPolyTimeFn threeSATToNAE3SATMap := by
  have hvalid : IsPolyTimeFn (fun x => [isValidThreeSAT x]) := isPolyTimeFn_isValidNAE3SAT
  have huVars := IsPolyTimeFn.fst
  have hcls := IsPolyTimeFn.snd
  have huM := hcls.natToUnaryBounded hcls.listLength
  have huVars' := (huVars.append (IsPolyTimeFn.const [true])).append huM
  have hout := (IsPolyTimeFn.id.pair huM.natRangeUnary).comp
    (IsPolyTimeFn.listFlatMapWithEnv isPolyTimeFn_threeSATToNAE3SATClauseBits)
  exact IsPolyTimeFn.ite hvalid (huVars'.pair hout) (IsPolyTimeFn.const [])

theorem threeSATToNAE3SATMap_encodeThreeSAT (Φ : ThreeSATInst) :
    threeSATToNAE3SATMap (encodeThreeSAT Φ) = encodeNAE3SAT (threeSATToNAE3SAT Φ) := by
  dsimp [threeSATToNAE3SATMap]
  rw [(isValidThreeSAT_iff (encodeThreeSAT Φ)).mpr ⟨Φ, rfl⟩]
  simp only [↓reduceIte, encodeThreeSAT, encodeNAE3SAT, pairFst_encodePair, pairSnd_encodePair,
    listLength_encodeList, List.length_map, natToUnaryBounded_encodePair, bitsToNat_natToBits]
  let L := Φ.clauses.map fun cl =>
    encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2))
  have hM_le : Φ.clauses.length ≤ (encodeList L).length := by
    simpa [L] using encodeList_length_ge_len L
  rw [min_eq_right hM_le, natRangeUnary_replicate]
  have huVars' : List.replicate Φ.numVars true ++ [true] ++ List.replicate Φ.clauses.length true =
      List.replicate (Φ.numVars + 1 + Φ.clauses.length) true := by
    rw [show ([true] : List Bool) = List.replicate 1 true from rfl,
      ← List.replicate_add, ← List.replicate_add]
  rw [huVars']
  congr 1
  let fBits : List Bool → List (List Bool) := fun q =>
    let env := pairFst q
    let uVars := pairFst env
    let clsBits := pairSnd env
    let jBits := pairSnd q
    let cl := listGetNat clsBits jBits
    let l1 := pairFst cl
    let l2 := pairFst (pairSnd cl)
    let l3 := pairSnd (pairSnd cl)
    let nBits := unaryToNat uVars
    let yBits := natAdd (natAdd nBits [true]) jBits
    let yTrue := encodePair yBits [true]
    let yFalse := encodePair yBits [false]
    let zTrue := encodePair nBits [true]
    [encodePair l1 (encodePair l2 yTrue), encodePair yFalse (encodePair l3 zTrue)]
  have hfn : threeSATToNAE3SATClauseBits = fun q => encodeList (fBits q) := by
    funext q
    exact listCons_two_eq _ _
  rw [hfn, listFlatMapWithEnv_encodeList, List.flatMap_map]
  congr 1
  rw [show (threeSATToNAE3SAT Φ).clauses.map (fun cl =>
      encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2))) =
      (List.finRange Φ.clauses.length).flatMap (fun j : Fin Φ.clauses.length =>
        let cl := Φ.clauses[j]
        [encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2),
           (Φ.numVars + 1 + j.val, true)),
         encodeNAEClauseBits ((Φ.numVars + 1 + j.val, false), (cl.2.2.1.val, cl.2.2.2),
           (Φ.numVars, true))]) from by
    simp only [threeSATToNAE3SAT, List.map_flatMap, List.map_cons, List.map_nil]]
  symm
  refine finRange_flatMap_eq_range_flatMap Φ.clauses.length _ _ (fun j => ?_)
  dsimp only [fBits]
  simp only [pairFst_encodePair, pairSnd_encodePair, unaryToNat_replicate]
  rw [show listGetNat (encodeList L) (natToBits j.val) = L[j.val]'(by simp [L]) from
    listGetNat_encodeList L (by simp [L])]
  simp only [L, List.getElem_map, encodeNAEClauseBits, pairFst_encodePair, pairSnd_encodePair,
    natAdd_bits, bitsToNat_natToBits]
  have h1 : bitsToNat [true] = 1 := rfl
  rw [h1]
  rfl

/-- Genuine `Turing.FinTM2` polynomial-time many-one reduction `ThreeSATLanguage ≤ₚ NAE3SATLanguage`. -/
theorem threeSAT_to_nae3sat : PolyManyOneReducible ThreeSATLanguage NAE3SATLanguage := by
  refine ⟨threeSATToNAE3SATMap, isPolyTimeFn_threeSATToNAE3SATMap, fun x => ?_⟩
  constructor
  · rintro ⟨Φ, rfl, hsat⟩
    rw [threeSATToNAE3SATMap_encodeThreeSAT]
    exact ⟨threeSATToNAE3SAT Φ, rfl, (threeSATToNAE3SAT_iff Φ).mp hsat⟩
  · intro hx
    by_cases hv : isValidThreeSAT x = true
    · rcases (isValidThreeSAT_iff x).mp hv with ⟨Φ, rfl⟩
      rw [threeSATToNAE3SATMap_encodeThreeSAT] at hx
      rcases hx with ⟨Ψ, hΨ, hsatΨ⟩
      have heq := encodeNAE3SAT_injective hΨ
      subst heq
      exact ⟨Φ, rfl, (threeSATToNAE3SAT_iff Φ).mpr hsatΨ⟩
    · have hvf : isValidThreeSAT x = false := Bool.eq_false_iff.mpr hv
      have hnil : threeSATToNAE3SATMap x = [] := by simp [threeSATToNAE3SATMap, hvf]
      rw [hnil] at hx
      rcases hx with ⟨Ψ, hΨ, _⟩
      have hlen := congrArg List.length hΨ
      simp only [List.length_nil, encodeNAE3SAT, encodePair_length] at hlen
      omega

end ThreeSATToNAE3SAT

/-! ## Section 2: `ThreeSATLanguage ≤ₚ Graph3ColorableLanguage` -/

section ThreeSATToGraph3Colorable

/-- Vertex index of literal `(v, b)` in `threeSATToGraph`: `3 + 2 * v` for positive,
`3 + 2 * v + 1` for negative. -/
def threeSATLitVert (n : ℕ) (l : Fin n × Bool) : ℕ :=
  3 + 2 * l.1.val + if l.2 then 0 else 1

/-- Palette triangle `{0, 1, 2}` edges. -/
def threeSATPaletteEdges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 2)]

/-- Variable gadget edges for variable `v`: `(2, xT), (2, xF), (xT, xF)`. -/
def threeSATVarEdges (v : ℕ) : List (ℕ × ℕ) :=
  let xT := 3 + 2 * v
  let xF := xT + 1
  [(2, xT), (2, xF), (xT, xF)]

/-- 5-vertex, 11-edge OR-gadget edges for clause `j` (`p_k = 3 + 2 * n + 5 * j + k`). -/
def threeSATClauseEdges (n j : ℕ)
    (cl : (Fin n × Bool) × (Fin n × Bool) × (Fin n × Bool)) : List (ℕ × ℕ) :=
  let u1 := threeSATLitVert n cl.1
  let u2 := threeSATLitVert n cl.2.1
  let u3 := threeSATLitVert n cl.2.2
  let p0 := 3 + 2 * n + 5 * j
  let p1 := p0 + 1
  let p2 := p0 + 2
  let p3 := p0 + 3
  let p4 := p0 + 4
  [(u1, p0), (u2, p1), (p0, p1), (p0, p2), (p1, p2), (2, p2),
   (p2, p3), (u3, p4), (p3, p4), (0, p3), (0, p4)]

/-- Complete ordered edge list of `threeSATToGraph Φ`. -/
def threeSATGraphEdges (Φ : ThreeSATInst) : List (ℕ × ℕ) :=
  threeSATPaletteEdges ++
    ((List.finRange Φ.numVars).flatMap (fun v => threeSATVarEdges v.val) ++
     (List.finRange Φ.clauses.length).flatMap
       (fun j => threeSATClauseEdges Φ.numVars j.val Φ.clauses[j]))

private theorem threeSATLitVert_bounds {n : ℕ} (l : Fin n × Bool) :
    3 ≤ threeSATLitVert n l ∧ threeSATLitVert n l < 3 + 2 * n := by
  dsimp [threeSATLitVert]
  have hlt := l.1.isLt
  cases l.2
  · simp; try omega
  · simp; try omega

private theorem threeSATVarEdges_bounds {v : ℕ} {e : ℕ × ℕ} (he : e ∈ threeSATVarEdges v) :
    e.1 < e.2 ∧ (e.2 = 3 + 2 * v ∨ e.2 = 3 + 2 * v + 1) := by
  simp only [threeSATVarEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> dsimp only <;> omega

private theorem threeSATClauseEdges_bounds {n j : ℕ}
    {cl : (Fin n × Bool) × (Fin n × Bool) × (Fin n × Bool)} {e : ℕ × ℕ}
    (he : e ∈ threeSATClauseEdges n j cl) :
    e.1 < e.2 ∧ 3 + 2 * n + 5 * j ≤ e.2 ∧ e.2 < 3 + 2 * n + 5 * j + 5 := by
  have hu1 := threeSATLitVert_bounds cl.1
  have hu2 := threeSATLitVert_bounds cl.2.1
  have hu3 := threeSATLitVert_bounds cl.2.2
  simp only [threeSATClauseEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only <;> omega

private theorem threeSATClauseEdges_nodup {n j : ℕ}
    (cl : (Fin n × Bool) × (Fin n × Bool) × (Fin n × Bool)) :
    (threeSATClauseEdges n j cl).Nodup := by
  have hu1 := threeSATLitVert_bounds cl.1
  have hu2 := threeSATLitVert_bounds cl.2.1
  have hu3 := threeSATLitVert_bounds cl.2.2
  simp only [threeSATClauseEdges, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, List.nodup_nil, and_true, not_or]
  repeat' constructor
  all_goals (intro h; first | contradiction | (rcases h with ⟨h1, h2⟩; omega) | omega)

private theorem nodup_flatMap_of_disjoint {α β : Type*} {L : List α} {f : α → List β}
    (hL : L.Nodup) (hf : ∀ a ∈ L, (f a).Nodup)
    (hdisj : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → List.Disjoint (f a) (f b)) :
    (L.flatMap f).Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hL
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨hf x (by simp), ih hL.2 (fun a ha => hf a (by simp [ha]))
      (fun a ha b hb => hdisj a (by simp [ha]) b (by simp [hb])), ?_⟩
    intro y hy z hz hyz
    subst hyz
    simp only [List.mem_flatMap] at hz
    rcases hz with ⟨a, ha, hya⟩
    have hne : x ≠ a := fun h => hL.1 (h ▸ ha)
    exact hdisj x (by simp) a (by simp [ha]) hne hy hya

private theorem threeSATGraphEdges_nodup (Φ : ThreeSATInst) :
    (threeSATGraphEdges Φ).Nodup := by
  have hpal : threeSATPaletteEdges.Nodup := by decide
  have hvar : ((List.finRange Φ.numVars).flatMap (fun v => threeSATVarEdges v.val)).Nodup := by
    refine nodup_flatMap_of_disjoint (List.nodup_finRange _) (fun v _ => ?_)
      (fun v₁ _ v₂ _ hne e he₁ he₂ => ?_)
    · simp only [threeSATVarEdges, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, List.nodup_nil, and_true, not_or]
      repeat' constructor
      all_goals (intro h; first | contradiction | (rcases h with ⟨h1, h2⟩); omega | omega)
    · have hb₁ := (threeSATVarEdges_bounds he₁).2
      have hb₂ := (threeSATVarEdges_bounds he₂).2
      have hv : v₁.val ≠ v₂.val := fun h => hne (Fin.ext h)
      omega
  have hcls : ((List.finRange Φ.clauses.length).flatMap
      (fun j => threeSATClauseEdges Φ.numVars j.val Φ.clauses[j])).Nodup := by
    refine nodup_flatMap_of_disjoint (List.nodup_finRange _)
      (fun j _ => threeSATClauseEdges_nodup _) (fun j₁ _ j₂ _ hne e he₁ he₂ => ?_)
    have hb₁ := (threeSATClauseEdges_bounds he₁).2
    have hb₂ := (threeSATClauseEdges_bounds he₂).2
    have hj : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
    omega
  have hvc : List.Disjoint
      ((List.finRange Φ.numVars).flatMap (fun v => threeSATVarEdges v.val))
      ((List.finRange Φ.clauses.length).flatMap
        (fun j => threeSATClauseEdges Φ.numVars j.val Φ.clauses[j])) := by
    intro e hev hec
    simp only [List.mem_flatMap, List.mem_finRange] at hev hec
    rcases hev with ⟨v, _, hev⟩
    rcases hec with ⟨j, _, hec⟩
    have h1 := (threeSATVarEdges_bounds hev).2
    have h2 := (threeSATClauseEdges_bounds hec).2
    omega
  have hpvc : List.Disjoint threeSATPaletteEdges
      ((List.finRange Φ.numVars).flatMap (fun v => threeSATVarEdges v.val) ++
       (List.finRange Φ.clauses.length).flatMap
         (fun j => threeSATClauseEdges Φ.numVars j.val Φ.clauses[j])) := by
    intro e hep hevc
    have h1 : e.2 < 3 := by
      simp only [threeSATPaletteEdges, List.mem_cons, List.not_mem_nil, or_false] at hep
      rcases hep with rfl | rfl | rfl <;> decide
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange] at hevc
    rcases hevc with ⟨v, _, hev⟩ | ⟨j, _, hec⟩
    · have h2 := (threeSATVarEdges_bounds hev).2
      omega
    · have h2 := (threeSATClauseEdges_bounds hec).2
      omega
  exact List.nodup_append.mpr ⟨hpal,
    List.nodup_append.mpr ⟨hvar, hcls, fun a ha b hb hab => hvc ha (hab ▸ hb)⟩,
    fun a ha b hb hab => hpvc ha (hab ▸ hb)⟩

private theorem threeSATGraphEdges_wf (Φ : ThreeSATInst) :
    ∀ e ∈ threeSATGraphEdges Φ,
      e.1 < 3 + 2 * Φ.numVars + 5 * Φ.clauses.length ∧
      e.2 < 3 + 2 * Φ.numVars + 5 * Φ.clauses.length ∧
      e.1 < e.2 := by
  intro e he
  simp only [threeSATGraphEdges, List.mem_append, List.mem_flatMap, List.mem_finRange] at he
  rcases he with hep | ⟨v, _, hev⟩ | ⟨j, _, hec⟩
  · simp only [threeSATPaletteEdges, List.mem_cons, List.not_mem_nil, or_false] at hep
    rcases hep with rfl | rfl | rfl <;> dsimp only <;> omega
  · have hb := threeSATVarEdges_bounds hev
    have hv := v.isLt
    omega
  · have hb := threeSATClauseEdges_bounds hec
    have hj := j.isLt
    omega

/-- Mathematical reduction from `ThreeSATInst` to `GraphInst` (3-colorability). -/
def threeSATToGraph (Φ : ThreeSATInst) : GraphInst where
  numVerts := 3 + 2 * Φ.numVars + 5 * Φ.clauses.length
  edges := threeSATGraphEdges Φ
  edges_nodup := threeSATGraphEdges_nodup Φ
  edges_wf := threeSATGraphEdges_wf Φ

private theorem fin3_trichotomy {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin 3) : x = a ∨ x = b ∨ x = c := by
  revert a b c x
  decide

private theorem clause5_valid (a b c : Bool) (h : a = true ∨ b = true ∨ c = true) :
    let u1 : Fin 3 := if a then 0 else 1
    let u2 : Fin 3 := if b then 0 else 1
    let u3 : Fin 3 := if c then 0 else 1
    let c5 : Fin 5 → Fin 3 :=
      if a then ![1, 2, 0, 1, 2]
      else if b then ![2, 1, 0, 1, 2]
      else ![0, 2, 1, 2, 1]
    u1 ≠ c5 0 ∧ u2 ≠ c5 1 ∧ c5 0 ≠ c5 1 ∧ c5 0 ≠ c5 2 ∧ c5 1 ≠ c5 2 ∧
    (2 : Fin 3) ≠ c5 2 ∧ c5 2 ≠ c5 3 ∧ u3 ≠ c5 4 ∧ c5 3 ≠ c5 4 ∧
    (0 : Fin 3) ≠ c5 3 ∧ (0 : Fin 3) ≠ c5 4 := by
  revert a b c h
  decide

/-- Exact 3-colorability equivalence for `threeSATToGraph`. -/
theorem threeSATToGraph_iff (Φ : ThreeSATInst) :
    Φ.Satisfiable ↔ (threeSATToGraph Φ).toSimpleGraph.Colorable 3 := by
  rw [GraphInst.colorable_three_iff]
  constructor
  · rintro ⟨val, hval⟩
    let χ : Fin (3 + 2 * Φ.numVars + 5 * Φ.clauses.length) → Fin 3 := fun k =>
      if _hk0 : k.val = 0 then 0
      else if _hk1 : k.val = 1 then 1
      else if _hk2 : k.val = 2 then 2
      else if _hk : k.val < 3 + 2 * Φ.numVars then
        let v : Fin Φ.numVars := ⟨(k.val - 3) / 2, by omega⟩
        if (k.val - 3) % 2 = 0 then (if val v then 0 else 1)
        else (if val v then 1 else 0)
      else
        let off := k.val - (3 + 2 * Φ.numVars)
        let j := off / 5
        let r := off % 5
        if hj : j < Φ.clauses.length then
          let cl := Φ.clauses[j]
          let c5 : Fin 5 → Fin 3 :=
            if evalLit val cl.1 then ![1, 2, 0, 1, 2]
            else if evalLit val cl.2.1 then ![2, 1, 0, 1, 2]
            else ![0, 2, 1, 2, 1]
          c5 ⟨r, by omega⟩
        else 0
    have hχ0 : χ ⟨0, by omega⟩ = 0 := rfl
    have hχ1 : χ ⟨1, by omega⟩ = 1 := rfl
    have hχ2 : χ ⟨2, by omega⟩ = 2 := rfl
    have hχLit : ∀ (l : Fin Φ.numVars × Bool) (hl : threeSATLitVert Φ.numVars l < 3 + 2 * Φ.numVars + 5 * Φ.clauses.length),
        χ ⟨threeSATLitVert Φ.numVars l, hl⟩ = if evalLit val l then 0 else 1 := by
      intro l hl
      have hb := threeSATLitVert_bounds l
      have hne0 : threeSATLitVert Φ.numVars l ≠ 0 := by omega
      have hne1 : threeSATLitVert Φ.numVars l ≠ 1 := by omega
      have hne2 : threeSATLitVert Φ.numVars l ≠ 2 := by omega
      dsimp only [χ]
      rw [dif_neg hne0, dif_neg hne1, dif_neg hne2, dif_pos hb.2]
      rcases l with ⟨v, b⟩
      cases b
      · have hdiv : (threeSATLitVert Φ.numVars (v, false) - 3) / 2 = v.val := by
          dsimp [threeSATLitVert]; simp; omega
        have hmod : (threeSATLitVert Φ.numVars (v, false) - 3) % 2 = 1 := by
          dsimp [threeSATLitVert]; simp; omega
        have hvfin : (⟨(threeSATLitVert Φ.numVars (v, false) - 3) / 2, by omega⟩ : Fin Φ.numVars) = v :=
          Fin.ext hdiv
        rw [if_neg (by omega), hvfin]
        simp only [evalLit, Bool.false_eq_true, ↓reduceIte]
        cases val v <;> rfl
      · have hdiv : (threeSATLitVert Φ.numVars (v, true) - 3) / 2 = v.val := by
          dsimp [threeSATLitVert]; simp
        have hmod : (threeSATLitVert Φ.numVars (v, true) - 3) % 2 = 0 := by
          dsimp [threeSATLitVert]; simp
        have hvfin : (⟨(threeSATLitVert Φ.numVars (v, true) - 3) / 2, by omega⟩ : Fin Φ.numVars) = v :=
          Fin.ext hdiv
        rw [if_pos hmod, hvfin]
        simp only [evalLit, ↓reduceIte]
    have hχP : ∀ (j : Fin Φ.clauses.length) (r : Fin 5)
        (hp : 3 + 2 * Φ.numVars + 5 * j.val + r.val < 3 + 2 * Φ.numVars + 5 * Φ.clauses.length),
        χ ⟨3 + 2 * Φ.numVars + 5 * j.val + r.val, hp⟩ =
          (if evalLit val Φ.clauses[j].1 then ![1, 2, 0, 1, 2]
           else if evalLit val Φ.clauses[j].2.1 then ![2, 1, 0, 1, 2]
           else ![0, 2, 1, 2, 1]) r := by
      intro j r hp
      have hr := r.isLt
      have hne0 : 3 + 2 * Φ.numVars + 5 * j.val + r.val ≠ 0 := by omega
      have hne1 : 3 + 2 * Φ.numVars + 5 * j.val + r.val ≠ 1 := by omega
      have hne2 : 3 + 2 * Φ.numVars + 5 * j.val + r.val ≠ 2 := by omega
      have hnlt : ¬(3 + 2 * Φ.numVars + 5 * j.val + r.val < 3 + 2 * Φ.numVars) := by omega
      have hdiv : (3 + 2 * Φ.numVars + 5 * j.val + r.val - (3 + 2 * Φ.numVars)) / 5 = j.val := by omega
      have hmod : (3 + 2 * Φ.numVars + 5 * j.val + r.val - (3 + 2 * Φ.numVars)) % 5 = r.val := by omega
      dsimp only [χ]
      rw [dif_neg hne0, dif_neg hne1, dif_neg hne2, dif_neg hnlt]
      simp only [hdiv, hmod, j.isLt, ↓reduceDIte, Fin.eta, Fin.getElem_fin]
    refine ⟨χ, fun e he h₁ h₂ => ?_⟩
    dsimp [threeSATToGraph] at he h₁ h₂ ⊢
    simp only [threeSATGraphEdges, List.mem_append, List.mem_flatMap, List.mem_finRange] at he
    rcases he with hep | ⟨v, _, hev⟩ | ⟨j, _, hec⟩
    · simp only [threeSATPaletteEdges, List.mem_cons, List.not_mem_nil, or_false] at hep
      rcases hep with rfl | rfl | rfl
      · rw [hχ0, hχ1]; decide
      · rw [hχ0, hχ2]; decide
      · rw [hχ1, hχ2]; decide
    · have hbT : threeSATLitVert Φ.numVars (v, true) < 3 + 2 * Φ.numVars + 5 * Φ.clauses.length := by
        have := threeSATLitVert_bounds (v, true); omega
      have hbF : threeSATLitVert Φ.numVars (v, false) < 3 + 2 * Φ.numVars + 5 * Φ.clauses.length := by
        have := threeSATLitVert_bounds (v, false); omega
      have hxT : χ ⟨3 + 2 * v.val, by omega⟩ = if val v then 0 else 1 := by
        simpa [threeSATLitVert, evalLit] using hχLit (v, true) hbT
      have hxF : χ ⟨3 + 2 * v.val + 1, by omega⟩ = if val v then 1 else 0 := by
        have h := hχLit (v, false) hbF
        simp only [threeSATLitVert, evalLit, Bool.false_eq_true, ↓reduceIte] at h
        rw [h]
        cases val v <;> rfl
      simp only [threeSATVarEdges, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl
      · rw [hχ2, hxT]; cases val v <;> decide
      · rw [hχ2, hxF]; cases val v <;> decide
      · rw [hxT, hxF]; cases val v <;> decide
    · have hsat := hval Φ.clauses[j] (List.getElem_mem _)
      have hc5 := clause5_valid (evalLit val Φ.clauses[j].1) (evalLit val Φ.clauses[j].2.1)
        (evalLit val Φ.clauses[j].2.2) hsat
      rcases hc5 with ⟨c1, c2, c3, c4, c5e, c6, c7, c8, c9, c10, c11⟩
      have hp0 := hχP j 0 (by omega)
      have hp1 := hχP j 1 (by omega)
      have hp2 := hχP j 2 (by omega)
      have hp3 := hχP j 3 (by omega)
      have hp4 := hχP j 4 (by omega)
      have hu1 := hχLit Φ.clauses[j].1 (by have := threeSATLitVert_bounds Φ.clauses[j].1; omega)
      have hu2 := hχLit Φ.clauses[j].2.1 (by have := threeSATLitVert_bounds Φ.clauses[j].2.1; omega)
      have hu3 := hχLit Φ.clauses[j].2.2 (by have := threeSATLitVert_bounds Φ.clauses[j].2.2; omega)
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl] at hp0 hp1 hp2 hp3 hp4
      simp only [threeSATClauseEdges, List.mem_cons, List.not_mem_nil, or_false] at hec
      rcases hec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hu1, hp0]; exact c1
      · rw [hu2, hp1]; exact c2
      · rw [hp0, hp1]; exact c3
      · rw [hp0, hp2]; exact c4
      · rw [hp1, hp2]; exact c5e
      · rw [hχ2, hp2]; exact c6
      · rw [hp2, hp3]; exact c7
      · rw [hu3, hp4]; exact c8
      · rw [hp3, hp4]; exact c9
      · rw [hχ0, hp3]; exact c10
      · rw [hχ0, hp4]; exact c11
  · rintro ⟨χ, hχ⟩
    have hEdge : ∀ {a b : ℕ}, (a, b) ∈ (threeSATToGraph Φ).edges →
        ∀ (ha : a < (threeSATToGraph Φ).numVerts) (hb : b < (threeSATToGraph Φ).numVerts),
          χ ⟨a, ha⟩ ≠ χ ⟨b, hb⟩ :=
      fun {a b} he ha hb => hχ (a, b) he ha hb
    let cT := χ ⟨0, by dsimp [threeSATToGraph]; omega⟩
    let cF := χ ⟨1, by dsimp [threeSATToGraph]; omega⟩
    let cB := χ ⟨2, by dsimp [threeSATToGraph]; omega⟩
    have hTF : cT ≠ cF := hEdge (by simp [threeSATToGraph, threeSATGraphEdges, threeSATPaletteEdges]) _ _
    have hTB : cT ≠ cB := hEdge (by simp [threeSATToGraph, threeSATGraphEdges, threeSATPaletteEdges]) _ _
    have hFB : cF ≠ cB := hEdge (by simp [threeSATToGraph, threeSATGraphEdges, threeSATPaletteEdges]) _ _
    let val : Fin Φ.numVars → Bool := fun v =>
      decide (χ ⟨3 + 2 * v.val, by dsimp [threeSATToGraph]; omega⟩ = cT)
    have hLitColor : ∀ l : Fin Φ.numVars × Bool,
        ∀ hl : threeSATLitVert Φ.numVars l < (threeSATToGraph Φ).numVerts,
        χ ⟨threeSATLitVert Φ.numVars l, hl⟩ = if evalLit val l then cT else cF := by
      rintro ⟨v, b⟩ hl
      have hv2T : cB ≠ χ ⟨3 + 2 * v.val, by dsimp [threeSATToGraph]; omega⟩ :=
        hEdge (by
          simp only [threeSATToGraph, threeSATGraphEdges, List.mem_append, List.mem_flatMap,
            List.mem_finRange]
          exact Or.inr (Or.inl ⟨v, trivial, by simp [threeSATVarEdges]⟩)) _ _
      have hv2F : cB ≠ χ ⟨3 + 2 * v.val + 1, by dsimp [threeSATToGraph]; omega⟩ :=
        hEdge (by
          simp only [threeSATToGraph, threeSATGraphEdges, List.mem_append, List.mem_flatMap,
            List.mem_finRange]
          exact Or.inr (Or.inl ⟨v, trivial, by simp [threeSATVarEdges]⟩)) _ _
      have hvTF : χ ⟨3 + 2 * v.val, by dsimp [threeSATToGraph]; omega⟩ ≠
          χ ⟨3 + 2 * v.val + 1, by dsimp [threeSATToGraph]; omega⟩ :=
        hEdge (by
          simp only [threeSATToGraph, threeSATGraphEdges, List.mem_append, List.mem_flatMap,
            List.mem_finRange]
          exact Or.inr (Or.inl ⟨v, trivial, by simp [threeSATVarEdges]⟩)) _ _
      have hcT_tri := fin3_trichotomy hTF hTB hFB (χ ⟨3 + 2 * v.val, by dsimp [threeSATToGraph]; omega⟩)
      have hcF_tri := fin3_trichotomy hTF hTB hFB (χ ⟨3 + 2 * v.val + 1, by dsimp [threeSATToGraph]; omega⟩)
      cases b
      · have hlit : (⟨threeSATLitVert Φ.numVars (v, false), hl⟩ : Fin (threeSATToGraph Φ).numVerts) =
            ⟨3 + 2 * v.val + 1, by dsimp [threeSATToGraph]; omega⟩ :=
          Fin.ext (by simp [threeSATLitVert])
        rw [hlit]
        dsimp only [evalLit, val]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hct : χ ⟨3 + 2 * v.val, by dsimp [threeSATToGraph]; omega⟩ = cT
        · simp only [hct, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rcases hcF_tri with h | h | h
          · exact absurd (hct.trans h.symm) hvTF
          · exact h
          · exact absurd h.symm hv2F
        · have hcf : χ ⟨3 + 2 * v.val, by dsimp [threeSATToGraph]; omega⟩ = cF := by
            rcases hcT_tri with h | h | h
            · exact absurd h hct
            · exact h
            · exact absurd h.symm hv2T
          simp only [hct, decide_false, Bool.not_false, ↓reduceIte]
          rcases hcF_tri with h | h | h
          · exact h
          · exact absurd (hcf.trans h.symm) hvTF
          · exact absurd h.symm hv2F
      · have hlit : (⟨threeSATLitVert Φ.numVars (v, true), hl⟩ : Fin (threeSATToGraph Φ).numVerts) =
            ⟨3 + 2 * v.val, by dsimp [threeSATToGraph]; omega⟩ :=
          Fin.ext (by simp [threeSATLitVert])
        rw [hlit]
        dsimp only [evalLit, val]
        simp only [↓reduceIte]
        by_cases hct : χ ⟨3 + 2 * v.val, by dsimp [threeSATToGraph]; omega⟩ = cT
        · simp only [hct, decide_true, ↓reduceIte]
        · simp only [hct, decide_false, Bool.false_eq_true, ↓reduceIte]
          rcases hcT_tri with h | h | h
          · exact absurd h hct
          · exact h
          · exact absurd h.symm hv2T
    refine ⟨val, fun cl hcl => ?_⟩
    rcases List.mem_iff_getElem.mp hcl with ⟨j, hj, rfl⟩
    let jFin : Fin Φ.clauses.length := ⟨j, hj⟩
    have hcMem : ∀ e ∈ threeSATClauseEdges Φ.numVars jFin.val Φ.clauses[jFin],
        e ∈ (threeSATToGraph Φ).edges := fun e he => by
      simp only [threeSATToGraph, threeSATGraphEdges, List.mem_append, List.mem_flatMap,
        List.mem_finRange]
      exact Or.inr (Or.inr ⟨jFin, trivial, he⟩)
    let p0 := 3 + 2 * Φ.numVars + 5 * jFin.val
    let p1 := p0 + 1
    let p2 := p0 + 2
    let p3 := p0 + 3
    let p4 := p0 + 4
    let u1 := threeSATLitVert Φ.numVars Φ.clauses[jFin].1
    let u2 := threeSATLitVert Φ.numVars Φ.clauses[jFin].2.1
    let u3 := threeSATLitVert Φ.numVars Φ.clauses[jFin].2.2
    have hu1_lt : u1 < (threeSATToGraph Φ).numVerts := by
      have := threeSATLitVert_bounds Φ.clauses[jFin].1; dsimp [threeSATToGraph]; omega
    have hu2_lt : u2 < (threeSATToGraph Φ).numVerts := by
      have := threeSATLitVert_bounds Φ.clauses[jFin].2.1; dsimp [threeSATToGraph]; omega
    have hu3_lt : u3 < (threeSATToGraph Φ).numVerts := by
      have := threeSATLitVert_bounds Φ.clauses[jFin].2.2; dsimp [threeSATToGraph]; omega
    have hp0_lt : p0 < (threeSATToGraph Φ).numVerts := by dsimp [threeSATToGraph]; omega
    have hp1_lt : p1 < (threeSATToGraph Φ).numVerts := by dsimp [threeSATToGraph]; omega
    have hp2_lt : p2 < (threeSATToGraph Φ).numVerts := by dsimp [threeSATToGraph]; omega
    have hp3_lt : p3 < (threeSATToGraph Φ).numVerts := by dsimp [threeSATToGraph]; omega
    have hp4_lt : p4 < (threeSATToGraph Φ).numVerts := by dsimp [threeSATToGraph]; omega
    have e_u1p0 : χ ⟨u1, hu1_lt⟩ ≠ χ ⟨p0, hp0_lt⟩ :=
      hEdge (hcMem _ (by simp [threeSATClauseEdges, p0, u1])) _ _
    have e_u2p1 : χ ⟨u2, hu2_lt⟩ ≠ χ ⟨p1, hp1_lt⟩ :=
      hEdge (hcMem _ (by simp [threeSATClauseEdges, p0, p1, u2])) _ _
    have e_p0p1 : χ ⟨p0, hp0_lt⟩ ≠ χ ⟨p1, hp1_lt⟩ :=
      hEdge (hcMem _ (by simp [threeSATClauseEdges, p0, p1])) _ _
    have e_p0p2 : χ ⟨p0, hp0_lt⟩ ≠ χ ⟨p2, hp2_lt⟩ :=
      hEdge (hcMem _ (by simp [threeSATClauseEdges, p0, p2])) _ _
    have e_p1p2 : χ ⟨p1, hp1_lt⟩ ≠ χ ⟨p2, hp2_lt⟩ :=
      hEdge (hcMem _ (by simp [threeSATClauseEdges, p0, p1, p2])) _ _
    have e_2p2 : cB ≠ χ ⟨p2, hp2_lt⟩ :=
      hEdge (hcMem _ (by simp [threeSATClauseEdges, p0, p2])) _ _
    have e_p2p3 : χ ⟨p2, hp2_lt⟩ ≠ χ ⟨p3, hp3_lt⟩ :=
      hEdge (hcMem _ (by simp [threeSATClauseEdges, p0, p2, p3])) _ _
    have e_u3p4 : χ ⟨u3, hu3_lt⟩ ≠ χ ⟨p4, hp4_lt⟩ :=
      hEdge (hcMem _ (by simp [threeSATClauseEdges, p0, p4, u3])) _ _
    have e_p3p4 : χ ⟨p3, hp3_lt⟩ ≠ χ ⟨p4, hp4_lt⟩ :=
      hEdge (hcMem _ (by simp [threeSATClauseEdges, p0, p3, p4])) _ _
    have e_0p3 : cT ≠ χ ⟨p3, hp3_lt⟩ :=
      hEdge (hcMem _ (by simp [threeSATClauseEdges, p0, p3])) _ _
    have e_0p4 : cT ≠ χ ⟨p4, hp4_lt⟩ :=
      hEdge (hcMem _ (by simp [threeSATClauseEdges, p0, p4])) _ _
    by_contra hnone
    simp only [not_or, Bool.not_eq_true] at hnone
    rcases hnone with ⟨h1, h2, h3⟩
    have cu1 : χ ⟨u1, hu1_lt⟩ = cF := by
      have hc := hLitColor Φ.clauses[jFin].1 hu1_lt
      change χ ⟨u1, hu1_lt⟩ = if evalLit val Φ.clauses[jFin].1 then cT else cF at hc
      have hev : evalLit val Φ.clauses[jFin].1 = false := h1
      rw [Fin.getElem_fin] at hev
      simpa [hev] using hc
    have cu2 : χ ⟨u2, hu2_lt⟩ = cF := by
      have hc := hLitColor Φ.clauses[jFin].2.1 hu2_lt
      change χ ⟨u2, hu2_lt⟩ = if evalLit val Φ.clauses[jFin].2.1 then cT else cF at hc
      have hev : evalLit val Φ.clauses[jFin].2.1 = false := h2
      rw [Fin.getElem_fin] at hev
      simpa [hev] using hc
    have cu3 : χ ⟨u3, hu3_lt⟩ = cF := by
      have hc := hLitColor Φ.clauses[jFin].2.2 hu3_lt
      change χ ⟨u3, hu3_lt⟩ = if evalLit val Φ.clauses[jFin].2.2 then cT else cF at hc
      have hev : evalLit val Φ.clauses[jFin].2.2 = false := h3
      rw [Fin.getElem_fin] at hev
      simpa [hev] using hc
    have hp0_tri := fin3_trichotomy hTF hTB hFB (χ ⟨p0, hp0_lt⟩)
    have hp1_tri := fin3_trichotomy hTF hTB hFB (χ ⟨p1, hp1_lt⟩)
    have hp2_tri := fin3_trichotomy hTF hTB hFB (χ ⟨p2, hp2_lt⟩)
    have hp3_tri := fin3_trichotomy hTF hTB hFB (χ ⟨p3, hp3_lt⟩)
    have hp4_tri := fin3_trichotomy hTF hTB hFB (χ ⟨p4, hp4_lt⟩)
    have cp2 : χ ⟨p2, hp2_lt⟩ = cF := by
      rcases hp2_tri with hp2T | hp2F | hp2B
      · rcases hp0_tri with hp0T | hp0F | hp0B
        · exact absurd (hp0T.trans hp2T.symm) e_p0p2
        · exact absurd (cu1.trans hp0F.symm) e_u1p0
        · rcases hp1_tri with hp1T | hp1F | hp1B
          · exact absurd (hp1T.trans hp2T.symm) e_p1p2
          · exact absurd (cu2.trans hp1F.symm) e_u2p1
          · exact absurd (hp0B.trans hp1B.symm) e_p0p1
      · exact hp2F
      · exact absurd hp2B.symm e_2p2
    have cp3 : χ ⟨p3, hp3_lt⟩ = cB := by
      rcases hp3_tri with h | h | h
      · exact absurd h.symm e_0p3
      · exact absurd (cp2.trans h.symm) e_p2p3
      · exact h
    have cp4 : χ ⟨p4, hp4_lt⟩ = cB := by
      rcases hp4_tri with h | h | h
      · exact absurd h.symm e_0p4
      · exact absurd (cu3.trans h.symm) e_u3p4
      · exact h
    exact e_p3p4 (cp3.trans cp4.symm)

private noncomputable def threeSATPaletteEdgesBits : List Bool :=
  encodeList (threeSATPaletteEdges.map fun e => encodePair (natToBits e.1) (natToBits e.2))

private noncomputable def threeSATVarEdgesBits (vBits : List Bool) : List Bool :=
  let xT := natAdd (natToBits 3) (natMul (natToBits 2) vBits)
  let xF := natAdd xT [true]
  listCons (encodePair (natToBits 2) xT)
    (listCons (encodePair (natToBits 2) xF)
      (listCons (encodePair xT xF) listNil))

private theorem isPolyTimeFn_threeSATVarEdgesBits :
    IsPolyTimeFn threeSATVarEdgesBits := by
  have hv := IsPolyTimeFn.id
  have hxT := (IsPolyTimeFn.const (natToBits 3)).natAdd
    ((IsPolyTimeFn.const (natToBits 2)).natMul hv)
  have hxF := hxT.natAdd (IsPolyTimeFn.const [true])
  have he1 := (IsPolyTimeFn.const (natToBits 2)).pair hxT
  have he2 := (IsPolyTimeFn.const (natToBits 2)).pair hxF
  have he3 := hxT.pair hxF
  exact he1.listCons (he2.listCons (he3.listCons isPolyTimeFn_listNil))

private noncomputable def threeSATLitVertBits (litBits : List Bool) : List Bool :=
  let v := pairFst litBits
  let b := (pairSnd litBits).headD false
  natAdd (natToBits 3) (natAdd (natMul (natToBits 2) v) (if b then [] else [true]))

private theorem IsPolyTimeFn.threeSATLitVertBits {f : List Bool → List Bool} (hf : IsPolyTimeFn f) :
    IsPolyTimeFn (fun x => threeSATLitVertBits (f x)) := by
  have hv := hf.comp IsPolyTimeFn.fst
  have hb := (hf.comp IsPolyTimeFn.snd).headD false
  have hbit := IsPolyTimeFn.ite hb (IsPolyTimeFn.const []) (IsPolyTimeFn.const [true])
  exact (IsPolyTimeFn.const (natToBits 3)).natAdd
    (((IsPolyTimeFn.const (natToBits 2)).natMul hv).natAdd hbit)

private noncomputable def threeSATClauseEdgesBits (q : List Bool) : List Bool :=
  let env := pairFst q
  let base := pairFst env
  let clsBits := pairSnd env
  let jBits := pairSnd q
  let cl := listGetNat clsBits jBits
  let u1 := threeSATLitVertBits (pairFst cl)
  let u2 := threeSATLitVertBits (pairFst (pairSnd cl))
  let u3 := threeSATLitVertBits (pairSnd (pairSnd cl))
  let p0 := natAdd base (natMul (natToBits 5) jBits)
  let p1 := natAdd p0 (natToBits 1)
  let p2 := natAdd p0 (natToBits 2)
  let p3 := natAdd p0 (natToBits 3)
  let p4 := natAdd p0 (natToBits 4)
  listCons (encodePair u1 p0)
    (listCons (encodePair u2 p1)
      (listCons (encodePair p0 p1)
        (listCons (encodePair p0 p2)
          (listCons (encodePair p1 p2)
            (listCons (encodePair (natToBits 2) p2)
              (listCons (encodePair p2 p3)
                (listCons (encodePair u3 p4)
                  (listCons (encodePair p3 p4)
                    (listCons (encodePair (natToBits 0) p3)
                      (listCons (encodePair (natToBits 0) p4) listNil))))))))))

private theorem isPolyTimeFn_threeSATClauseEdgesBits :
    IsPolyTimeFn threeSATClauseEdgesBits := by
  have henv := IsPolyTimeFn.fst
  have hbase := henv.comp IsPolyTimeFn.fst
  have hcls := henv.comp IsPolyTimeFn.snd
  have hj := IsPolyTimeFn.snd
  have hcl := hcls.listGetNat hj
  have hu1 := (hcl.comp IsPolyTimeFn.fst).threeSATLitVertBits
  have hu2 := ((hcl.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.fst).threeSATLitVertBits
  have hu3 := ((hcl.comp IsPolyTimeFn.snd).comp IsPolyTimeFn.snd).threeSATLitVertBits
  have hp0 := hbase.natAdd ((IsPolyTimeFn.const (natToBits 5)).natMul hj)
  have hp1 := hp0.natAdd (IsPolyTimeFn.const (natToBits 1))
  have hp2 := hp0.natAdd (IsPolyTimeFn.const (natToBits 2))
  have hp3 := hp0.natAdd (IsPolyTimeFn.const (natToBits 3))
  have hp4 := hp0.natAdd (IsPolyTimeFn.const (natToBits 4))
  have he1 := hu1.pair hp0
  have he2 := hu2.pair hp1
  have he3 := hp0.pair hp1
  have he4 := hp0.pair hp2
  have he5 := hp1.pair hp2
  have he6 := (IsPolyTimeFn.const (natToBits 2)).pair hp2
  have he7 := hp2.pair hp3
  have he8 := hu3.pair hp4
  have he9 := hp3.pair hp4
  have he10 := (IsPolyTimeFn.const (natToBits 0)).pair hp3
  have he11 := (IsPolyTimeFn.const (natToBits 0)).pair hp4
  exact he1.listCons (he2.listCons (he3.listCons (he4.listCons (he5.listCons
    (he6.listCons (he7.listCons (he8.listCons (he9.listCons
      (he10.listCons (he11.listCons isPolyTimeFn_listNil))))))))))

/-- Polynomial-time `FinTM2` reduction map from `ThreeSATLanguage` to `Graph3ColorableLanguage`. -/
noncomputable def threeSATToGraphMap (x : List Bool) : List Bool :=
  if isValidThreeSAT x then
    let uVars := pairFst x
    let clsBits := pairSnd x
    let uM := natToUnaryBounded (encodePair clsBits (listLength clsBits))
    let uVerts := [true, true, true] ++ uVars ++ uVars ++ uM ++ uM ++ uM ++ uM ++ uM
    let nBits := unaryToNat uVars
    let base := natAdd (natToBits 3) (natMul (natToBits 2) nBits)
    let palEdges := threeSATPaletteEdgesBits
    let varEdges := listFlatMap threeSATVarEdgesBits (natRangeUnary uVars)
    let clsEdges := listFlatMapWithEnv threeSATClauseEdgesBits
      (encodePair (encodePair base clsBits) (natRangeUnary uM))
    encodePair uVerts (listAppend palEdges (listAppend varEdges clsEdges))
  else []

theorem isPolyTimeFn_threeSATToGraphMap : IsPolyTimeFn threeSATToGraphMap := by
  have hvalid : IsPolyTimeFn (fun x => [isValidThreeSAT x]) := isPolyTimeFn_isValidNAE3SAT
  have huVars := IsPolyTimeFn.fst
  have hcls := IsPolyTimeFn.snd
  have huM := hcls.natToUnaryBounded hcls.listLength
  have huVerts := (((((((IsPolyTimeFn.const [true, true, true]).append huVars).append huVars).append
    huM).append huM).append huM).append huM).append huM
  have hnBits := huVars.unaryToNat
  have hbase := (IsPolyTimeFn.const (natToBits 3)).natAdd
    ((IsPolyTimeFn.const (natToBits 2)).natMul hnBits)
  have hpal := IsPolyTimeFn.const threeSATPaletteEdgesBits
  have hvar := huVars.natRangeUnary.comp (IsPolyTimeFn.listFlatMap isPolyTimeFn_threeSATVarEdgesBits)
  have hclsEdges := ((hbase.pair hcls).pair huM.natRangeUnary).comp
    (IsPolyTimeFn.listFlatMapWithEnv isPolyTimeFn_threeSATClauseEdgesBits)
  exact IsPolyTimeFn.ite hvalid (huVerts.pair (hpal.listAppend (hvar.listAppend hclsEdges)))
    (IsPolyTimeFn.const [])

private theorem threeSATLitVertBits_eq {n : ℕ} (l : Fin n × Bool) :
    threeSATLitVertBits (encodeNAELitBits l.1.val l.2) = natToBits (threeSATLitVert n l) := by
  dsimp [threeSATLitVertBits, encodeNAELitBits, threeSATLitVert]
  simp only [pairFst_encodePair, pairSnd_encodePair, List.headD_cons]
  cases l.2
  · simp only [Bool.false_eq_true, ↓reduceIte, bitsToNat_natToBits]
    have h1 : bitsToNat [true] = 1 := rfl
    rw [h1]
    congr 1
  · simp only [↓reduceIte, bitsToNat_natToBits]
    have h0 : bitsToNat [] = 0 := rfl
    rw [h0]
    congr 1

private theorem encodeGraph_injective : Function.Injective encodeGraph := by
  intro G₁ G₂ h
  have hp := encodePair_injective h
  have hn : G₁.numVerts = G₂.numVerts := by
    have := congrArg List.length hp.1
    simpa using this
  rcases G₁ with ⟨n₁, E₁, nd₁, wf₁⟩
  rcases G₂ with ⟨n₂, E₂, nd₂, wf₂⟩
  dsimp at hn
  subst hn
  have hE := encodeList_injective hp.2
  have hmap : E₁ = E₂ := by
    refine List.map_injective_iff.mpr (fun a b hab => ?_) hE
    have hp2 := encodePair_injective hab
    have h1 := congrArg bitsToNat hp2.1
    have h2 := congrArg bitsToNat hp2.2
    simp only [bitsToNat_natToBits] at h1 h2
    ext <;> assumption
  subst hmap
  rfl

theorem threeSATToGraphMap_encodeThreeSAT (Φ : ThreeSATInst) :
    threeSATToGraphMap (encodeThreeSAT Φ) = encodeGraph (threeSATToGraph Φ) := by
  dsimp [threeSATToGraphMap]
  rw [(isValidThreeSAT_iff (encodeThreeSAT Φ)).mpr ⟨Φ, rfl⟩]
  simp only [↓reduceIte, encodeThreeSAT, encodeNAE3SAT, pairFst_encodePair, pairSnd_encodePair,
    listLength_encodeList, List.length_map, natToUnaryBounded_encodePair, bitsToNat_natToBits,
    unaryToNat_replicate]
  let L := Φ.clauses.map fun cl =>
    encodeNAEClauseBits ((cl.1.1.val, cl.1.2), (cl.2.1.1.val, cl.2.1.2), (cl.2.2.1.val, cl.2.2.2))
  have hM_le : Φ.clauses.length ≤ (encodeList L).length := by
    simpa [L] using encodeList_length_ge_len L
  rw [min_eq_right hM_le, natRangeUnary_replicate, natRangeUnary_replicate]
  have huVerts : true :: true :: true ::
      (List.replicate Φ.numVars true ++ List.replicate Φ.numVars true ++
        List.replicate Φ.clauses.length true ++ List.replicate Φ.clauses.length true ++
        List.replicate Φ.clauses.length true ++ List.replicate Φ.clauses.length true ++
        List.replicate Φ.clauses.length true) =
      List.replicate (3 + 2 * Φ.numVars + 5 * Φ.clauses.length) true := by
    rw [show true :: true :: true ::
        (List.replicate Φ.numVars true ++ List.replicate Φ.numVars true ++
          List.replicate Φ.clauses.length true ++ List.replicate Φ.clauses.length true ++
          List.replicate Φ.clauses.length true ++ List.replicate Φ.clauses.length true ++
          List.replicate Φ.clauses.length true) =
        List.replicate 3 true ++ List.replicate Φ.numVars true ++ List.replicate Φ.numVars true ++
          List.replicate Φ.clauses.length true ++ List.replicate Φ.clauses.length true ++
          List.replicate Φ.clauses.length true ++ List.replicate Φ.clauses.length true ++
          List.replicate Φ.clauses.length true from by simp [List.replicate_succ]]
    simp only [← List.replicate_add]
    congr 1; ring
  have hvar : listFlatMap threeSATVarEdgesBits (encodeList ((List.range Φ.numVars).map natToBits)) =
      encodeList (((List.finRange Φ.numVars).flatMap fun v => threeSATVarEdges v.val).map
        fun e => encodePair (natToBits e.1) (natToBits e.2)) := by
    let fVar : List Bool → List (List Bool) := fun vBits =>
      let xT := natAdd (natToBits 3) (natMul (natToBits 2) vBits)
      let xF := natAdd xT [true]
      [encodePair (natToBits 2) xT, encodePair (natToBits 2) xF, encodePair xT xF]
    have hfn : threeSATVarEdgesBits = fun v => encodeList (fVar v) := by
      funext v; exact listCons_three_eq _ _ _
    rw [hfn, listFlatMap_encodeList, List.flatMap_map, List.map_flatMap]
    congr 1
    symm
    refine finRange_flatMap_eq_range_flatMap Φ.numVars _ _ (fun v => ?_)
    dsimp only [fVar, threeSATVarEdges]
    simp only [natAdd_bits, natMul_bits, bitsToNat_natToBits, List.map_cons, List.map_nil]
    have h1 : bitsToNat [true] = 1 := rfl
    rw [h1]
  have hcls : listFlatMapWithEnv threeSATClauseEdgesBits
      (encodePair (encodePair (natToBits (3 + 2 * Φ.numVars))
        (encodeList L)) (encodeList ((List.range Φ.clauses.length).map natToBits))) =
      encodeList (((List.finRange Φ.clauses.length).flatMap
        (fun j => threeSATClauseEdges Φ.numVars j.val Φ.clauses[j])).map
        fun e => encodePair (natToBits e.1) (natToBits e.2)) := by
    let fCls : List Bool → List (List Bool) := fun q =>
      let env := pairFst q
      let base := pairFst env
      let clsBits := pairSnd env
      let jBits := pairSnd q
      let cl := listGetNat clsBits jBits
      let u1 := threeSATLitVertBits (pairFst cl)
      let u2 := threeSATLitVertBits (pairFst (pairSnd cl))
      let u3 := threeSATLitVertBits (pairSnd (pairSnd cl))
      let p0 := natAdd base (natMul (natToBits 5) jBits)
      let p1 := natAdd p0 (natToBits 1)
      let p2 := natAdd p0 (natToBits 2)
      let p3 := natAdd p0 (natToBits 3)
      let p4 := natAdd p0 (natToBits 4)
      [encodePair u1 p0, encodePair u2 p1, encodePair p0 p1, encodePair p0 p2, encodePair p1 p2,
       encodePair (natToBits 2) p2, encodePair p2 p3, encodePair u3 p4, encodePair p3 p4,
       encodePair (natToBits 0) p3, encodePair (natToBits 0) p4]
    have hfn : threeSATClauseEdgesBits = fun q => encodeList (fCls q) := by
      funext q; exact listCons_eleven_eq _ _ _ _ _ _ _ _ _ _ _
    rw [hfn, listFlatMapWithEnv_encodeList, List.flatMap_map, List.map_flatMap]
    congr 1
    symm
    refine finRange_flatMap_eq_range_flatMap Φ.clauses.length _ _ (fun j => ?_)
    dsimp only [fCls]
    simp only [pairFst_encodePair, pairSnd_encodePair]
    rw [show listGetNat (encodeList L) (natToBits j.val) = L[j.val]'(by simp [L]) from
      listGetNat_encodeList L (by simp [L])]
    simp only [L, List.getElem_map, encodeNAEClauseBits, pairFst_encodePair, pairSnd_encodePair,
      threeSATLitVertBits_eq, natAdd_bits, natMul_bits, bitsToNat_natToBits,
      threeSATClauseEdges, List.map_cons, List.map_nil]
    rfl
  rw [huVerts, hvar, hcls]
  unfold encodeGraph threeSATToGraph threeSATGraphEdges threeSATPaletteEdgesBits
  rw [listAppend_encodeList, listAppend_encodeList]
  simp only [List.map_append]

/-- Genuine `Turing.FinTM2` polynomial-time many-one reduction
`ThreeSATLanguage ≤ₚ Graph3ColorableLanguage`. -/
theorem threeSAT_to_graph3Colorable :
    PolyManyOneReducible ThreeSATLanguage Graph3ColorableLanguage := by
  refine ⟨threeSATToGraphMap, isPolyTimeFn_threeSATToGraphMap, fun x => ?_⟩
  constructor
  · rintro ⟨Φ, rfl, hsat⟩
    rw [threeSATToGraphMap_encodeThreeSAT]
    exact ⟨threeSATToGraph Φ, rfl, (threeSATToGraph_iff Φ).mp hsat⟩
  · intro hx
    by_cases hv : isValidThreeSAT x = true
    · rcases (isValidThreeSAT_iff x).mp hv with ⟨Φ, rfl⟩
      rw [threeSATToGraphMap_encodeThreeSAT] at hx
      rcases hx with ⟨G, hG, hcol⟩
      have heq := encodeGraph_injective hG
      subst heq
      exact ⟨Φ, rfl, (threeSATToGraph_iff Φ).mpr hcol⟩
    · have hvf : isValidThreeSAT x = false := Bool.eq_false_iff.mpr hv
      have hnil : threeSATToGraphMap x = [] := by simp [threeSATToGraphMap, hvf]
      rw [hnil] at hx
      rcases hx with ⟨G, hG, _⟩
      have hlen := congrArg List.length hG
      simp only [List.length_nil, encodeGraph, encodePair_length] at hlen
      omega

end ThreeSATToGraph3Colorable

section UnconditionalSourceHardness

/-- Unconditional NP-hardness of the exact encoded `NAE3SATLanguage` under `Turing.FinTM2`
polynomial-time many-one reductions (`∀ L', InNP L' → PolyManyOneReducible L' NAE3SATLanguage`). -/
theorem nae3sat_npHard : NPHard NAE3SATLanguage :=
  threeSAT_npHard.of_polyManyOneReducible threeSAT_to_nae3sat

/-- Unconditional NP-completeness of the exact encoded `NAE3SATLanguage`. -/
theorem nae3sat_npComplete : NPComplete NAE3SATLanguage :=
  ⟨nae3sat_inNP, nae3sat_npHard⟩

/-- Unconditional NP-hardness of the exact encoded `Graph3ColorableLanguage` under `Turing.FinTM2`
polynomial-time many-one reductions (`∀ L', InNP L' → PolyManyOneReducible L' Graph3ColorableLanguage`). -/
theorem graph3Colorable_npHard : NPHard Graph3ColorableLanguage :=
  threeSAT_npHard.of_polyManyOneReducible threeSAT_to_graph3Colorable

/-- Unconditional NP-completeness of the exact encoded `Graph3ColorableLanguage`. -/
theorem graph3Colorable_npComplete : NPComplete Graph3ColorableLanguage :=
  ⟨graph3Colorable_inNP, graph3Colorable_npHard⟩

end UnconditionalSourceHardness

end ComplexityFMCInclusion
