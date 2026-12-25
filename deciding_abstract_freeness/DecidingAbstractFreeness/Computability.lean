module

public import DecidingAbstractFreeness.Defs
public import Mathlib.Computability.TuringMachine.ToPartrec
public import Mathlib.Tactic.FieldSimp
import all Mathlib.Basic.Denumerable
import all Mathlib.Data.Rat.Denumerable

@[expose] public section

set_option autoImplicit false

namespace DecidingAbstractFreeness

open Encodable Denumerable

/-! ### 1. Effective Field Instances & Helpers -/

section EffectiveFieldInstances

theorem computable_of_fintype {α β : Type*} [Fintype α] [DecidableEq α]
    [Primcodable α] [Primcodable β] (f : α → β) : Computable f :=
  (Primrec.dom_finite f).to_comp

instance instEffectiveFieldFintype (F : Type) [Field F] [Fintype F] [DecidableEq F]
    [Primcodable F] : EffectiveField F where
  computable_add := computable_of_fintype (fun p : F × F => p.1 + p.2)
  computable_neg := computable_of_fintype (Neg.neg : F → F)
  computable_mul := computable_of_fintype (fun p : F × F => p.1 * p.2)
  computable_inv := computable_of_fintype (Inv.inv : F → F)

section IntPrimrec

private lemma primrec_intEquivNatSumNat : Primrec (fun z : ℤ => Equiv.intEquivNatSumNat z) := by
  rw [← Primrec.encode_iff]
  refine Primrec.encode.of_eq fun z => ?_
  have h : encode z = Equiv.intEquivNat z := rfl
  rw [h, Equiv.intEquivNat, Equiv.trans_apply]
  cases Equiv.intEquivNatSumNat z <;> rfl

private lemma primrec_intEquivNatSumNat_symm :
    Primrec (fun s : ℕ ⊕ ℕ => Equiv.intEquivNatSumNat.symm s) := by
  rw [← Primrec.encode_iff]
  refine Primrec.encode.of_eq fun s => ?_
  have h1 : encode (Equiv.intEquivNatSumNat.symm s) =
      Equiv.intEquivNat (Equiv.intEquivNatSumNat.symm s) := rfl
  rw [h1, Equiv.intEquivNat, Equiv.trans_apply, Equiv.apply_symm_apply]
  cases s <;> rfl

private lemma primrec_intOfNat : Primrec (Int.ofNat : ℕ → ℤ) :=
  (primrec_intEquivNatSumNat_symm.comp Primrec.sumInl).of_eq fun _ => rfl

private lemma primrec_intNegSucc : Primrec Int.negSucc :=
  (primrec_intEquivNatSumNat_symm.comp Primrec.sumInr).of_eq fun _ => rfl

private def subNatNatPrim (a b : ℕ) : ℤ :=
  if b ≤ a then Int.ofNat (a - b) else Int.negSucc (b - a - 1)

private lemma subNatNatPrim_eq (a b : ℕ) : subNatNatPrim a b = (a : ℤ) - (b : ℤ) := by
  dsimp [subNatNatPrim]
  split_ifs with h
  · omega
  · have : Int.negSucc (b - a - 1) = -((b - a : ℕ) : ℤ) := by
      rw [Int.negSucc_eq]
      omega
    omega

private lemma primrec₂_subNatNatPrim : Primrec₂ subNatNatPrim :=
  Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (primrec_intOfNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (primrec_intNegSucc.comp
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))

private lemma intEquivNatSumNat_ofNat (n : ℕ) :
    Equiv.intEquivNatSumNat (Int.ofNat n) = Sum.inl n := rfl

private lemma intEquivNatSumNat_negSucc (n : ℕ) :
    Equiv.intEquivNatSumNat (Int.negSucc n) = Sum.inr n := rfl

private lemma primrec_intNeg : Primrec (Neg.neg : ℤ → ℤ) := by
  have h : (Neg.neg : ℤ → ℤ) = fun z =>
      Sum.casesOn (Equiv.intEquivNatSumNat z)
        (fun a => subNatNatPrim 0 a)
        (fun a => Int.ofNat (a + 1)) := by
    funext z
    cases z with
    | ofNat n =>
      rw [intEquivNatSumNat_ofNat]
      dsimp only
      rw [subNatNatPrim_eq]
      change -(n : ℤ) = 0 - (n : ℤ)
      omega
    | negSucc n =>
      rw [intEquivNatSumNat_negSucc]
      dsimp only
      change -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ)
      rw [Int.negSucc_eq]
      omega
  rw [h]
  exact Primrec.sumCasesOn primrec_intEquivNatSumNat
    (primrec₂_subNatNatPrim.comp (Primrec.const 0) Primrec.snd).to₂
    (primrec_intOfNat.comp (Primrec.succ.comp Primrec.snd)).to₂

private lemma primrec_intNatAbs : Primrec Int.natAbs := by
  have h : Int.natAbs = fun z =>
      Sum.casesOn (Equiv.intEquivNatSumNat z) id Nat.succ := by
    funext z
    cases z with
    | ofNat n => rw [intEquivNatSumNat_ofNat]; rfl
    | negSucc n => rw [intEquivNatSumNat_negSucc]; rfl
  rw [h]
  exact Primrec.sumCasesOn primrec_intEquivNatSumNat Primrec.snd.to₂ (Primrec.succ.comp Primrec.snd).to₂

private lemma primrecPred_intNonneg : PrimrecPred (fun z : ℤ => 0 ≤ z) := by
  refine Primrec.primrecPred ?_
  have hb : (fun z : ℤ => decide (0 ≤ z)) = fun z =>
      Sum.casesOn (Equiv.intEquivNatSumNat z) (fun _ => true) (fun _ => false) := by
    funext z
    cases z with
    | ofNat n =>
      rw [intEquivNatSumNat_ofNat]
      simp
    | negSucc n =>
      rw [intEquivNatSumNat_negSucc]
      have hneg : ¬ (0 ≤ Int.negSucc n) := by rw [Int.negSucc_eq]; omega
      simp [hneg]
  rw [hb]
  exact Primrec.sumCasesOn primrec_intEquivNatSumNat
    (Primrec.const true).to₂ (Primrec.const false).to₂

private lemma primrec₂_intAdd : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h : (fun p : ℤ × ℤ => p.1 + p.2) = fun p =>
      Sum.casesOn (Equiv.intEquivNatSumNat p.1)
        (fun a => Sum.casesOn (Equiv.intEquivNatSumNat p.2)
          (fun b => Int.ofNat (a + b))
          (fun b => subNatNatPrim a (b + 1)))
        (fun a => Sum.casesOn (Equiv.intEquivNatSumNat p.2)
          (fun b => subNatNatPrim b (a + 1))
          (fun b => Int.negSucc (a + b + 1))) := by
    funext ⟨x, y⟩
    cases x with
    | ofNat a =>
      cases y with
      | ofNat b =>
        rw [intEquivNatSumNat_ofNat, intEquivNatSumNat_ofNat]
        rfl
      | negSucc b =>
        rw [intEquivNatSumNat_ofNat, intEquivNatSumNat_negSucc]
        dsimp only
        rw [subNatNatPrim_eq, Int.ofNat_eq_natCast, Int.negSucc_eq]
        omega
    | negSucc a =>
      cases y with
      | ofNat b =>
        rw [intEquivNatSumNat_negSucc, intEquivNatSumNat_ofNat]
        dsimp only
        rw [subNatNatPrim_eq, Int.ofNat_eq_natCast, Int.negSucc_eq]
        omega
      | negSucc b =>
        rw [intEquivNatSumNat_negSucc, intEquivNatSumNat_negSucc]
        dsimp only
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]
        push_cast
        ring
  refine Primrec₂.mk ?_
  rw [h]
  refine Primrec.sumCasesOn (primrec_intEquivNatSumNat.comp Primrec.fst) ?_ ?_
  · refine Primrec.sumCasesOn (primrec_intEquivNatSumNat.comp (Primrec.snd.comp Primrec.fst)) ?_ ?_
    · exact (primrec_intOfNat.comp
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
    · exact (primrec₂_subNatNatPrim.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.succ.comp Primrec.snd)).to₂
  · refine Primrec.sumCasesOn (primrec_intEquivNatSumNat.comp (Primrec.snd.comp Primrec.fst)) ?_ ?_
    · exact (primrec₂_subNatNatPrim.comp Primrec.snd
        (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))).to₂
    · exact (primrec_intNegSucc.comp
        (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂

private lemma primrec₂_intMul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have h : (fun p : ℤ × ℤ => p.1 * p.2) = fun p =>
      Sum.casesOn (Equiv.intEquivNatSumNat p.1)
        (fun a => Sum.casesOn (Equiv.intEquivNatSumNat p.2)
          (fun b => Int.ofNat (a * b))
          (fun b => subNatNatPrim 0 (a * (b + 1))))
        (fun a => Sum.casesOn (Equiv.intEquivNatSumNat p.2)
          (fun b => subNatNatPrim 0 ((a + 1) * b))
          (fun b => Int.ofNat ((a + 1) * (b + 1)))) := by
    funext ⟨x, y⟩
    cases x with
    | ofNat a =>
      cases y with
      | ofNat b =>
        rw [intEquivNatSumNat_ofNat, intEquivNatSumNat_ofNat]
        rfl
      | negSucc b =>
        rw [intEquivNatSumNat_ofNat, intEquivNatSumNat_negSucc]
        dsimp only
        rw [subNatNatPrim_eq, Int.ofNat_eq_natCast, Int.negSucc_eq]
        push_cast
        ring
    | negSucc a =>
      cases y with
      | ofNat b =>
        rw [intEquivNatSumNat_negSucc, intEquivNatSumNat_ofNat]
        dsimp only
        rw [subNatNatPrim_eq, Int.ofNat_eq_natCast, Int.negSucc_eq]
        push_cast
        ring
      | negSucc b =>
        rw [intEquivNatSumNat_negSucc, intEquivNatSumNat_negSucc]
        dsimp only
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.negSucc_eq]
        push_cast
        ring
  refine Primrec₂.mk ?_
  rw [h]
  refine Primrec.sumCasesOn (primrec_intEquivNatSumNat.comp Primrec.fst) ?_ ?_
  · refine Primrec.sumCasesOn (primrec_intEquivNatSumNat.comp (Primrec.snd.comp Primrec.fst)) ?_ ?_
    · exact (primrec_intOfNat.comp
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
    · exact (primrec₂_subNatNatPrim.comp (Primrec.const 0)
        (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))).to₂
  · refine Primrec.sumCasesOn (primrec_intEquivNatSumNat.comp (Primrec.snd.comp Primrec.fst)) ?_ ?_
    · exact (primrec₂_subNatNatPrim.comp (Primrec.const 0)
        (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂
    · exact (primrec_intOfNat.comp
        (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.succ.comp Primrec.snd))).to₂

private lemma primrec₂_natGcd : Primrec₂ Nat.gcd := by
  have hdiv : PrimrecRel (fun (p : ℕ × ℕ) (d : ℕ) => p.1 % d = 0 ∧ p.2 % d = 0) :=
    PrimrecPred.and
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0))
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0))
  have hfg : Primrec (fun p : ℕ × ℕ => p.1.findGreatest (fun d => p.1 % d = 0 ∧ p.2 % d = 0)) :=
    Primrec.nat_findGreatest Primrec.fst hdiv
  have heq : (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) = fun p =>
      if p.1 = 0 then p.2
      else if p.2 = 0 then p.1
      else p.1.findGreatest (fun d => p.1 % d = 0 ∧ p.2 % d = 0) := by
    funext ⟨a, b⟩
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [ha, hb]
      · simp only [ha, hb, ↓reduceIte]
        symm
        apply Nat.findGreatest_eq_iff.mpr
        have hpos : 0 < a := Nat.pos_of_ne_zero ha
        have hgpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b hpos
        refine ⟨Nat.le_of_dvd hpos (Nat.gcd_dvd_left a b), fun _ => ?_, ?_⟩
        · exact ⟨Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b),
            Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b)⟩
        · intro m hgt _ hmod
          have hm1 : m ∣ a := Nat.dvd_of_mod_eq_zero hmod.1
          have hm2 : m ∣ b := Nat.dvd_of_mod_eq_zero hmod.2
          have hmd : m ∣ a.gcd b := Nat.dvd_gcd hm1 hm2
          exact absurd (Nat.le_of_dvd hgpos hmd) (not_le_of_gt hgt)
  refine Primrec₂.mk ?_
  rw [heq]
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
    Primrec.snd
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) Primrec.fst hfg)

end IntPrimrec

section RatEffective

private abbrev QRep := { p : ℤ × ℕ // 0 < p.2 ∧ p.1.natAbs.Coprime p.2 }

private lemma primrecPred_qRep :
    PrimrecPred (fun p : ℤ × ℕ => 0 < p.2 ∧ p.1.natAbs.Coprime p.2) := by
  refine PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd) ?_
  refine PrimrecPred.of_eq ?_ (fun p => Nat.coprime_iff_gcd_eq_one.symm)
  exact Primrec.eq.comp (primrec₂_natGcd.comp (primrec_intNatAbs.comp Primrec.fst) Primrec.snd)
    (Primrec.const 1)

private local instance instPrimcodableQRep : Primcodable QRep :=
  Primcodable.subtype primrecPred_qRep

private def ratToQRep (q : ℚ) : QRep :=
  ⟨(q.num, q.den), q.pos, q.reduced⟩

private def qRepToRat (p : QRep) : ℚ :=
  ⟨p.1.1, p.1.2, Nat.pos_iff_ne_zero.mp p.2.1, p.2.2⟩

private lemma qRepToRat_ratToQRep (q : ℚ) : qRepToRat (ratToQRep q) = q := by
  cases q
  rfl

private def ratRangeSet : Set ℕ :=
  Set.range (@Encodable.encode ℚ Rat.instEncodable)

private lemma mem_ratRangeSet_iff (m : ℕ) :
    m ∈ ratRangeSet ↔ 0 < m.unpair.2 ∧ (ofNat ℤ m.unpair.1).natAbs.Coprime m.unpair.2 := by
  constructor
  · rintro ⟨q, rfl⟩
    have he : @Encodable.encode ℚ Rat.instEncodable q = Nat.pair (encode q.num) q.den := rfl
    rw [he, Nat.unpair_pair, ofNat_encode]
    exact ⟨q.pos, q.reduced⟩
  · rintro ⟨hd, hcop⟩
    refine ⟨⟨ofNat ℤ m.unpair.1, m.unpair.2, Nat.pos_iff_ne_zero.mp hd, hcop⟩, ?_⟩
    have he : @Encodable.encode ℚ Rat.instEncodable
        ⟨ofNat ℤ m.unpair.1, m.unpair.2, Nat.pos_iff_ne_zero.mp hd, hcop⟩ =
        Nat.pair (encode (ofNat ℤ m.unpair.1)) m.unpair.2 := rfl
    rw [he, encode_ofNat, Nat.pair_unpair]

private lemma primrecPred_ratRangeSet : PrimrecPred (· ∈ ratRangeSet) := by
  refine PrimrecPred.of_eq ?_ (fun m => (mem_ratRangeSet_iff m).symm)
  refine PrimrecPred.and
    (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp Primrec.unpair)) ?_
  refine PrimrecPred.of_eq ?_ (fun m => Nat.coprime_iff_gcd_eq_one.symm)
  exact Primrec.eq.comp
    (primrec₂_natGcd.comp
      (primrec_intNatAbs.comp ((Primrec.ofNat ℤ).comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec.snd.comp Primrec.unpair))
    (Primrec.const 1)

private noncomputable local instance instDecidableRatRangeSet :
    DecidablePred (· ∈ ratRangeSet) :=
  @Encodable.decidableRangeEncode ℚ Rat.instEncodable

private local instance instInfiniteRatRangeSet : Infinite ratRangeSet :=
  Infinite.of_injective _
    (Equiv.ofInjective _ (@encode_injective ℚ Rat.instEncodable)).injective

private lemma exists_ratRangeSet_gt (x : ℕ) : ∃ d : ℕ, x + d + 1 ∈ ratRangeSet := by
  by_contra h
  have hle : ∀ y ∈ ratRangeSet, y ≤ x := by
    intro y hy
    by_contra hgt
    have hy' : x + (y - x - 1) + 1 = y := by omega
    exact h ⟨y - x - 1, by rw [hy']; exact hy⟩
  have hfin : ratRangeSet.Finite :=
    (Set.finite_le_nat x).subset fun y hy => hle y hy
  exact hfin.not_infinite (Set.infinite_coe_iff.mp instInfiniteRatRangeSet)

private lemma ratSubtype_ofNat_val_computable :
    Computable (fun n : ℕ => (Nat.Subtype.ofNat ratRangeSet n).1) := by
  let succFn : ℕ → ℕ := fun x => x + Nat.find (exists_ratRangeSet_gt x) + 1
  have hsucc : Computable succFn := by
    have hP : ComputablePred (fun p : ℕ × ℕ => p.1 + p.2 + 1 ∈ ratRangeSet) :=
      (primrecPred_ratRangeSet.comp
        (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd) (Primrec.const 1))).computablePred
    have hfind : Computable (fun x : ℕ => Nat.find (exists_ratRangeSet_gt x)) :=
      Computable.find hP exists_ratRangeSet_gt
    exact (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.id hfind) (Computable.const 1))
  let botVal : ℕ := (⊥ : ratRangeSet).1
  have hrec : Computable (fun n : ℕ => @Nat.rec (fun _ => ℕ) botVal (fun _ ih => succFn ih) n) :=
    @Computable.nat_rec ℕ ℕ _ _ id (fun _ => botVal) (fun _ p => succFn p.2)
      Computable.id (Computable.const botVal)
      (hsucc.comp (Computable.snd.comp Computable.snd)).to₂
  refine hrec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    change succFn (@Nat.rec (fun _ => ℕ) botVal (fun _ ih => succFn ih) n) = _
    rw [ih]
    simp only [Nat.Subtype.ofNat, Nat.Subtype.succ, succFn]

private lemma ratDenumerable_ofNat_encode_val (n : ℕ) :
    @Encodable.encode ℚ Rat.instEncodable (@ofNat ℚ Rat.instDenumerable n) =
      (Nat.Subtype.ofNat ratRangeSet n).1 := by
  let e := @Encodable.equivRangeEncode ℚ Rat.instEncodable
  let d : Denumerable ratRangeSet := Nat.Subtype.denumerable ratRangeSet
  have h1 : @ofNat ℚ Rat.instDenumerable n = e.symm (Nat.Subtype.ofNat ratRangeSet n) := by
    change @ofNat ℚ (@Denumerable.ofEquiv _ _ d e) n = e.symm (@ofNat ratRangeSet d n)
    exact @Denumerable.ofEquiv_ofNat _ _ d e n
  rw [h1]
  exact congrArg Subtype.val (e.apply_symm_apply (Nat.Subtype.ofNat ratRangeSet n))

private lemma computable_ratToQRep : Computable ratToQRep := by
  have henc : Computable (@Encodable.encode ℚ Rat.instDenumerable.toEncodable) :=
    @Computable.encode ℚ _
  have hf : Computable (fun q : ℚ => @Encodable.encode ℚ Rat.instEncodable q) := by
    refine (ratSubtype_ofNat_val_computable.comp henc).of_eq fun q => ?_
    rw [← ratDenumerable_ofNat_encode_val (@Encodable.encode ℚ Rat.instDenumerable.toEncodable q),
      @ofNat_encode ℚ Rat.instDenumerable q]
  have hpair : Computable (fun q : ℚ =>
      (ofNat ℤ (@Encodable.encode ℚ Rat.instEncodable q).unpair.1,
       (@Encodable.encode ℚ Rat.instEncodable q).unpair.2)) :=
    Computable.pair
      ((Primrec.ofNat ℤ).to_comp.comp (Computable.fst.comp (Computable.unpair.comp hf)))
      (Computable.snd.comp (Computable.unpair.comp hf))
  exact Computable.subtype_mk primrecPred_qRep (hpair.of_eq fun q => by
    have he : @Encodable.encode ℚ Rat.instEncodable q = Nat.pair (encode q.num) q.den := rfl
    have he2 : ofNat ℤ (encode q.num) = q.num := ofNat_encode q.num
    rw [he, Nat.unpair_pair]
    change (ofNat ℤ (encode q.num), q.den) = (q.num, q.den)
    rw [he2])

private lemma computable_qRepToRat : Computable qRepToRat := by
  rw [← @Computable.encode_iff QRep ℚ _ _ qRepToRat]
  let g : ℕ → ℕ := fun n => @Encodable.encode ℚ Rat.instEncodable (@ofNat ℚ Rat.instDenumerable n)
  have hg : Computable g :=
    ratSubtype_ofNat_val_computable.of_eq fun n => (ratDenumerable_ofNat_encode_val n).symm
  have hex : ∀ p : QRep, ∃ n : ℕ, g n = Nat.pair (encode p.1.1) p.1.2 := by
    intro p
    refine ⟨@Encodable.encode ℚ Rat.instDenumerable.toEncodable (qRepToRat p), ?_⟩
    dsimp only [g]
    rw [@ofNat_encode ℚ Rat.instDenumerable (qRepToRat p)]
    rfl
  have hval : Primrec (fun p : QRep => p.1) :=
    @Primrec.subtypeVal (ℤ × ℕ) _ _ _ primrecPred_qRep
  have hP : ComputablePred (fun t : QRep × ℕ => g t.2 = Nat.pair (encode t.1.1.1) t.1.1.2) := by
    exact (Primrec.eq.decide.to_comp.comp
      (hg.comp Computable.snd)
      (Primrec₂.natPair.to_comp.comp
        (Computable.encode.comp (Computable.fst.comp (hval.to_comp.comp Computable.fst)))
        (Computable.snd.comp (hval.to_comp.comp Computable.fst)))).computablePred
  have hfind : Computable (fun p : QRep => Nat.find (hex p)) :=
    Computable.find hP hex
  refine hfind.of_eq fun p => ?_
  rw [Nat.find_eq_iff (hex p)]
  refine ⟨?_, ?_⟩
  · dsimp only [g]
    rw [@ofNat_encode ℚ Rat.instDenumerable (qRepToRat p)]
    rfl
  · intro m hm hgm
    have heq : @ofNat ℚ Rat.instDenumerable m = qRepToRat p := by
      apply @encode_injective ℚ Rat.instEncodable
      exact hgm
    have hme : m = @Encodable.encode ℚ Rat.instDenumerable.toEncodable (qRepToRat p) := by
      calc m = @Encodable.encode ℚ Rat.instDenumerable.toEncodable (@ofNat ℚ Rat.instDenumerable m) :=
            (@encode_ofNat ℚ Rat.instDenumerable m).symm
        _ = @Encodable.encode ℚ Rat.instDenumerable.toEncodable (qRepToRat p) := by rw [heq]
    omega

private def reducePair (n : ℤ) (d : ℕ) : QRep :=
  if hd : d = 0 then ⟨(0, 1), Nat.zero_lt_one, by simp⟩
  else
    let g := n.natAbs.gcd d
    let n' : ℤ := if 0 ≤ n then Int.ofNat (n.natAbs / g) else -(Int.ofNat (n.natAbs / g))
    let d' : ℕ := d / g
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hdpos
    have hgle : g ≤ d := Nat.le_of_dvd hdpos (Nat.gcd_dvd_right n.natAbs d)
    have hd' : 0 < d' := Nat.div_pos hgle hgpos
    have hcop : n'.natAbs.Coprime d' := by
      have hna : n'.natAbs = n.natAbs / g := by
        dsimp [n']
        split_ifs
        · rfl
        · exact Int.natAbs_neg _
      rw [hna]
      exact Nat.coprime_div_gcd_div_gcd hgpos
    ⟨(n', d'), hd', hcop⟩

private lemma primrec₂_reducePair : Primrec₂ reducePair := by
  have hg : Primrec (fun p : ℤ × ℕ => p.1.natAbs.gcd p.2) :=
    primrec₂_natGcd.comp (primrec_intNatAbs.comp Primrec.fst) Primrec.snd
  have hn' : Primrec (fun p : ℤ × ℕ =>
      if 0 ≤ p.1 then Int.ofNat (p.1.natAbs / (p.1.natAbs.gcd p.2))
      else -(Int.ofNat (p.1.natAbs / (p.1.natAbs.gcd p.2)))) :=
    Primrec.ite (primrecPred_intNonneg.comp Primrec.fst)
      (primrec_intOfNat.comp (Primrec.nat_div.comp (primrec_intNatAbs.comp Primrec.fst) hg))
      (primrec_intNeg.comp (primrec_intOfNat.comp
        (Primrec.nat_div.comp (primrec_intNatAbs.comp Primrec.fst) hg)))
  have hd' : Primrec (fun p : ℤ × ℕ => p.2 / (p.1.natAbs.gcd p.2)) :=
    Primrec.nat_div.comp Primrec.snd hg
  have hval : Primrec (fun p : ℤ × ℕ => (reducePair p.1 p.2).1) := by
    refine (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      (Primrec.const ((0 : ℤ), (1 : ℕ))) (Primrec.pair hn' hd')).of_eq fun p => ?_
    rcases p with ⟨n, d⟩
    by_cases hd : d = 0
    · simp [reducePair, hd]
    · simp [reducePair, hd]
  exact Primrec.subtype_mk (hp := primrecPred_qRep) hval

private lemma qRepToRat_eq_div (p : QRep) : (qRepToRat p : ℚ) = (p.1.1 : ℚ) / (p.1.2 : ℚ) := by
  simpa [qRepToRat] using (Rat.num_div_den (qRepToRat p)).symm

private lemma qRepToRat_reducePair {n : ℤ} {d : ℕ} (hd : d ≠ 0) :
    qRepToRat (reducePair n d) = (n : ℚ) / (d : ℚ) := by
  simp only [reducePair, hd, ↓reduceDIte]
  set g := n.natAbs.gcd d
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hdpos
  have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hgpos)
  have hdv1 : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
  have hdv2 : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hd_cast : ((d / g : ℕ) : ℚ) = (d : ℚ) / (g : ℚ) := by
    rw [eq_div_iff hg_ne, ← Nat.cast_mul, Nat.div_mul_cancel hdv2]
  have hn_cast : ((if 0 ≤ n then Int.ofNat (n.natAbs / g) else -(Int.ofNat (n.natAbs / g)) : ℤ) : ℚ) =
      (n : ℚ) / (g : ℚ) := by
    rw [eq_div_iff hg_ne]
    split_ifs with hn
    · have hna : n = (n.natAbs : ℤ) := (Int.natAbs_of_nonneg hn).symm
      have hmul : ((n.natAbs / g : ℕ) : ℚ) * (g : ℚ) = (n.natAbs : ℚ) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hdv1]
      have hnq : (n : ℚ) = (n.natAbs : ℚ) := by
        conv_lhs => rw [hna]
        exact Int.cast_natCast n.natAbs
      rw [Int.ofNat_eq_natCast, Int.cast_natCast, hmul, hnq]
    · have hna : n = -(n.natAbs : ℤ) := by
        have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hn)
        omega
      have hmul : ((n.natAbs / g : ℕ) : ℚ) * (g : ℚ) = (n.natAbs : ℚ) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hdv1]
      have hnq : (n : ℚ) = -(n.natAbs : ℚ) := by
        conv_lhs => rw [hna]
        rw [Int.cast_neg, Int.cast_natCast]
      rw [Int.cast_neg, Int.ofNat_eq_natCast, Int.cast_natCast, neg_mul, hmul, hnq]
  rw [qRepToRat_eq_div]
  dsimp only
  rw [hn_cast, hd_cast, div_div_div_cancel_right₀ hg_ne]

private def qRepAdd (p q : QRep) : QRep :=
  reducePair (p.1.1 * (q.1.2 : ℤ) + q.1.1 * (p.1.2 : ℤ)) (p.1.2 * q.1.2)

private def qRepNeg (p : QRep) : QRep :=
  ⟨(-p.1.1, p.1.2), p.2.1, by simpa using p.2.2⟩

private def qRepMul (p q : QRep) : QRep :=
  reducePair (p.1.1 * q.1.1) (p.1.2 * q.1.2)

private def qRepInv (p : QRep) : QRep :=
  if h : p.1.1 = 0 then ⟨(0, 1), Nat.zero_lt_one, by simp⟩
  else
    let n' : ℤ := if 0 ≤ p.1.1 then (p.1.2 : ℤ) else -(p.1.2 : ℤ)
    ⟨(n', p.1.1.natAbs), Int.natAbs_pos.mpr h, by
      have hna : n'.natAbs = p.1.2 := by
        dsimp [n']
        split_ifs
        · exact Int.natAbs_natCast _
        · rw [Int.natAbs_neg, Int.natAbs_natCast]
      rw [hna]
      exact p.2.2.symm⟩

instance instEffectiveFieldRat : EffectiveField ℚ where
  computable_add := by
    have hval : Computable (fun p : QRep => p.1) :=
      (@Primrec.subtypeVal (ℤ × ℕ) _ _ _ primrecPred_qRep).to_comp
    have hadd : Computable (fun pq : QRep × QRep => qRepAdd pq.1 pq.2) := by
      refine (primrec₂_reducePair.to_comp.comp ?_ ?_).of_eq fun _ => rfl
      · exact primrec₂_intAdd.to_comp.comp
          (primrec₂_intMul.to_comp.comp
            (Computable.fst.comp (hval.comp Computable.fst))
            (primrec_intOfNat.to_comp.comp
              (Computable.snd.comp (hval.comp Computable.snd))))
          (primrec₂_intMul.to_comp.comp
            (Computable.fst.comp (hval.comp Computable.snd))
            (primrec_intOfNat.to_comp.comp
              (Computable.snd.comp (hval.comp Computable.fst))))
      · exact Primrec.nat_mul.to_comp.comp
          (Computable.snd.comp (hval.comp Computable.fst))
          (Computable.snd.comp (hval.comp Computable.snd))
    refine (computable_qRepToRat.comp
      (hadd.comp (Computable.pair (computable_ratToQRep.comp Computable.fst)
        (computable_ratToQRep.comp Computable.snd)))).of_eq fun ⟨x, y⟩ => ?_
    have hnz : (ratToQRep x).1.2 * (ratToQRep y).1.2 ≠ 0 :=
      Nat.mul_ne_zero (Nat.ne_of_gt (ratToQRep x).2.1) (Nat.ne_of_gt (ratToQRep y).2.1)
    dsimp only [qRepAdd]
    rw [qRepToRat_reducePair hnz]
    have hx : x = ((ratToQRep x).1.1 : ℚ) / ((ratToQRep x).1.2 : ℚ) := by
      rw [← qRepToRat_eq_div, qRepToRat_ratToQRep]
    have hy : y = ((ratToQRep y).1.1 : ℚ) / ((ratToQRep y).1.2 : ℚ) := by
      rw [← qRepToRat_eq_div, qRepToRat_ratToQRep]
    have hdx : ((ratToQRep x).1.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (ratToQRep x).2.1)
    have hdy : ((ratToQRep y).1.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (ratToQRep y).2.1)
    conv_rhs => rw [hx, hy]
    push_cast
    field_simp
  computable_neg := by
    have hval : Primrec (fun p : QRep => p.1) :=
      @Primrec.subtypeVal (ℤ × ℕ) _ _ _ primrecPred_qRep
    have hneg : Computable qRepNeg := by
      refine Computable.subtype_mk primrecPred_qRep ?_
      exact (Computable.pair
        (primrec_intNeg.to_comp.comp (Computable.fst.comp hval.to_comp))
        (Computable.snd.comp hval.to_comp)).of_eq fun _ => rfl
    refine (computable_qRepToRat.comp (hneg.comp computable_ratToQRep)).of_eq fun x => ?_
    have hx : x = ((ratToQRep x).1.1 : ℚ) / ((ratToQRep x).1.2 : ℚ) := by
      rw [← qRepToRat_eq_div, qRepToRat_ratToQRep]
    rw [qRepToRat_eq_div]
    conv_rhs => rw [hx]
    simp [qRepNeg, neg_div]
  computable_mul := by
    have hval : Computable (fun p : QRep => p.1) :=
      (@Primrec.subtypeVal (ℤ × ℕ) _ _ _ primrecPred_qRep).to_comp
    have hmul : Computable (fun pq : QRep × QRep => qRepMul pq.1 pq.2) := by
      refine (primrec₂_reducePair.to_comp.comp ?_ ?_).of_eq fun _ => rfl
      · exact primrec₂_intMul.to_comp.comp
          (Computable.fst.comp (hval.comp Computable.fst))
          (Computable.fst.comp (hval.comp Computable.snd))
      · exact Primrec.nat_mul.to_comp.comp
          (Computable.snd.comp (hval.comp Computable.fst))
          (Computable.snd.comp (hval.comp Computable.snd))
    refine (computable_qRepToRat.comp
      (hmul.comp (Computable.pair (computable_ratToQRep.comp Computable.fst)
        (computable_ratToQRep.comp Computable.snd)))).of_eq fun ⟨x, y⟩ => ?_
    have hnz : (ratToQRep x).1.2 * (ratToQRep y).1.2 ≠ 0 :=
      Nat.mul_ne_zero (Nat.ne_of_gt (ratToQRep x).2.1) (Nat.ne_of_gt (ratToQRep y).2.1)
    dsimp only [qRepMul]
    rw [qRepToRat_reducePair hnz]
    have hx : x = ((ratToQRep x).1.1 : ℚ) / ((ratToQRep x).1.2 : ℚ) := by
      rw [← qRepToRat_eq_div, qRepToRat_ratToQRep]
    have hy : y = ((ratToQRep y).1.1 : ℚ) / ((ratToQRep y).1.2 : ℚ) := by
      rw [← qRepToRat_eq_div, qRepToRat_ratToQRep]
    conv_rhs => rw [hx, hy]
    push_cast
    ring
  computable_inv := by
    have hval : Primrec (fun p : QRep => p.1) :=
      @Primrec.subtypeVal (ℤ × ℕ) _ _ _ primrecPred_qRep
    have hinv_val : Computable (fun p : QRep => (qRepInv p).1) := by
      have hp0 : PrimrecPred (fun p : QRep => p.1.1 = 0) :=
        Primrec.eq.comp (Primrec.fst.comp hval) (Primrec.const (0 : ℤ))
      have hn' : Primrec (fun p : QRep =>
          if 0 ≤ p.1.1 then (p.1.2 : ℤ) else -(p.1.2 : ℤ)) :=
        Primrec.ite (primrecPred_intNonneg.comp (Primrec.fst.comp hval))
          (primrec_intOfNat.comp (Primrec.snd.comp hval))
          (primrec_intNeg.comp (primrec_intOfNat.comp (Primrec.snd.comp hval)))
      refine (Primrec.ite hp0 (Primrec.const ((0 : ℤ), (1 : ℕ)))
        (Primrec.pair hn' (primrec_intNatAbs.comp (Primrec.fst.comp hval)))).to_comp.of_eq
        fun p => ?_
      by_cases h : p.1.1 = 0
      · simp [qRepInv, h]
      · simp [qRepInv, h]
    have hinv : Computable qRepInv := Computable.subtype_mk primrecPred_qRep hinv_val
    refine (computable_qRepToRat.comp (hinv.comp computable_ratToQRep)).of_eq fun x => ?_
    have hx : x = ((ratToQRep x).1.1 : ℚ) / ((ratToQRep x).1.2 : ℚ) := by
      rw [← qRepToRat_eq_div, qRepToRat_ratToQRep]
    rw [qRepToRat_eq_div]
    by_cases h0 : (ratToQRep x).1.1 = 0
    · have hx0 : x = 0 := by rw [hx, h0]; simp
      dsimp only [qRepInv]
      rw [dite_eq_left h0]
      simp [hx0]
    · simp only [qRepInv, h0, ↓reduceDIte]
      have hna : ((ratToQRep x).1.1.natAbs : ℚ) =
          if 0 ≤ (ratToQRep x).1.1 then ((ratToQRep x).1.1 : ℚ) else -((ratToQRep x).1.1 : ℚ) := by
        split_ifs with hpos
        · have h1 : ((ratToQRep x).1.1.natAbs : ℤ) = (ratToQRep x).1.1 :=
            Int.natAbs_of_nonneg hpos
          conv_rhs => rw [← h1]
          exact (Int.cast_natCast _).symm
        · have h1 : ((ratToQRep x).1.1.natAbs : ℤ) = -(ratToQRep x).1.1 := by
            have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hpos)
            omega
          have h2 : (((ratToQRep x).1.1.natAbs : ℤ) : ℚ) = -((ratToQRep x).1.1 : ℚ) := by
            rw [h1, Int.cast_neg]
          simpa using h2
      conv_rhs => rw [hx]
      rw [inv_div]
      split_ifs with hpos
      · rw [hna, ite_eq_left hpos]
        simp
      · rw [hna, ite_eq_right hpos]
        simp [div_neg, neg_div]

end RatEffective

end EffectiveFieldInstances

section EffectiveFieldHelpers

theorem EffectiveField.computable_eq (K : Type*) [Field K] [DecidableEq K] [Primcodable K] :
    ComputablePred (fun p : K × K => p.1 = p.2) :=
  Primrec.eq.computablePred

theorem EffectiveField.computable_enumK (K : Type*) [Field K] [DecidableEq K] [Primcodable K] :
    Computable (enumK K) :=
  Computable.option_getD Computable.decode (Computable.const 0)

theorem enumK_surjective (K : Type*) [Zero K] [Primcodable K] :
    Function.Surjective (enumK K) := by
  intro x
  refine ⟨Encodable.encode x, ?_⟩
  simp [enumK, Encodable.encodek]

theorem EffectiveField.computable_pow (K : Type*) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable₂ (fun (x : K) (n : ℕ) => x ^ n) := by
  have hrec : Computable (fun p : K × ℕ =>
      Nat.rec (motive := fun _ => K) (1 : K) (fun _ ih => ih * p.1) p.2) :=
    Computable.nat_rec Computable.snd (Computable.const (1 : K))
      (EffectiveField.computable_mul.comp (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.fst)).to₂
  refine hrec.of_eq fun p => ?_
  induction p.2 with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

theorem EffectiveField.computable_natCast (K : Type*) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable (Nat.cast : ℕ → K) := by
  have hrec : Computable (fun n : ℕ =>
      Nat.rec (motive := fun _ => K) (0 : K) (fun _ ih => ih + 1) n) :=
    Computable.nat_rec Computable.id (Computable.const (0 : K))
      (EffectiveField.computable_add.comp (Computable.snd.comp Computable.snd)
        (Computable.const (1 : K))).to₂
  refine hrec.of_eq fun n => ?_
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ, ih]

theorem EffectiveField.computable_intCast (K : Type*) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable (Int.cast : ℤ → K) := by
  have h : (Int.cast : ℤ → K) = fun z =>
      Sum.casesOn (Equiv.intEquivNatSumNat z)
        (fun a => (a : K))
        (fun a => -((a + 1 : ℕ) : K)) := by
    funext z
    cases z with
    | ofNat n =>
      rw [intEquivNatSumNat_ofNat]
      change ((n : ℤ) : K) = (n : K)
      exact Int.cast_natCast n
    | negSucc n =>
      rw [intEquivNatSumNat_negSucc]
      dsimp only
      rw [Int.negSucc_eq]
      push_cast
      ring
  rw [h]
  exact Computable.sumCasesOn primrec_intEquivNatSumNat.to_comp
    ((EffectiveField.computable_natCast K).comp Computable.snd).to₂
    (EffectiveField.computable_neg.comp
      ((EffectiveField.computable_natCast K).comp (Computable.succ.comp Computable.snd))).to₂

theorem EffectiveField.computable_sub (K : Type*) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable₂ ((· - ·) : K → K → K) :=
  (EffectiveField.computable_add.comp Computable.fst
    (EffectiveField.computable_neg.comp Computable.snd)).of_eq fun p =>
      (sub_eq_add_neg p.1 p.2).symm

theorem EffectiveField.computable_div (K : Type*) [Field K] [DecidableEq K] [Primcodable K]
    [EffectiveField K] : Computable₂ ((· / ·) : K → K → K) :=
  (EffectiveField.computable_mul.comp Computable.fst
    (EffectiveField.computable_inv.comp Computable.snd)).of_eq fun p =>
      (div_eq_mul_inv p.1 p.2).symm

end EffectiveFieldHelpers


private lemma part_map_dom {α β : Type*} (f : α → β) (p : Part α) :
    (p.map f).Dom ↔ p.Dom := by
  rw [Part.dom_iff_mem, Part.dom_iff_mem]
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨a, ha, _⟩ := (Part.mem_map_iff f).mp h
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨f a, (Part.mem_map_iff f).mpr ⟨a, ha, rfl⟩⟩


/-! ### 3. `REPred` to `OneSidedTM` with Prologue Guarantee & `HaltingCode` -/

section UniversalHalting

def HaltingCode (n : ℕ) : Prop :=
  (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom

theorem rePred_haltingCode : REPred HaltingCode :=
  (Nat.Partrec.Code.eval_part.comp (Computable.ofNat Nat.Partrec.Code)
    (Computable.const 0)).dom_re

theorem not_computablePred_haltingCode : ¬ ComputablePred HaltingCode := by
  intro h
  have hred : (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) ≤₀ HaltingCode := by
    refine ⟨encode, Computable.encode, fun c => ?_⟩
    simp [HaltingCode]
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible hred h)

end UniversalHalting

section REToOneSidedTM

open Turing

private def fixedBits : ℕ → ℕ → List PartrecToTM2.Γ'
  | 0, _ => []
  | k + 1, m => (if m % 2 = 0 then .bit0 else .bit1) :: fixedBits k (m / 2)

private lemma fixedBits_length (k m : ℕ) : (fixedBits k m).length = k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp [fixedBits, ih]

private lemma trNat_posNum (p : PosNum) :
    PartrecToTM2.trNat (p : ℕ) = PartrecToTM2.trPosNum p := by
  have hp : ((p : ℕ) : Num) = Num.pos p := by simp
  rw [PartrecToTM2.trNat, hp, PartrecToTM2.trNum]

private lemma trNat_step {x : ℕ} (hx : 0 < x) :
    PartrecToTM2.trNat x =
      (if x % 2 = 0 then PartrecToTM2.Γ'.bit0 else PartrecToTM2.Γ'.bit1) ::
        PartrecToTM2.trNat (x / 2) := by
  have hpos : ∀ (p : PosNum),
      PartrecToTM2.trPosNum p =
        (if (p : ℕ) % 2 = 0 then PartrecToTM2.Γ'.bit0 else PartrecToTM2.Γ'.bit1) ::
          PartrecToTM2.trNat ((p : ℕ) / 2) := by
    intro p
    cases p with
    | one => simp [PartrecToTM2.trPosNum]
    | bit0 p =>
      have hp : (PosNum.bit0 p : ℕ) = 2 * (p : ℕ) := by
        change ((p : ℕ) + (p : ℕ)) = 2 * (p : ℕ)
        omega
      rw [PartrecToTM2.trPosNum, hp, Nat.mul_mod_right,
        Nat.mul_div_right _ (by decide : 0 < 2)]
      simp [trNat_posNum]
    | bit1 p =>
      have hp : (PosNum.bit1 p : ℕ) = 2 * (p : ℕ) + 1 := by
        change ((p : ℕ) + (p : ℕ) + 1) = 2 * (p : ℕ) + 1
        omega
      rw [PartrecToTM2.trPosNum, hp]
      have hmod : (2 * (p : ℕ) + 1) % 2 = 1 := by omega
      have hdiv : (2 * (p : ℕ) + 1) / 2 = (p : ℕ) := by omega
      rw [hmod, hdiv]
      simp [trNat_posNum]
  cases hnum : (x : Num) with
  | zero =>
    have : x = 0 := by simpa using congrArg ((↑) : Num → ℕ) hnum
    omega
  | pos p =>
    have hx_eq : x = (p : ℕ) := by simpa using congrArg ((↑) : Num → ℕ) hnum
    rw [PartrecToTM2.trNat, hnum, PartrecToTM2.trNum, hpos p, ← hx_eq]

private lemma trNat_block (k m n : ℕ) (hm : m < 2 ^ k) :
    PartrecToTM2.trNat (m + 2 ^ k + 2 ^ (k + 1) * n) =
      fixedBits k m ++ [PartrecToTM2.Γ'.bit1] ++ PartrecToTM2.trNat n := by
  induction k generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    have hpos : 0 < 0 + 2 ^ 0 + 2 ^ 1 * n := by omega
    rw [trNat_step hpos]
    have hmod : (0 + 2 ^ 0 + 2 ^ 1 * n) % 2 = 1 := by omega
    have hdiv : (0 + 2 ^ 0 + 2 ^ 1 * n) / 2 = n := by omega
    rw [hmod, hdiv]
    simp [fixedBits]
  | succ k ih =>
    set P := 2 ^ k
    have hP1 : 2 ^ (k + 1) = 2 * P := by simp [P, pow_succ']
    have hP2 : 2 ^ (k + 1 + 1) = 2 * (2 * P) := by simp [P, pow_succ']
    have hPpos : 0 < P := Nat.pos_of_ne_zero (by positivity)
    have hpos : 0 < m + 2 * P + 2 * (2 * P) * n := by omega
    rw [hP1, hP2, trNat_step hpos]
    have heq : m + 2 * P + 2 * (2 * P) * n = m + 2 * (P + 2 * P * n) := by ring
    have hmod : (m + 2 * P + 2 * (2 * P) * n) % 2 = m % 2 := by
      rw [heq, Nat.add_mul_mod_self_left]
    have hdiv : (m + 2 * P + 2 * (2 * P) * n) / 2 = m / 2 + P + 2 * P * n := by
      rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
      ring
    have hm' : m / 2 < P := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      omega
    rw [hmod, hdiv, ← hP1, ih (m / 2) hm']
    simp [fixedBits]

private lemma encodeNat_trNat {Γ₀ : Type} [Fintype Γ₀] (eΓ₀ : Γ₀ ≃ Fin (Fintype.card Γ₀))
    (w : List Γ₀) :
    let k := Fintype.card Γ₀
    let encodeNat : List Γ₀ → ℕ :=
      List.foldr (fun a acc => (eΓ₀ a).1 + 2 ^ k + 2 ^ (k + 1) * acc) 0
    PartrecToTM2.trNat (encodeNat w) =
      w.flatMap (fun a => fixedBits k (eΓ₀ a).1 ++ [PartrecToTM2.Γ'.bit1]) := by
  intro k encodeNat
  induction w with
  | nil => simp [encodeNat]
  | cons a w ih =>
    have ha : (eΓ₀ a).1 < 2 ^ k :=
      lt_trans (eΓ₀ a).isLt (Nat.lt_two_pow_self)
    change PartrecToTM2.trNat ((eΓ₀ a).1 + 2 ^ k + 2 ^ (k + 1) * encodeNat w) = _
    rw [trNat_block k (eΓ₀ a).1 (encodeNat w) ha, ih]
    simp [List.append_assoc]

private lemma oneSidedTM_runSteps_add {Γ₀ : Type} (M : OneSidedTM Γ₀) (t₁ t₂ : ℕ) (c : M.Cfg) :
    M.runSteps (t₁ + t₂) c = (M.runSteps t₁ c).bind (M.runSteps t₂) := by
  induction t₁ generalizing c with
  | zero => simp [OneSidedTM.runSteps]
  | succ t₁ ih =>
    rw [Nat.add_right_comm, OneSidedTM.runSteps, OneSidedTM.runSteps]
    cases M.stepCfg c with
    | none => rfl
    | some c' => exact ih c'

private lemma oneSidedTM_runSteps_succ_right {Γ₀ : Type} (M : OneSidedTM Γ₀) (t : ℕ) (c : M.Cfg) :
    M.runSteps (t + 1) c = (M.runSteps t c).bind M.stepCfg := by
  rw [oneSidedTM_runSteps_add]
  cases M.runSteps t c with
  | none => rfl
  | some c' => simp [OneSidedTM.runSteps]

private lemma oneSidedTM_stepCfg_accept {Γ₀ : Type} (M : OneSidedTM Γ₀) (c : M.Cfg)
    (hc : c.state = M.accept) : M.stepCfg c = none := by
  simp [OneSidedTM.stepCfg, hc, M.accept_halts]

private lemma oneSidedTM_runSteps_accept_eq {Γ₀ : Type} (M : OneSidedTM Γ₀) (t : ℕ) (c : M.Cfg)
    (hc : c.state = M.accept) :
    M.runSteps t c = if t = 0 then some c else none := by
  cases t with
  | zero => simp [OneSidedTM.runSteps]
  | succ t => simp [OneSidedTM.runSteps, oneSidedTM_stepCfg_accept M c hc]

private lemma oneSidedTM_acceptTime_unique {Γ₀ : Type} (M : OneSidedTM Γ₀) (w : List Γ₀)
    {T₁ T₂ : ℕ} (h1 : M.AcceptTime w T₁) (h2 : M.AcceptTime w T₂) : T₁ = T₂ := by
  by_contra hne
  wlog hlt : T₁ < T₂ generalizing T₁ T₂
  · exact this h2 h1 (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  rcases h1 with ⟨c1, hr1, hs1⟩
  rcases h2 with ⟨c2, hr2, hs2⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  rw [Nat.add_assoc, oneSidedTM_runSteps_add, hr1, Option.bind_some,
    oneSidedTM_runSteps_accept_eq M (k + 1) c1 hs1] at hr2
  simp at hr2

private lemma oneSidedTM_head_le_of_step0_stay {Γ₀ : Type} (M : OneSidedTM Γ₀) (w : List Γ₀)
    (h0 : ∃ q' a', M.step M.start true (M.initTape w 0) = some (q', a', .stay))
    {t : ℕ} {cfg : M.Cfg} (ht : 0 < t) (hrun : M.runSteps t (M.initCfg w) = some cfg) :
    cfg.head ≤ t - 1 := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  clear ht
  induction t' generalizing cfg with
  | zero =>
    rcases h0 with ⟨q', a', hstep⟩
    simp [OneSidedTM.runSteps, OneSidedTM.stepCfg, OneSidedTM.initCfg, hstep] at hrun
    rcases hrun with rfl
    simp
  | succ t' ih =>
    rw [oneSidedTM_runSteps_succ_right] at hrun
    cases hr : M.runSteps (t' + 1) (M.initCfg w) with
    | none => rw [hr] at hrun; simp at hrun
    | some cprev =>
      rw [hr, Option.bind_some] at hrun
      have ih_le : cprev.head ≤ t' := ih hr
      dsimp only [OneSidedTM.stepCfg] at hrun
      cases hs : M.step cprev.state (decide (cprev.head = 0)) (cprev.tape cprev.head) with
      | none => rw [hs] at hrun; simp at hrun
      | some val =>
        rcases val with ⟨q', a', dir⟩
        rw [hs] at hrun
        simp only [Option.some.injEq] at hrun
        subst cfg
        cases dir <;> simp only [] <;> omega

private local instance instFintypePartrecK' : Fintype PartrecToTM2.K' where
  elems := ⟨[PartrecToTM2.K'.main, PartrecToTM2.K'.rev,
    PartrecToTM2.K'.aux, PartrecToTM2.K'.stack], by decide⟩
  complete x := by cases x <;> decide

private local instance instInhabitedTM2to1Γ' :
    Inhabited (TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')) :=
  TM2to1.Γ'.inhabited

private inductive SimState (Γ₀ Q₀ : Type) (k : ℕ) where
  | prolStay
  | prolScanRight
  | prolRewind
  | findEnd
  | popOrig
  | rewindToSeek (a : Γ₀)
  | seekWrite (a : Γ₀)
  | writeBlock (a : Γ₀) (idx : Fin (k + 1))
  | rewindToZero
  | sim (q : Q₀) (onLeft : Bool)
  | accept
  deriving DecidableEq

private def simStateEquiv {Γ₀ Q₀ : Type} {k : ℕ} :
    SimState Γ₀ Q₀ k ≃
      Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Γ₀ ⊕ Γ₀ ⊕ (Γ₀ × Fin (k + 1)) ⊕ Unit ⊕
        (Q₀ × Bool) ⊕ Unit where
  toFun
    | .prolStay => Sum.inl ()
    | .prolScanRight => Sum.inr (Sum.inl ())
    | .prolRewind => Sum.inr (Sum.inr (Sum.inl ()))
    | .findEnd => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
    | .popOrig => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
    | .rewindToSeek a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
    | .seekWrite a => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))))
    | .writeBlock a idx =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, idx))))))))
    | .rewindToZero =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))
    | .sim q b =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b))))))))))
    | .accept =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))
  invFun
    | Sum.inl () => .prolStay
    | Sum.inr (Sum.inl ()) => .prolScanRight
    | Sum.inr (Sum.inr (Sum.inl ())) => .prolRewind
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .findEnd
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => .popOrig
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))) => .rewindToSeek a
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))) => .seekWrite a
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, idx)))))))) =>
      .writeBlock a idx
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) =>
      .rewindToZero
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, b)))))))))) =>
      .sim q b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) =>
      .accept
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

private instance instFintypeSimState {Γ₀ Q₀ : Type} [Fintype Γ₀] [Fintype Q₀] {k : ℕ} :
    Fintype (SimState Γ₀ Q₀ k) :=
  Fintype.ofEquiv _ simStateEquiv.symm

private lemma simState_sim_ne_accept {Γ₀ Q₀ : Type} {k : ℕ} (q : Q₀) (b : Bool) :
    (SimState.sim q b : SimState Γ₀ Q₀ k) ≠ .accept := by
  intro h
  cases h

private def toInt (pos : ℕ) (onLeft : Bool) : ℤ :=
  if onLeft && pos ≠ 0 then -(pos : ℤ) else (pos : ℤ)

private def unfoldTape {Γ₀ Γ_tm0 : Type} [Inhabited Γ_tm0]
    (f : ℕ → Option Γ₀ × Option (Γ_tm0 × Γ_tm0)) : ℤ → Γ_tm0
  | Int.ofNat n => ((f n).2.getD (default, default)).1
  | Int.negSucc n => ((f (n + 1)).2.getD (default, default)).2

private lemma unfoldTape_zero {Γ₀ Γ_tm0 : Type} [Inhabited Γ_tm0]
    (f : ℕ → Option Γ₀ × Option (Γ_tm0 × Γ_tm0)) :
    unfoldTape f 0 = ((f 0).2.getD (default, default)).1 := rfl

private lemma unfoldTape_toInt {Γ₀ Γ_tm0 : Type} [Inhabited Γ_tm0]
    (f : ℕ → Option Γ₀ × Option (Γ_tm0 × Γ_tm0)) (pos : ℕ) (onLeft : Bool) :
    unfoldTape f (toInt pos onLeft) =
      if onLeft && pos ≠ 0 then ((f pos).2.getD (default, default)).2
      else ((f pos).2.getD (default, default)).1 := by
  cases pos with
  | zero => simp [toInt, unfoldTape]
  | succ n =>
    cases onLeft
    · rfl
    · have ht : toInt (n + 1) true = Int.negSucc n := by
        simp [toInt, Int.negSucc_eq]
      rw [ht]
      simp [unfoldTape]

private lemma toInt_move_right (pos : ℕ) (onLeft : Bool) :
    (if onLeft && pos ≠ 0 then
      toInt (pos - 1) true
    else
      toInt (pos + 1) false) = toInt pos onLeft + 1 := by
  cases pos with
  | zero => simp [toInt]
  | succ n =>
    cases onLeft
    · simp [toInt]
    · cases n <;> simp [toInt]

private lemma toInt_move_left (pos : ℕ) (onLeft : Bool) :
    (if pos = 0 then
      toInt 1 true
    else if onLeft then
      toInt (pos + 1) true
    else
      toInt (pos - 1) false) = toInt pos onLeft - 1 := by
  cases pos with
  | zero => simp [toInt]
  | succ n =>
    cases onLeft
    · simp [toInt]
    · simp [toInt]; omega

private lemma unfoldTape_update {Γ₀ Γ_tm0 : Type} [Inhabited Γ_tm0]
    (f : ℕ → Option Γ₀ × Option (Γ_tm0 × Γ_tm0)) (pos : ℕ) (onLeft : Bool) (b : Γ_tm0)
    (o' : Option Γ₀) :
    let pair := (f pos).2.getD (default, default)
    let newPair := if onLeft && pos ≠ 0 then (pair.1, b) else (b, pair.2)
    ∀ k : ℤ,
      unfoldTape (Function.update f pos (o', some newPair)) k =
        if k = toInt pos onLeft then b else unfoldTape f k := by
  intro pair newPair k
  cases k with
  | ofNat m =>
    by_cases hmp : m = pos
    · subst hmp
      cases m with
      | zero => simp [unfoldTape, toInt, newPair]
      | succ n =>
        cases onLeft
        · simp [unfoldTape, toInt, newPair]
        · have hnp : newPair = (pair.1, b) := by simp [newPair]
          have hne : Int.ofNat (n + 1) ≠ toInt (n + 1) true := by
            rw [Int.ofNat_eq_natCast]
            simp [toInt]
            omega
          simp only [unfoldTape, Function.update_self, Option.getD_some, hnp, pair]
          rw [ite_eq_right hne]
    · have hne : Int.ofNat m ≠ toInt pos onLeft := by
        rw [Int.ofNat_eq_natCast]
        cases pos with
        | zero => simp [toInt]; omega
        | succ p => cases onLeft <;> simp [toInt] <;> omega
      simp only [unfoldTape, Function.update_of_ne hmp]
      rw [ite_eq_right hne]
  | negSucc m =>
    by_cases hmp : m + 1 = pos
    · subst hmp
      cases onLeft
      · have hnp : newPair = (b, pair.2) := by simp [newPair]
        have hne : Int.negSucc m ≠ toInt (m + 1) false := by
          rw [Int.negSucc_eq]; simp [toInt]; omega
        simp only [unfoldTape, Function.update_self, Option.getD_some, hnp, pair]
        rw [ite_eq_right hne]
      · have hnp : newPair = (pair.1, b) := by simp [newPair]
        have heq : Int.negSucc m = toInt (m + 1) true := by
          rw [Int.negSucc_eq]; simp [toInt]
        simp only [unfoldTape, Function.update_self, Option.getD_some, hnp, pair]
        rw [ite_eq_left heq]
    · have hne : Int.negSucc m ≠ toInt pos onLeft := by
        rw [Int.negSucc_eq]
        cases pos with
        | zero => simp [toInt]; omega
        | succ p => cases onLeft <;> simp [toInt] <;> omega
      simp only [unfoldTape, Function.update_of_ne hmp]
      rw [ite_eq_right hne]

private lemma reaches_iff_iterate {σ : Type*} (f : σ → Option σ) (a b : σ) :
    StateTransition.Reaches f a b ↔ ∃ t : ℕ, (fun o : Option σ => o.bind f)^[t] (some a) = some b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail c d _ hcd ih =>
      rcases ih with ⟨t, ht⟩
      refine ⟨t + 1, ?_⟩
      rw [Function.iterate_succ_apply', ht, Option.bind_some]
      exact hcd
  · rintro ⟨t, ht⟩
    induction t generalizing b with
    | zero =>
      simp only [Function.iterate_zero_apply, Option.some.injEq] at ht
      subst ht
      exact Relation.ReflTransGen.refl
    | succ t ih =>
      rw [Function.iterate_succ_apply'] at ht
      cases hprev : (fun o : Option σ => o.bind f)^[t] (some a) with
      | none => rw [hprev] at ht; simp at ht
      | some c =>
        rw [hprev, Option.bind_some] at ht
        exact Relation.ReflTransGen.tail (ih c hprev) ht

private lemma tm0_sim_eval_iff {Γ₀ Γ_tm0 Λ_tm0 : Type} [Inhabited Γ_tm0] [Inhabited Λ_tm0]
    (M₀ : TM0.Machine Γ_tm0 Λ_tm0) (M : OneSidedTM Γ₀)
    (TmSimRel : TM0.Cfg Γ_tm0 Λ_tm0 → M.Cfg → Prop)
    (hno_acc : ∀ c₀ c, TmSimRel c₀ c → c.state ≠ M.accept)
    (hsim_none : ∀ c₀ c, TmSimRel c₀ c → TM0.step M₀ c₀ = none →
      M.stepCfg c = some ⟨M.accept, c.head, c.tape⟩)
    (hsim_some : ∀ c₀ c c₀', TmSimRel c₀ c → TM0.step M₀ c₀ = some c₀' →
      ∃ c', M.stepCfg c = some c' ∧ TmSimRel c₀' c')
    (c₀ : TM0.Cfg Γ_tm0 Λ_tm0) (c : M.Cfg) (hrel : TmSimRel c₀ c) :
    (StateTransition.eval (TM0.step M₀) c₀).Dom ↔
      ∃ t' : ℕ, ∃ cf : M.Cfg, M.runSteps t' c = some cf ∧ cf.state = M.accept := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨c₀', hc₀'⟩
    obtain ⟨hreach, hterm⟩ := StateTransition.mem_eval.mp hc₀'
    obtain ⟨t, ht⟩ := (reaches_iff_iterate (TM0.step M₀) c₀ c₀').mp hreach
    have hfwd : ∀ (n : ℕ) (c₀ c₀' : TM0.Cfg Γ_tm0 Λ_tm0) (c : M.Cfg),
        TmSimRel c₀ c →
        (fun o : Option _ => o.bind (TM0.step M₀))^[n] (some c₀) = some c₀' →
        TM0.step M₀ c₀' = none →
        ∃ t' : ℕ, ∃ cf : M.Cfg, M.runSteps t' c = some cf ∧ cf.state = M.accept := by
      intro n
      induction n with
      | zero =>
        intro c₀ c₀' c hrel h0 hterm
        simp only [Function.iterate_zero_apply, Option.some.injEq] at h0
        subst h0
        have hs := hsim_none c₀ c hrel hterm
        exact ⟨1, ⟨M.accept, c.head, c.tape⟩, by simp [OneSidedTM.runSteps, hs], rfl⟩
      | succ n ih =>
        intro c₀ c₀' c hrel ht hterm
        rw [Function.iterate_succ_apply] at ht
        cases hstep0 : TM0.step M₀ c₀ with
        | none =>
          rw [Option.bind_some, hstep0] at ht
          clear ih
          exfalso
          induction n with
          | zero => simp at ht
          | succ n ih' =>
            rw [Function.iterate_succ_apply] at ht
            exact ih' ht
        | some c₀_next =>
          rw [Option.bind_some, hstep0] at ht
          rcases hsim_some c₀ c c₀_next hrel hstep0 with ⟨c_next, hstepM, hrel_next⟩
          obtain ⟨t', cf, hrun', hcf⟩ := ih c₀_next c₀' c_next hrel_next ht hterm
          exact ⟨t' + 1, cf, by rw [OneSidedTM.runSteps, hstepM, Option.bind_some, hrun'], hcf⟩
    exact hfwd t c₀ c₀' c hrel ht hterm
  · rintro ⟨t', cf, hrun, hcf⟩
    have hbwd : ∀ (n : ℕ) (c₀ : TM0.Cfg Γ_tm0 Λ_tm0) (c cf : M.Cfg),
        TmSimRel c₀ c → M.runSteps n c = some cf → cf.state = M.accept →
        ∃ c₀', c₀' ∈ StateTransition.eval (TM0.step M₀) c₀ := by
      intro n
      induction n with
      | zero =>
        intro c₀ c cf hrel h0 hcf
        rw [OneSidedTM.runSteps, Option.some.injEq] at h0
        rw [← h0] at hcf
        exact absurd hcf (hno_acc c₀ c hrel)
      | succ n ih =>
        intro c₀ c cf hrel hrun hcf
        rw [OneSidedTM.runSteps] at hrun
        cases hstep0 : TM0.step M₀ c₀ with
        | none =>
          exact ⟨c₀, StateTransition.mem_eval.mpr ⟨Relation.ReflTransGen.refl, hstep0⟩⟩
        | some c₀_next =>
          rcases hsim_some c₀ c c₀_next hrel hstep0 with ⟨c_next, hstepM, hrel_next⟩
          rw [hstepM, Option.bind_some] at hrun
          obtain ⟨c₀', hc₀'⟩ := ih c₀_next c_next cf hrel_next hrun hcf
          obtain ⟨hreach, hterm⟩ := StateTransition.mem_eval.mp hc₀'
          exact ⟨c₀', StateTransition.mem_eval.mpr
            ⟨Relation.ReflTransGen.head hstep0 hreach, hterm⟩⟩
    exact hbwd t' c₀ c cf hrel hrun hcf

private def reEncodeNat {Γ₀ : Type} {k : ℕ} (eΓ₀ : Γ₀ ≃ Fin k) : List Γ₀ → ℕ :=
  List.foldr (fun a acc => ((eΓ₀ a).1 + 2 ^ k) + 2 ^ (k + 1) * acc) 0

private lemma rePred_to_code {Γ₀ : Type} [Fintype Γ₀] [DecidableEq Γ₀] [Primcodable Γ₀]
    (P : List Γ₀ → Prop) (hP : REPred P) {k : ℕ} (eΓ₀ : Γ₀ ≃ Fin k) :
    ∃ c : ToPartrec.Code, ∀ w : List Γ₀, (c.eval [reEncodeNat eΓ₀ w]).Dom ↔ P w := by
  classical
  let digitVal : Γ₀ → ℕ := fun a => (eΓ₀ a).1 + 2 ^ k
  have hdigit_prim : Primrec digitVal := Primrec.dom_finite digitVal
  let encodeNat : List Γ₀ → ℕ := reEncodeNat eΓ₀
  have hencode_prim : Primrec encodeNat :=
    Primrec.list_foldr Primrec.id (Primrec.const 0)
      ((Primrec.nat_add.comp (hdigit_prim.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.nat_mul.comp (Primrec.const (2 ^ (k + 1))) (Primrec.snd.comp Primrec.snd)))).to₂
  let symList : List Γ₀ := List.ofFn (fun i : Fin k => eΓ₀.symm i)
  have hsymList : ∀ m : ℕ, symList[m]? = if h : m < k then some (eΓ₀.symm ⟨m, h⟩) else none := by
    intro m
    simp [symList]
  let decodeNat : ℕ → Option (List Γ₀) := fun n =>
    WellFounded.fix Nat.lt_wfRel.wf (fun m rec =>
      if hm : m = 0 then some []
      else
        let rem := m % 2 ^ (k + 1)
        let q := m / 2 ^ (k + 1)
        if 2 ^ k ≤ rem then
          match symList[rem - 2 ^ k]? with
          | none => none
          | some a =>
            have hlt : q < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by
              have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
              rw [pow_succ']
              omega)
            (rec q hlt).map (a :: ·)
        else none) n
  have hdecode_eq : ∀ n, decodeNat n =
      if n = 0 then some []
      else
        let rem := n % 2 ^ (k + 1)
        let q := n / 2 ^ (k + 1)
        if 2 ^ k ≤ rem then
          match symList[rem - 2 ^ k]? with
          | none => none
          | some a => (decodeNat q).map (a :: ·)
        else none := by
    intro n
    dsimp [decodeNat]
    rw [WellFounded.fix_eq]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceDIte, ↓reduceIte]
  have hdecode_prim : Primrec decodeNat := by
    let g : Unit → List (Option (List Γ₀)) → Option (Option (List Γ₀)) := fun _ ih =>
      let n := ih.length
      if n = 0 then some (some [])
      else
        let rem := n % 2 ^ (k + 1)
        let q := n / 2 ^ (k + 1)
        if 2 ^ k ≤ rem then
          match symList[rem - 2 ^ k]? with
          | none => some none
          | some a => some (((ih[q]?).join).map (a :: ·))
        else some none
    have hg : Primrec₂ g := by
      refine Primrec₂.mk ?_
      have hn : Primrec (fun p : Unit × List (Option (List Γ₀)) => p.2.length) :=
        Primrec.list_length.comp Primrec.snd
      have hrem : Primrec (fun p : Unit × List (Option (List Γ₀)) => p.2.length % 2 ^ (k + 1)) :=
        Primrec.nat_mod.comp hn (Primrec.const (2 ^ (k + 1)))
      have hq : Primrec (fun p : Unit × List (Option (List Γ₀)) => p.2.length / 2 ^ (k + 1)) :=
        Primrec.nat_div.comp hn (Primrec.const (2 ^ (k + 1)))
      have hsym : Primrec (fun p : Unit × List (Option (List Γ₀)) =>
          symList[p.2.length % 2 ^ (k + 1) - 2 ^ k]?) :=
        Primrec.list_getElem?.comp (Primrec.const symList)
          (Primrec.nat_sub.comp hrem (Primrec.const (2 ^ k)))
      have hihq : Primrec (fun p : Unit × List (Option (List Γ₀)) => (p.2[p.2.length / 2 ^ (k + 1)]?).join) :=
        Primrec.option_bind (Primrec.list_getElem?.comp Primrec.snd hq) Primrec.snd
      have hbranch : Primrec (fun p : Unit × List (Option (List Γ₀)) =>
          Option.casesOn (motive := fun _ => Option (Option (List Γ₀)))
            (symList[p.2.length % 2 ^ (k + 1) - 2 ^ k]?) (some (none : Option (List Γ₀)))
            (fun a => some (((p.2[p.2.length / 2 ^ (k + 1)]?).join).map (a :: ·)))) := by
        have hcons : Primrec₂ (fun (q : (Unit × List (Option (List Γ₀))) × Γ₀) (w : List Γ₀) => q.2 :: w) :=
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
        have hmap : Primrec (fun q : (Unit × List (Option (List Γ₀))) × Γ₀ =>
            ((q.1.2[q.1.2.length / 2 ^ (k + 1)]?).join).map (q.2 :: ·)) :=
          Primrec.option_map (hihq.comp Primrec.fst) hcons
        refine Primrec.option_casesOn hsym (Primrec.const (some (none : Option (List Γ₀)))) ?_
        exact ((Primrec.option_some (α := Option (List Γ₀))).comp hmap).to₂
      refine (Primrec.ite (Primrec.eq.comp hn (Primrec.const 0))
        (Primrec.const (some (some ([] : List Γ₀))))
        (Primrec.ite (Primrec.nat_le.comp (Primrec.const (2 ^ k)) hrem)
          hbranch (Primrec.const (some (none : Option (List Γ₀)))))).of_eq fun p => ?_
      dsimp [g]
      split_ifs <;> try rfl
      cases symList[p.2.length % 2 ^ (k + 1) - 2 ^ k]? <;> rfl
    have hrec : Primrec₂ (fun (_ : Unit) (n : ℕ) => decodeNat n) := by
      refine Primrec.nat_strong_rec (fun (_ : Unit) n => decodeNat n) hg fun _ n => ?_
      dsimp [g]
      rw [List.length_map, List.length_range]
      rw [hdecode_eq n]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        have hq_lt : n / 2 ^ (k + 1) < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          rw [pow_succ']
          omega)
        split_ifs with hrem
        · cases hs : symList[n % 2 ^ (k + 1) - 2 ^ k]? with
          | none => rfl
          | some a =>
            simp [hq_lt]
        · rfl
    exact hrec.comp (Primrec.const ()) Primrec.id
  have hdecode_encode : ∀ w : List Γ₀, decodeNat (encodeNat w) = some w := by
    intro w
    induction w with
    | nil =>
      rw [hdecode_eq]
      simp [encodeNat, reEncodeNat]
    | cons a w ih =>
      have ha_lt : (eΓ₀ a).1 < k := (eΓ₀ a).isLt
      have ha_pow : (eΓ₀ a).1 < 2 ^ k := lt_trans ha_lt Nat.lt_two_pow_self
      have hval_pos : 0 < digitVal a + 2 ^ (k + 1) * encodeNat w := by
        dsimp [digitVal]
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      have hne0 : encodeNat (a :: w) ≠ 0 := Nat.ne_of_gt hval_pos
      have hd_lt : digitVal a < 2 ^ (k + 1) := by
        dsimp [digitVal]
        rw [pow_succ']
        omega
      have hrem : encodeNat (a :: w) % 2 ^ (k + 1) = digitVal a := by
        change (digitVal a + 2 ^ (k + 1) * encodeNat w) % 2 ^ (k + 1) = digitVal a
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd_lt]
      have hq : encodeNat (a :: w) / 2 ^ (k + 1) = encodeNat w := by
        change (digitVal a + 2 ^ (k + 1) * encodeNat w) / 2 ^ (k + 1) = encodeNat w
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hd_lt, zero_add]
      rw [hdecode_eq]
      simp only [hne0, ↓reduceIte, hrem, hq]
      have hle : 2 ^ k ≤ digitVal a := by dsimp [digitVal]; omega
      have hsub : digitVal a - 2 ^ k = (eΓ₀ a).1 := by dsimp [digitVal]; omega
      simp only [hle, ↓reduceIte, hsymList, hsub, ha_lt, ↓reduceDIte, Fin.eta,
        Equiv.symm_apply_apply, ih, Option.map_some]
  let P_nat : ℕ → Prop := fun n => ∃ w : List Γ₀, encodeNat w = n ∧ P w
  have hP_nat_iff : ∀ w : List Γ₀, P_nat (encodeNat w) ↔ P w := by
    intro w
    constructor
    · rintro ⟨w', hw', hPw'⟩
      have heq : some w' = some w := by
        rw [← hdecode_encode w', hw', hdecode_encode w]
      cases heq
      exact hPw'
    · intro hPw
      exact ⟨w, rfl, hPw⟩
  have hP_nat_re : REPred P_nat := by
    have hP_nat_eq : ∀ n : ℕ, P_nat n ↔ ∃ w : List Γ₀, decodeNat n = some w ∧ P w := by
      intro n
      constructor
      · rintro ⟨w, rfl, hPw⟩
        exact ⟨w, hdecode_encode w, hPw⟩
      · rintro ⟨w, hdec, hPw⟩
        have heq : n = encodeNat w := by
          clear hPw
          induction w generalizing n with
          | nil =>
            rw [hdecode_eq] at hdec
            by_cases hn : n = 0
            · exact hn
            · simp only [hn, ↓reduceIte] at hdec
              split_ifs at hdec
              · cases h : symList[n % 2 ^ (k + 1) - 2 ^ k]? <;> simp [h] at hdec
          | cons a w ih =>
            rw [hdecode_eq] at hdec
            by_cases hn : n = 0
            · simp [hn] at hdec
            · simp only [hn, ↓reduceIte] at hdec
              split_ifs at hdec with hrem
              · cases hs : symList[n % 2 ^ (k + 1) - 2 ^ k]? with
                | none => simp [hs] at hdec
                | some b =>
                  simp only [hs, Option.map_eq_some_iff, List.cons.injEq] at hdec
                  rcases hdec with ⟨w', hw', rfl, rfl⟩
                  have hq_eq := ih (n / 2 ^ (k + 1)) hw'
                  rw [hsymList] at hs
                  split_ifs at hs with hlt
                  simp only [Option.some.injEq] at hs
                  have hb_eq : (eΓ₀ b).1 = n % 2 ^ (k + 1) - 2 ^ k := by
                    rw [← hs]
                    simp
                  have hdiv_mod := Nat.div_add_mod n (2 ^ (k + 1))
                  change n = digitVal b + 2 ^ (k + 1) * encodeNat w'
                  dsimp [digitVal]
                  rw [← hq_eq]
                  omega
        exact ⟨w, heq.symm, hPw⟩
    have hpart : Partrec (fun n : ℕ =>
        (Part.ofOption (decodeNat n)).bind (fun w => Part.assert (P w) fun _ => Part.some ())) :=
      (Computable.ofOption hdecode_prim.to_comp).bind (hP.comp Computable.snd).to₂
    refine hpart.dom_re.of_eq fun n => ?_
    rw [hP_nat_eq n]
    cases hdn : decodeNat n with
    | none => simp [Part.ofOption]
    | some w =>
      simp only [Part.ofOption]
      exact ⟨fun ⟨_, h, _⟩ => ⟨w, rfl, h⟩,
        fun ⟨w', hw', hPw'⟩ => by cases hw'; exact ⟨trivial, hPw', trivial⟩⟩
  let fvec : List.Vector ℕ 1 →. ℕ := fun v =>
    Part.assert (P_nat v.head) fun _ => Part.some 0
  have hfvec_part : Nat.Partrec' fvec := by
    rw [Nat.Partrec'.part_iff]
    exact (hP_nat_re.comp Primrec.vector_head.to_comp).map (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code hfvec_part
  have hc_dom : ∀ n : ℕ, (c.eval [n]).Dom ↔ P_nat n := by
    intro n
    have hv := hc ⟨[n], rfl⟩
    change c.eval [n] = pure <$> fvec ⟨[n], rfl⟩ at hv
    rw [hv, Part.map_eq_map, part_map_dom]
    dsimp [fvec, List.Vector.head]
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩
  exact ⟨c, fun w => (hc_dom (encodeNat w)).trans (hP_nat_iff w)⟩

theorem rePred_to_oneSidedTM {Γ₀ : Type} [Fintype Γ₀] [DecidableEq Γ₀] [Primcodable Γ₀]
    (P : List Γ₀ → Prop) (hP : REPred P) :
    ∃ M : OneSidedTM Γ₀,
      (∀ w, M.Accepts w ↔ P w) ∧
      (∀ w T, M.AcceptTime w T → 2 * w.length + 1 ≤ T) ∧
      (∀ w T t cfg, M.AcceptTime w T → t ≤ T → M.runSteps t (M.initCfg w) = some cfg →
        cfg.head < T) := by
  classical
  let k := Fintype.card Γ₀
  let eΓ₀ : Γ₀ ≃ Fin k := Fintype.equivFin Γ₀
  let encodeNat : List Γ₀ → ℕ := reEncodeNat eΓ₀
  obtain ⟨c, hc_dom_word⟩ := rePred_to_code P hP eΓ₀
  -- Chain Mathlib's TM2 → TM1 → TM0 reductions for `c`
  let inhΛ2 : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal c .halt⟩
  let inhΛ1 : Inhabited (TM2to1.Λ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')
      PartrecToTM2.Λ' (Option PartrecToTM2.Γ')) :=
    @TM2to1.Λ'.inhabited _ _ _ _ inhΛ2
  let M₁ := TM2to1.tr (σ := Option PartrecToTM2.Γ') PartrecToTM2.tr
  let inhΛ0 : Inhabited (TM1to0.Λ' M₁) := ⟨(some (M₁ (@default _ inhΛ1)), default)⟩
  let M₀ : TM0.Machine (TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')) (TM1to0.Λ' M₁) :=
    TM1to0.tr M₁
  let S₂ := PartrecToTM2.codeSupp c .halt
  have hS₂ : @TM2.Supports _ _ _ _ inhΛ2 PartrecToTM2.tr S₂ :=
    PartrecToTM2.tr_supports c .halt
  let S₁ := TM2to1.trSupp PartrecToTM2.tr S₂
  have hS₁ : @TM1.Supports _ _ _ inhΛ1 M₁ S₁ :=
    @TM2to1.tr_supports _ _ _ _ _ PartrecToTM2.tr inhΛ2 S₂ hS₂
  let S₀ := TM1to0.trStmts M₁ S₁
  have hS₀ : @TM0.Supports _ _ inhΛ0 M₀ ↑S₀ :=
    @TM1to0.tr_supports _ _ inhΛ1 _ _ M₁ _ S₁ hS₁
  have hM₀_dom : ∀ n : ℕ,
      (TM0.eval (Λ := TM1to0.Λ' M₁) M₀
        (TM2to1.trInit (Γ := fun _ => PartrecToTM2.Γ') PartrecToTM2.K'.main
          (PartrecToTM2.trList [n]))).Dom ↔
      (c.eval [n]).Dom := by
    intro n
    let L := PartrecToTM2.trList [n]
    let l := TM2to1.trInit (Γ := fun _ => PartrecToTM2.Γ') PartrecToTM2.K'.main L
    have h1 : @TM0.eval _ _ inhΛ0 _ M₀ l = @TM1.eval _ _ _ inhΛ1 _ _ M₁ l :=
      @TM1to0.tr_eval _ _ inhΛ1 _ _ M₁ _ l
    have h2 : (@TM1.eval _ _ _ inhΛ1 _ _ M₁ l).Dom ↔
        (@TM2.eval _ _ _ _ inhΛ2 _ _ PartrecToTM2.tr PartrecToTM2.K'.main L).Dom :=
      @TM2to1.tr_eval_dom _ _ _ _ _ PartrecToTM2.tr inhΛ2 _ PartrecToTM2.K'.main L
    have hinit : @TM2.init _ _ _ _ inhΛ2 _ _ PartrecToTM2.K'.main L = PartrecToTM2.init c [n] := by
      dsimp [TM2.init, PartrecToTM2.init]
      congr 1
      funext k'
      cases k' <;> rfl
    have h3 : @TM2.eval _ _ _ _ inhΛ2 _ _ PartrecToTM2.tr PartrecToTM2.K'.main L =
        (StateTransition.eval (TM2.step PartrecToTM2.tr) (PartrecToTM2.init c [n])).map
          (fun cfg => cfg.stk PartrecToTM2.K'.main) := by
      dsimp [TM2.eval]
      rw [hinit]
    have h4 := PartrecToTM2.tr_eval c [n]
    rw [h1]
    rw [h2, h3, part_map_dom, h4, Part.map_eq_map, part_map_dom]
  -- Build the concrete OneSidedTM
  let Γ_tm0 := TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')
  let Q₀ := { q : TM1to0.Λ' M₁ // q ∈ S₀ }
  let q_start₀ : Q₀ := ⟨@default _ inhΛ0, hS₀.1⟩
  let stk₀ : PartrecToTM2.K' → Option PartrecToTM2.Γ' :=
    Function.update (fun _ => none) PartrecToTM2.K'.main (some PartrecToTM2.Γ'.cons)
  let stk : PartrecToTM2.Γ' → PartrecToTM2.K' → Option PartrecToTM2.Γ' :=
    fun x => Function.update (fun _ => none) PartrecToTM2.K'.main (some x)
  let tmInit0 : Γ_tm0 := (true, stk₀)
  let tmSym : PartrecToTM2.Γ' → Γ_tm0 := fun x => (false, stk x)
  let revBlock : Γ₀ → List PartrecToTM2.Γ' := fun a =>
    PartrecToTM2.Γ'.bit1 :: (fixedBits k (eΓ₀ a).1).reverse
  have hrevBlock_len : ∀ a : Γ₀, (revBlock a).length = k + 1 := fun a => by
    simp [revBlock, fixedBits_length]
  let tmStep : SimState Γ₀ Q₀ k → Bool → Option Γ₀ × Option (Γ_tm0 × Γ_tm0) →
      Option (SimState Γ₀ Q₀ k × (Option Γ₀ × Option (Γ_tm0 × Γ_tm0)) × TMDir)
    | .prolStay, _, cell => some (.prolScanRight, cell, .stay)
    | .prolScanRight, atZero, cell =>
      if cell.1.isSome then some (.prolScanRight, cell, .right)
      else if atZero then some (.sim q_start₀ false, (none, some (tmInit0, default)), .stay)
      else some (.prolRewind, cell, .left)
    | .prolRewind, atZero, cell =>
      if atZero then some (.findEnd, (cell.1, some (tmInit0, default)), .stay)
      else some (.prolRewind, cell, .left)
    | .findEnd, atZero, cell =>
      if cell.1.isSome then some (.findEnd, cell, .right)
      else if atZero then some (.sim q_start₀ false, cell, .stay)
      else some (.popOrig, cell, .left)
    | .popOrig, atZero, cell =>
      match cell.1 with
      | none => none
      | some a =>
        if atZero then some (.seekWrite a, (none, cell.2), .stay)
        else some (.rewindToSeek a, (none, cell.2), .left)
    | .rewindToSeek a, atZero, cell =>
      if atZero then some (.seekWrite a, cell, .stay)
      else some (.rewindToSeek a, cell, .left)
    | .seekWrite a, _, cell =>
      if cell.2.isSome then some (.seekWrite a, cell, .right)
      else some (.writeBlock a ⟨0, Nat.zero_lt_succ k⟩, cell, .stay)
    | .writeBlock a idx, atZero, cell =>
      let x := (revBlock a)[idx.1]'(by rw [hrevBlock_len]; exact idx.isLt)
      let cell' := (cell.1, some (tmSym x, default))
      if hlt : idx.1 + 1 < k + 1 then
        some (.writeBlock a ⟨idx.1 + 1, hlt⟩, cell', .right)
      else if atZero then
        some (.findEnd, cell', .stay)
      else
        some (.rewindToZero, cell', .left)
    | .rewindToZero, atZero, cell =>
      if atZero then some (.findEnd, cell, .stay)
      else some (.rewindToZero, cell, .left)
    | .sim q onLeft, atZero, cell =>
      let effLeft := onLeft && !atZero
      let pair := cell.2.getD (default, default)
      let sym := if effLeft then pair.2 else pair.1
      match h : M₀ q.1 sym with
      | none => some (.accept, cell, .stay)
      | some (q', stmt) =>
        let q'' : Q₀ := ⟨q', hS₀.2 h q.2⟩
        match stmt with
        | TM0.Stmt.write b =>
          let newPair := if effLeft then (pair.1, b) else (b, pair.2)
          some (.sim q'' effLeft, (cell.1, some newPair), .stay)
        | TM0.Stmt.move Dir.right =>
          if effLeft then
            some (.sim q'' true, cell, .left)
          else
            some (.sim q'' false, cell, .right)
        | TM0.Stmt.move Dir.left =>
          if atZero then
            some (.sim q'' true, cell, .right)
          else if effLeft then
            some (.sim q'' true, cell, .right)
          else
            some (.sim q'' false, cell, .left)
    | .accept, _, _ => none
  let M : OneSidedTM Γ₀ :=
    { State := SimState Γ₀ Q₀ k
      Γ := Option Γ₀ × Option (Γ_tm0 × Γ_tm0)
      start := .prolStay
      accept := .accept
      blank := (none, none)
      embed := ⟨fun a => (some a, none), fun a b h => by
        injection h with h1 _
        exact Option.some.inj h1⟩
      step := tmStep
      no_left_at_zero := by
        intro q a q' a' d h
        cases q with
        | prolStay => simp [tmStep] at h; rcases h with ⟨_, _, rfl⟩; decide
        | prolScanRight =>
          simp [tmStep] at h
          split_ifs at h <;> rcases h with ⟨_, _, rfl⟩ <;> decide
        | prolRewind =>
          simp [tmStep] at h
          rcases h with ⟨_, _, rfl⟩; decide
        | findEnd =>
          simp [tmStep] at h
          split_ifs at h <;> rcases h with ⟨_, _, rfl⟩ <;> decide
        | popOrig =>
          simp [tmStep] at h
          cases h1 : a.1 with
          | none => simp [h1] at h
          | some _ => simp [h1] at h; rcases h with ⟨_, _, rfl⟩; decide
        | rewindToSeek _ =>
          simp [tmStep] at h
          rcases h with ⟨_, _, rfl⟩; decide
        | seekWrite _ =>
          simp [tmStep] at h
          split_ifs at h <;> rcases h with ⟨_, _, rfl⟩ <;> decide
        | writeBlock _ _ =>
          simp [tmStep] at h
          split_ifs at h <;> rcases h with ⟨_, _, rfl⟩ <;> decide
        | rewindToZero =>
          simp [tmStep] at h
          rcases h with ⟨_, _, rfl⟩; decide
        | sim q onLeft =>
          simp only [tmStep, Bool.not_true, Bool.and_false, ↓reduceIte] at h
          split at h
          · simp at h
            rcases h with ⟨_, _, rfl⟩; decide
          · rename_i q' stmt _
            cases stmt with
            | write b => simp at h; rcases h with ⟨_, _, rfl⟩; decide
            | move dir =>
              cases dir <;> simp at h <;> rcases h with ⟨_, _, rfl⟩ <;> decide
        | accept => simp [tmStep] at h
      accept_halts := fun _ _ => rfl }
  have hMstep : M.step = tmStep := rfl
  have hMembed : ∀ a : Γ₀, M.embed a = (some a, none) := fun _ => rfl
  have hMblank : M.blank = (none, none) := rfl
  -- Helper setup tape
  let setupTape : List Γ₀ → List PartrecToTM2.Γ' → ℕ → M.Γ := fun u acc i =>
    (if h : i < u.length then some u[i] else none,
     if i = 0 then some (tmInit0, default)
     else if h : i - 1 < acc.length then some (tmSym acc[i - 1], default)
     else none)
  have hsetup_init : ∀ w : List Γ₀, ∀ i,
      Function.update (M.initTape w) 0 ((M.initTape w 0).1, some (tmInit0, default)) i =
        setupTape w [] i := by
    intro w i
    by_cases hi : i = 0
    · subst hi
      simp only [Function.update_self, setupTape, ↓reduceIte, OneSidedTM.initTape, hMembed,
        hMblank]
      split_ifs <;> rfl
    · simp only [Function.update_of_ne hi, setupTape, hi, ↓reduceIte, List.length_nil,
        Nat.not_lt_zero, ↓reduceDIte, OneSidedTM.initTape, hMembed, hMblank]
      split_ifs <;> rfl
  -- Phase 1: Prologue lemmas
  have hprol_scan : ∀ (w : List Γ₀) (i : ℕ), i ≤ w.length →
      M.runSteps (w.length - i) ⟨.prolScanRight, i, M.initTape w⟩ =
        some ⟨.prolScanRight, w.length, M.initTape w⟩ := by
    intro w i hi
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    have hlen : w.length - i = d := by omega
    clear hd
    rw [hlen]
    induction d generalizing i with
    | zero =>
      have : i = w.length := by omega
      subst this
      simp [OneSidedTM.runSteps]
    | succ d ih =>
      rw [OneSidedTM.runSteps]
      have hilt : i < w.length := by omega
      have hcell : (M.initTape w i).1.isSome = true := by
        simp [OneSidedTM.initTape, hMembed, hilt]
      have hstep : M.stepCfg ⟨.prolScanRight, i, M.initTape w⟩ =
          some ⟨.prolScanRight, i + 1, M.initTape w⟩ := by
        simp only [OneSidedTM.stepCfg, hMstep, tmStep, hcell, ↓reduceIte,
          Function.update_eq_self]
      rw [hstep, Option.bind_some]
      exact ih (i + 1) (by omega) (by omega)
  have hprol_rewind : ∀ (w : List Γ₀) (i : ℕ),
      M.runSteps i ⟨.prolRewind, i, M.initTape w⟩ =
        some ⟨.prolRewind, 0, M.initTape w⟩ := by
    intro w i
    induction i with
    | zero => simp [OneSidedTM.runSteps]
    | succ i ih =>
      rw [OneSidedTM.runSteps]
      have hstep : M.stepCfg ⟨.prolRewind, i + 1, M.initTape w⟩ =
          some ⟨.prolRewind, i, M.initTape w⟩ := by
        simp only [OneSidedTM.stepCfg, hMstep, tmStep, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
          Function.update_eq_self]
      rw [hstep, Option.bind_some]
      exact ih
  -- Phase 2: Setup loop lemmas
  have hfindEnd_walk : ∀ (u : List Γ₀) (acc : List PartrecToTM2.Γ') (i : ℕ), i ≤ u.length →
      M.runSteps (u.length - i) ⟨.findEnd, i, setupTape u acc⟩ =
        some ⟨.findEnd, u.length, setupTape u acc⟩ := by
    intro u acc i hi
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    have hlen : u.length - i = d := by omega
    clear hd
    rw [hlen]
    induction d generalizing i with
    | zero =>
      have : i = u.length := by omega
      subst this
      simp [OneSidedTM.runSteps]
    | succ d ih =>
      rw [OneSidedTM.runSteps]
      have hilt : i < u.length := by omega
      have hcell : (setupTape u acc i).1.isSome = true := by
        simp [setupTape, hilt]
      have hstep : M.stepCfg ⟨.findEnd, i, setupTape u acc⟩ =
          some ⟨.findEnd, i + 1, setupTape u acc⟩ := by
        simp only [OneSidedTM.stepCfg, hMstep, tmStep, hcell, ↓reduceIte,
          Function.update_eq_self]
      rw [hstep, Option.bind_some]
      exact ih (i + 1) (by omega) (by omega)
  have hrewindToSeek : ∀ (a : Γ₀) (f : ℕ → M.Γ) (i : ℕ),
      M.runSteps i ⟨.rewindToSeek a, i, f⟩ = some ⟨.rewindToSeek a, 0, f⟩ := by
    intro a f i
    induction i with
    | zero => simp [OneSidedTM.runSteps]
    | succ i ih =>
      rw [OneSidedTM.runSteps]
      have hstep : M.stepCfg ⟨.rewindToSeek a, i + 1, f⟩ = some ⟨.rewindToSeek a, i, f⟩ := by
        simp only [OneSidedTM.stepCfg, hMstep, tmStep, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
          Function.update_eq_self]
      rw [hstep, Option.bind_some]
      exact ih
  have hrewindToZero : ∀ (f : ℕ → M.Γ) (i : ℕ),
      M.runSteps i ⟨.rewindToZero, i, f⟩ = some ⟨.rewindToZero, 0, f⟩ := by
    intro f i
    induction i with
    | zero => simp [OneSidedTM.runSteps]
    | succ i ih =>
      rw [OneSidedTM.runSteps]
      have hstep : M.stepCfg ⟨.rewindToZero, i + 1, f⟩ = some ⟨.rewindToZero, i, f⟩ := by
        simp only [OneSidedTM.stepCfg, hMstep, tmStep, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel,
          Function.update_eq_self]
      rw [hstep, Option.bind_some]
      exact ih
  have hseekWrite_walk : ∀ (a : Γ₀) (u : List Γ₀) (acc : List PartrecToTM2.Γ') (i : ℕ),
      i ≤ acc.length + 1 →
      M.runSteps (acc.length + 1 - i) ⟨.seekWrite a, i, setupTape u acc⟩ =
        some ⟨.seekWrite a, acc.length + 1, setupTape u acc⟩ := by
    intro a u acc i hi
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    have hlen : acc.length + 1 - i = d := by omega
    clear hd
    rw [hlen]
    induction d generalizing i with
    | zero =>
      have : i = acc.length + 1 := by omega
      subst this
      simp [OneSidedTM.runSteps]
    | succ d ih =>
      rw [OneSidedTM.runSteps]
      have hilt : i < acc.length + 1 := by omega
      have hsome : (setupTape u acc i).2.isSome = true := by
        dsimp [setupTape]
        by_cases hi0 : i = 0
        · simp [hi0]
        · have hi1 : i - 1 < acc.length := by omega
          simp [hi0, hi1]
      have hstep : M.stepCfg ⟨.seekWrite a, i, setupTape u acc⟩ =
          some ⟨.seekWrite a, i + 1, setupTape u acc⟩ := by
        simp only [OneSidedTM.stepCfg, hMstep, tmStep, hsome, ↓reduceIte,
          Function.update_eq_self]
      rw [hstep, Option.bind_some]
      exact ih (i + 1) (by omega) (by omega)
  have hwriteBlock_walk : ∀ (a : Γ₀) (u : List Γ₀) (acc : List PartrecToTM2.Γ') (m : ℕ)
      (hm : m ≤ k + 1),
      let partialTape : ℕ → M.Γ := fun i =>
        ((setupTape u acc i).1,
         if i = 0 then some (tmInit0, default)
         else if h : i - 1 < acc.length then some (tmSym acc[i - 1], default)
         else if h2 : i - 1 < acc.length + m then
           some (tmSym ((revBlock a)[i - 1 - acc.length]'(by
             rw [hrevBlock_len]; omega)), default)
         else none)
      ∃ t : ℕ, M.runSteps t ⟨.writeBlock a ⟨0, Nat.zero_lt_succ k⟩, acc.length + 1, setupTape u acc⟩ =
        if m = 0 then some ⟨.writeBlock a ⟨0, Nat.zero_lt_succ k⟩, acc.length + 1, setupTape u acc⟩
        else if hm' : m < k + 1 then
          some ⟨.writeBlock a ⟨m, hm'⟩, acc.length + 1 + m, partialTape⟩
        else
          some ⟨.rewindToZero, acc.length + k, setupTape u (acc ++ revBlock a)⟩ := by
    intro a u acc m hm
    induction m with
    | zero =>
      refine ⟨0, ?_⟩
      simp [OneSidedTM.runSteps]
    | succ m ih =>
      rcases ih (Nat.le_of_succ_le hm) with ⟨t, ht⟩
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨1, ?_⟩
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hstep : M.stepCfg ⟨.writeBlock a ⟨0, Nat.zero_lt_succ k⟩, acc.length + 1, setupTape u acc⟩ =
            if h1 : 0 + 1 < k + 1 then
              some ⟨.writeBlock a ⟨1, h1⟩, acc.length + 1 + 1, fun i =>
                ((setupTape u acc i).1,
                 if i = 0 then some (tmInit0, default)
                 else if h : i - 1 < acc.length then some (tmSym acc[i - 1], default)
                 else if h2 : i - 1 < acc.length + 1 then
                   some (tmSym ((revBlock a)[i - 1 - acc.length]'(by
                     rw [hrevBlock_len]; omega)), default)
                 else none)⟩
            else
              some ⟨.rewindToZero, acc.length + k, setupTape u (acc ++ revBlock a)⟩ := by
          simp only [OneSidedTM.stepCfg, hMstep, tmStep, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          split_ifs with h1
          · simp only [Option.some.injEq, OneSidedTM.Cfg.mk.injEq, true_and]
            funext i
            by_cases hi : i = acc.length + 1
            · subst hi
              simp [setupTape]
            · simp only [Function.update_of_ne hi, setupTape]
              congr 1
              split_ifs with h0 hacc hacc2 <;> try rfl
              omega
          · have hk0 : k = 0 := by omega
            simp only [hk0, Nat.add_zero, Nat.add_sub_cancel, Option.some.injEq,
              OneSidedTM.Cfg.mk.injEq, true_and]
            funext i
            by_cases hi : i = acc.length + 1
            · subst hi
              simp only [Function.update_self, setupTape, Nat.add_eq_zero_iff, one_ne_zero,
                and_false, ↓reduceIte, Nat.add_sub_cancel, ↓reduceDIte,
                List.length_append, hrevBlock_len, hk0, Nat.zero_add, lt_add_iff_pos_right,
                zero_lt_one]
              rw [List.getElem_append_right (le_refl _)]
              simp
            · simp only [Function.update_of_ne hi, setupTape]
              congr 1
              by_cases h0 : i = 0
              · simp [h0]
              · by_cases hacc : i - 1 < acc.length
                · have hacc2 : i - 1 < acc.length + (revBlock a).length := by omega
                  simp [h0, hacc, hacc2, List.getElem_append_left]
                · have hacc2 : ¬ i - 1 < acc.length + (revBlock a).length := by
                    rw [hrevBlock_len, hk0]; omega
                  simp [h0, hacc, hacc2]
        rw [OneSidedTM.runSteps, hstep]
        split_ifs with h1 <;> simp [OneSidedTM.runSteps]
      · have hmlt : m < k + 1 := Nat.lt_of_succ_le hm
        rw [ite_eq_right hm0, dite_eq_left hmlt] at ht
        refine ⟨t + 1, ?_⟩
        rw [oneSidedTM_runSteps_succ_right, ht, Option.bind_some]
        have hstep : M.stepCfg ⟨.writeBlock a ⟨m, hmlt⟩, acc.length + 1 + m, fun i =>
            ((setupTape u acc i).1,
             if i = 0 then some (tmInit0, default)
             else if h : i - 1 < acc.length then some (tmSym acc[i - 1], default)
             else if h2 : i - 1 < acc.length + m then
               some (tmSym ((revBlock a)[i - 1 - acc.length]'(by
                 rw [hrevBlock_len]; omega)), default)
             else none)⟩ =
            if hm1 : m + 1 < k + 1 then
              some ⟨.writeBlock a ⟨m + 1, hm1⟩, acc.length + 1 + (m + 1), fun i =>
                ((setupTape u acc i).1,
                 if i = 0 then some (tmInit0, default)
                 else if h : i - 1 < acc.length then some (tmSym acc[i - 1], default)
                 else if h2 : i - 1 < acc.length + (m + 1) then
                   some (tmSym ((revBlock a)[i - 1 - acc.length]'(by
                     rw [hrevBlock_len]; omega)), default)
                 else none)⟩
            else
              some ⟨.rewindToZero, acc.length + k, setupTape u (acc ++ revBlock a)⟩ := by
          have hnz : acc.length + 1 + m ≠ 0 := by omega
          simp only [OneSidedTM.stepCfg, hMstep, tmStep, hnz, decide_false, Bool.false_eq_true,
            ↓reduceIte]
          split_ifs with hm1
          · simp only [Option.some.injEq, OneSidedTM.Cfg.mk.injEq, true_and]
            refine ⟨by omega, ?_⟩
            funext i
            by_cases hi : i = acc.length + 1 + m
            · subst hi
              simp only [Function.update_self, Nat.add_eq_zero_iff,
                one_ne_zero, and_false]
              have h1 : ¬ acc.length + 1 + m - 1 < acc.length := by omega
              have h2 : acc.length + 1 + m - 1 < acc.length + (m + 1) := by omega
              have hidx : acc.length + 1 + m - 1 - acc.length = m := by omega
              simp only [h1, ↓reduceDIte, h2, hidx, false_and, ↓reduceIte]
            · simp only [Function.update_of_ne hi]
              split_ifs with h0 hacc h1 h2 <;> try rfl
              · omega
              · omega
          · have hm_eq : m = k := by omega
            simp only [Option.some.injEq, OneSidedTM.Cfg.mk.injEq, true_and]
            refine ⟨by omega, ?_⟩
            funext i
            by_cases hi : i = acc.length + 1 + m
            · subst hi
              simp only [Function.update_self, setupTape, Nat.add_eq_zero_iff, one_ne_zero,
                and_false]
              have h2 : acc.length + 1 + m - 1 < (acc ++ revBlock a).length := by
                simp [List.length_append, hrevBlock_len]; omega
              have hidx : acc.length + 1 + m - 1 - acc.length = m := by omega
              simp only [h2, ↓reduceDIte]
              rw [List.getElem_append_right (by omega)]
              simp only [hidx, false_and, ↓reduceIte]
            · simp only [Function.update_of_ne hi, setupTape]
              congr 1
              by_cases h0 : i = 0
              · simp [h0]
              · by_cases hacc : i - 1 < acc.length
                · have h2 : i - 1 < (acc ++ revBlock a).length := by
                    simp [List.length_append, hrevBlock_len]; omega
                  simp only [h0, hacc, h2, ↓reduceIte, ↓reduceDIte]
                  rw [List.getElem_append_left hacc]
                · by_cases h1 : i - 1 < acc.length + m
                  · have h2 : i - 1 < (acc ++ revBlock a).length := by
                      simp [List.length_append, hrevBlock_len]; omega
                    simp only [h0, hacc, h1, h2, ↓reduceIte, ↓reduceDIte]
                    rw [List.getElem_append_right (by omega)]
                  · have h2 : ¬ i - 1 < (acc ++ revBlock a).length := by
                      simp [List.length_append, hrevBlock_len]; omega
                    simp only [h0, hacc, h1, h2, ↓reduceIte, ↓reduceDIte]
        rw [hstep]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  have hsetup_step : ∀ (u : List Γ₀) (a : Γ₀) (acc : List PartrecToTM2.Γ'),
      ∃ t : ℕ, M.runSteps t ⟨.findEnd, 0, setupTape (u ++ [a]) acc⟩ =
        some ⟨.findEnd, 0, setupTape u (acc ++ revBlock a)⟩ := by
    intro u a acc
    have h1 := hfindEnd_walk (u ++ [a]) acc 0 (Nat.zero_le _)
    rw [Nat.sub_zero] at h1
    have hpop : M.stepCfg ⟨.findEnd, (u ++ [a]).length, setupTape (u ++ [a]) acc⟩ =
        some ⟨.popOrig, u.length, setupTape (u ++ [a]) acc⟩ := by
      have hc : (setupTape (u ++ [a]) acc (u ++ [a]).length).1.isSome = false := by
        simp [setupTape]
      simp only [OneSidedTM.stepCfg, hMstep]
      dsimp only [tmStep]
      rw [hc]
      simp [List.length_append]
    have hpop2_ex : ∃ t2 : ℕ, M.runSteps t2 ⟨.popOrig, u.length, setupTape (u ++ [a]) acc⟩ =
        some ⟨.seekWrite a, 0, setupTape u acc⟩ := by
      cases hu : u with
      | nil =>
        refine ⟨1, ?_⟩
        simp only [OneSidedTM.runSteps, OneSidedTM.stepCfg, hMstep, tmStep, setupTape,
          List.nil_append, List.length_singleton, List.length_nil, zero_lt_one, ↓reduceDIte,
          List.getElem_cons_zero, decide_true, ↓reduceIte, Option.bind_some, Option.some.injEq,
          OneSidedTM.Cfg.mk.injEq, true_and]
        funext i
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi]
      | cons u0 us =>
        have hnz : (u0 :: us).length ≠ 0 := by simp
        have hlen_lt : (u0 :: us).length < ((u0 :: us) ++ [a]).length := by simp
        have hget : ((u0 :: us) ++ [a])[(u0 :: us).length]'hlen_lt = a := by
          rw [List.getElem_append_right (le_refl _)]
          simp
        have hstep_pop : M.stepCfg ⟨.popOrig, (u0 :: us).length, setupTape ((u0 :: us) ++ [a]) acc⟩ =
            some ⟨.rewindToSeek a, (u0 :: us).length - 1, setupTape (u0 :: us) acc⟩ := by
          simp only [OneSidedTM.stepCfg, hMstep, tmStep, setupTape, hlen_lt, ↓reduceDIte, hget,
            hnz, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
            OneSidedTM.Cfg.mk.injEq, true_and]
          funext i
          by_cases hi : i = (u0 :: us).length
          · subst hi; simp
          · simp only [Function.update_of_ne hi]
            congr 1
            by_cases hA : i < (u0 :: us).length
            · have hB : i < ((u0 :: us) ++ [a]).length := by
                simp only [List.length_append, List.length_singleton]
                omega
              simp only [hA, hB, ↓reduceDIte]
              rw [List.getElem_append_left hA]
            · have hB : ¬ i < ((u0 :: us) ++ [a]).length := by
                simp only [List.length_append, List.length_singleton]
                omega
              rw [dite_eq_right hB, dite_eq_right hA]
        have hrew := hrewindToSeek a (setupTape (u0 :: us) acc) ((u0 :: us).length - 1)
        have hstay : M.stepCfg ⟨.rewindToSeek a, 0, setupTape (u0 :: us) acc⟩ =
            some ⟨.seekWrite a, 0, setupTape (u0 :: us) acc⟩ := by
          simp only [OneSidedTM.stepCfg, hMstep, tmStep, decide_true, ↓reduceIte,
            Function.update_eq_self]
        refine ⟨1 + ((u0 :: us).length - 1) + 1, ?_⟩
        rw [oneSidedTM_runSteps_add, oneSidedTM_runSteps_add]
        simp only [OneSidedTM.runSteps, hstep_pop, Option.bind_some, hrew, hstay]
    rcases hpop2_ex with ⟨t2, ht2⟩
    have hseek := hseekWrite_walk a u acc 0 (Nat.zero_le _)
    rw [Nat.sub_zero] at hseek
    have hseek_done : M.stepCfg ⟨.seekWrite a, acc.length + 1, setupTape u acc⟩ =
        some ⟨.writeBlock a ⟨0, Nat.zero_lt_succ k⟩, acc.length + 1, setupTape u acc⟩ := by
      have hnone : (setupTape u acc (acc.length + 1)).2 = none := by
        dsimp [setupTape]
        simp
      simp only [OneSidedTM.stepCfg, hMstep, tmStep, hnone, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, Function.update_eq_self]
    have hwb := hwriteBlock_walk a u acc (k + 1) le_rfl
    rcases hwb with ⟨t3, ht3⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, lt_self_iff_false,
      ↓reduceDIte] at ht3
    have hrew0 := hrewindToZero (setupTape u (acc ++ revBlock a)) (acc.length + k)
    have hrew0_done : M.stepCfg ⟨.rewindToZero, 0, setupTape u (acc ++ revBlock a)⟩ =
        some ⟨.findEnd, 0, setupTape u (acc ++ revBlock a)⟩ := by
      simp only [OneSidedTM.stepCfg, hMstep, tmStep, decide_true, ↓reduceIte,
        Function.update_eq_self]
    have hrun1 : ∀ c : M.Cfg, M.runSteps 1 c = M.stepCfg c := fun c => by
      simp [OneSidedTM.runSteps]
    refine ⟨(u ++ [a]).length + (1 + (t2 + ((acc.length + 1) + (1 + (t3 + ((acc.length + k) + 1)))))), ?_⟩
    rw [oneSidedTM_runSteps_add, h1, Option.bind_some]
    rw [oneSidedTM_runSteps_add, hrun1, hpop, Option.bind_some]
    rw [oneSidedTM_runSteps_add, ht2, Option.bind_some]
    rw [oneSidedTM_runSteps_add, hseek, Option.bind_some]
    rw [oneSidedTM_runSteps_add, hrun1, hseek_done, Option.bind_some]
    rw [oneSidedTM_runSteps_add, ht3, Option.bind_some]
    rw [oneSidedTM_runSteps_add, hrew0, Option.bind_some]
    rw [hrun1, hrew0_done]
  have hsetup_all : ∀ (u : List Γ₀) (acc : List PartrecToTM2.Γ'),
      ∃ t : ℕ, M.runSteps t ⟨.findEnd, 0, setupTape u acc⟩ =
        some ⟨.findEnd, 0, setupTape [] (acc ++ u.reverse.flatMap revBlock)⟩ := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      intro acc
      exact ⟨0, by simp [OneSidedTM.runSteps]⟩
    | append_singleton u a ih =>
      intro acc
      obtain ⟨t1, ht1⟩ := hsetup_step u a acc
      obtain ⟨t2, ht2⟩ := ih (acc ++ revBlock a)
      refine ⟨t1 + t2, ?_⟩
      rw [oneSidedTM_runSteps_add, ht1, Option.bind_some, ht2]
      simp [List.reverse_append, List.append_assoc]
  -- Combined prologue + setup reachability to `.sim q_start₀ false`
  let setupDoneTape : List Γ₀ → ℕ → M.Γ := fun w =>
    setupTape [] (w.reverse.flatMap revBlock)
  have hreach_sim : ∀ w : List Γ₀, ∃ T_pre : ℕ, 2 * w.length + 1 ≤ T_pre ∧
      M.runSteps T_pre (M.initCfg w) =
        some ⟨.sim q_start₀ false, 0, setupDoneTape w⟩ := by
    intro w
    have hrun1 : ∀ c : M.Cfg, M.runSteps 1 c = M.stepCfg c := fun c => by
      simp [OneSidedTM.runSteps]
    have hstep0 : M.stepCfg (M.initCfg w) =
        some ⟨.prolScanRight, 0, M.initTape w⟩ := by
      have hst : M.start = .prolStay := rfl
      simp only [OneSidedTM.stepCfg, OneSidedTM.initCfg, hst, hMstep, tmStep,
        Function.update_eq_self]
    cases w with
    | nil =>
      refine ⟨2, by simp, ?_⟩
      have hstep1 : M.stepCfg ⟨.prolScanRight, 0, M.initTape []⟩ =
          some ⟨.sim q_start₀ false, 0, setupDoneTape []⟩ := by
        have hc : (M.initTape [] 0).1.isSome = false := by
          simp [OneSidedTM.initTape, hMblank]
        simp only [OneSidedTM.stepCfg, hMstep, tmStep, hc, Bool.false_eq_true, ↓reduceIte,
          decide_true, setupDoneTape, setupTape, List.reverse_nil, List.flatMap_nil,
          List.length_nil, Option.some.injEq, OneSidedTM.Cfg.mk.injEq, true_and]
        funext i
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi, OneSidedTM.initTape, hMblank]
      rw [OneSidedTM.runSteps, hstep0, Option.bind_some, OneSidedTM.runSteps, hstep1,
        Option.bind_some, OneSidedTM.runSteps]
    | cons w0 ws =>
      let w' := w0 :: ws
      have hscan := hprol_scan w' 0 (Nat.zero_le _)
      rw [Nat.sub_zero] at hscan
      have hnz : w'.length ≠ 0 := by simp [w']
      have hturn : M.stepCfg ⟨.prolScanRight, w'.length, M.initTape w'⟩ =
          some ⟨.prolRewind, w'.length - 1, M.initTape w'⟩ := by
        have hc : (M.initTape w' w'.length).1.isSome = false := by
          simp [OneSidedTM.initTape, hMblank]
        simp only [OneSidedTM.stepCfg, hMstep, tmStep, hc, Bool.false_eq_true, ↓reduceIte, hnz,
          decide_false, Function.update_eq_self]
      have hrew := hprol_rewind w' (w'.length - 1)
      have hrew_done : M.stepCfg ⟨.prolRewind, 0, M.initTape w'⟩ =
          some ⟨.findEnd, 0, setupTape w' []⟩ := by
        simp only [OneSidedTM.stepCfg, hMstep, tmStep, decide_true, ↓reduceIte,
          Option.some.injEq, OneSidedTM.Cfg.mk.injEq, true_and]
        funext i
        exact hsetup_init w' i
      obtain ⟨t_setup, hsetup⟩ := hsetup_all w' []
      simp only [List.nil_append] at hsetup
      have hfind_done : M.stepCfg ⟨.findEnd, 0, setupDoneTape w'⟩ =
          some ⟨.sim q_start₀ false, 0, setupDoneTape w'⟩ := by
        have hc : (setupDoneTape w' 0).1.isSome = false := by
          simp [setupDoneTape, setupTape]
        simp only [OneSidedTM.stepCfg, hMstep, tmStep, hc, Bool.false_eq_true, ↓reduceIte,
          decide_true, Function.update_eq_self]
      refine ⟨1 + (w'.length + (1 + ((w'.length - 1) + (1 + (t_setup + 1))))), ?_, ?_⟩
      · simp only [w', List.length_cons]
        omega
      · rw [oneSidedTM_runSteps_add, hrun1, hstep0, Option.bind_some]
        rw [oneSidedTM_runSteps_add, hscan, Option.bind_some]
        rw [oneSidedTM_runSteps_add, hrun1, hturn, Option.bind_some]
        rw [oneSidedTM_runSteps_add, hrew, Option.bind_some]
        rw [oneSidedTM_runSteps_add, hrun1, hrew_done, Option.bind_some]
        rw [oneSidedTM_runSteps_add, hsetup, Option.bind_some]
        change (M.runSteps 1 { state := SimState.findEnd, head := 0, tape := setupDoneTape w' }) = _
        rw [hrun1, hfind_done]
  -- Phase 3: Simulation of M₀ by M
  let TmSimRel : TM0.Cfg Γ_tm0 (TM1to0.Λ' M₁) → M.Cfg → Prop := fun c₀ c =>
    ∃ (q : Q₀) (onLeft : Bool), c.state = .sim q onLeft ∧ q.1 = c₀.q ∧
      ∀ j : ℤ, c₀.Tape.nth j = unfoldTape c.tape (toInt c.head onLeft + j)
  have hsim_init : ∀ w : List Γ₀,
      TmSimRel (@TM0.init _ _ inhΛ0 _ (TM2to1.trInit (Γ := fun _ => PartrecToTM2.Γ')
          PartrecToTM2.K'.main (PartrecToTM2.trList [encodeNat w])))
        ⟨.sim q_start₀ false, 0, setupDoneTape w⟩ := by
    intro w
    refine ⟨q_start₀, false, rfl, rfl, fun j => ?_⟩
    have htr : PartrecToTM2.trNat (encodeNat w) =
        w.flatMap (fun a => fixedBits k (eΓ₀ a).1 ++ [PartrecToTM2.Γ'.bit1]) :=
      encodeNat_trNat eΓ₀ w
    have hrev_tr : (PartrecToTM2.trNat (encodeNat w)).reverse = w.reverse.flatMap revBlock := by
      rw [htr, List.reverse_flatMap]
      congr 1
      funext a
      simp [revBlock]
    have hlist_rev : (PartrecToTM2.trList [encodeNat w]).reverse =
        PartrecToTM2.Γ'.cons :: w.reverse.flatMap revBlock := by
      simp [PartrecToTM2.trList, hrev_tr]
    have hinit_eq : TM2to1.trInit (Γ := fun _ => PartrecToTM2.Γ') PartrecToTM2.K'.main
          (PartrecToTM2.trList [encodeNat w]) =
        tmInit0 :: (w.reverse.flatMap revBlock).map tmSym := by
      simp only [TM2to1.trInit, hlist_rev]
      rfl
    have hzero : toInt 0 false = 0 := rfl
    rw [hzero, zero_add]
    cases j with
    | ofNat m =>
      have hnth : (@TM0.init _ _ inhΛ0 _ (TM2to1.trInit (Γ := fun _ => PartrecToTM2.Γ')
            PartrecToTM2.K'.main (PartrecToTM2.trList [encodeNat w]))).Tape.nth
          (Int.ofNat m) = (tmInit0 :: (w.reverse.flatMap revBlock).map tmSym).getI m := by
        dsimp only [TM0.init, Tape.mk₁, Tape.mk₂]
        rw [hinit_eq]
        cases m <;> simp [Tape.nth]
      rw [hnth]
      cases m with
      | zero =>
        simp [unfoldTape, setupDoneTape, setupTape]
      | succ m =>
        simp only [List.getI_cons_succ, unfoldTape, setupDoneTape, setupTape,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [List.getI_eq_getElem?_getD, List.getElem?_map]
        have hlen : (w.reverse.flatMap revBlock).length =
            (List.map (fun a => (revBlock a).length) w).sum := by
          simp [List.length_flatMap, List.map_reverse, List.sum_reverse]
        by_cases hm : m < (w.reverse.flatMap revBlock).length
        · have hm' : m < (List.map (fun a => (revBlock a).length) w).sum := hlen ▸ hm
          simp [hm']
        · have hm' : ¬ m < (List.map (fun a => (revBlock a).length) w).sum := fun h => hm (hlen.symm ▸ h)
          simp [hm']
    | negSucc m =>
      have hnth : (@TM0.init _ _ inhΛ0 _ (TM2to1.trInit (Γ := fun _ => PartrecToTM2.Γ')
            PartrecToTM2.K'.main (PartrecToTM2.trList [encodeNat w]))).Tape.nth
          (Int.negSucc m) = default := by
        simp [TM0.init, Tape.mk₁, Tape.mk₂, Tape.nth]
      rw [hnth]
      simp [unfoldTape, setupDoneTape, setupTape]
      split_ifs <;> rfl
  have hsim_step : ∀ {c₀ : TM0.Cfg Γ_tm0 (TM1to0.Λ' M₁)} {c : M.Cfg},
      TmSimRel c₀ c →
      match TM0.step M₀ c₀ with
      | none => M.stepCfg c = some ⟨M.accept, c.head, c.tape⟩
      | some c₀' => ∃ c', M.stepCfg c = some c' ∧ TmSimRel c₀' c' := by
    intro c₀ c ⟨q, onLeft, hstate, hq, htape⟩
    have hhead_eq : c₀.Tape.1 =
        (let effLeft := onLeft && !decide (c.head = 0)
         let pair := (c.tape c.head).2.getD (default, default)
         if effLeft then pair.2 else pair.1) := by
      have h0 := htape 0
      rw [Tape.nth_zero, add_zero, unfoldTape_toInt] at h0
      rw [h0]
      cases hc0 : decide (c.head = 0)
      · have hne : c.head ≠ 0 := by simpa using hc0
        simp [hne]
      · have heq : c.head = 0 := by simpa using hc0
        rw [heq]
        simp
    dsimp only [TM0.step]
    rw [← hq, hhead_eq]
    have hstepCfg_some : ∀ (c : M.Cfg) {q' a' d},
        M.step c.state (decide (c.head = 0)) (c.tape c.head) = some (q', a', d) →
        M.stepCfg c = some ⟨q',
          match d with | .left => c.head - 1 | .stay => c.head | .right => c.head + 1,
          Function.update c.tape c.head a'⟩ := fun c q' a' d h => by
      simp only [OneSidedTM.stepCfg, h]
      cases d <;> rfl
    cases hm : M₀ q.1
        (let effLeft := onLeft && !decide (c.head = 0)
         let pair := (c.tape c.head).2.getD (default, default)
         if effLeft then pair.2 else pair.1) with
    | none =>
      have hM : M.step c.state (decide (c.head = 0)) (c.tape c.head) =
          some (.accept, c.tape c.head, .stay) := by
        rw [hMstep, hstate]
        dsimp only [tmStep]
        split
        · rfl
        · rename_i q'₁ stmt₁ h
          exact absurd (hm.symm.trans h) (Option.some_ne_none _).symm
      have hMaccept : M.accept = .accept := rfl
      rw [hstepCfg_some c hM, Function.update_eq_self, hMaccept]
      rfl
    | some val =>
      rcases val with ⟨q', stmt⟩
      simp only [Option.map_some]
      let q'' : Q₀ := ⟨q', hS₀.2 hm q.2⟩
      have hM : M.step c.state (decide (c.head = 0)) (c.tape c.head) =
          (let effLeft := onLeft && !decide (c.head = 0)
           let pair := (c.tape c.head).2.getD (default, default)
           match stmt with
           | .write b =>
             let newPair := if effLeft then (pair.1, b) else (b, pair.2)
             some (.sim q'' effLeft, ((c.tape c.head).1, some newPair), .stay)
           | .move .right =>
             if effLeft then some (.sim q'' true, c.tape c.head, .left)
             else some (.sim q'' false, c.tape c.head, .right)
           | .move .left =>
             if decide (c.head = 0) then some (.sim q'' true, c.tape c.head, .right)
             else if effLeft then some (.sim q'' true, c.tape c.head, .right)
             else some (.sim q'' false, c.tape c.head, .left)) := by
        rw [hMstep, hstate]
        dsimp only [tmStep]
        split
        · rename_i h
          exact absurd (hm.symm.trans h) (Option.some_ne_none _)
        · rename_i q'₁ stmt₁ h
          have heq := h.symm.trans hm
          cases heq
          cases stmt with
          | write _ => rfl
          | move dir => cases dir <;> rfl
      have htm_branch : M.stepCfg c =
          (let effLeft := onLeft && !decide (c.head = 0)
           let pair := (c.tape c.head).2.getD (default, default)
           match stmt with
           | .write b =>
             let newPair := if effLeft then (pair.1, b) else (b, pair.2)
             some ⟨.sim q'' effLeft, c.head,
               Function.update c.tape c.head ((c.tape c.head).1, some newPair)⟩
           | .move .right =>
             if effLeft then some ⟨.sim q'' true, c.head - 1, c.tape⟩
             else some ⟨.sim q'' false, c.head + 1, c.tape⟩
           | .move .left =>
             if decide (c.head = 0) then some ⟨.sim q'' true, c.head + 1, c.tape⟩
             else if effLeft then some ⟨.sim q'' true, c.head + 1, c.tape⟩
             else some ⟨.sim q'' false, c.head - 1, c.tape⟩) := by
        cases stmt with
        | write b => exact hstepCfg_some c hM
        | move dir =>
          cases dir with
          | right =>
            by_cases heff : (onLeft && !decide (c.head = 0)) = true
            · have hM' : M.step c.state (decide (c.head = 0)) (c.tape c.head) =
                  some (.sim q'' true, c.tape c.head, .left) := by
                rw [hM]; dsimp only; rw [ite_eq_left heff]
              rw [hstepCfg_some c hM', Function.update_eq_self]
              dsimp only; rw [ite_eq_left heff]
            · have hM' : M.step c.state (decide (c.head = 0)) (c.tape c.head) =
                  some (.sim q'' false, c.tape c.head, .right) := by
                rw [hM]; dsimp only; rw [ite_eq_right heff]
              rw [hstepCfg_some c hM', Function.update_eq_self]
              dsimp only; rw [ite_eq_right heff]
          | left =>
            by_cases h0 : c.head = 0
            · have hd0 : decide (c.head = 0) = true := decide_eq_true h0
              have hM' : M.step c.state (decide (c.head = 0)) (c.tape c.head) =
                  some (.sim q'' true, c.tape c.head, .right) := by
                rw [hM]; dsimp only; rw [ite_eq_left hd0]
              rw [hstepCfg_some c hM', Function.update_eq_self]
              dsimp only; rw [ite_eq_left hd0]
            · have hd0 : decide (c.head = 0) = false := decide_eq_false h0
              by_cases heff : (onLeft && !decide (c.head = 0)) = true
              · have hM' : M.step c.state (decide (c.head = 0)) (c.tape c.head) =
                    some (.sim q'' true, c.tape c.head, .right) := by
                  rw [hM]; dsimp only; rw [ite_eq_right (by simp [hd0]), ite_eq_left heff]
                rw [hstepCfg_some c hM', Function.update_eq_self]
                dsimp only; rw [ite_eq_right (by simp [hd0]), ite_eq_left heff]
              · have hM' : M.step c.state (decide (c.head = 0)) (c.tape c.head) =
                    some (.sim q'' false, c.tape c.head, .left) := by
                  rw [hM]; dsimp only; rw [ite_eq_right (by simp [hd0]), ite_eq_right heff]
                rw [hstepCfg_some c hM', Function.update_eq_self]
                dsimp only; rw [ite_eq_right (by simp [hd0]), ite_eq_right heff]
      cases stmt with
      | write b =>
        refine ⟨⟨.sim q'' (onLeft && !decide (c.head = 0)), c.head,
          Function.update c.tape c.head
            ((c.tape c.head).1, some (if onLeft && !decide (c.head = 0)
              then (((c.tape c.head).2.getD (default, default)).1, b)
              else (b, ((c.tape c.head).2.getD (default, default)).2)))⟩, ?_, ?_⟩
        · exact htm_branch
        · refine ⟨q'', onLeft && !decide (c.head = 0), rfl, rfl, fun j => ?_⟩
          have hbool : (onLeft && !decide (c.head = 0)) = (onLeft && decide (c.head ≠ 0)) := by
            cases onLeft <;> by_cases h0 : c.head = 0 <;> simp [h0]
          have htoint : toInt c.head (onLeft && !decide (c.head = 0)) = toInt c.head onLeft := by
            simp [toInt, hbool]
          rw [Tape.write_nth, htape j, htoint]
          have hupd := unfoldTape_update c.tape c.head onLeft b (c.tape c.head).1 (toInt c.head onLeft + j)
          simp only [hbool]
          rw [hupd]
          by_cases hj : j = 0
          · subst hj
            simp
          · have hne : toInt c.head onLeft + j ≠ toInt c.head onLeft := by omega
            simp [hj, hne]
      | move dir =>
        cases dir with
        | right =>
          by_cases heff : (onLeft && !decide (c.head = 0)) = true
          · refine ⟨⟨.sim q'' true, c.head - 1, c.tape⟩, ?_, ?_⟩
            · rw [htm_branch]; simp [heff]
            · refine ⟨q'', true, rfl, rfl, fun j => ?_⟩
              rw [Tape.move_right_nth, htape (j + 1)]
              have heff2 : (onLeft && decide (c.head ≠ 0)) = true := by
                cases onLeft
                · simp only [Bool.false_and, Bool.false_eq_true] at heff
                · by_cases h0 : c.head = 0
                  · simp only [Bool.true_and, h0, decide_true, Bool.not_true,
                      Bool.false_eq_true] at heff
                  · simp only [Bool.true_and, decide_eq_true_eq]
                    exact h0
              have hti := toInt_move_right c.head onLeft
              rw [heff2, ite_eq_left rfl] at hti
              dsimp only
              rw [hti, add_assoc, add_comm 1 j]
          · refine ⟨⟨.sim q'' false, c.head + 1, c.tape⟩, ?_, ?_⟩
            · rw [htm_branch]; simp [heff]
            · refine ⟨q'', false, rfl, rfl, fun j => ?_⟩
              rw [Tape.move_right_nth, htape (j + 1)]
              have heff2 : (onLeft && decide (c.head ≠ 0)) = false := by
                cases onLeft
                · rfl
                · by_cases h0 : c.head = 0
                  · simp only [Bool.true_and, decide_eq_false_iff_not, not_not]
                    exact h0
                  · exfalso
                    apply heff
                    simp only [Bool.true_and, h0, decide_false, Bool.not_false]
              have hti := toInt_move_right c.head onLeft
              rw [heff2, ite_eq_right Bool.false_ne_true] at hti
              dsimp only
              rw [hti, add_assoc, add_comm 1 j]
        | left =>
          by_cases h0 : c.head = 0
          · refine ⟨⟨.sim q'' true, c.head + 1, c.tape⟩, ?_, ?_⟩
            · rw [htm_branch]; simp [h0]
            · refine ⟨q'', true, rfl, rfl, fun j => ?_⟩
              rw [Tape.move_left_nth, htape (j - 1)]
              have hti := toInt_move_left c.head onLeft
              rw [ite_eq_left h0, h0] at hti
              rw [h0]
              simp only [Nat.zero_add]
              rw [hti]
              ring_nf
          · by_cases hol : onLeft = true
            · refine ⟨⟨.sim q'' true, c.head + 1, c.tape⟩, ?_, ?_⟩
              · rw [htm_branch]; simp [h0, hol]
              · refine ⟨q'', true, rfl, rfl, fun j => ?_⟩
                rw [Tape.move_left_nth, htape (j - 1)]
                have hti := toInt_move_left c.head onLeft
                rw [ite_eq_right h0, ite_eq_left hol] at hti
                rw [hti]
                ring_nf
            · refine ⟨⟨.sim q'' false, c.head - 1, c.tape⟩, ?_, ?_⟩
              · have hol_f : onLeft = false := Bool.eq_false_iff.mpr hol
                rw [htm_branch]; simp [h0, hol_f]
              · refine ⟨q'', false, rfl, rfl, fun j => ?_⟩
                rw [Tape.move_left_nth, htape (j - 1)]
                have hti := toInt_move_left c.head onLeft
                rw [ite_eq_right h0, ite_eq_right hol] at hti
                rw [hti]
                ring_nf
  have hno_acc : ∀ {c₀ : TM0.Cfg Γ_tm0 (TM1to0.Λ' M₁)} {c : M.Cfg},
      TmSimRel c₀ c → c.state ≠ M.accept := by
    rintro c₀ c ⟨q, onLeft, hstate, _, _⟩ hacc
    rw [hstate] at hacc
    exact absurd hacc (simState_sim_ne_accept q onLeft)
  have hsim_eval : ∀ (c₀ : TM0.Cfg Γ_tm0 (TM1to0.Λ' M₁)) (c : M.Cfg),
      TmSimRel c₀ c →
      ((StateTransition.eval (TM0.step M₀) c₀).Dom ↔
        ∃ t' : ℕ, ∃ cf : M.Cfg, M.runSteps t' c = some cf ∧ cf.state = M.accept) :=
    fun c₀ c hrel =>
      tm0_sim_eval_iff M₀ M TmSimRel (fun _ _ h => hno_acc h)
        (fun _ _ h h0 => by have hs := hsim_step h; rw [h0] at hs; exact hs)
        (fun _ _ _ h h0 => by have hs := hsim_step h; rw [h0] at hs; exact hs)
        c₀ c hrel
  have hlen_ge : ∀ w T, M.AcceptTime w T → 2 * w.length + 1 ≤ T := by
    intro w T ⟨c, hT, hc⟩
    obtain ⟨T_pre, hlen, hpre⟩ := hreach_sim w
    by_contra hlt_not
    have hlt : T < T_pre := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    have hnone : M.runSteps T_pre (M.initCfg w) = none := by
      rw [hd, Nat.add_assoc, oneSidedTM_runSteps_add, hT, Option.bind_some,
        oneSidedTM_runSteps_accept_eq M (d + 1) c hc]
      simp
    rw [hnone] at hpre
    cases hpre
  -- Assemble the 3 required guarantees for `M`
  refine ⟨M, ?_, hlen_ge, ?_⟩
  · intro w
    obtain ⟨T_pre, _, hpre⟩ := hreach_sim w
    have hacc_iff : M.Accepts w ↔
        ∃ t' : ℕ, ∃ cf : M.Cfg,
          M.runSteps t' ⟨.sim q_start₀ false, 0, setupDoneTape w⟩ = some cf ∧
            cf.state = M.accept := by
      constructor
      · rintro ⟨T, c, hT, hc⟩
        by_cases hlt : T < T_pre
        · exfalso
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
          have hnone : M.runSteps T_pre (M.initCfg w) = none := by
            rw [hd, Nat.add_assoc, oneSidedTM_runSteps_add, hT, Option.bind_some,
              oneSidedTM_runSteps_accept_eq M (d + 1) c hc]
            simp
          rw [hnone] at hpre
          cases hpre
        · have hle : T_pre ≤ T := le_of_not_gt hlt
          obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le hle
          rw [oneSidedTM_runSteps_add, hpre, Option.bind_some] at hT
          exact ⟨t', c, hT, hc⟩
      · rintro ⟨t', c, ht', hc⟩
        refine ⟨T_pre + t', c, ?_, hc⟩
        rw [oneSidedTM_runSteps_add, hpre, Option.bind_some, ht']
    rw [hacc_iff, ← hsim_eval _ _ (hsim_init w)]
    have htm0_iff : (StateTransition.eval (TM0.step M₀)
          (@TM0.init _ _ inhΛ0 _ (TM2to1.trInit (Γ := fun _ => PartrecToTM2.Γ')
            PartrecToTM2.K'.main (PartrecToTM2.trList [encodeNat w])))).Dom ↔
        (TM0.eval (Λ := TM1to0.Λ' M₁) M₀
          (TM2to1.trInit (Γ := fun _ => PartrecToTM2.Γ')
            PartrecToTM2.K'.main (PartrecToTM2.trList [encodeNat w]))).Dom := by
      dsimp [TM0.eval]
      rw [part_map_dom]
    rw [htm0_iff, hM₀_dom (encodeNat w), hc_dom_word w]
  · intro w T t cfg hacc ht hrun
    have hT_ge : 2 * w.length + 1 ≤ T := hlen_ge w T hacc
    have h0 : ∃ q' a', M.step M.start true (M.initTape w 0) = some (q', a', .stay) :=
      ⟨.prolScanRight, M.initTape w 0, rfl⟩
    by_cases ht0 : t = 0
    · subst ht0
      simp only [OneSidedTM.runSteps, Option.some.injEq] at hrun
      rw [← hrun]
      simp only [OneSidedTM.initCfg]
      omega
    · have hpos : 0 < t := Nat.pos_of_ne_zero ht0
      have hle := oneSidedTM_head_le_of_step0_stay M w h0 hpos hrun
      omega

end REToOneSidedTM


/-! ### 4. Computable List Combinators -/

section ComputableListHelpers

theorem computable_list_range : Computable List.range := by
  have hrec : Computable (fun n : ℕ =>
      Nat.rec (motive := fun _ => List ℕ) [] (fun i acc => acc ++ [i]) n) :=
    Computable.nat_rec Computable.id (Computable.const [])
      (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.snd)).to₂
  refine hrec.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.rec [] (fun i acc => acc ++ [i]) n ++ [n] = List.range (n + 1)
    rw [ih, List.range_succ]

theorem computable_list_foldl {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} (h : α × σ × β → σ)
    (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable (fun a => (f a).foldl (fun s b => h (a, s, b)) (g a)) := by
  let step : α → ℕ × σ → σ := fun a p =>
    match (f a)[p.1]? with
    | some b => h (a, p.2, b)
    | none => p.2
  have hstep : Computable₂ step := by
    have hopt : Computable (fun p : α × ℕ × σ => (f p.1)[p.2.1]?) :=
      Computable.list_getElem?.comp (hf.comp Computable.fst) (Computable.fst.comp Computable.snd)
    have hnone : Computable (fun p : α × ℕ × σ => p.2.2) :=
      Computable.snd.comp Computable.snd
    have hsome : Computable₂ (fun (p : α × ℕ × σ) (b : β) => h (p.1, p.2.2, b)) :=
      Computable.to₂ <| hh.comp
        (Computable.pair (Computable.fst.comp Computable.fst)
          (Computable.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))
            Computable.snd))
    exact (Computable.option_casesOn hopt hnone hsome).to₂.of_eq fun p => by
      dsimp only [step]
      cases (f p.1)[p.2.1]? <;> rfl
  have hrec : Computable (fun a =>
      Nat.rec (motive := fun _ => σ) (g a) (fun i acc => step a (i, acc)) (f a).length) :=
    Computable.nat_rec (Computable.list_length.comp hf) hg hstep
  refine hrec.of_eq fun a => ?_
  have htake : ∀ n ≤ (f a).length,
      Nat.rec (motive := fun _ => σ) (g a) (fun i acc => step a (i, acc)) n =
        ((f a).take n).foldl (fun s b => h (a, s, b)) (g a) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : n < (f a).length := Nat.lt_of_succ_le hn
      have ih' := ih (Nat.le_of_lt hlt)
      change step a (n, Nat.rec (g a) (fun i acc => step a (i, acc)) n) = _
      dsimp only [step]
      rw [List.getElem?_eq_getElem hlt, ih', List.take_add_one, List.getElem?_eq_getElem hlt,
        Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simpa using htake (f a).length le_rfl

theorem computable_list_foldr {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} (h : α × β × σ → σ)
    (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable (fun a => (f a).foldr (fun b s => h (a, b, s)) (g a)) := by
  have hfold := computable_list_foldl (fun p : α × σ × β => h (p.1, p.2.2, p.2.1))
    (Computable.list_reverse.comp hf) hg
    (hh.comp (Computable.pair Computable.fst
      (Computable.pair (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd))))
  refine hfold.of_eq fun a => ?_
  rw [List.foldl_reverse]

theorem computable_list_map {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} (h : α × β → σ)
    (hf : Computable f) (hh : Computable h) :
    Computable (fun a => (f a).map (fun b => h (a, b))) := by
  have hstep : Computable (fun p : α × β × List σ => h (p.1, p.2.1) :: p.2.2) :=
    Computable.list_cons.comp
      (hh.comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
  have hfold := computable_list_foldr (fun p : α × β × List σ => h (p.1, p.2.1) :: p.2.2)
    hf (Computable.const ([] : List σ)) hstep
  refine hfold.of_eq fun a => ?_
  induction (f a) with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem computable_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} (p : α × β → Bool)
    (hf : Computable f) (hp : Computable p) :
    Computable (fun a => (f a).filter (fun b => p (a, b))) := by
  have hstep : Computable (fun q : α × β × List β =>
      cond (p (q.1, q.2.1)) (q.2.1 :: q.2.2) q.2.2) :=
    Computable.cond
      (hp.comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd)))
      (Computable.list_cons.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  have hfold := computable_list_foldr
    (fun q : α × β × List β => cond (p (q.1, q.2.1)) (q.2.1 :: q.2.2) q.2.2)
    hf (Computable.const ([] : List β)) hstep
  refine hfold.of_eq fun a => ?_
  induction (f a) with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldr_cons, ih]
    cases hb : p (a, b) <;> simp [hb]

theorem computable_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} (p : α × β → Bool)
    (hf : Computable f) (hp : Computable p) :
    Computable (fun a => (f a).all (fun b => p (a, b))) := by
  have hstep : Computable (fun q : α × Bool × β => cond q.2.1 (p (q.1, q.2.2)) false) :=
    Computable.cond (Computable.fst.comp Computable.snd)
      (hp.comp (Computable.pair Computable.fst (Computable.snd.comp Computable.snd)))
      (Computable.const false)
  have hfold := computable_list_foldl
    (fun q : α × Bool × β => cond q.2.1 (p (q.1, q.2.2)) false)
    hf (Computable.const true) hstep
  refine hfold.of_eq fun a => ?_
  have hgen : ∀ (l : List β) (b : Bool),
      l.foldl (fun acc x => cond acc (p (a, x)) false) b = (b && l.all (fun x => p (a, x))) := by
    intro l
    induction l with
    | nil => intro b; cases b <;> rfl
    | cons x l ih =>
      intro b
      cases b
      · simpa using ih false
      · simpa using ih (p (a, x))
  simpa using hgen (f a) true

theorem computable_list_zipWith {α β γ σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]
    {f₁ : α → List β} {f₂ : α → List γ} (h : α × β × γ → σ)
    (hf₁ : Computable f₁) (hf₂ : Computable f₂) (hh : Computable h) :
    Computable (fun a => List.zipWith (fun b c => h (a, b, c)) (f₁ a) (f₂ a)) := by
  let m : α → ℕ := fun a => min (f₁ a).length (f₂ a).length
  have hm : Computable m :=
    Primrec.nat_min.to_comp.comp (Computable.list_length.comp hf₁) (Computable.list_length.comp hf₂)
  let step : α × ℕ × List σ → List σ := fun q =>
    match (f₁ q.1)[q.2.1]?, (f₂ q.1)[q.2.1]? with
    | some x, some y => h (q.1, x, y) :: q.2.2
    | _, _ => q.2.2
  have hstep : Computable step := by
    have ho₁ : Computable (fun q : α × ℕ × List σ => (f₁ q.1)[q.2.1]?) :=
      Computable.list_getElem?.comp (hf₁.comp Computable.fst) (Computable.fst.comp Computable.snd)
    have hn₁ : Computable (fun q : α × ℕ × List σ => q.2.2) :=
      Computable.snd.comp Computable.snd
    have hq1 : Computable (fun qx : (α × ℕ × List σ) × β => qx.1.1) :=
      Computable.fst.comp Computable.fst
    have hq21 : Computable (fun qx : (α × ℕ × List σ) × β => qx.1.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.fst)
    have hq22 : Computable (fun qx : (α × ℕ × List σ) × β => qx.1.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.fst)
    have ho₂ : Computable (fun qx : (α × ℕ × List σ) × β => (f₂ qx.1.1)[qx.1.2.1]?) :=
      Computable.list_getElem?.comp (hf₂.comp hq1) hq21
    have hs₂ : Computable₂ (fun (qx : (α × ℕ × List σ) × β) (y : γ) =>
        h (qx.1.1, qx.2, y) :: qx.1.2.2) :=
      (Computable.list_cons.comp
        (hh.comp (Computable.pair (hq1.comp Computable.fst)
          (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)))
        (hq22.comp Computable.fst)).to₂
    have hs₁ := (Computable.option_casesOn ho₂ hq22 hs₂).to₂
    exact (Computable.option_casesOn ho₁ hn₁ hs₁).of_eq fun q => by
      dsimp only [step]
      cases (f₁ q.1)[q.2.1]? with
      | none => rfl
      | some x => cases (f₂ q.1)[q.2.1]? <;> rfl
  have hfold := computable_list_foldr step (computable_list_range.comp hm)
    (Computable.const ([] : List σ)) hstep
  refine hfold.of_eq fun a => ?_
  have hgen : ∀ (k : ℕ) (l₁ : List β) (l₂ : List γ),
      (List.range k).foldr
        (fun i acc => match l₁[i]?, l₂[i]? with | some x, some y => h (a, x, y) :: acc | _, _ => acc)
        [] =
      (List.zipWith (fun x y => h (a, x, y)) l₁ l₂).take k := by
    intro k
    induction k with
    | zero => intro l₁ l₂; simp
    | succ k ih =>
      intro l₁ l₂
      cases l₁ with
      | nil =>
        have hnil : ∀ (m : ℕ), (List.range m).foldr
            (fun i acc => match ([] : List β)[i]?, l₂[i]? with
              | some x, some y => h (a, x, y) :: acc | _, _ => acc)
            [] = [] := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
            rw [List.range_succ, List.foldr_append]
            simp
        simp
      | cons x l₁ =>
        cases l₂ with
        | nil =>
          have hnil : ∀ (m : ℕ), (List.range m).foldr
              (fun i acc => match (x :: l₁)[i]?, ([] : List γ)[i]? with
                | some x, some y => h (a, x, y) :: acc | _, _ => acc)
              [] = [] := by
            intro m
            induction m with
            | zero => rfl
            | succ m ihm =>
              rw [List.range_succ, List.foldr_append]
              simp
          simp
        | cons y l₂ =>
          have hrange_eq : ∀ n : ℕ, List.range (n + 1) = 0 :: (List.range n).map Nat.succ := by
            intro n
            induction n with
            | zero => rfl
            | succ n ihn =>
              conv_lhs => rw [List.range_succ, ihn]
              conv_rhs => rw [List.range_succ]
              simp
          rw [hrange_eq k, List.foldr_cons, List.foldr_map]
          simpa using ih l₁ l₂
  have hres := hgen (m a) (f₁ a) (f₂ a)
  rw [List.take_of_length_le (by simp [m, List.length_zipWith])] at hres
  exact hres

theorem computable_list_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {i : α → ℕ} {d : α → β}
    (hf : Computable f) (hi : Computable i) (hd : Computable d) :
    Computable (fun a => (f a).getD (i a) (d a)) := by
  exact (Computable.option_getD (Computable.list_getElem?.comp hf hi) hd).of_eq fun a => by
    simp [List.getD_eq_getElem?_getD]

end ComputableListHelpers

end DecidingAbstractFreeness
