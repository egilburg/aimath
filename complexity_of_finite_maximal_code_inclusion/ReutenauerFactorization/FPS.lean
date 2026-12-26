module

public import BoundedCodeFactors.Series

@[expose] public section

/-!
# Formal Power Series (`FPS A R`) for Reutenauer's Factorization Theorem

This module wraps `BoundedCodeFactors.WordSeries A R` in a bundled structure `FPS A R`
with `Semiring`, `Ring`, `SMul`, `Module`, and `Algebra` instances, standard constructors
(`single`, `const`, `alpha`, `char`, `star`, `leftShift`, `lead`), polynomial predicates
and degree (`IsPoly`, `suppFinset`, `deg`), ring homomorphisms (`mapRingHom`, `restrictRingHom`),
and structural lemmas needed for polynomial division and Reutenauer's factorization.
-/

set_option autoImplicit false

namespace ReutenauerFactorization

open BoundedCodeFactors BinaryNonfreeFactorization

section StructureAndInstances

/-- Noncommutative formal power series over alphabet `A` with coefficients in `R`. -/
@[ext]
structure FPS (A R : Type*) where
  coeff : WordSeries A R

variable {A R : Type*}

instance instZeroFPS [Zero R] : Zero (FPS A R) := ⟨⟨wsZero⟩⟩
instance instOneFPS [Zero R] [One R] : One (FPS A R) := ⟨⟨wsOne⟩⟩
instance instAddFPS [Add R] : Add (FPS A R) := ⟨fun F G => ⟨wsAdd F.coeff G.coeff⟩⟩
instance instNegFPS [Neg R] : Neg (FPS A R) := ⟨fun F => ⟨wsNeg F.coeff⟩⟩
instance instSubFPS [Sub R] : Sub (FPS A R) := ⟨fun F G => ⟨wsSub F.coeff G.coeff⟩⟩
instance instMulFPS [AddCommMonoid R] [Mul R] : Mul (FPS A R) := ⟨fun F G => ⟨wsMul F.coeff G.coeff⟩⟩
instance instSMulFPS [Mul R] : SMul R (FPS A R) := ⟨fun r F => ⟨fun w => r * F.coeff w⟩⟩

@[simp]
theorem zero_coeff [Zero R] (w : List A) : (0 : FPS A R).coeff w = 0 := rfl

@[simp]
theorem one_coeff_nil [Zero R] [One R] : (1 : FPS A R).coeff [] = 1 := rfl

@[simp]
theorem one_coeff_cons [Zero R] [One R] (a : A) (w : List A) :
    (1 : FPS A R).coeff (a :: w) = 0 := rfl

@[simp]
theorem one_coeff [Zero R] [One R] (w : List A) :
    (1 : FPS A R).coeff w = if w = [] then 1 else 0 := rfl

@[simp]
theorem add_coeff [Add R] (F G : FPS A R) (w : List A) :
    (F + G).coeff w = F.coeff w + G.coeff w := rfl

@[simp]
theorem neg_coeff [Neg R] (F : FPS A R) (w : List A) :
    (-F).coeff w = -F.coeff w := rfl

@[simp]
theorem sub_coeff [Sub R] (F G : FPS A R) (w : List A) :
    (F - G).coeff w = F.coeff w - G.coeff w := rfl

@[simp]
theorem mul_coeff_nil [NonUnitalNonAssocSemiring R] (F G : FPS A R) :
    (F * G).coeff [] = F.coeff [] * G.coeff [] :=
  wsMul_nil F.coeff G.coeff

@[simp]
theorem mul_coeff [AddCommMonoid R] [Mul R] (F G : FPS A R) (w : List A) :
    (F * G).coeff w = ∑ i : Fin (w.length + 1), F.coeff (w.take i) * G.coeff (w.drop i) := rfl

@[simp]
theorem smul_coeff [Mul R] (r : R) (F : FPS A R) (w : List A) :
    (r • F).coeff w = r * F.coeff w := rfl

instance instAddZeroClassFPS [AddZeroClass R] : AddZeroClass (FPS A R) where
  zero_add F := FPS.ext (zero_wsAdd F.coeff)
  add_zero F := FPS.ext (wsAdd_zero F.coeff)

instance instAddMonoidFPS [AddMonoid R] : AddMonoid (FPS A R) where
  add_assoc F G H := FPS.ext (wsAdd_assoc F.coeff G.coeff H.coeff)
  nsmul n F := ⟨fun w => n • F.coeff w⟩
  nsmul_zero F := FPS.ext (funext fun w => zero_nsmul (F.coeff w))
  nsmul_succ n F := FPS.ext (funext fun w => AddMonoid.nsmul_succ n (F.coeff w))

instance instAddCommMonoidFPS [AddCommMonoid R] : AddCommMonoid (FPS A R) where
  add_comm F G := FPS.ext (wsAdd_comm F.coeff G.coeff)

instance instNonUnitalNonAssocSemiringFPS [NonUnitalNonAssocSemiring R] :
    NonUnitalNonAssocSemiring (FPS A R) where
  left_distrib F G H := FPS.ext (wsMul_add F.coeff G.coeff H.coeff)
  right_distrib F G H := FPS.ext (add_wsMul F.coeff G.coeff H.coeff)
  zero_mul F := FPS.ext (zero_wsMul F.coeff)
  mul_zero F := FPS.ext (wsMul_zero F.coeff)

instance instNonUnitalSemiringFPS [NonUnitalSemiring R] : NonUnitalSemiring (FPS A R) where
  mul_assoc F G H := FPS.ext (wsMul_assoc F.coeff G.coeff H.coeff)

instance instSemiringFPS [Semiring R] : Semiring (FPS A R) where
  one_mul F := FPS.ext (one_wsMul F.coeff)
  mul_one F := FPS.ext (wsMul_one F.coeff)
  npow := npowRec
  natCast n := ⟨fun w => if w = [] then (n : R) else 0⟩
  natCast_zero := by ext w; change (if w = [] then ((0 : ℕ) : R) else 0) = 0; simp
  natCast_succ n := by
    ext w
    change (if w = [] then ((n + 1 : ℕ) : R) else 0) =
      (if w = [] then (n : R) else 0) + (if w = [] then 1 else 0)
    by_cases hw : w = [] <;> simp [hw]

instance instAddGroupFPS [AddGroup R] : AddGroup (FPS A R) where
  sub_eq_add_neg F G := FPS.ext (wsSub_eq_wsAdd_wsNeg F.coeff G.coeff)
  neg_add_cancel F := by ext w; simp
  zsmul z F := ⟨fun w => z • F.coeff w⟩
  zsmul_zero' F := FPS.ext (funext fun w => zero_zsmul (F.coeff w))
  zsmul_succ' n F := FPS.ext (funext fun w => SubNegMonoid.zsmul_succ' n (F.coeff w))
  zsmul_neg' n F := FPS.ext (funext fun w => SubNegMonoid.zsmul_neg' n (F.coeff w))

instance instAddCommGroupFPS [AddCommGroup R] : AddCommGroup (FPS A R) where
  add_comm F G := FPS.ext (wsAdd_comm F.coeff G.coeff)

instance instRingFPS [Ring R] : Ring (FPS A R) where
  intCast z := ⟨fun w => if w = [] then (z : R) else 0⟩
  intCast_ofNat n := by
    ext w
    change (if w = [] then ((n : ℤ) : R) else 0) = (if w = [] then (n : R) else 0)
    simp
  intCast_negSucc n := by
    ext w
    change (if w = [] then (Int.negSucc n : R) else 0) = -(if w = [] then ((n + 1 : ℕ) : R) else 0)
    by_cases hw : w = [] <;> simp [hw]

@[simp]
theorem natCast_coeff [Semiring R] (n : ℕ) (w : List A) :
    (n : FPS A R).coeff w = if w = [] then (n : R) else 0 := rfl

@[simp]
theorem intCast_coeff [Ring R] (z : ℤ) (w : List A) :
    (z : FPS A R).coeff w = if w = [] then (z : R) else 0 := rfl

@[simp]
theorem nsmul_coeff [AddMonoid R] (n : ℕ) (F : FPS A R) (w : List A) :
    (n • F).coeff w = n • F.coeff w := rfl

@[simp]
theorem zsmul_coeff [AddGroup R] (z : ℤ) (F : FPS A R) (w : List A) :
    (z • F).coeff w = z • F.coeff w := rfl

@[simp]
theorem sum_coeff {ι : Type*} [AddCommMonoid R] (s : Finset ι) (f : ι → FPS A R) (w : List A) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance [Semiring R] : Module R (FPS A R) where
  one_smul F := by ext w; simp
  mul_smul r s F := by ext w; simp [mul_assoc]
  smul_zero r := by ext w; simp
  smul_add r F G := by ext w; simp [mul_add]
  add_smul r s F := by ext w; simp [add_mul]
  zero_smul F := by ext w; simp

instance [Semiring R] : IsScalarTower R (FPS A R) (FPS A R) where
  smul_assoc r F G := by
    ext w
    simp [mul_coeff, Finset.mul_sum, mul_assoc]

instance [CommSemiring R] : SMulCommClass R (FPS A R) (FPS A R) where
  smul_comm r F G := by
    ext w
    simp only [smul_coeff, smul_eq_mul, mul_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

instance [CommSemiring R] : Algebra R (FPS A R) where
  algebraMap :=
    { toFun := fun r => ⟨fun w => if w = [] then r else 0⟩
      map_one' := by ext w; simp
      map_mul' := fun r s => by
        ext w
        cases w with
        | nil => simp
        | cons a u =>
          simp only [mul_coeff, List.cons_ne_nil, ↓reduceIte]
          symm
          rw [Finset.sum_eq_zero]
          intro i _
          by_cases hi : i.val = 0
          · have hdrop : (a :: u).drop i ≠ [] := by
              rw [hi]; simp
            simp [hdrop]
          · have htake : (a :: u).take i ≠ [] := by
              intro hnil
              have hlen := congrArg List.length hnil
              simp only [List.length_take, List.length_cons, List.length_nil] at hlen
              omega
            simp [htake]
      map_zero' := by ext w; simp
      map_add' := fun r s => by ext w; by_cases hw : w = [] <;> simp [hw] }
  commutes' r F := by
    ext w
    simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_coeff]
    have hlhs : (∑ i : Fin (w.length + 1),
        (if w.take i = [] then r else 0) * F.coeff (w.drop i)) =
        r * F.coeff w := by
      rw [Finset.sum_eq_single (0 : Fin (w.length + 1))]
      · simp
      · intro i _ hi
        have htake : w.take i ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          simp only [List.length_take, List.length_nil] at hlen
          apply hi; ext; simp only [Fin.val_zero]; omega
        simp [htake]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs : (∑ i : Fin (w.length + 1),
        F.coeff (w.take i) * (if w.drop i = [] then r else 0)) =
        F.coeff w * r := by
      rw [Finset.sum_eq_single (Fin.last w.length)]
      · simp
      · intro i _ hi
        have hdrop : w.drop i ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          simp only [List.length_drop, List.length_nil] at hlen
          apply hi; ext; simp only [Fin.val_last]; omega
        simp [hdrop]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs, hrhs, mul_comm]
  smul_def' r F := by
    ext w
    simp only [smul_coeff, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_coeff]
    symm
    rw [Finset.sum_eq_single (0 : Fin (w.length + 1))]
    · simp
    · intro i _ hi
      have htake : w.take i ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [List.length_take, List.length_nil] at hlen
        apply hi; ext; simp only [Fin.val_zero]; omega
      simp [htake]
    · intro h; exact absurd (Finset.mem_univ _) h

end StructureAndInstances

namespace FPS

variable {A R : Type*}

section Constructors

/-- Single monomial `r • w`. -/
noncomputable def single [Zero R] (w : List A) (r : R) : FPS A R :=
  open Classical in ⟨fun u => if u = w then r else 0⟩

@[simp]
theorem single_coeff [Zero R] (w : List A) (r : R) (u : List A) :
    (single w r).coeff u = by classical exact if u = w then r else 0 := rfl

@[simp]
theorem single_coeff_self [Zero R] (w : List A) (r : R) :
    (single w r).coeff w = r := by
  classical simp

@[simp]
theorem single_coeff_of_ne [Zero R] {w u : List A} (h : u ≠ w) (r : R) :
    (single w r).coeff u = 0 := by
  classical simp [h]

@[simp]
theorem single_zero [Zero R] (w : List A) : (single w (0 : R) : FPS A R) = 0 := by
  classical
  ext u
  simp

theorem single_add [AddMonoid R] (w : List A) (r s : R) :
    single w (r + s) = (single w r : FPS A R) + single w s := by
  classical
  ext u
  by_cases hu : u = w <;> simp [hu]

theorem smul_single [MulZeroClass R] (r s : R) (w : List A) :
    r • (single w s : FPS A R) = single w (r * s) := by
  classical
  ext u
  by_cases hu : u = w <;> simp [hu]

@[simp]
theorem single_nil_one [Zero R] [One R] :
    (single ([] : List A) (1 : R) : FPS A R) = 1 := by
  classical
  ext u
  by_cases hu : u = [] <;> simp [hu]

/-- Constant series `r • []`. -/
noncomputable def const [Zero R] (r : R) : FPS A R :=
  single [] r

@[simp]
theorem const_coeff_nil [Zero R] (r : R) : (const r : FPS A R).coeff [] = r := by
  simp [const]

@[simp]
theorem const_coeff_cons [Zero R] (r : R) (a : A) (w : List A) :
    (const r : FPS A R).coeff (a :: w) = 0 := by
  simp [const]

theorem const_coeff [Zero R] (r : R) (w : List A) :
    (const r : FPS A R).coeff w = by classical exact if w = [] then r else 0 := rfl

@[simp]
theorem const_zero [Zero R] : (const (0 : R) : FPS A R) = 0 := by
  simp [const]

@[simp]
theorem const_one [Zero R] [One R] : (const (1 : R) : FPS A R) = 1 := by
  simp [const]

theorem const_add [AddMonoid R] (r s : R) :
    (const (r + s) : FPS A R) = const r + const s :=
  single_add [] r s

theorem algebraMap_eq_const [CommSemiring R] (r : R) :
    algebraMap R (FPS A R) r = const r := by
  classical
  ext w
  by_cases hw : w = [] <;> simp [const, Algebra.algebraMap_eq_smul_one, hw]

/-- Alphabet sum `A = ∑_{a ∈ A} a`. -/
def alpha [Zero R] [One R] (A : Type*) : FPS A R :=
  ⟨wsAlpha A⟩

@[simp]
theorem alpha_coeff [Zero R] [One R] (w : List A) :
    (alpha A : FPS A R).coeff w = if w.length = 1 then 1 else 0 := rfl

@[simp]
theorem alpha_coeff_nil [Zero R] [One R] :
    (alpha A : FPS A R).coeff [] = 0 := by
  simp

@[simp]
theorem alpha_coeff_singleton [Zero R] [One R] (a : A) :
    (alpha A : FPS A R).coeff [a] = 1 := by
  simp

/-- Characteristic series of a language `L ⊆ A*`. -/
noncomputable def char [Zero R] [One R] (L : Set (List A)) : FPS A R :=
  ⟨wsChar L⟩

theorem char_coeff [Zero R] [One R] (L : Set (List A)) (w : List A) :
    (char L : FPS A R).coeff w = by classical exact if w ∈ L then 1 else 0 := rfl

@[simp]
theorem char_coeff_mem [Zero R] [One R] {L : Set (List A)} {w : List A} (hw : w ∈ L) :
    (char L : FPS A R).coeff w = 1 :=
  wsChar_mem hw

@[simp]
theorem char_coeff_not_mem [Zero R] [One R] {L : Set (List A)} {w : List A} (hw : w ∉ L) :
    (char L : FPS A R).coeff w = 0 :=
  wsChar_not_mem hw

/-- Formal Kleene star `F* = ∑_{k ≥ 0} F^k` for `F` with `F.coeff [] = 0`. -/
def star [Semiring R] (F : FPS A R) : FPS A R :=
  ⟨wsStar F.coeff⟩

@[simp]
theorem star_coeff_nil [Semiring R] (F : FPS A R) :
    F.star.coeff [] = 1 :=
  wsStar_nil F.coeff

theorem star_coeff_cons [Semiring R] (F : FPS A R) (a : A) (u : List A) :
    F.star.coeff (a :: u) =
      ∑ i : Fin (u.length + 1),
        F.coeff ((a :: u).take (i.val + 1)) * F.star.coeff ((a :: u).drop (i.val + 1)) :=
  wsStar_cons F.coeff a u

/-- Left shift `(a⁻¹ F)[w] = F[a :: w]`. -/
def leftShift (a : A) (F : FPS A R) : FPS A R :=
  ⟨fun w => F.coeff (a :: w)⟩

@[simp]
theorem leftShift_coeff (a : A) (F : FPS A R) (w : List A) :
    (leftShift a F).coeff w = F.coeff (a :: w) := rfl

@[simp]
theorem leftShift_zero [Zero R] (a : A) :
    leftShift a (0 : FPS A R) = 0 := by
  ext w; simp

@[simp]
theorem leftShift_add [Add R] (a : A) (F G : FPS A R) :
    leftShift a (F + G) = leftShift a F + leftShift a G := by
  ext w; simp

@[simp]
theorem leftShift_neg [Neg R] (a : A) (F : FPS A R) :
    leftShift a (-F) = -leftShift a F := by
  ext w; simp

@[simp]
theorem leftShift_sub [Sub R] (a : A) (F G : FPS A R) :
    leftShift a (F - G) = leftShift a F - leftShift a G := by
  ext w; simp

@[simp]
theorem leftShift_smul [Mul R] (a : A) (r : R) (F : FPS A R) :
    leftShift a (r • F) = r • leftShift a F := by
  ext w; simp

/-- Predicate that a formal series is a polynomial (finite support). -/
@[reducible]
def IsPoly [Zero R] (F : FPS A R) : Prop :=
  (wsSupport F.coeff).Finite

/-- Finite support of a polynomial. -/
noncomputable def suppFinset [Zero R] {F : FPS A R} (hF : F.IsPoly) : Finset (List A) :=
  hF.toFinset

@[simp]
theorem mem_suppFinset [Zero R] {F : FPS A R} (hF : F.IsPoly) {w : List A} :
    w ∈ suppFinset hF ↔ F.coeff w ≠ 0 := by
  rw [suppFinset, Set.Finite.mem_toFinset]
  rfl

/-- Degree of a series (maximum word length in support for polynomials, `0` otherwise). -/
noncomputable def deg [Zero R] (F : FPS A R) : ℕ :=
  open Classical in if hF : F.IsPoly then (suppFinset hF).sup List.length else 0

/-- Homogeneous leading part of `F` at degree `F.deg`. -/
noncomputable def lead [Zero R] (F : FPS A R) : FPS A R :=
  ⟨fun w => if w.length = deg F then F.coeff w else 0⟩

@[simp]
theorem lead_coeff [Zero R] (F : FPS A R) (w : List A) :
    (lead F).coeff w = if w.length = deg F then F.coeff w else 0 := rfl

/-- Coefficient ring homomorphism `FPS A R →+* FPS A S` induced by `φ : R →+* S`. -/
def mapRingHom {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    FPS A R →+* FPS A S where
  toFun F := ⟨fun w => φ (F.coeff w)⟩
  map_one' := by
    ext w
    by_cases hw : w = [] <;> simp [hw]
  map_mul' F G := by
    ext w
    simp [mul_coeff, map_sum, map_mul]
  map_zero' := by
    ext w
    simp
  map_add' F G := by
    ext w
    simp

@[simp]
theorem mapRingHom_coeff {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (F : FPS A R) (w : List A) :
    (mapRingHom φ F).coeff w = φ (F.coeff w) := rfl

/-- Alphabet restriction ring homomorphism `FPS A R →+* FPS B R` induced by `ι : B → A`. -/
def restrictRingHom {A B R : Type*} [Semiring R] (ι : B → A) :
    FPS A R →+* FPS B R where
  toFun F := ⟨fun w => F.coeff (w.map ι)⟩
  map_one' := by
    ext w
    cases w <;> simp
  map_mul' F G := by
    ext w
    simp only [mul_coeff]
    rw [List.length_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [List.map_take, List.map_drop]
  map_zero' := by
    ext w
    simp
  map_add' F G := by
    ext w
    simp

@[simp]
theorem restrictRingHom_coeff {A B R : Type*} [Semiring R] (ι : B → A)
    (F : FPS A R) (w : List B) :
    (restrictRingHom ι F).coeff w = F.coeff (w.map ι) := rfl

end Constructors

section StarBridges

theorem one_sub_mul_star [Ring R] {F : FPS A R} (h0 : F.coeff [] = 0) :
    (1 - F) * F.star = 1 :=
  FPS.ext (wsOne_sub_wsMul_wsStar h0)

theorem star_mul_one_sub [Ring R] {F : FPS A R} (h0 : F.coeff [] = 0) :
    F.star * (1 - F) = 1 :=
  FPS.ext (wsStar_wsMul_wsOne_sub h0)

theorem one_sub_alpha_mul_char_univ [Ring R] :
    (1 - alpha A : FPS A R) * char Set.univ = 1 := by
  ext w
  change wsMul (wsSub wsOne (wsAlpha A)) (wsChar Set.univ) w = (wsOne : WordSeries A R) w
  rw [sub_wsMul, one_wsMul, wsSub_apply, wsAlpha_wsMul_apply]
  cases w with
  | nil => simp
  | cons a u => simp

theorem char_univ_mul_one_sub_alpha [Ring R] :
    char Set.univ * (1 - alpha A : FPS A R) = 1 := by
  ext w
  change wsMul (wsChar Set.univ) (wsSub wsOne (wsAlpha A)) w = (wsOne : WordSeries A R) w
  rw [wsMul_sub, wsMul_one, wsSub_apply, wsMul_wsAlpha_apply]
  cases w with
  | nil => simp
  | cons a u => simp

theorem star_char_of_isCode [Semiring R] {C : Set (List A)} (hC : IsCode C) :
    (char C : FPS A R).star = char (WordMonoid C) :=
  FPS.ext (wsStar_wsChar_of_isCode hC)

end StarBridges

section MultiplicationHelpers

theorem single_mul_coeff [Semiring R] (u : List A) (r : R) (F : FPS A R) (w : List A) :
    (single u r * F).coeff w = by
      classical exact if u <+: w then r * F.coeff (w.drop u.length) else 0 := by
  classical
  rw [mul_coeff]
  by_cases hpre : u <+: w
  · rw [ite_eq_left hpre]
    have hlen : u.length ≤ w.length := hpre.length_le
    let k : Fin (w.length + 1) := ⟨u.length, Nat.lt_succ_of_le hlen⟩
    have hsum : (∑ i : Fin (w.length + 1),
        (single u r).coeff (w.take i) * F.coeff (w.drop i)) =
        (single u r).coeff (w.take k) * F.coeff (w.drop k) := by
      refine Finset.sum_eq_single k (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
      have hne : w.take i ≠ u := by
        intro heq
        have hlen_eq := congrArg List.length heq
        rw [List.length_take, Nat.min_eq_left (Nat.lt_succ_iff.mp i.isLt)] at hlen_eq
        apply hi
        ext
        exact hlen_eq
      rw [single_coeff_of_ne hne, zero_mul]
    rw [hsum]
    have htake : w.take k = u := by
      rcases hpre with ⟨s, rfl⟩
      simp [k]
    rw [htake, single_coeff_self]
  · rw [ite_eq_right hpre]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : w.take i ≠ u := by
      intro heq
      apply hpre
      rw [← heq]
      exact List.take_prefix i w
    rw [single_coeff_of_ne hne, zero_mul]

@[simp]
theorem single_mul_append_coeff [Semiring R] (u : List A) (r : R) (F : FPS A R) (v : List A) :
    (single u r * F).coeff (u ++ v) = r * F.coeff v := by
  classical
  rw [single_mul_coeff, ite_eq_left (List.prefix_append u v), List.drop_left]

@[simp]
theorem single_singleton_mul_nil [Semiring R] (a : A) (r : R) (F : FPS A R) :
    (single [a] r * F).coeff [] = 0 := by
  classical
  rw [single_mul_coeff, ite_eq_right]
  intro h
  have := h.length_le
  simp at this

theorem single_singleton_mul_cons [Semiring R] (a b : A) (r : R) (F : FPS A R) (w : List A) :
    (single [a] r * F).coeff (b :: w) = by
      classical exact if a = b then r * F.coeff w else 0 := by
  classical
  rw [single_mul_coeff]
  by_cases hab : a = b
  · subst hab
    simp [List.prefix_iff_eq_take]
  · have hpre : ¬ ([a] <+: b :: w) := by
      rintro ⟨s, hs⟩
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hs
      exact hab hs.1
    simp [hpre, hab]

theorem mul_single_coeff [Semiring R] (F : FPS A R) (v : List A) (r : R) (w : List A) :
    (F * single v r).coeff w = by
      classical exact if v <:+ w then F.coeff (w.take (w.length - v.length)) * r else 0 := by
  classical
  rw [mul_coeff]
  by_cases hsuf : v <:+ w
  · rw [ite_eq_left hsuf]
    have hlen : v.length ≤ w.length := hsuf.length_le
    let k : Fin (w.length + 1) := ⟨w.length - v.length, by omega⟩
    have hsum : (∑ i : Fin (w.length + 1),
        F.coeff (w.take i) * (single v r).coeff (w.drop i)) =
        F.coeff (w.take k) * (single v r).coeff (w.drop k) := by
      refine Finset.sum_eq_single k (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
      have hne : w.drop i ≠ v := by
        intro heq
        have hlen_eq := congrArg List.length heq
        rw [List.length_drop] at hlen_eq
        apply hi
        ext
        dsimp [k]
        omega
      rw [single_coeff_of_ne hne, mul_zero]
    rw [hsum]
    have hdrop : w.drop k = v := by
      rcases hsuf with ⟨p, rfl⟩
      simp [k]
    rw [hdrop, single_coeff_self]
  · rw [ite_eq_right hsuf]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : w.drop i ≠ v := by
      intro heq
      apply hsuf
      rw [← heq]
      exact List.drop_suffix i w
    rw [single_coeff_of_ne hne, mul_zero]

@[simp]
theorem mul_single_append_coeff [Semiring R] (F : FPS A R) (u v : List A) (r : R) :
    (F * single v r).coeff (u ++ v) = F.coeff u * r := by
  classical
  rw [mul_single_coeff, ite_eq_left (List.suffix_append u v)]
  simp [List.length_append]

theorem single_mul_single [Semiring R] (u v : List A) (r s : R) :
    (single u r : FPS A R) * single v s = single (u ++ v) (r * s) := by
  classical
  ext w
  rw [single_mul_coeff]
  by_cases hpre : u <+: w
  · rw [ite_eq_left hpre, single_coeff, single_coeff]
    rcases hpre with ⟨t, rfl⟩
    simp only [List.drop_left, List.append_cancel_left_eq]
    by_cases htv : t = v <;> simp [htv]
  · rw [ite_eq_right hpre, single_coeff, ite_eq_right]
    intro heq
    subst heq
    exact hpre (List.prefix_append u v)

theorem single_one_mul_mul_single_one_coeff [Semiring R]
    (u v : List A) (F : FPS A R) (w : List A) :
    (single u (1 : R) * F * single v 1).coeff w = by
      classical exact
        if u <+: w ∧ v <:+ w.drop u.length
        then F.coeff ((w.drop u.length).take (w.length - u.length - v.length))
        else 0 := by
  classical
  rw [mul_single_coeff]
  by_cases hcond : u <+: w ∧ v <:+ w.drop u.length
  · rcases hcond with ⟨hpre, hsuf_drop⟩
    have hsuf : v <:+ w := hsuf_drop.trans (List.drop_suffix u.length w)
    rw [ite_eq_left hsuf, single_mul_coeff]
    have hlen_v : v.length ≤ (w.drop u.length).length := hsuf_drop.length_le
    rw [List.length_drop] at hlen_v
    have hpre_take : u <+: w.take (w.length - v.length) := by
      rcases hpre with ⟨s, hs⟩
      have hlen_s : v.length ≤ s.length := by
        rw [← hs, List.length_append] at hlen_v
        omega
      refine ⟨s.take (w.length - v.length - u.length), ?_⟩
      have htake_u : u.take ((u ++ s).length - v.length) = u :=
        List.take_of_length_le (by rw [List.length_append]; omega)
      rw [← hs, List.take_append, htake_u]
    rw [ite_eq_left hpre_take, ite_eq_left ⟨hpre, hsuf_drop⟩, one_mul, mul_one]
    congr 1
    rw [List.drop_take]
    congr 1
    omega
  · rw [ite_eq_right hcond]
    by_cases hsuf : v <:+ w
    · rw [ite_eq_left hsuf, single_mul_coeff, mul_one, ite_eq_right]
      intro hpre_take
      apply hcond
      have hpre : u <+: w := hpre_take.trans (List.take_prefix _ w)
      refine ⟨hpre, ?_⟩
      have htake_len : u.length ≤ (w.take (w.length - v.length)).length := hpre_take.length_le
      rw [List.length_take] at htake_len
      have hv_le : v.length ≤ w.length := hsuf.length_le
      rcases hsuf with ⟨p, hp⟩
      have hp_eq : w.take (w.length - v.length) = p := by
        rw [← hp]
        simp [List.length_append]
      have hu_pref_p : u <+: p := by rwa [← hp_eq]
      rcases hu_pref_p with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hp_eq' : u ++ (q ++ v) = w := by
        rw [← List.append_assoc, hq, hp]
      have hd := congrArg (List.drop u.length) hp_eq'
      simpa using hd
    · rw [ite_eq_right hsuf]

theorem alpha_mul_coeff [Semiring R] (F : FPS A R) (w : List A) :
    (alpha A * F).coeff w = if w = [] then 0 else F.coeff w.tail :=
  wsAlpha_wsMul_apply F.coeff w

@[simp]
theorem alpha_mul_coeff_nil [Semiring R] (F : FPS A R) :
    (alpha A * F).coeff [] = 0 := by
  rw [alpha_mul_coeff]; simp

@[simp]
theorem alpha_mul_coeff_cons [Semiring R] (F : FPS A R) (a : A) (w : List A) :
    (alpha A * F).coeff (a :: w) = F.coeff w := by
  rw [alpha_mul_coeff]; simp

theorem mul_alpha_coeff [Semiring R] (F : FPS A R) (w : List A) :
    (F * alpha A).coeff w = if w = [] then 0 else F.coeff w.dropLast :=
  wsMul_wsAlpha_apply F.coeff w

theorem const_mul [Semiring R] (r : R) (F : FPS A R) :
    const r * F = r • F := by
  ext w
  rw [const, single_mul_coeff]
  simp

theorem mul_const_comm [CommSemiring R] (F : FPS A R) (r : R) :
    F * const r = r • F := by
  ext w
  rw [const, mul_single_coeff]
  simp [mul_comm]

end MultiplicationHelpers

section PolynomialsAndDegree

theorem isPoly_zero [Zero R] : (0 : FPS A R).IsPoly := by
  change (wsSupport (wsZero : WordSeries A R)).Finite
  have : wsSupport (wsZero : WordSeries A R) = ∅ := by
    ext w; simp
  rw [this]
  exact Set.finite_empty

theorem isPoly_one [Zero R] [One R] : (1 : FPS A R).IsPoly := by
  change (wsSupport (wsOne : WordSeries A R)).Finite
  refine Set.Finite.subset (Set.finite_singleton []) ?_
  intro w hw
  by_contra hne
  simp only [Set.mem_singleton_iff] at hne
  exact hw (by simp [wsOne_apply, hne])

theorem isPoly_single [Zero R] (w : List A) (r : R) : (single w r : FPS A R).IsPoly := by
  refine Set.Finite.subset (Set.finite_singleton w) ?_
  intro u hu
  by_contra hne
  exact hu (single_coeff_of_ne hne r)

theorem isPoly_const [Zero R] (r : R) : (const r : FPS A R).IsPoly :=
  isPoly_single [] r

theorem isPoly_alpha [Fintype A] [Zero R] [One R] : (alpha A : FPS A R).IsPoly := by
  have hsub : wsSupport (alpha A : FPS A R).coeff ⊆ Set.range (fun a : A => [a]) := by
    intro w hw
    rcases w with _ | ⟨a, _ | ⟨b, u⟩⟩
    · simp at hw
    · exact ⟨a, rfl⟩
    · simp at hw
  exact (Set.finite_range _).subset hsub

theorem isPoly_char_of_finite [Zero R] [One R] {L : Set (List A)} (hL : L.Finite) :
    (char L : FPS A R).IsPoly := by
  refine hL.subset ?_
  intro w hw
  by_contra hmem
  exact hw (char_coeff_not_mem hmem)

theorem IsPoly.add [AddZeroClass R] {F G : FPS A R} (hF : F.IsPoly) (hG : G.IsPoly) :
    (F + G).IsPoly :=
  (hF.union hG).subset (wsSupport_wsAdd_subset F.coeff G.coeff)

theorem IsPoly.neg [AddGroup R] {F : FPS A R} (hF : F.IsPoly) : (-F).IsPoly := by
  change (wsSupport (wsNeg F.coeff)).Finite
  rw [wsSupport_wsNeg]
  exact hF

theorem IsPoly.sub [AddGroup R] {F G : FPS A R} (hF : F.IsPoly) (hG : G.IsPoly) :
    (F - G).IsPoly :=
  (hF.union hG).subset (wsSupport_wsSub_subset F.coeff G.coeff)

theorem IsPoly.mul [NonUnitalSemiring R] {F G : FPS A R} (hF : F.IsPoly) (hG : G.IsPoly) :
    (F * G).IsPoly :=
  (hF.image2 (· ++ ·) hG).subset (wsSupport_wsMul_subset F.coeff G.coeff)

theorem IsPoly.smul [MulZeroClass R] (r : R) {F : FPS A R} (hF : F.IsPoly) :
    (r • F).IsPoly := by
  refine hF.subset ?_
  intro w hw h0
  exact hw (by simp [h0])

theorem isPoly_sum {ι : Type*} [Semiring R] (s : Finset ι) {f : ι → FPS A R}
    (hf : ∀ i ∈ s, (f i).IsPoly) : (∑ i ∈ s, f i).IsPoly := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPoly_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsPoly.leftShift [Zero R] (a : A) {F : FPS A R} (hF : F.IsPoly) :
    (leftShift a F).IsPoly := by
  have hinj : Function.Injective (List.cons a) := fun _ _ h => (List.cons.inj h).2
  refine (hF.preimage hinj.injOn).subset ?_
  intro w hw
  exact hw

theorem IsPoly.lead [Zero R] {F : FPS A R} (hF : F.IsPoly) : F.lead.IsPoly := by
  refine hF.subset ?_
  intro w hw
  simp only [mem_wsSupport, lead_coeff] at hw ⊢
  split_ifs at hw <;> simp_all

theorem IsPoly.mapRingHom {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {F : FPS A R} (hF : F.IsPoly) : (mapRingHom φ F).IsPoly := by
  refine hF.subset ?_
  intro w hw h0
  exact hw (by simp [h0])

theorem IsPoly.restrictRingHom {A B R : Type*} [Semiring R] {ι : B → A}
    (hι : Function.Injective ι) {F : FPS A R} (hF : F.IsPoly) :
    (restrictRingHom ι F).IsPoly := by
  have hinj : Function.Injective (List.map ι) := List.map_injective_iff.mpr hι
  refine (hF.preimage hinj.injOn).subset ?_
  intro w hw
  exact hw

theorem coeff_eq_zero_of_deg_lt [Zero R] {F : FPS A R} (hF : F.IsPoly)
    {w : List A} (hw : deg F < w.length) : F.coeff w = 0 := by
  by_contra hne
  have hmem : w ∈ suppFinset hF := (mem_suppFinset hF).mpr hne
  have hle : w.length ≤ (suppFinset hF).sup List.length := Finset.le_sup hmem
  have hdeg : deg F = (suppFinset hF).sup List.length := dite_eq_left hF
  omega

theorem isPoly_iff_exists_deg_bound [Fintype A] [Zero R] {F : FPS A R} :
    F.IsPoly ↔ ∃ N : ℕ, ∀ w : List A, N < w.length → F.coeff w = 0 := by
  constructor
  · intro hF
    exact ⟨deg F, fun w hw => coeff_eq_zero_of_deg_lt hF hw⟩
  · rintro ⟨N, hN⟩
    have hsub : wsSupport F.coeff ⊆
        ⋃ k ∈ Finset.range (N + 1), Set.range (List.ofFn : (Fin k → A) → List A) := by
      intro w hw
      have hle : w.length ≤ N := by
        by_contra hlt
        exact hw (hN w (Nat.lt_of_not_ge hlt))
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_range]
      refine ⟨w.length, Nat.lt_succ_of_le hle, fun i => w[i], ?_⟩
      simp
    refine (Finset.finite_toSet _ |>.biUnion fun k _ => Set.finite_range _).subset hsub

theorem exists_word_length_eq_deg [Zero R] {F : FPS A R} (hF : F.IsPoly) (hne : F ≠ 0) :
    ∃ w : List A, w.length = deg F ∧ F.coeff w ≠ 0 := by
  have hnonempty : (suppFinset hF).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    ext w
    by_contra hw
    have hw' : F.coeff w ≠ 0 := hw
    have : w ∈ suppFinset hF := (mem_suppFinset hF).mpr hw'
    rw [hempty] at this
    simp at this
  obtain ⟨w, hw_mem, hw_sup⟩ := (suppFinset hF).exists_mem_eq_sup hnonempty List.length
  refine ⟨w, ?_, (mem_suppFinset hF).mp hw_mem⟩
  rw [deg, dite_eq_left hF, hw_sup]

theorem lead_ne_zero [Zero R] {F : FPS A R} (hF : F.IsPoly) (hne : F ≠ 0) :
    lead F ≠ 0 := by
  obtain ⟨w, hlen, hw⟩ := exists_word_length_eq_deg hF hne
  intro h0
  have := congrArg (fun G : FPS A R => G.coeff w) h0
  simp [hlen, hw] at this

theorem deg_le_of_forall_coeff_eq_zero [Zero R] {F : FPS A R} {N : ℕ}
    (h : ∀ w : List A, N < w.length → F.coeff w = 0) : deg F ≤ N := by
  classical
  by_cases hF : F.IsPoly
  · rw [deg, dite_eq_left hF]
    refine Finset.sup_le fun w hw => ?_
    by_contra hlt
    exact ((mem_suppFinset hF).mp hw) (h w (Nat.lt_of_not_ge hlt))
  · rw [deg, dite_eq_right hF]
    exact Nat.zero_le N

@[simp]
theorem deg_zero [Zero R] : deg (0 : FPS A R) = 0 :=
  Nat.eq_zero_of_le_zero (deg_le_of_forall_coeff_eq_zero fun _ _ => rfl)

@[simp]
theorem deg_one [Zero R] [One R] : deg (1 : FPS A R) = 0 := by
  refine Nat.eq_zero_of_le_zero (deg_le_of_forall_coeff_eq_zero fun w hw => ?_)
  cases w with
  | nil => simp at hw
  | cons a u => simp

@[simp]
theorem deg_const [Zero R] (r : R) : deg (const r : FPS A R) = 0 := by
  refine Nat.eq_zero_of_le_zero (deg_le_of_forall_coeff_eq_zero fun w hw => ?_)
  cases w with
  | nil => simp at hw
  | cons a u => simp

theorem deg_single [Zero R] {w : List A} {r : R} (hr : r ≠ 0) :
    deg (single w r : FPS A R) = w.length := by
  apply le_antisymm
  · refine deg_le_of_forall_coeff_eq_zero fun u hu => ?_
    exact single_coeff_of_ne (fun h => by subst h; omega) r
  · have hmem : w ∈ suppFinset (isPoly_single w r) :=
      (mem_suppFinset (isPoly_single w r)).mpr (by simp [hr])
    have hle := Finset.le_sup (f := List.length) hmem
    rw [deg, dite_eq_left (isPoly_single w r)]
    exact hle

theorem deg_alpha [Fintype A] [Nonempty A] [Semiring R] [Nontrivial R] :
    deg (alpha A : FPS A R) = 1 := by
  apply le_antisymm
  · refine deg_le_of_forall_coeff_eq_zero fun w hw => ?_
    simp [show w.length ≠ 1 by omega]
  · obtain ⟨a⟩ := ‹Nonempty A›
    have hmem : [a] ∈ suppFinset (isPoly_alpha (A := A) (R := R)) :=
      (mem_suppFinset (isPoly_alpha (A := A) (R := R))).mpr (by simp)
    have hle := Finset.le_sup (f := List.length) hmem
    simpa [deg, dite_eq_left (isPoly_alpha (A := A) (R := R))] using hle

theorem deg_one_sub_alpha [Fintype A] [Nonempty A] [Ring R] [Nontrivial R] :
    deg (1 - alpha A : FPS A R) = 1 := by
  have hpoly : (1 - alpha A : FPS A R).IsPoly := isPoly_one.sub isPoly_alpha
  apply le_antisymm
  · refine deg_le_of_forall_coeff_eq_zero fun w hw => ?_
    rcases w with _ | ⟨a, _ | ⟨b, u⟩⟩
    · simp at hw
    · simp at hw
    · simp
  · obtain ⟨a⟩ := ‹Nonempty A›
    have hne : (1 - alpha A : FPS A R).coeff [a] ≠ 0 := by simp
    have hmem : [a] ∈ suppFinset hpoly := (mem_suppFinset hpoly).mpr hne
    have hle := Finset.le_sup (f := List.length) hmem
    simpa [deg, dite_eq_left hpoly] using hle

theorem deg_add_le [AddZeroClass R] {F G : FPS A R} (hF : F.IsPoly) (hG : G.IsPoly) :
    deg (F + G) ≤ max (deg F) (deg G) := by
  refine deg_le_of_forall_coeff_eq_zero fun w hw => ?_
  have hwF : deg F < w.length := lt_of_le_of_lt (le_max_left _ _) hw
  have hwG : deg G < w.length := lt_of_le_of_lt (le_max_right _ _) hw
  simp [coeff_eq_zero_of_deg_lt hF hwF, coeff_eq_zero_of_deg_lt hG hwG]

theorem deg_neg [AddGroup R] (F : FPS A R) : deg (-F) = deg F := by
  classical
  by_cases hF : F.IsPoly
  · have hneg : (-F).IsPoly := hF.neg
    have hset : suppFinset hneg = suppFinset hF := by
      ext w; simp
    rw [deg, dite_eq_left hneg, deg, dite_eq_left hF, hset]
  · have hneg : ¬ (-F).IsPoly := by
      intro h
      apply hF
      rw [← neg_neg F]
      exact h.neg
    rw [deg, dite_eq_right hneg, deg, dite_eq_right hF]

theorem deg_sub_le [AddGroup R] {F G : FPS A R} (hF : F.IsPoly) (hG : G.IsPoly) :
    deg (F - G) ≤ max (deg F) (deg G) := by
  refine deg_le_of_forall_coeff_eq_zero fun w hw => ?_
  have hwF : deg F < w.length := lt_of_le_of_lt (le_max_left _ _) hw
  have hwG : deg G < w.length := lt_of_le_of_lt (le_max_right _ _) hw
  simp [coeff_eq_zero_of_deg_lt hF hwF, coeff_eq_zero_of_deg_lt hG hwG]

theorem deg_smul_le [MulZeroClass R] (r : R) {F : FPS A R} (hF : F.IsPoly) :
    deg (r • F) ≤ deg F := by
  refine deg_le_of_forall_coeff_eq_zero fun w hw => ?_
  simp [coeff_eq_zero_of_deg_lt hF hw]

theorem deg_lead_le [Zero R] (F : FPS A R) : deg (lead F) ≤ deg F := by
  refine deg_le_of_forall_coeff_eq_zero fun w hw => ?_
  simp [show w.length ≠ deg F by omega]

theorem deg_sub_lead_lt [AddGroup R] {F : FPS A R} (hF : F.IsPoly) (hdeg : 1 ≤ deg F) :
    deg (F - lead F) < deg F := by
  refine lt_of_le_of_lt (deg_le_of_forall_coeff_eq_zero fun w hw => ?_) (by omega : deg F - 1 < deg F)
  have hge : deg F ≤ w.length := by omega
  by_cases heq : w.length = deg F
  · simp [heq]
  · have hlt : deg F < w.length := lt_of_le_of_ne hge (Ne.symm heq)
    simp [coeff_eq_zero_of_deg_lt hF hlt, heq]

theorem eq_const_of_deg_zero [Zero R] {F : FPS A R} (hF : F.IsPoly) (hdeg : deg F = 0) :
    F = const (F.coeff []) := by
  ext w
  cases w with
  | nil => simp
  | cons a u =>
    have hw : deg F < (a :: u).length := by simp [hdeg]
    simp [coeff_eq_zero_of_deg_lt hF hw]

theorem mul_coeff_append_of_deg [Semiring R] {F G : FPS A R} (hFp : F.IsPoly) (hGp : G.IsPoly)
    {u v : List A} (hu : u.length = deg F) (hv : v.length = deg G) :
    (F * G).coeff (u ++ v) = F.coeff u * G.coeff v := by
  rw [mul_coeff]
  let k : Fin ((u ++ v).length + 1) := ⟨u.length, by simp⟩
  have hsum : (∑ i : Fin ((u ++ v).length + 1),
      F.coeff ((u ++ v).take i) * G.coeff ((u ++ v).drop i)) =
      F.coeff ((u ++ v).take k) * G.coeff ((u ++ v).drop k) := by
    refine Finset.sum_eq_single k (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)
    have hne : i.val ≠ u.length := fun heq => hi (Fin.ext heq)
    have hi_le : i.val ≤ (u ++ v).length := Nat.lt_succ_iff.mp i.isLt
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdrop_len : deg G < ((u ++ v).drop i).length := by
        simp only [List.length_drop, List.length_append]
        omega
      rw [coeff_eq_zero_of_deg_lt hGp hdrop_len, mul_zero]
    · have htake_len : deg F < ((u ++ v).take i).length := by
        rw [List.length_take_of_le hi_le]
        omega
      rw [coeff_eq_zero_of_deg_lt hFp htake_len, zero_mul]
  rw [hsum]
  simp [k]

theorem mul_ne_zero [Ring R] [IsDomain R] {F G : FPS A R}
    (hFp : F.IsPoly) (hGp : G.IsPoly) (hF : F ≠ 0) (hG : G ≠ 0) : F * G ≠ 0 := by
  obtain ⟨u, hu, hFu⟩ := exists_word_length_eq_deg hFp hF
  obtain ⟨v, hv, hGv⟩ := exists_word_length_eq_deg hGp hG
  intro h0
  have heq := congrArg (fun H : FPS A R => H.coeff (u ++ v)) h0
  rw [mul_coeff_append_of_deg hFp hGp hu hv, zero_coeff] at heq
  exact _root_.mul_ne_zero hFu hGv heq

theorem deg_mul [Ring R] [IsDomain R] {F G : FPS A R}
    (hFp : F.IsPoly) (hGp : G.IsPoly) (hF : F ≠ 0) (hG : G ≠ 0) :
    deg (F * G) = deg F + deg G := by
  apply le_antisymm
  · refine deg_le_of_forall_coeff_eq_zero fun w hw => ?_
    rw [mul_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : deg F < i.val
    · have htake : deg F < (w.take i).length := by
        rw [List.length_take]
        have := Nat.lt_succ_iff.mp i.isLt
        omega
      rw [coeff_eq_zero_of_deg_lt hFp htake, zero_mul]
    · have hdrop : deg G < (w.drop i).length := by
        rw [List.length_drop]
        omega
      rw [coeff_eq_zero_of_deg_lt hGp hdrop, mul_zero]
  · obtain ⟨u, hu, hFu⟩ := exists_word_length_eq_deg hFp hF
    obtain ⟨v, hv, hGv⟩ := exists_word_length_eq_deg hGp hG
    have hmul_ne : (F * G).coeff (u ++ v) ≠ 0 := by
      rw [mul_coeff_append_of_deg hFp hGp hu hv]
      exact _root_.mul_ne_zero hFu hGv
    have hmem : u ++ v ∈ suppFinset (hFp.mul hGp) :=
      (mem_suppFinset (hFp.mul hGp)).mpr hmul_ne
    have hle := Finset.le_sup (f := List.length) hmem
    calc
      deg F + deg G = u.length + v.length := by rw [hu, hv]
      _ = (u ++ v).length := (List.length_append).symm
      _ ≤ (suppFinset (hFp.mul hGp)).sup List.length := hle
      _ = deg (F * G) := by rw [deg, dite_eq_left (hFp.mul hGp)]

end PolynomialsAndDegree

section LeftShiftLemmas

theorem leftShift_mul_of_nil_zero [Semiring R] (a : A) {f : FPS A R}
    (hf0 : f.coeff [] = 0) (E : FPS A R) :
    leftShift a (f * E) = leftShift a f * E := by
  ext w
  rw [leftShift_coeff, mul_coeff, mul_coeff,
    Fin.sum_univ_eq_sum_range (fun i => f.coeff ((a :: w).take i) * E.coeff ((a :: w).drop i)),
    List.length_cons, Finset.sum_range_succ', List.take_zero, hf0, zero_mul, add_zero,
    Fin.sum_univ_eq_sum_range (fun i => (leftShift a f).coeff (w.take i) * E.coeff (w.drop i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem eq_sum_single_mul_leftShift [Fintype A] [Semiring R] {h : FPS A R}
    (hh0 : h.coeff [] = 0) :
    h = ∑ a : A, single [a] 1 * leftShift a h := by
  classical
  ext w
  rw [sum_coeff]
  cases w with
  | nil =>
    rw [hh0, Finset.sum_eq_zero]
    intro a _
    simp
  | cons b u =>
    have hsingle : ∀ a : A, (single [a] (1 : R) * leftShift a h).coeff (b :: u) =
        if a = b then h.coeff (b :: u) else 0 := by
      intro a
      rw [single_singleton_mul_cons]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    simp_rw [hsingle]
    rw [Finset.sum_eq_single b (fun a _ hab => ite_eq_right hab) (fun hmem => absurd (Finset.mem_univ _) hmem)]
    simp

theorem deg_leftShift_lt [Zero R] {h : FPS A R} (hhp : h.IsPoly)
    (hh0 : h.coeff [] = 0) (hne : h ≠ 0) (a : A) :
    deg (leftShift a h) < deg h := by
  have hdeg_pos : 1 ≤ deg h := by
    by_contra hlt
    have hdeg0 : deg h = 0 := by omega
    have hconst := eq_const_of_deg_zero hhp hdeg0
    rw [hh0, const_zero] at hconst
    exact hne hconst
  refine lt_of_le_of_lt (deg_le_of_forall_coeff_eq_zero fun w hw => ?_)
    (by omega : deg h - 1 < deg h)
  rw [leftShift_coeff]
  exact coeff_eq_zero_of_deg_lt hhp (by simp; omega)

theorem exists_leftShift_ne_zero [Zero R] {h : FPS A R}
    (hh0 : h.coeff [] = 0) (hne : h ≠ 0) :
    ∃ a : A, leftShift a h ≠ 0 := by
  have hex : ∃ w : List A, h.coeff w ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (FPS.ext (funext fun w => by simp [hall w]))
  rcases hex with ⟨w, hw⟩
  cases w with
  | nil => exact absurd hh0 hw
  | cons a u =>
    refine ⟨a, fun h0 => hw ?_⟩
    have := congrArg (fun F : FPS A R => F.coeff u) h0
    simpa using this

end LeftShiftLemmas

end FPS

end ReutenauerFactorization
