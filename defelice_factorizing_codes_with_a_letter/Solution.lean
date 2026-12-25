module

public import DeFeliceLetterCode

@[expose] public section

set_option autoImplicit false

/-!
# Solution for `defelice_factorizing_codes_with_a_letter`

Defines the exact vocabulary of `Challenge.lean` (byte-identical) and proves
all 9 headline declarations listed in `comparator.json` directly from the
ported `DeFeliceLetterCode` library, with zero `sorry` and only the standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace DeFeliceLetterCodePalomar

section WordAndSeriesFoundations

variable {A : Type*}

/-- A set `X` of words is a (uniquely decipherable) code if every word in `X` is nonempty
and every concatenation of words in `X` has a unique factorization into words of `X`. -/
def IsCode (X : Set (List A)) : Prop :=
  (∀ x ∈ X, x ≠ []) ∧
    ∀ ws₁ ws₂ : List (List A),
      (∀ x ∈ ws₁, x ∈ X) → (∀ x ∈ ws₂, x ∈ X) → ws₁.flatten = ws₂.flatten → ws₁ = ws₂

/-- A prefix code is a set of nonempty words in which no codeword is a prefix of another. -/
def IsPrefixCode (X : Set (List A)) : Prop :=
  (∀ x ∈ X, x ≠ []) ∧ ∀ x ∈ X, ∀ y ∈ X, x <+: y → x = y

/-- A suffix code is a set of nonempty words in which no codeword is a suffix of another. -/
def IsSuffixCode (X : Set (List A)) : Prop :=
  (∀ x ∈ X, x ≠ []) ∧ ∀ x ∈ X, ∀ y ∈ X, x <:+ y → x = y

/-- A code `C ⊆ A⁺` is maximal over `A` if no strictly larger code over `A` contains it. -/
def IsMaximalCode (C : Set (List A)) : Prop :=
  IsCode C ∧ ∀ C' : Set (List A), IsCode C' → C ⊆ C' → C' = C

/-- Noncommutative formal power series over alphabet `A` with integer coefficients. -/
abbrev WordSeries (A : Type*) : Type _ :=
  List A → ℤ

/-- Identity series `1` (coefficient `1` at `[]`, `0` elsewhere). -/
def wsOne : WordSeries A :=
  fun w => if w = [] then 1 else 0

/-- Pointwise sum `F + G` of integer formal series. -/
def wsAdd (F G : WordSeries A) : WordSeries A :=
  fun w => F w + G w

/-- Pointwise difference `F - G` of integer formal series. -/
def wsSub (F G : WordSeries A) : WordSeries A :=
  fun w => F w - G w

/-- Characteristic series `char L` of a language `L ⊆ A*`. -/
noncomputable def wsChar (L : Set (List A)) : WordSeries A :=
  by classical exact fun w => if w ∈ L then 1 else 0

/-- Alphabet sum `∑_{a ∈ A} a` (characteristic series of length-`1` words). -/
def wsAlpha (A : Type*) : WordSeries A :=
  fun w => if w.length = 1 then 1 else 0

/-- Single monomial `c · u`. -/
noncomputable def wsSingle (u : List A) (c : ℤ) : WordSeries A :=
  by classical exact fun w => if w = u then c else 0

/-- Cauchy product `(F * G)[w] = ∑_{i = 0}^{|w|} F[w[:i]] * G[w[i:]]`. -/
def wsMul (F G : WordSeries A) : WordSeries A :=
  fun w => ∑ i : Fin (w.length + 1), F (w.take i) * G (w.drop i)

/-- Support `{w | F w ≠ 0}` of a formal series `F`. -/
def wsSupport (F : WordSeries A) : Set (List A) :=
  {w | F w ≠ 0}

/-- A formal series is a polynomial if its support is finite. -/
def IsPoly (F : WordSeries A) : Prop :=
  (wsSupport F).Finite

/-- Concatenation lift of a token word `ws : List T` along a morphism `φ : T → List A`. -/
def wordLift {T A : Type*} (φ : T → List A) (ws : List T) : List A :=
  (ws.map φ).flatten

/-- Normalized integral factorization: polynomials `P, Q ∈ ℤ⟨A⟩` with `P [] = Q [] = 1`
and `char C - 1 = P * (alpha A - 1) * Q`. -/
def IsFactorization (C : Set (List A)) (P Q : WordSeries A) : Prop :=
  IsPoly P ∧ IsPoly Q ∧ P [] = 1 ∧ Q [] = 1 ∧
    wsSub (wsChar C) wsOne = wsMul (wsMul P (wsSub (wsAlpha A) wsOne)) Q

/-- Normalized positive factorization (`P ≥ 0`, `Q ≥ 0`). -/
def IsPosFactorization (C : Set (List A)) (P Q : WordSeries A) : Prop :=
  IsFactorization C P Q ∧ (∀ w, 0 ≤ P w) ∧ (∀ w, 0 ≤ Q w)

/-- `C` admits a normalized positive factorization. -/
def PosFactorizing (C : Set (List A)) : Prop :=
  ∃ P Q, IsPosFactorization C P Q

/-- Parameterized factorization predicate (`posOnly = true` positive, `posOnly = false` integral). -/
def Factorizes (posOnly : Bool) (C : Set (List A)) (P Q : WordSeries A) : Prop :=
  IsFactorization C P Q ∧ (posOnly = true → (∀ w, 0 ≤ P w) ∧ (∀ w, 0 ≤ Q w))

universe u

/-- Inductive closure of finite maximal prefix and suffix codes under composition and
shared-factor substitution in both orientations (`posOnly = true` uses nonnegative shared
factors; `posOnly = false` allows integral shared factors). -/
inductive Generated (posOnly : Bool) : ∀ {A : Type u}, Set (List A) → Prop where
  | basePrefix {A : Type u} {C : Set (List A)} :
      C.Finite → IsMaximalCode C → IsPrefixCode C → Generated posOnly C
  | baseSuffix {A : Type u} {C : Set (List A)} :
      C.Finite → IsMaximalCode C → IsSuffixCode C → Generated posOnly C
  | comp {A T : Type u} (φ : T → List A) (hφ : Function.Injective φ)
      {X : Set (List T)} (hX : Generated posOnly X)
      (hY : Generated posOnly (Set.range φ)) :
      Generated posOnly (wordLift φ '' X)
  | substRight {A : Type u} {C' D : Set (List A)} {w : List A}
      (hw : w ∈ C') (hC' : Generated posOnly C') (hD : Generated posOnly D)
      (hfact : ∃ P' P_D S : WordSeries A,
        Factorizes posOnly C' P' S ∧ Factorizes posOnly D P_D S) :
      Generated posOnly ((C' \ {w}) ∪ (fun d => w ++ d) '' D)
  | substLeft {A : Type u} {C' D : Set (List A)} {w : List A}
      (hw : w ∈ C') (hC' : Generated posOnly C') (hD : Generated posOnly D)
      (hfact : ∃ P S' S_D : WordSeries A,
        Factorizes posOnly C' P S' ∧ Factorizes posOnly D P S_D) :
      Generated posOnly ((C' \ {w}) ∪ (fun d => d ++ w) '' D)

end WordAndSeriesFoundations

section BinaryWitnessDefinitions

/-- Canonical binary alphabet `{a, b}` for the 13-word witness. -/
inductive BinLet : Type
  | a
  | b
  deriving DecidableEq

/-- Left factor `P = 1 + b + b³ a` of the 13-word binary witness. -/
noncomputable def P₁₃ : WordSeries BinLet :=
  wsAdd (wsAdd wsOne (wsSingle [.b] 1)) (wsSingle [.b, .b, .b, .a] 1)

/-- Right factor `S = 1 + ba + aba + baba` of the 13-word binary witness. -/
noncomputable def S₁₃ : WordSeries BinLet :=
  wsAdd
    (wsAdd (wsAdd wsOne (wsSingle [.b, .a] 1)) (wsSingle [.a, .b, .a] 1))
    (wsSingle [.b, .a, .b, .a] 1)

/-- The 13-word binary maximal code `C₁₃` defined by `char C₁₃ = 1 + P₁₃ (a + b - 1) S₁₃`. -/
def C₁₃ : Set (List BinLet) :=
  {w | wsAdd wsOne (wsMul (wsMul P₁₃ (wsSub (wsAlpha BinLet) wsOne)) S₁₃) w = 1}

/-- The 13 printed codewords of `C₁₃` in the table of Section 3, grouped by `b`-count. -/
def C₁₃_words : List (List BinLet) :=
  [ [.a]
  , [.a, .a, .b, .a]
  , [.a, .b, .a, .b, .a]
  , [.b, .a, .a, .b, .a]
  , [.b, .b]
  , [.b, .a, .b, .a, .b, .a]
  , [.b, .b, .a, .b, .a]
  , [.b, .b, .b, .a, .a]
  , [.b, .b, .b, .a, .a, .a, .b, .a]
  , [.b, .b, .b, .a, .b]
  , [.b, .b, .b, .a, .a, .b, .a, .b, .a]
  , [.b, .b, .b, .a, .b, .b, .a]
  , [.b, .b, .b, .a, .b, .b, .a, .b, .a]
  ]

end BinaryWitnessDefinitions

section LibraryBridges

private theorem isCode_iff {A : Type*} {X : Set (List A)} :
    IsCode X ↔ BinaryNonfreeFactorization.IsCode X := Iff.rfl

private theorem isPrefixCode_iff {A : Type*} {X : Set (List A)} :
    IsPrefixCode X ↔ BinaryNonfreeFactorization.IsPrefixCode X := Iff.rfl

private theorem isSuffixCode_iff {A : Type*} {X : Set (List A)} :
    IsSuffixCode X ↔ BinaryNonfreeFactorization.IsSuffixCode X := Iff.rfl

private theorem isMaximalCode_iff {A : Type*} {C : Set (List A)} :
    IsMaximalCode C ↔ BoundedCodeFactors.IsMaximalCode C := Iff.rfl

private theorem isFactorization_iff {A : Type*} {C : Set (List A)} {P Q : WordSeries A} :
    IsFactorization C P Q ↔ DeFeliceLetterCode.IsFactorization C ⟨P⟩ ⟨Q⟩ := by
  constructor
  · rintro ⟨hP, hQ, hP0, hQ0, heq⟩
    refine ⟨hP, hQ, hP0, hQ0, ?_⟩
    exact ReutenauerFactorization.FPS.ext heq
  · rintro ⟨hP, hQ, hP0, hQ0, heq⟩
    refine ⟨hP, hQ, hP0, hQ0, ?_⟩
    funext w
    exact congrArg (fun F : ReutenauerFactorization.FPS A ℤ => F.coeff w) heq

private theorem isPosFactorization_iff {A : Type*} {C : Set (List A)} {P Q : WordSeries A} :
    IsPosFactorization C P Q ↔ DeFeliceLetterCode.IsPosFactorization C ⟨P⟩ ⟨Q⟩ := by
  constructor
  · rintro ⟨hf, hP, hQ⟩
    exact ⟨isFactorization_iff.mp hf, hP, hQ⟩
  · rintro ⟨hf, hP, hQ⟩
    exact ⟨isFactorization_iff.mpr hf, hP, hQ⟩

private theorem posFactorizing_iff {A : Type*} {C : Set (List A)} :
    PosFactorizing C ↔ DeFeliceLetterCode.PosFactorizing C := by
  constructor
  · rintro ⟨P, Q, h⟩
    exact ⟨⟨P⟩, ⟨Q⟩, isPosFactorization_iff.mp h⟩
  · rintro ⟨P, Q, h⟩
    exact ⟨P.coeff, Q.coeff, isPosFactorization_iff.mpr h⟩

private theorem factorizes_iff {posOnly : Bool} {A : Type*} {C : Set (List A)} {P Q : WordSeries A} :
    Factorizes posOnly C P Q ↔ DeFeliceLetterCode.Factorizes posOnly C ⟨P⟩ ⟨Q⟩ := by
  constructor
  · rintro ⟨hf, hp⟩
    exact ⟨isFactorization_iff.mp hf, hp⟩
  · rintro ⟨hf, hp⟩
    exact ⟨isFactorization_iff.mpr hf, hp⟩

private theorem generated_iff.{u} {posOnly : Bool} {A : Type u} {C : Set (List A)} :
    Generated posOnly C ↔ DeFeliceLetterCode.Generated posOnly C := by
  constructor
  · intro h
    induction h with
    | basePrefix hfin hmax hpre =>
      exact DeFeliceLetterCode.Generated.basePrefix hfin hmax hpre
    | baseSuffix hfin hmax hsuf =>
      exact DeFeliceLetterCode.Generated.baseSuffix hfin hmax hsuf
    | comp φ hφ _ _ ihX ihY =>
      exact DeFeliceLetterCode.Generated.comp φ hφ ihX ihY
    | substRight hw _ _ hfact ihC' ihD =>
      rcases hfact with ⟨P', P_D, S, h1, h2⟩
      exact DeFeliceLetterCode.Generated.substRight hw ihC' ihD
        ⟨⟨P'⟩, ⟨P_D⟩, ⟨S⟩, factorizes_iff.mp h1, factorizes_iff.mp h2⟩
    | substLeft hw _ _ hfact ihC' ihD =>
      rcases hfact with ⟨P, S', S_D, h1, h2⟩
      exact DeFeliceLetterCode.Generated.substLeft hw ihC' ihD
        ⟨⟨P⟩, ⟨S'⟩, ⟨S_D⟩, factorizes_iff.mp h1, factorizes_iff.mp h2⟩
  · intro h
    induction h with
    | basePrefix hfin hmax hpre =>
      exact Generated.basePrefix hfin hmax hpre
    | baseSuffix hfin hmax hsuf =>
      exact Generated.baseSuffix hfin hmax hsuf
    | comp φ hφ _ _ ihX ihY =>
      exact Generated.comp φ hφ ihX ihY
    | substRight hw _ _ hfact ihC' ihD =>
      rcases hfact with ⟨P', P_D, S, h1, h2⟩
      exact Generated.substRight hw ihC' ihD
        ⟨P'.coeff, P_D.coeff, S.coeff, factorizes_iff.mpr h1, factorizes_iff.mpr h2⟩
    | substLeft hw _ _ hfact ihC' ihD =>
      rcases hfact with ⟨P, S', S_D, h1, h2⟩
      exact Generated.substLeft hw ihC' ihD
        ⟨P.coeff, S'.coeff, S_D.coeff, factorizes_iff.mpr h1, factorizes_iff.mpr h2⟩

private def binLetEquiv : BinLet ≃ DeFeliceLetterCode.BinLet where
  toFun
    | .a => .a
    | .b => .b
  invFun
    | .a => .a
    | .b => .b
  left_inv c := by cases c <;> rfl
  right_inv c := by cases c <;> rfl

private theorem map_binLetEquiv_symm_map (w : List BinLet) :
    (w.map binLetEquiv).map binLetEquiv.symm = w := by
  simp

private theorem map_binLetEquiv_map_symm (w : List DeFeliceLetterCode.BinLet) :
    (w.map binLetEquiv.symm).map binLetEquiv = w := by
  simp

private def seriesToLib (F : WordSeries BinLet) :
    ReutenauerFactorization.FPS DeFeliceLetterCode.BinLet ℤ :=
  ⟨fun w => F (w.map binLetEquiv.symm)⟩

private theorem seriesToLib_wsOne :
    seriesToLib wsOne = (1 : ReutenauerFactorization.FPS DeFeliceLetterCode.BinLet ℤ) := by
  ext w
  cases w <;> rfl

private theorem seriesToLib_wsAlpha :
    seriesToLib (wsAlpha BinLet) =
      (ReutenauerFactorization.FPS.alpha DeFeliceLetterCode.BinLet :
        ReutenauerFactorization.FPS DeFeliceLetterCode.BinLet ℤ) := by
  ext w
  simp [seriesToLib, wsAlpha]

private theorem seriesToLib_wsAdd (F G : WordSeries BinLet) :
    seriesToLib (wsAdd F G) = seriesToLib F + seriesToLib G := by
  ext w; rfl

private theorem seriesToLib_wsSub (F G : WordSeries BinLet) :
    seriesToLib (wsSub F G) = seriesToLib F - seriesToLib G := by
  ext w; rfl

private theorem seriesToLib_wsSingle (u : List BinLet) (c : ℤ) :
    seriesToLib (wsSingle u c) =
      ReutenauerFactorization.FPS.single (u.map binLetEquiv) c := by
  classical
  ext w
  simp only [seriesToLib, wsSingle, ReutenauerFactorization.FPS.single_coeff]
  have hiff : w.map binLetEquiv.symm = u ↔ w = u.map binLetEquiv := by
    constructor
    · intro h; rw [← h, map_binLetEquiv_map_symm]
    · intro h; rw [h, map_binLetEquiv_symm_map]
  simp [hiff]

private theorem seriesToLib_wsMul (F G : WordSeries BinLet) :
    seriesToLib (wsMul F G) = seriesToLib F * seriesToLib G := by
  ext w
  simp only [seriesToLib, wsMul, ReutenauerFactorization.mul_coeff]
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
  simp [List.map_take, List.map_drop]

private theorem seriesToLib_P₁₃ : seriesToLib P₁₃ = DeFeliceLetterCode.P₁₃ := by
  unfold P₁₃ DeFeliceLetterCode.P₁₃
  rw [seriesToLib_wsAdd, seriesToLib_wsAdd, seriesToLib_wsOne,
    seriesToLib_wsSingle, seriesToLib_wsSingle]
  rfl

private theorem seriesToLib_S₁₃ : seriesToLib S₁₃ = DeFeliceLetterCode.S₁₃ := by
  unfold S₁₃ DeFeliceLetterCode.S₁₃
  rw [seriesToLib_wsAdd, seriesToLib_wsAdd, seriesToLib_wsAdd, seriesToLib_wsOne,
    seriesToLib_wsSingle, seriesToLib_wsSingle, seriesToLib_wsSingle]
  rfl

private theorem mem_C₁₃_iff (w : List BinLet) :
    w ∈ C₁₃ ↔ w.map binLetEquiv ∈ DeFeliceLetterCode.C₁₃ := by
  have hseries :
      seriesToLib (wsAdd wsOne (wsMul (wsMul P₁₃ (wsSub (wsAlpha BinLet) wsOne)) S₁₃)) =
        1 + DeFeliceLetterCode.P₁₃ *
          (ReutenauerFactorization.FPS.alpha DeFeliceLetterCode.BinLet - 1) *
          DeFeliceLetterCode.S₁₃ := by
    rw [seriesToLib_wsAdd, seriesToLib_wsOne, seriesToLib_wsMul, seriesToLib_wsMul,
      seriesToLib_wsSub, seriesToLib_wsAlpha, seriesToLib_wsOne, seriesToLib_P₁₃, seriesToLib_S₁₃]
  have hcoeff := congrArg
    (fun F : ReutenauerFactorization.FPS DeFeliceLetterCode.BinLet ℤ =>
      F.coeff (w.map binLetEquiv)) hseries
  simpa [seriesToLib, C₁₃, DeFeliceLetterCode.C₁₃] using Iff.of_eq (congrArg (· = 1) hcoeff)

private theorem image_C₁₃_eq :
    List.map binLetEquiv '' C₁₃ = DeFeliceLetterCode.C₁₃ := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (mem_C₁₃_iff u).mp hu
  · intro hw
    refine ⟨w.map binLetEquiv.symm, (mem_C₁₃_iff _).mpr ?_, map_binLetEquiv_map_symm w⟩
    simpa using hw

private theorem C₁₃_eq_image_symm :
    C₁₃ = List.map binLetEquiv.symm '' DeFeliceLetterCode.C₁₃ := by
  ext w
  constructor
  · intro hw
    exact ⟨w.map binLetEquiv, (mem_C₁₃_iff w).mp hw, map_binLetEquiv_symm_map w⟩
  · rintro ⟨u, hu, rfl⟩
    exact (mem_C₁₃_iff _).mpr (by simpa using hu)

private theorem seriesToLib_wsChar_C₁₃ :
    seriesToLib (wsChar C₁₃) = ReutenauerFactorization.FPS.char DeFeliceLetterCode.C₁₃ := by
  classical
  ext w
  simp only [seriesToLib, wsChar, ReutenauerFactorization.FPS.char_coeff]
  have hiff : w.map binLetEquiv.symm ∈ C₁₃ ↔ w ∈ DeFeliceLetterCode.C₁₃ := by
    rw [mem_C₁₃_iff, map_binLetEquiv_map_symm]
  simp [hiff]

private theorem seriesToLib_isPoly {F : WordSeries BinLet} (hF : IsPoly F) :
    (seriesToLib F).IsPoly := by
  have hinj : Function.Injective (List.map binLetEquiv.symm) :=
    List.map_injective_iff.mpr binLetEquiv.symm.injective
  exact hF.preimage hinj.injOn

private theorem seriesToLib_inj {F G : WordSeries BinLet}
    (h : seriesToLib F = seriesToLib G) : F = G := by
  funext w
  have hc := congrArg
    (fun H : ReutenauerFactorization.FPS DeFeliceLetterCode.BinLet ℤ =>
      H.coeff (w.map binLetEquiv)) h
  simpa [seriesToLib] using hc

end LibraryBridges

section HeadlineClaims

universe u

/-- **Theorem 1 (`thm:main`, complete statement)**: Over every finite alphabet of size `q ≥ 2`,
the smallest positively factorizing code outside the class generated from prefix and suffix
codes by composition and shared-factor substitution (in both positive and integral regimes,
with both orientations) has `1 + 12(q - 1)` codewords, attained with every prescribed letter,
while every finite maximal positively factorizing code with fewer than `1 + 12(q - 1)` codewords
(with or without a letter codeword) is generated in both regimes. Over a unary alphabet (`q = 1`),
the singleton is the only code containing the letter. -/
theorem theorem_1_main :
    (∀ (A : Type u) [Fintype A], 2 ≤ Fintype.card A →
      (∀ a₀ : A, ∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧
        [a₀] ∈ C ∧ C.ncard = 1 + 12 * (Fintype.card A - 1) ∧
        ¬ Generated true C ∧ ¬ Generated false C) ∧
      (∀ C : Set (List A), C.Finite → IsMaximalCode C → PosFactorizing C →
        C.ncard < 1 + 12 * (Fintype.card A - 1) →
        Generated true C ∧ Generated false C)) ∧
    (∀ (A : Type u) [Fintype A], Fintype.card A = 1 → ∀ a₀ : A, ∀ C : Set (List A),
      IsCode C → [a₀] ∈ C →
        C = {[a₀]} ∧ C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧ Generated true C) := by
  obtain ⟨hge, hunary⟩ := DeFeliceLetterCode.thm_main.{u}
  refine ⟨?_, ?_⟩
  · intro A _ hq
    obtain ⟨hatt, hlb⟩ := hge A hq
    refine ⟨?_, ?_⟩
    · intro a₀
      obtain ⟨C, hfin, hmax, hpf, ha₀, hnc, hnpos, hnsig⟩ := hatt a₀
      exact ⟨C, hfin, isMaximalCode_iff.mpr hmax, posFactorizing_iff.mpr hpf, ha₀, hnc,
        fun h => hnpos (generated_iff.mp h), fun h => hnsig (generated_iff.mp h)⟩
    · intro C hfin hmax hpf hlt
      obtain ⟨hpos, hsig⟩ :=
        hlb C hfin (isMaximalCode_iff.mp hmax) (posFactorizing_iff.mp hpf) hlt
      exact ⟨generated_iff.mpr hpos, generated_iff.mpr hsig⟩
  · intro A _ h1 a₀ C hC ha
    obtain ⟨heq, hfin, hmax, hpf, hgen⟩ := hunary A h1 a₀ C (isCode_iff.mp hC) ha
    exact ⟨heq, hfin, isMaximalCode_iff.mpr hmax, posFactorizing_iff.mpr hpf,
      generated_iff.mpr hgen⟩

/-- **Theorem 1 (general sharp minimum for `q ≥ 2`)**: Prescribed-letter attainment at
`1 + 12(q - 1)` and universal lower bound below `1 + 12(q - 1)` for all positively factorizing
codes over every finite alphabet of size `q ≥ 2`. -/
theorem theorem_1_sharp_minimum {A : Type u} [Fintype A] (hq : 2 ≤ Fintype.card A) :
    (∀ a₀ : A, ∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧
      [a₀] ∈ C ∧ C.ncard = 1 + 12 * (Fintype.card A - 1) ∧
      ¬ Generated true C ∧ ¬ Generated false C) ∧
    (∀ C : Set (List A), C.Finite → IsMaximalCode C → PosFactorizing C →
      C.ncard < 1 + 12 * (Fintype.card A - 1) →
      Generated true C ∧ Generated false C) :=
  theorem_1_main.1 A hq

/-- **Theorem 1 (binary specialization, `q = 2`)**: Exact minimum `13` over every 2-letter
alphabet, attained by a letter-containing witness outside both generation regimes. -/
theorem theorem_1_binary_sharp_minimum {A : Type u} [Fintype A] (hcard : Fintype.card A = 2) :
    (∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧
      (∃ a : A, [a] ∈ C) ∧ C.ncard = 13 ∧ ¬ Generated true C ∧ ¬ Generated false C) ∧
    (∀ C : Set (List A), C.Finite → IsMaximalCode C → PosFactorizing C →
      (∃ a : A, [a] ∈ C) → C.ncard < 13 → Generated true C ∧ Generated false C) := by
  obtain ⟨hatt, hlb⟩ := DeFeliceLetterCode.thm_binary_sharp_minimum hcard
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hfin, hmax, hpf, hlet, hnc, hnpos, hnsig⟩ := hatt
    exact ⟨C, hfin, isMaximalCode_iff.mpr hmax, posFactorizing_iff.mpr hpf, hlet, hnc,
      fun h => hnpos (generated_iff.mp h), fun h => hnsig (generated_iff.mp h)⟩
  · intro C hfin hmax hpf hlet hlt
    obtain ⟨hpos, hsig⟩ :=
      hlb C hfin (isMaximalCode_iff.mp hmax) (posFactorizing_iff.mp hpf) hlet hlt
    exact ⟨generated_iff.mpr hpos, generated_iff.mpr hsig⟩

/-- **Theorem 1 / Section 5 (prescribed-letter minimizing witness)**: For every finite alphabet
of size `q ≥ 2` and every prescribed letter `a₀`, there is a finite maximal positively
factorizing code of size `1 + 12(q - 1)` containing `[a₀]` that cannot be generated in either
the positive or the integral substitution regime. -/
theorem theorem_1_prescribed_letter {A : Type u} [Fintype A] (hq : 2 ≤ Fintype.card A) (a₀ : A) :
    ∃ C : Set (List A), C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧
      [a₀] ∈ C ∧ C.ncard = 1 + 12 * (Fintype.card A - 1) ∧
      ¬ Generated true C ∧ ¬ Generated false C :=
  (theorem_1_sharp_minimum hq).1 a₀

/-- **Theorem 1 / Section 5 (unary case, `q = 1`)**: Over a unary alphabet, any code containing
the sole letter is the singleton code, which is finite, maximal, positively factorizing, and
positively generated. -/
theorem theorem_1_unary {A : Type u} [Fintype A] (hcard : Fintype.card A = 1)
    (a₀ : A) {C : Set (List A)} (hC : IsCode C) (ha : [a₀] ∈ C) :
    C = {[a₀]} ∧ C.Finite ∧ IsMaximalCode C ∧ PosFactorizing C ∧ Generated true C :=
  theorem_1_main.2 A hcard a₀ C hC ha

/-- **Section 3 (13-word binary witness)**: The displayed 13-word code `C₁₃` matches the printed
table, is finite, maximal, positively factorizing, contains `[a]`, has 13 codewords, is neither
prefix nor suffix, and lies outside both `Generated true` and `Generated false`. -/
theorem binary_witness_13 :
    C₁₃ = {w | w ∈ C₁₃_words} ∧
      C₁₃.Finite ∧ IsMaximalCode C₁₃ ∧ PosFactorizing C₁₃ ∧
      [BinLet.a] ∈ C₁₃ ∧ C₁₃.ncard = 13 ∧
      ¬ IsPrefixCode C₁₃ ∧ ¬ IsSuffixCode C₁₃ ∧
      ¬ Generated true C₁₃ ∧ ¬ Generated false C₁₃ := by
  have hwords : C₁₃ = {w | w ∈ C₁₃_words} := by
    ext w
    rw [mem_C₁₃_iff, DeFeliceLetterCode.C₁₃_eq_words]
    have hmap : C₁₃_words.map (List.map binLetEquiv) = DeFeliceLetterCode.C₁₃_words := rfl
    simp only [Set.mem_ofPred_eq, ← hmap, List.mem_map]
    constructor
    · rintro ⟨u, hu, heq⟩
      have hinj : Function.Injective (List.map binLetEquiv) :=
        List.map_injective_iff.mpr binLetEquiv.injective
      exact hinj heq ▸ hu
    · intro hw
      exact ⟨w, hw, rfl⟩
  have hfin : C₁₃.Finite := by
    rw [C₁₃_eq_image_symm]
    exact DeFeliceLetterCode.C₁₃_finite.image _
  have hmax : IsMaximalCode C₁₃ := by
    rw [isMaximalCode_iff, C₁₃_eq_image_symm]
    refine ⟨DeFeliceLetterCode.C₁₃_isMaximalCode.1.image_map binLetEquiv.symm.injective, ?_⟩
    intro C' hC' hsub
    have hsub2 : DeFeliceLetterCode.C₁₃ ⊆ List.map binLetEquiv '' C' := by
      intro u hu
      exact ⟨u.map binLetEquiv.symm, hsub ⟨u, hu, rfl⟩, map_binLetEquiv_map_symm u⟩
    have heq2 : List.map binLetEquiv '' C' = DeFeliceLetterCode.C₁₃ :=
      DeFeliceLetterCode.C₁₃_isMaximalCode.2 _ (hC'.image_map binLetEquiv.injective) hsub2
    ext w
    constructor
    · intro hw
      have hmem : w.map binLetEquiv ∈ DeFeliceLetterCode.C₁₃ := heq2 ▸ ⟨w, hw, rfl⟩
      exact ⟨w.map binLetEquiv, hmem, map_binLetEquiv_symm_map w⟩
    · exact fun hw => hsub hw
  have hpf : PosFactorizing C₁₃ := by
    refine ⟨P₁₃, S₁₃, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · have hinj : Function.Injective (List.map binLetEquiv) :=
        List.map_injective_iff.mpr binLetEquiv.injective
      have hsub : wsSupport P₁₃ ⊆ (List.map binLetEquiv) ⁻¹'
          BoundedCodeFactors.wsSupport DeFeliceLetterCode.P₁₃.coeff := by
        intro w hw
        have hc := congrArg
          (fun F : ReutenauerFactorization.FPS DeFeliceLetterCode.BinLet ℤ =>
            F.coeff (w.map binLetEquiv)) seriesToLib_P₁₃
        simpa [seriesToLib, wsSupport, BoundedCodeFactors.wsSupport, ← hc] using hw
      exact (DeFeliceLetterCode.P₁₃_isPoly.preimage hinj.injOn).subset hsub
    · have hinj : Function.Injective (List.map binLetEquiv) :=
        List.map_injective_iff.mpr binLetEquiv.injective
      have hsub : wsSupport S₁₃ ⊆ (List.map binLetEquiv) ⁻¹'
          BoundedCodeFactors.wsSupport DeFeliceLetterCode.S₁₃.coeff := by
        intro w hw
        have hc := congrArg
          (fun F : ReutenauerFactorization.FPS DeFeliceLetterCode.BinLet ℤ =>
            F.coeff (w.map binLetEquiv)) seriesToLib_S₁₃
        simpa [seriesToLib, wsSupport, BoundedCodeFactors.wsSupport, ← hc] using hw
      exact (DeFeliceLetterCode.S₁₃_isPoly.preimage hinj.injOn).subset hsub
    · have hc := congrArg
        (fun F : ReutenauerFactorization.FPS DeFeliceLetterCode.BinLet ℤ => F.coeff [])
        seriesToLib_P₁₃
      simpa [seriesToLib] using hc.trans DeFeliceLetterCode.P₁₃_nil
    · have hc := congrArg
        (fun F : ReutenauerFactorization.FPS DeFeliceLetterCode.BinLet ℤ => F.coeff [])
        seriesToLib_S₁₃
      simpa [seriesToLib] using hc.trans DeFeliceLetterCode.S₁₃_nil
    · apply seriesToLib_inj
      rw [seriesToLib_wsSub, seriesToLib_wsChar_C₁₃, seriesToLib_wsOne,
        seriesToLib_wsMul, seriesToLib_wsMul, seriesToLib_wsSub, seriesToLib_wsAlpha,
        seriesToLib_wsOne, seriesToLib_P₁₃, seriesToLib_S₁₃]
      exact DeFeliceLetterCode.C₁₃_isPosFactorization.eq
    · intro w
      have hc := congrArg
        (fun F : ReutenauerFactorization.FPS DeFeliceLetterCode.BinLet ℤ =>
          F.coeff (w.map binLetEquiv)) seriesToLib_P₁₃
      have hnn := DeFeliceLetterCode.P₁₃_nonneg (w.map binLetEquiv)
      rw [← hc] at hnn
      simpa [seriesToLib] using hnn
    · intro w
      have hc := congrArg
        (fun F : ReutenauerFactorization.FPS DeFeliceLetterCode.BinLet ℤ =>
          F.coeff (w.map binLetEquiv)) seriesToLib_S₁₃
      have hnn := DeFeliceLetterCode.S₁₃_nonneg (w.map binLetEquiv)
      rw [← hc] at hnn
      simpa [seriesToLib] using hnn
  have hmem_a : [BinLet.a] ∈ C₁₃ := (mem_C₁₃_iff [.a]).mpr DeFeliceLetterCode.C₁₃_mem_a
  have hncard : C₁₃.ncard = 13 := by
    have hinj : Function.Injective (List.map binLetEquiv.symm) :=
      List.map_injective_iff.mpr binLetEquiv.symm.injective
    rw [C₁₃_eq_image_symm, Set.ncard_image_of_injective _ hinj, DeFeliceLetterCode.C₁₃_ncard]
  have hnot_pre : ¬ IsPrefixCode C₁₃ := by
    intro hpre
    have ha : [BinLet.a] ∈ C₁₃ := hmem_a
    have haaba : [BinLet.a, .a, .b, .a] ∈ C₁₃ := by rw [hwords]; simp [C₁₃_words]
    have heq := hpre.2 [.a] ha [.a, .a, .b, .a] haaba ⟨[.a, .b, .a], rfl⟩
    cases heq
  have hnot_suf : ¬ IsSuffixCode C₁₃ := by
    intro hsuf
    have ha : [BinLet.a] ∈ C₁₃ := hmem_a
    have haaba : [BinLet.a, .a, .b, .a] ∈ C₁₃ := by rw [hwords]; simp [C₁₃_words]
    have heq := hsuf.2 [.a] ha [.a, .a, .b, .a] haaba ⟨[.a, .a, .b], rfl⟩
    cases heq
  have hnot_sig : ¬ Generated false C₁₃ := by
    intro hgen
    have hlib : DeFeliceLetterCode.Generated false C₁₃ := generated_iff.mp hgen
    have hmap : DeFeliceLetterCode.Generated false (List.map binLetEquiv '' C₁₃) :=
      (DeFeliceLetterCode.Generated.map_equiv binLetEquiv).mpr hlib
    rw [image_C₁₃_eq] at hmap
    exact DeFeliceLetterCode.C₁₃_not_generatedSigned hmap
  have hnot_pos : ¬ Generated true C₁₃ := by
    intro hgen
    exact hnot_sig (generated_iff.mpr
      (DeFeliceLetterCode.Generated.pos_to_signed (generated_iff.mp hgen)))
  exact ⟨hwords, hfin, hmax, hpf, hmem_a, hncard, hnot_pre, hnot_suf, hnot_pos, hnot_sig⟩

/-- **Lemma 2 (`lem:unique`)**: Uniqueness of the normalized integral factors `P₁₃` and `S₁₃`
of the 13-word binary witness `C₁₃`. -/
theorem lemma_2_unique_factors {U V : WordSeries BinLet}
    (hUV : IsFactorization C₁₃ U V) : U = P₁₃ ∧ V = S₁₃ := by
  rcases hUV with ⟨hUp, hVp, hU0, hV0, heq⟩
  have hlib : DeFeliceLetterCode.IsFactorization DeFeliceLetterCode.C₁₃
      (seriesToLib U) (seriesToLib V) := by
    refine ⟨seriesToLib_isPoly hUp, seriesToLib_isPoly hVp, hU0, hV0, ?_⟩
    rw [← seriesToLib_wsChar_C₁₃, ← seriesToLib_wsOne, ← seriesToLib_wsSub,
      ← seriesToLib_wsAlpha, ← seriesToLib_wsSub, ← seriesToLib_wsMul, ← seriesToLib_wsMul, heq]
  obtain ⟨hU, hV⟩ := DeFeliceLetterCode.C₁₃_unique_factorization hlib
  exact ⟨seriesToLib_inj (hU.trans seriesToLib_P₁₃.symm),
    seriesToLib_inj (hV.trans seriesToLib_S₁₃.symm)⟩

/-- **Section 4 (De Felice's two-term-factor theorem)**: Every finite maximal positively
factorizing code whose left or right normalized factor has support size 2 is positively
generated from prefix and suffix codes. -/
theorem two_term_factor_generatedPos {A : Type u} [Fintype A]
    {C : Set (List A)} (hCfin : C.Finite) (hCmax : IsMaximalCode C)
    {P Q : WordSeries A} (hPQ : IsPosFactorization C P Q)
    (hcard2 : (wsSupport P).ncard = 2 ∨ (wsSupport Q).ncard = 2) :
    Generated true C :=
  generated_iff.mpr
    (DeFeliceLetterCode.generatedPos_of_factor_card_two
      hCfin (isMaximalCode_iff.mp hCmax) (isPosFactorization_iff.mp hPQ) hcard2)

/-- **Section 4 (`3 × 3` factor reduction)**: Every finite maximal positively factorizing code
over a finite alphabet of size `q ≥ 2` whose normalized factors each have support size 3 is
positively generated from prefix and suffix codes. -/
theorem three_by_three_generatedPos {A : Type u} [Fintype A] (hq : 2 ≤ Fintype.card A)
    {C : Set (List A)} (hCfin : C.Finite) (hCmax : IsMaximalCode C)
    {P Q : WordSeries A} (hPQ : IsPosFactorization C P Q)
    (hP3 : (wsSupport P).ncard = 3) (hQ3 : (wsSupport Q).ncard = 3) :
    Generated true C :=
  generated_iff.mpr
    (DeFeliceLetterCode.three_by_three_generatedPos
      hq hCfin (isMaximalCode_iff.mp hCmax) (isPosFactorization_iff.mp hPQ) hP3 hQ3)

end HeadlineClaims

end DeFeliceLetterCodePalomar
