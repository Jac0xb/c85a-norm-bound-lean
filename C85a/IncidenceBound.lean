module

public import C85a.BinomialBound
public import C85a.PathFormula
public import C85a.CStarBlocks
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Set.PowersetCard
public import Mathlib.Tactic

@[expose] public section

/-!
# Norm bounds for binomial incidence operators

This file contains the Hilbert-space estimate underlying the killed-walk
bound.  We first isolate the standard fact that a diagonal operator between
two orthonormal families has norm at most the largest diagonal coefficient.
-/

noncomputable section

open scoped ComplexConjugate
open scoped Matrix.Norms.L2Operator

namespace Optim.Commutators

open IsCuntzPair

open scoped ComplexOrder Classical

/-- Binary words as subsets of their coordinate set. -/
def binaryWordEquivFinset (m : ℕ) : BinaryWord m ≃ Finset (Fin m) where
  toFun α := Finset.univ.filter fun i ↦ α i = 1
  invFun s i := if i ∈ s then 1 else 0
  left_inv α := by
    funext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize ha : α i = a
    fin_cases a <;> simp [ha]
  right_inv s := by
    ext i
    simp

@[simp]
theorem binaryWordEquivFinset_card (m : ℕ) (α : BinaryWord m) :
    (binaryWordEquivFinset m α).card = wordWeight α := by
  simp only [binaryWordEquivFinset, Equiv.coe_fn_mk, wordWeight]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  generalize ha : α i = a
  fin_cases a <;> simp [ha]

/-- The normalized indicator of the `p`th layer of the Boolean cube. -/
def booleanLayerUnit (m : ℕ) (p : Fin (m + 1)) :
    EuclideanSpace ℂ (Finset (Fin m)) :=
  WithLp.toLp 2 fun s ↦
    if s.card = p then
      ((Real.sqrt (Nat.choose m p) : ℂ)⁻¹)
    else 0

@[simp]
theorem booleanLayerUnit_apply (m : ℕ) (p : Fin (m + 1)) (s : Finset (Fin m)) :
    booleanLayerUnit m p s =
      if s.card = p then ((Real.sqrt (Nat.choose m p) : ℂ)⁻¹) else 0 := rfl

/-- The normalized Boolean layers are an orthonormal family. -/
theorem orthonormal_booleanLayerUnit (m : ℕ) :
    Orthonormal ℂ (booleanLayerUnit m) := by
  rw [orthonormal_iff_ite]
  intro p q
  by_cases hpq : p = q
  · subst q
    simp only [↓reduceIte]
    have hp : p.1 ≤ m := Nat.lt_succ_iff.mp p.2
    have hchoose : 0 < (Nat.choose m p : ℝ) := by exact_mod_cast Nat.choose_pos hp
    have hcard :
        (Finset.univ.filter fun s : Finset (Fin m) ↦ s.card = p).card =
          Nat.choose m p := by
      simpa [Set.powersetCard, Nat.card_eq_fintype_card] using
        (Set.powersetCard.card (α := Fin m) (n := (p : ℕ)))
    rw [PiLp.inner_apply]
    simp only [booleanLayerUnit_apply, RCLike.inner_apply]
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hsum :
        (∑ x ∈ Finset.univ.filter (fun s : Finset (Fin m) ↦ s.card = p),
            (↑(Real.sqrt (Nat.choose m p)) : ℂ)⁻¹ *
              (starRingEnd ℂ) (if x.card = p then
                (↑(Real.sqrt (Nat.choose m p)) : ℂ)⁻¹ else 0)) =
          ∑ _x ∈ Finset.univ.filter (fun s : Finset (Fin m) ↦ s.card = p),
            (↑(Real.sqrt (Nat.choose m p)) : ℂ)⁻¹ *
              (starRingEnd ℂ) ((↑(Real.sqrt (Nat.choose m p)) : ℂ)⁻¹) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [(Finset.mem_filter.mp hx).2, ↓reduceIte]
    rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    rw [starRingEnd_apply, star_inv₀]
    have hstar : star (↑(Real.sqrt (Nat.choose m p)) : ℂ) =
        (↑(Real.sqrt (Nat.choose m p)) : ℂ) := Complex.conj_ofReal _
    rw [hstar]
    norm_cast
    field_simp [Real.sqrt_ne_zero'.2 hchoose]
    exact_mod_cast (Real.sq_sqrt hchoose.le).symm
  · simp only [hpq, ↓reduceIte, PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro s _
    have hpqval : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hpq (Fin.ext h)
    by_cases hsp : s.card = p
    · have hsq : s.card ≠ q := fun h ↦ hpqval (hsp.symm.trans h)
      have h1 : booleanLayerUnit m p s = (↑(Real.sqrt (Nat.choose m p)) : ℂ)⁻¹ := by
        simp [booleanLayerUnit_apply, hsp]
      have h2 : booleanLayerUnit m q s = 0 := by
        simp [booleanLayerUnit_apply, hsq]
      rw [RCLike.inner_apply, h1, h2, zero_mul]
    · have h1 : booleanLayerUnit m p s = 0 := by
        simp [booleanLayerUnit_apply, hsp]
      rw [RCLike.inner_apply, h1, map_zero, mul_zero]

/-- Pairs of Boolean layers whose weights differ by `d`. -/
abbrev BooleanLayerPair (m : ℕ) (d : ℤ) :=
  {pq : Fin (m + 1) × Fin (m + 1) // (pq.2 : ℤ) - (pq.1 : ℤ) = d}

private theorem booleanLayerPair_fst_injective (m : ℕ) (d : ℤ) :
    Function.Injective (fun r : BooleanLayerPair m d ↦ r.1.1) := by
  intro r s hrs
  apply Subtype.ext
  apply Prod.ext hrs
  apply Fin.ext
  have hr := r.2
  have hs := s.2
  have hrsZ : (r.1.1 : ℤ) = (s.1.1 : ℤ) := congrArg (fun x : Fin (m + 1) ↦ (x : ℤ)) hrs
  exact_mod_cast (by omega : (r.1.2 : ℤ) = (s.1.2 : ℤ))

private theorem booleanLayerPair_snd_injective (m : ℕ) (d : ℤ) :
    Function.Injective (fun r : BooleanLayerPair m d ↦ r.1.2) := by
  intro r s hrs
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    have hr := r.2
    have hs := s.2
    have hrsZ : (r.1.2 : ℤ) = (s.1.2 : ℤ) :=
      congrArg (fun x : Fin (m + 1) ↦ (x : ℤ)) hrs
    exact_mod_cast (by omega : (r.1.1 : ℤ) = (s.1.1 : ℤ))
  · exact hrs

/-- The unrestricted Boolean-cube incidence operator with weight displacement
`d`, written in singular-value form.  Its matrix entries are `2⁻ᵐ` exactly
when the target and source Hamming weights differ by `d`. -/
def booleanIncidenceOperator (m : ℕ) (d : ℤ) :
    EuclideanSpace ℂ (Finset (Fin m)) →L[ℂ]
      EuclideanSpace ℂ (Finset (Fin m)) :=
  ∑ r : BooleanLayerPair m d,
    ((Real.sqrt ((Nat.choose m r.1.1 : ℝ) * Nat.choose m r.1.2) /
        (2 : ℝ) ^ m : ℝ) : ℂ) •
      InnerProductSpace.rankOne ℂ
        (booleanLayerUnit m r.1.2) (booleanLayerUnit m r.1.1)

private theorem incidenceCoefficient_cancel (m p q : ℕ) (hp : p ≤ m) (hq : q ≤ m) :
    Real.sqrt ((Nat.choose m p : ℝ) * Nat.choose m q) / (2 : ℝ) ^ m *
          (Real.sqrt (Nat.choose m p : ℝ))⁻¹ *
        (Real.sqrt (Nat.choose m q : ℝ))⁻¹ =
      ((2 : ℝ) ^ m)⁻¹ := by
  have hposp : 0 < (Nat.choose m p : ℝ) := by exact_mod_cast Nat.choose_pos hp
  have hposq : 0 < (Nat.choose m q : ℝ) := by exact_mod_cast Nat.choose_pos hq
  rw [Real.sqrt_mul (by positivity : 0 ≤ (Nat.choose m p : ℝ))]
  field_simp [Real.sqrt_ne_zero'.2 hposp, Real.sqrt_ne_zero'.2 hposq]

theorem booleanIncidenceOperator_single_apply
    (m : ℕ) (d : ℤ) (s t : Finset (Fin m)) :
    booleanIncidenceOperator m d (EuclideanSpace.single s (1 : ℂ)) t =
      if (t.card : ℤ) - (s.card : ℤ) = d then ((2 : ℂ) ^ m)⁻¹ else 0 := by
  classical
  simp only [booleanIncidenceOperator, sum_apply, ContinuousLinearMap.smul_apply,
    InnerProductSpace.rankOne_apply, Pi.smul_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.inner_single_right, one_mul,
    PiLp.smul_apply, booleanLayerUnit_apply]
  have hsle : s.card ≤ m := by
    simpa using Finset.card_le_univ s
  have htle : t.card ≤ m := by
    simpa using Finset.card_le_univ t
  let p : Fin (m + 1) := ⟨s.card, Nat.lt_succ_of_le hsle⟩
  let q : Fin (m + 1) := ⟨t.card, Nat.lt_succ_of_le htle⟩
  by_cases hdiff : (t.card : ℤ) - (s.card : ℤ) = d
  · simp only [hdiff, ↓reduceIte]
    let r₀ : BooleanLayerPair m d := ⟨(p, q), by simpa [p, q] using hdiff⟩
    rw [Finset.sum_eq_single r₀]
    · dsimp [r₀, p, q]
      simp only [smul_eq_mul, ↓reduceIte]
      rw [starRingEnd_apply, star_inv₀]
      have hstar : star (↑(Real.sqrt (Nat.choose m s.card)) : ℂ) =
          (↑(Real.sqrt (Nat.choose m s.card)) : ℂ) := Complex.conj_ofReal _
      rw [hstar]
      calc
        _ = ((Real.sqrt ((Nat.choose m s.card : ℝ) * Nat.choose m t.card) /
                (2 : ℝ) ^ m * (Real.sqrt (Nat.choose m s.card : ℝ))⁻¹ *
              (Real.sqrt (Nat.choose m t.card : ℝ))⁻¹ : ℝ) : ℂ) := by
                push_cast
                ring
        _ = ((((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) := by
              rw [incidenceCoefficient_cancel m s.card t.card hsle htle]
        _ = _ := by norm_num
    · intro r _ hr
      by_cases hrs : s.card = (r.1.1 : ℕ)
      · by_cases hrt : t.card = (r.1.2 : ℕ)
        · exfalso
          apply hr
          apply Subtype.ext
          apply Prod.ext <;> apply Fin.ext
          · simpa [p] using hrs.symm
          · simpa [q] using hrt.symm
        · simp [hrs, hrt]
      · simp [hrs]
    · simp
  · simp only [hdiff, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hrs : s.card = (r.1.1 : ℕ)
    · have hrt : t.card ≠ (r.1.2 : ℕ) := by
        intro hrt
        apply hdiff
        have hr := r.2
        omega
      simp [hrs, hrt]
    · simp [hrs]

/-- The same incidence kernel as a scalar matrix, in the row-vector
orientation used by `CStarMatrix`. -/
def booleanIncidenceMatrix (m : ℕ) (d : ℤ) :
    Matrix (Finset (Fin m)) (Finset (Fin m)) ℂ :=
  (Matrix.toEuclideanCLM (n := Finset (Fin m)) (𝕜 := ℂ)).symm
    (booleanIncidenceOperator m (-d))

@[simp]
theorem booleanIncidenceMatrix_apply (m : ℕ) (d : ℤ)
    (s t : Finset (Fin m)) :
    booleanIncidenceMatrix m d s t =
      if (t.card : ℤ) - (s.card : ℤ) = d then ((2 : ℂ) ^ m)⁻¹ else 0 := by
  have happ := booleanIncidenceOperator_single_apply m (-d) t s
  have heq :
      Matrix.toEuclideanCLM (n := Finset (Fin m)) (𝕜 := ℂ)
          (booleanIncidenceMatrix m d) =
        booleanIncidenceOperator m (-d) := by
    simp [booleanIncidenceMatrix]
  rw [← heq] at happ
  have happ' :
      booleanIncidenceMatrix m d s t =
        if (s.card : ℤ) - (t.card : ℤ) = -d then ((2 : ℂ) ^ m)⁻¹ else 0 := by
    simpa [Matrix.toEuclideanCLM_toLp, Matrix.mulVec, dotProduct] using happ
  by_cases h : (t.card : ℤ) - (s.card : ℤ) = d
  · have h' : (s.card : ℤ) - (t.card : ℤ) = -d := by omega
    simpa [h, h'] using happ'
  · have h' : (s.card : ℤ) - (t.card : ℤ) ≠ -d := by omega
    simpa [h, h'] using happ'

variable {ι E F : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A finite diagonal sum of rank-one operators between orthonormal families
has operator norm bounded by the largest diagonal coefficient. -/
theorem norm_sum_smul_rankOne_le
    (x : ι → F) (y : ι → E) (c : ι → ℂ)
    (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C) :
    ‖∑ i, c i • InnerProductSpace.rankOne ℂ (x i) (y i)‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro z
  have happly :
      (∑ i, c i • InnerProductSpace.rankOne ℂ (x i) (y i)) z =
        ∑ i, (c i * inner ℂ (y i) z) • x i := by
    simp [InnerProductSpace.rankOne_apply, mul_smul]
  have hnormsq :
      ‖(∑ i, c i • InnerProductSpace.rankOne ℂ (x i) (y i)) z‖ ^ 2 =
        ∑ i, ‖c i‖ ^ 2 * ‖inner ℂ (y i) z‖ ^ 2 := by
    rw [happly, @InnerProductSpace.norm_sq_eq_re_inner ℂ]
    rw [hx.inner_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [RCLike.conj_mul]
    norm_cast
    rw [norm_mul, mul_pow]
  have hsquares :
      ‖(∑ i, c i • InnerProductSpace.rankOne ℂ (x i) (y i)) z‖ ^ 2 ≤
        (C * ‖z‖) ^ 2 := by
    rw [hnormsq, mul_pow]
    calc
      (∑ i, ‖c i‖ ^ 2 * ‖inner ℂ (y i) z‖ ^ 2) ≤
          ∑ i, C ^ 2 * ‖inner ℂ (y i) z‖ ^ 2 := by
            gcongr with i
            exact hc i
      _ = C ^ 2 * ∑ i, ‖inner ℂ (y i) z‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ C ^ 2 * ‖z‖ ^ 2 := by
        gcongr
        simpa using hy.sum_inner_products_le z (s := Finset.univ)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsquares

/-- The binomial incidence operator has the diffusive `1 / sqrt (m+1)`
operator-norm bound. -/
theorem norm_booleanIncidenceOperator_le (m : ℕ) (d : ℤ) :
    ‖booleanIncidenceOperator m d‖ ≤ 1 / Real.sqrt (m + 1 : ℝ) := by
  apply norm_sum_smul_rankOne_le
  · simpa [Function.comp_def] using
      (orthonormal_booleanLayerUnit m).comp
        (fun r : BooleanLayerPair m d ↦ r.1.2)
        (booleanLayerPair_snd_injective m d)
  · simpa [Function.comp_def] using
      (orthonormal_booleanLayerUnit m).comp
        (fun r : BooleanLayerPair m d ↦ r.1.1)
        (booleanLayerPair_fst_injective m d)
  · positivity
  · intro r
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact sqrt_choose_product_div_pow_le m r.1.1 r.1.2

theorem norm_booleanIncidenceMatrix_le (m : ℕ) (d : ℤ) :
    ‖booleanIncidenceMatrix m d‖ ≤ 1 / Real.sqrt (m + 1 : ℝ) := by
  rw [Matrix.cstar_norm_def]
  simpa [booleanIncidenceMatrix] using norm_booleanIncidenceOperator_le m (-d)

/-- For complex entries, the `CStarMatrix` norm agrees with the usual
Euclidean operator norm on matrices. -/
theorem norm_cstarMatrix_ofMatrix_complex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℂ) :
    ‖CStarMatrix.ofMatrix M‖ = ‖M‖ := by
  letI : NonUnitalCStarAlgebra (Matrix κ κ ℂ) :=
    { smul_assoc := fun x y z ↦ by simp
      smul_comm := fun x y z ↦ (Matrix.mul_smul _ _ _).symm }
  exact NonUnitalStarAlgHom.norm_map
    (CStarMatrix.ofMatrixStarAlgEquiv :
      Matrix κ κ ℂ ≃⋆ₐ[ℂ] CStarMatrix κ κ ℂ)
    (CStarMatrix.ofMatrixStarAlgEquiv :
      Matrix κ κ ℂ ≃⋆ₐ[ℂ] CStarMatrix κ κ ℂ).injective M

theorem norm_cstar_booleanIncidenceMatrix_le (m : ℕ) (d : ℤ) :
    ‖CStarMatrix.ofMatrix (booleanIncidenceMatrix m d)‖ ≤
      1 / Real.sqrt (m + 1 : ℝ) := by
  rw [norm_cstarMatrix_ofMatrix_complex]
  exact norm_booleanIncidenceMatrix_le m d

/-- Entrywise complexification of a real matrix. -/
def complexifyMatrix {κ : Type*} (M : Matrix κ κ ℝ) : Matrix κ κ ℂ :=
  M.map (fun x ↦ (x : ℂ))

/-- Replace every coordinate of a Euclidean vector by its norm, regarded as
a nonnegative complex number. -/
def euclideanNormVector {κ : Type*} [Fintype κ]
    (x : EuclideanSpace ℂ κ) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 fun i ↦ (‖x i‖ : ℂ)

@[simp]
theorem euclideanNormVector_apply {κ : Type*} [Fintype κ]
    (x : EuclideanSpace ℂ κ) (i : κ) :
    euclideanNormVector x i = (‖x i‖ : ℂ) := rfl

theorem norm_euclideanNormVector {κ : Type*} [Fintype κ]
    (x : EuclideanSpace ℂ κ) : ‖euclideanNormVector x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [EuclideanSpace.norm_sq_eq, euclideanNormVector]

private theorem norm_complexify_mulVec_apply_le {κ : Type*} [Fintype κ]
    (K L : Matrix κ κ ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hKL : ∀ i j, K i j ≤ L i j) (x : EuclideanSpace ℂ κ) (i : κ) :
    ‖Matrix.mulVec (complexifyMatrix K) x i‖ ≤
      ‖Matrix.mulVec (complexifyMatrix L) (euclideanNormVector x) i‖ := by
  have hL : ∀ i j, 0 ≤ L i j := fun i j ↦ (hK i j).trans (hKL i j)
  calc
    ‖Matrix.mulVec (complexifyMatrix K) x i‖ =
        ‖∑ j, (K i j : ℂ) * x j‖ := by rfl
    _ ≤ ∑ j, ‖(K i j : ℂ) * x j‖ := norm_sum_le _ _
    _ = ∑ j, K i j * ‖x j‖ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hK i j)]
    _ ≤ ∑ j, L i j * ‖x j‖ := by
      gcongr with j
      exact hKL i j
    _ = ‖∑ j, (L i j : ℂ) * (‖x j‖ : ℂ)‖ := by
      have hcast :
          (∑ j, (L i j : ℂ) * (‖x j‖ : ℂ)) =
            ((∑ j, L i j * ‖x j‖ : ℝ) : ℂ) := by
          push_cast
          rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hL i j) (norm_nonneg _))]
    _ = ‖Matrix.mulVec (complexifyMatrix L) (euclideanNormVector x) i‖ := by rfl

/-- Spectral operator norm is monotone under entrywise domination for
matrices with nonnegative real entries. -/
theorem norm_complexifyMatrix_mono {κ : Type*} [Fintype κ] [DecidableEq κ]
    (K L : Matrix κ κ ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hKL : ∀ i j, K i j ≤ L i j) :
    ‖complexifyMatrix K‖ ≤ ‖complexifyMatrix L‖ := by
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let TK := Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (complexifyMatrix K)
  let TL := Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (complexifyMatrix L)
  have hsquares :
      ‖TK x‖ ^ 2 ≤ ‖TL (euclideanNormVector x)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    gcongr with i
    exact norm_complexify_mulVec_apply_le K L hK hKL x i
  calc
    ‖TK x‖ ≤ ‖TL (euclideanNormVector x)‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsquares
    _ ≤ ‖TL‖ * ‖euclideanNormVector x‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖TL‖ * ‖x‖ := by
      rw [norm_euclideanNormVector]

/-- Real scalar matrix of the paths which survive the boundary killing. -/
def killedPathRealMatrix (n j r m : ℕ) :
    Matrix (Finset (Fin m)) (Finset (Fin m)) ℝ :=
  fun s t ↦
    if pathReaches n j r ((binaryWordEquivFinset m).symm s)
        ((binaryWordEquivFinset m).symm t) then
      ((2 : ℝ) ^ m)⁻¹
    else 0

/-- Real version of the unrestricted incidence comparison matrix. -/
def booleanIncidenceRealMatrix (m : ℕ) (d : ℤ) :
    Matrix (Finset (Fin m)) (Finset (Fin m)) ℝ :=
  fun s t ↦
    if (t.card : ℤ) - (s.card : ℤ) = d then ((2 : ℝ) ^ m)⁻¹ else 0

theorem complexify_booleanIncidenceRealMatrix (m : ℕ) (d : ℤ) :
    complexifyMatrix (booleanIncidenceRealMatrix m d) = booleanIncidenceMatrix m d := by
  ext s t
  simp [complexifyMatrix, booleanIncidenceRealMatrix, booleanIncidenceMatrix_apply]
  split_ifs <;> norm_num

/-- Boundary killing can only delete entries of the nonnegative incidence
kernel, so it cannot increase its spectral norm. -/
theorem norm_complexify_killedPathRealMatrix_le (n j r m : ℕ) :
    ‖complexifyMatrix (killedPathRealMatrix n j r m)‖ ≤
      1 / Real.sqrt (m + 1 : ℝ) := by
  have hmono :
      ‖complexifyMatrix (killedPathRealMatrix n j r m)‖ ≤
        ‖complexifyMatrix (booleanIncidenceRealMatrix m ((j : ℤ) - r))‖ := by
    apply norm_complexifyMatrix_mono
    · intro s t
      rw [killedPathRealMatrix]
      split_ifs <;> positivity
    · intro s t
      by_cases hp : pathReaches n j r ((binaryWordEquivFinset m).symm s)
          ((binaryWordEquivFinset m).symm t)
      · have hw := pathReaches_wordWeight n j
          ((binaryWordEquivFinset m).symm s) ((binaryWordEquivFinset m).symm t) r hp
        have hs : wordWeight ((binaryWordEquivFinset m).symm s) = s.card := by
          rw [← binaryWordEquivFinset_card]
          simp
        have ht : wordWeight ((binaryWordEquivFinset m).symm t) = t.card := by
          rw [← binaryWordEquivFinset_card]
          simp
        have hd : (t.card : ℤ) - (s.card : ℤ) = (j : ℤ) - r := by omega
        simp [killedPathRealMatrix, booleanIncidenceRealMatrix, hp, hd]
      · simp only [killedPathRealMatrix, booleanIncidenceRealMatrix, hp, if_false]
        split_ifs <;> positivity
  calc
    _ ≤ ‖complexifyMatrix (booleanIncidenceRealMatrix m ((j : ℤ) - r))‖ := hmono
    _ = ‖booleanIncidenceMatrix m ((j : ℤ) - r)‖ := by
      rw [complexify_booleanIncidenceRealMatrix]
    _ ≤ _ := norm_booleanIncidenceMatrix_le m ((j : ℤ) - r)

theorem norm_cstar_killedPathRealMatrix_le (n j r m : ℕ) :
    ‖CStarMatrix.ofMatrix (complexifyMatrix (killedPathRealMatrix n j r m))‖ ≤
      1 / Real.sqrt (m + 1 : ℝ) := by
  rw [norm_cstarMatrix_ofMatrix_complex]
  exact norm_complexify_killedPathRealMatrix_le n j r m

/-- The killed path kernel, reindexed by binary words as in the iterated
Cuntz block decomposition. -/
def killedPathCStarMatrix (n j r m : ℕ) :
    CStarMatrix (BinaryWord m) (BinaryWord m) ℂ :=
  CStarMatrix.reindexₐ ℂ ℂ (binaryWordEquivFinset m).symm
    (CStarMatrix.ofMatrix (complexifyMatrix (killedPathRealMatrix n j r m)))

@[simp]
theorem killedPathCStarMatrix_apply (n j r m : ℕ) (α β : BinaryWord m) :
    killedPathCStarMatrix n j r m α β =
      if pathReaches n j r α β then ((2 : ℂ) ^ m)⁻¹ else 0 := by
  rw [killedPathCStarMatrix, CStarMatrix.reindexₐ_apply]
  change (Matrix.reindex (binaryWordEquivFinset m).symm
      (binaryWordEquivFinset m).symm
      (complexifyMatrix (killedPathRealMatrix n j r m))) α β = _
  rw [Matrix.reindex_apply]
  simp only [Matrix.submatrix_apply, Equiv.symm_symm]
  simp only [complexifyMatrix, Matrix.map_apply, killedPathRealMatrix,
    Equiv.symm_apply_apply]
  split_ifs <;> norm_num

theorem norm_killedPathCStarMatrix_le (n j r m : ℕ) :
    ‖killedPathCStarMatrix n j r m‖ ≤ 1 / Real.sqrt (m + 1 : ℝ) := by
  let M := CStarMatrix.ofMatrix (complexifyMatrix (killedPathRealMatrix n j r m))
  have hisom := NonUnitalStarAlgHom.norm_map
    (CStarMatrix.reindexₐ ℂ ℂ (binaryWordEquivFinset m).symm)
    (CStarMatrix.reindexₐ ℂ ℂ (binaryWordEquivFinset m).symm).injective M
  rw [show killedPathCStarMatrix n j r m =
    CStarMatrix.reindexₐ ℂ ℂ (binaryWordEquivFinset m).symm M by rfl, hisom]
  exact norm_cstar_killedPathRealMatrix_le n j r m

/-- Apply the scalar inclusion `ℂ → A` entrywise to a square C⋆ matrix. -/
def scalarCStarMatrixHom {κ A : Type*} [Fintype κ]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    CStarMatrix κ κ ℂ →⋆ₙₐ[ℂ] CStarMatrix κ κ A :=
  CStarMatrix.mapₙₐ (StarAlgHom.ofId ℂ A).toNonUnitalStarAlgHom

@[simp]
theorem scalarCStarMatrixHom_apply {κ A : Type*} [Fintype κ]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (M : CStarMatrix κ κ ℂ) (i j : κ) :
    scalarCStarMatrixHom (A := A) M i j = algebraMap ℂ A (M i j) := rfl

theorem scalarCStarMatrixHom_injective {κ A : Type*} [Fintype κ]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A] :
    Function.Injective (scalarCStarMatrixHom (κ := κ) (A := A)) := by
  exact CStarMatrix.map_injective (algebraMap_isometry ℂ A).injective

theorem norm_scalarCStarMatrixHom {κ A : Type*} [Fintype κ]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (M : CStarMatrix κ κ ℂ) :
    ‖scalarCStarMatrixHom (A := A) M‖ = ‖M‖ :=
  NonUnitalStarAlgHom.norm_map _ scalarCStarMatrixHom_injective M

theorem iteratedBlock_scalarPointSource_eq_killedPath
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (n j r m : ℕ) (u v : A) (h : IsCuntzPair u v) :
    IsCuntzPair.iteratedBlockStarAlgHom h m
        (extended n ((walkOperator n u v)^[m] (scalarPointSource n j)) r) =
      scalarCStarMatrixHom (A := A) (killedPathCStarMatrix n j r m) := by
  ext α β
  rw [IsCuntzPair.iteratedBlockStarAlgHom_apply,
    iterated_walk_scalarPointSource n j u v h,
    scalarCStarMatrixHom_apply,
    killedPathCStarMatrix_apply]
  split_ifs
  · rw [Algebra.algebraMap_eq_smul_one]
    congr 1
    norm_num [div_pow]
  · simp

/-- Diffusive decay of an iterated killed walk started from a scalar point
source, in the ambient C⋆-algebra norm. -/
theorem norm_iterated_walk_scalarPointSource_le
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (n j r m : ℕ) (u v : A) (h : IsCuntzPair u v) :
    ‖extended n ((walkOperator n u v)^[m] (scalarPointSource n j)) r‖ ≤
      1 / Real.sqrt (m + 1 : ℝ) := by
  rw [← IsCuntzPair.norm_iteratedBlock h m]
  rw [iteratedBlock_scalarPointSource_eq_killedPath n j r m u v h,
    norm_scalarCStarMatrixHom]
  exact norm_killedPathCStarMatrix_le n j r m

/-- The coordinatewise diffusive estimate in the supremum norm on `Yₙ`. -/
theorem norm_iterated_walk_scalarPointSource_vector_le
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (n j m : ℕ) (u v : A) (h : IsCuntzPair u v) :
    ‖(walkOperator n u v)^[m] (scalarPointSource n j)‖ ≤
      1 / Real.sqrt (m + 1 : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg]
  · intro k
    rw [← extended_fin n ((walkOperator n u v)^[m] (scalarPointSource n j)) k]
    exact norm_iterated_walk_scalarPointSource_le n j (k + 2) m u v h
  · positivity


section ConstantDiagonal

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The constant diagonal matrix with diagonal entry `a`. -/
def cstarDiagonal {κ : Type*} [Fintype κ] (a : A) : CStarMatrix κ κ A :=
  CStarMatrix.ofMatrix (Matrix.diagonal fun _ => a)

@[simp]
theorem cstarDiagonal_apply {κ : Type*} [Fintype κ] (a : A) (i j : κ) :
    cstarDiagonal (κ := κ) a i j = if i = j then a else 0 := by
  rw [cstarDiagonal]
  exact Matrix.diagonal_apply _ _ _

/-- Constant diagonal matrices form a star algebra embedding. -/
def cstarDiagonalStarAlgHom {κ : Type*} [Fintype κ] [Nonempty κ] :
    A →⋆ₐ[ℂ] CStarMatrix κ κ A where
  toFun := cstarDiagonal
  map_zero' := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.diagonal (fun _ : κ => (0 : A)) i j = (0 : Matrix κ κ A) i j
    rw [Matrix.diagonal_zero]
  map_add' a b := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.diagonal (fun _ : κ => a + b) i j =
      (Matrix.diagonal (fun _ : κ => a) + Matrix.diagonal (fun _ : κ => b)) i j
    rw [Matrix.diagonal_add]
  map_one' := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.diagonal (fun _ : κ => (1 : A)) i j = (1 : Matrix κ κ A) i j
    rw [Matrix.diagonal_one]
  map_mul' a b := by
    apply CStarMatrix.ext
    intro i j
    change Matrix.diagonal (fun _ : κ => a * b) i j =
      (Matrix.diagonal (fun _ : κ => a) * Matrix.diagonal (fun _ : κ => b)) i j
    rw [Matrix.diagonal_mul_diagonal]
  commutes' z := by
    apply CStarMatrix.ext
    intro i j
    rw [cstarDiagonal_apply, CStarMatrix.algebraMap_apply]
  map_star' a := by
    ext i j
    rw [CStarMatrix.star_apply, cstarDiagonal_apply, cstarDiagonal_apply]
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]

theorem cstarDiagonalStarAlgHom_injective {κ : Type*} [Fintype κ] [Nonempty κ] :
    Function.Injective (cstarDiagonalStarAlgHom (κ := κ) (A := A)) := by
  intro a b hab
  let i : κ := Classical.arbitrary κ
  have hij := congrFun (congrFun hab i) i
  simpa [cstarDiagonalStarAlgHom, cstarDiagonal_apply] using hij

/-- A constant diagonal matrix has exactly the norm of its entry. -/
@[simp]
theorem norm_cstarDiagonal {κ : Type*} [Fintype κ] [Nonempty κ] (a : A) :
    ‖cstarDiagonal (κ := κ) a‖ = ‖a‖ :=
  NonUnitalStarAlgHom.norm_map
    (cstarDiagonalStarAlgHom (κ := κ) (A := A))
    (cstarDiagonalStarAlgHom_injective (κ := κ) (A := A)) a

end ConstantDiagonal

section UpperBarrierAndNarayana

theorem wordWeight_filter_card (m p : ℕ) :
    (Finset.univ.filter fun α : BinaryWord m => wordWeight α = p).card = Nat.choose m p := by
  let S₁ := Finset.univ.filter fun α : BinaryWord m => wordWeight α = p
  let S₂ := Finset.univ.filter fun s : Finset (Fin m) => s.card = p
  have hbij : S₁.card = S₂.card := by
    refine Finset.card_bij (fun α _ => binaryWordEquivFinset m α) ?_ ?_ ?_
    · intro α hα
      rw [Finset.mem_filter] at hα ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [binaryWordEquivFinset_card, hα.2]
    · intro α₁ _ α₂ _ h
      exact (binaryWordEquivFinset m).injective h
    · intro s hs
      refine ⟨(binaryWordEquivFinset m).symm s, ?_, by simp⟩
      rw [Finset.mem_filter] at hs ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← binaryWordEquivFinset_card, Equiv.apply_symm_apply]
      exact hs.2
  rw [hbij]
  simpa [S₂, Set.powersetCard, Nat.card_eq_fintype_card] using
    (Set.powersetCard.card (α := Fin m) (n := p))

/-- Prefix-swapping reflection up to the first step exceeding `d`. -/
def reflectPair : ℤ → {m : ℕ} → BinaryWord m × BinaryWord m → BinaryWord m × BinaryWord m
  | _, 0, ab => ab
  | d, _ + 1, (α, β) =>
      if 0 ≤ d then
        let d' := d - ((β 0 : ℤ) - (α 0 : ℤ))
        if d' < 0 then (Fin.cons (β 0) (Fin.tail α), Fin.cons (α 0) (Fin.tail β))
        else
          let r := reflectPair d' (Fin.tail α, Fin.tail β)
          (Fin.cons (β 0) r.1, Fin.cons (α 0) r.2)
      else (α, β)

/-- Inverse prefix-swapping reflection up to the first step reaching `0` from `e < 0`. -/
def unreflectPair : ℤ → {m : ℕ} → BinaryWord m × BinaryWord m → BinaryWord m × BinaryWord m
  | _, 0, ab => ab
  | e, _ + 1, (α, β) =>
      let e' := e - ((β 0 : ℤ) - (α 0 : ℤ))
      if 0 ≤ e' then (Fin.cons (β 0) (Fin.tail α), Fin.cons (α 0) (Fin.tail β))
      else
        let r := unreflectPair e' (Fin.tail α, Fin.tail β)
        (Fin.cons (β 0) r.1, Fin.cons (α 0) r.2)

theorem reflectPair_props :
    ∀ {m : ℕ} (d : ℤ) (α β : BinaryWord m),
      0 ≤ d → ¬ prefixBound d α β →
        (wordWeight (reflectPair d (α, β)).1 : ℤ) = (wordWeight α : ℤ) + d + 1 ∧
        (wordWeight (reflectPair d (α, β)).2 : ℤ) = (wordWeight β : ℤ) - (d + 1) ∧
        unreflectPair (-(d + 1)) (reflectPair d (α, β)) = (α, β)
  | 0, d, α, β, hd, hbad => False.elim (hbad hd)
  | m + 1, d, α, β, hd, hbad => by
      simp only [prefixBound, not_and] at hbad
      have htail_bad := hbad hd
      set d' : ℤ := d - ((β 0 : ℤ) - (α 0 : ℤ))
      by_cases hd' : d' < 0
      · have h_eq : d = 0 ∧ β 0 = 1 ∧ α 0 = 0 := by
          have ha : α 0 = 0 ∨ α 0 = 1 := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp (α 0).isLt with h | h
            · left; exact Fin.ext (by omega)
            · right; exact Fin.ext (by omega)
          have hb : β 0 = 0 ∨ β 0 = 1 := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp (β 0).isLt with h | h
            · left; exact Fin.ext (by omega)
            · right; exact Fin.ext (by omega)
          rcases ha with ha | ha <;> rcases hb with hb | hb <;>
            simp only [d', ha, hb, Fin.val_zero, Fin.val_one] at hd' <;> omega
        rcases h_eq with ⟨rfl, hb1, ha0⟩
        have hstep : reflectPair 0 (α, β) =
            (Fin.cons (β 0) (Fin.tail α), Fin.cons (α 0) (Fin.tail β)) := by
          simp [reflectPair, d', hb1, ha0]
        rw [hstep]
        refine ⟨?_, ?_, ?_⟩
        · simp only [wordWeight_succ, Fin.cons_zero, Fin.tail_cons, Nat.cast_add, hb1, ha0]
          omega
        · simp only [wordWeight_succ, Fin.cons_zero, Fin.tail_cons, Nat.cast_add, hb1, ha0]
          omega
        · simp only [unreflectPair, Fin.cons_zero, Fin.tail_cons, hb1, ha0]
          norm_num
          constructor
          · ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp [hb1, ha0, Fin.tail]
          · ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp [hb1, ha0, Fin.tail]
      · have hd'_nonneg : 0 ≤ d' := by omega
        obtain ⟨hw1, hw2, hinv⟩ := reflectPair_props d' (Fin.tail α) (Fin.tail β) hd'_nonneg htail_bad
        have hstep : reflectPair d (α, β) =
            (Fin.cons (β 0) (reflectPair d' (Fin.tail α, Fin.tail β)).1,
             Fin.cons (α 0) (reflectPair d' (Fin.tail α, Fin.tail β)).2) := by
          simp [reflectPair, hd, d', hd']
        rw [hstep]
        refine ⟨?_, ?_, ?_⟩
        · have hwa : (wordWeight α : ℤ) = (α 0 : ℤ) + (wordWeight (Fin.tail α) : ℤ) := by
            rw [wordWeight_succ α]; push_cast; rfl
          simp only [wordWeight_succ, Fin.cons_zero, Fin.tail_cons, Nat.cast_add]
          rw [hw1]; dsimp [d'] at *; omega
        · have hwb : (wordWeight β : ℤ) = (β 0 : ℤ) + (wordWeight (Fin.tail β) : ℤ) := by
            rw [wordWeight_succ β]; push_cast; rfl
          simp only [wordWeight_succ, Fin.cons_zero, Fin.tail_cons, Nat.cast_add]
          rw [hw2]; dsimp [d'] at *; omega
        · have he' : -(d + 1) - ((α 0 : ℤ) - (β 0 : ℤ)) = -(d' + 1) := by dsimp [d']; omega
          have he'_neg : ¬ (0 ≤ -(d' + 1)) := by omega
          simp only [unreflectPair, Fin.cons_zero, Fin.tail_cons, he', he'_neg, ↓reduceIte]
          rw [hinv]
          refine Prod.ext ?_ ?_
          · ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp [Fin.tail]
          · ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp [Fin.tail]

theorem unreflectPair_props :
    ∀ {m : ℕ} (e : ℤ) (α' β' : BinaryWord m),
      e < 0 → (wordWeight β' : ℤ) - (wordWeight α' : ℤ) < e →
        (wordWeight (unreflectPair e (α', β')).1 : ℤ) = (wordWeight α' : ℤ) + e ∧
        (wordWeight (unreflectPair e (α', β')).2 : ℤ) = (wordWeight β' : ℤ) - e ∧
        ¬ prefixBound (-e - 1) (unreflectPair e (α', β')).1 (unreflectPair e (α', β')).2 ∧
        reflectPair (-e - 1) (unreflectPair e (α', β')) = (α', β')
  | 0, e, α', β', he, hlt => by
      simp only [wordWeight_zero, Nat.cast_zero, sub_self] at hlt
      omega
  | m + 1, e, α', β', he, hlt => by
      set e' : ℤ := e - ((β' 0 : ℤ) - (α' 0 : ℤ))
      by_cases he' : 0 ≤ e'
      · have h_eq : e = -1 ∧ β' 0 = 0 ∧ α' 0 = 1 := by
          have ha : α' 0 = 0 ∨ α' 0 = 1 := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp (α' 0).isLt with h | h
            · left; exact Fin.ext (by omega)
            · right; exact Fin.ext (by omega)
          have hb : β' 0 = 0 ∨ β' 0 = 1 := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp (β' 0).isLt with h | h
            · left; exact Fin.ext (by omega)
            · right; exact Fin.ext (by omega)
          rcases ha with ha | ha <;> rcases hb with hb | hb <;>
            simp only [e', ha, hb, Fin.val_zero, Fin.val_one] at he' <;> omega
        rcases h_eq with ⟨rfl, hb0, ha1⟩
        have hstep : unreflectPair (-1) (α', β') =
            (Fin.cons (β' 0) (Fin.tail α'), Fin.cons (α' 0) (Fin.tail β')) := by
          simp [unreflectPair, e', hb0, ha1]
        rw [hstep]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [wordWeight_succ, Fin.cons_zero, Fin.tail_cons, Nat.cast_add, hb0, ha1]
          omega
        · simp only [wordWeight_succ, Fin.cons_zero, Fin.tail_cons, Nat.cast_add, hb0, ha1]
          omega
        · simp only [prefixBound, Fin.cons_zero, Fin.tail_cons, hb0, ha1]
          norm_num
          intro h0
          cases m with
          | zero => simp only [prefixBound] at h0; norm_num at h0
          | succ m' => simp only [prefixBound] at h0; norm_num at h0
        · simp only [reflectPair, Fin.cons_zero, Fin.tail_cons, hb0, ha1]
          norm_num
          constructor
          · ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp [hb0, ha1, Fin.tail]
          · ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp [hb0, ha1, Fin.tail]
      · have he'_neg : e' < 0 := by omega
        have htail_lt : (wordWeight (Fin.tail β') : ℤ) - (wordWeight (Fin.tail α') : ℤ) < e' := by
          have hwa : (wordWeight α' : ℤ) = (α' 0 : ℤ) + (wordWeight (Fin.tail α') : ℤ) := by
            rw [wordWeight_succ α']; push_cast; rfl
          have hwb : (wordWeight β' : ℤ) = (β' 0 : ℤ) + (wordWeight (Fin.tail β') : ℤ) := by
            rw [wordWeight_succ β']; push_cast; rfl
          rw [hwa, hwb] at hlt
          dsimp [e']; omega
        obtain ⟨hw1, hw2, hbad, hinv⟩ :=
          unreflectPair_props e' (Fin.tail α') (Fin.tail β') he'_neg htail_lt
        have hstep : unreflectPair e (α', β') =
            (Fin.cons (β' 0) (unreflectPair e' (Fin.tail α', Fin.tail β')).1,
             Fin.cons (α' 0) (unreflectPair e' (Fin.tail α', Fin.tail β')).2) := by
          simp only [unreflectPair, ↓reduceIte,
            show ¬ 0 ≤ e - ((β' 0 : ℤ) - (α' 0 : ℤ)) from he']
          rfl
        rw [hstep]
        refine ⟨?_, ?_, ?_, ?_⟩
        · have hwa : (wordWeight α' : ℤ) = (α' 0 : ℤ) + (wordWeight (Fin.tail α') : ℤ) := by
            rw [wordWeight_succ α']; push_cast; rfl
          simp only [wordWeight_succ, Fin.cons_zero, Fin.tail_cons, Nat.cast_add]
          rw [hw1]; dsimp [e'] at *; omega
        · have hwb : (wordWeight β' : ℤ) = (β' 0 : ℤ) + (wordWeight (Fin.tail β') : ℤ) := by
            rw [wordWeight_succ β']; push_cast; rfl
          simp only [wordWeight_succ, Fin.cons_zero, Fin.tail_cons, Nat.cast_add]
          rw [hw2]; dsimp [e'] at *; omega
        · intro hgood
          simp only [prefixBound, Fin.cons_zero, Fin.tail_cons] at hgood
          have hd_eq : -e - 1 - ((α' 0 : ℤ) - (β' 0 : ℤ)) = -e' - 1 := by dsimp [e']; omega
          rw [hd_eq] at hgood
          exact hbad hgood.2
        · have hd_nonneg : 0 ≤ -e - 1 := by omega
          have hd_eq : -e - 1 - ((α' 0 : ℤ) - (β' 0 : ℤ)) = -e' - 1 := by dsimp [e']; omega
          have hd'_nonneg : ¬ (-e' - 1 < 0) := by omega
          simp only [reflectPair, hd_nonneg, ↓reduceIte, Fin.cons_zero, Fin.tail_cons,
            hd_eq, hd'_nonneg]
          rw [hinv]
          refine Prod.ext ?_ ?_
          · ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp [Fin.tail]
          · ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp [Fin.tail]

def upperKilledPairs (m p d : ℕ) : Finset (BinaryWord m × BinaryWord m) :=
  Finset.univ.filter fun ab =>
    wordWeight ab.1 = p ∧ wordWeight ab.2 = p + d ∧ prefixBound (d : ℤ) ab.1 ab.2

def badUpperKilledPairs (m p d : ℕ) : Finset (BinaryWord m × BinaryWord m) :=
  Finset.univ.filter fun ab =>
    wordWeight ab.1 = p ∧ wordWeight ab.2 = p + d ∧ ¬ prefixBound (d : ℤ) ab.1 ab.2

theorem card_upperKilledPairs_add_bad (m p d : ℕ) :
    (upperKilledPairs m p d).card + (badUpperKilledPairs m p d).card =
      Nat.choose m p * Nat.choose m (p + d) := by
  let total : Finset (BinaryWord m × BinaryWord m) :=
    Finset.univ.filter fun ab => wordWeight ab.1 = p ∧ wordWeight ab.2 = p + d
  have hpart : upperKilledPairs m p d ∪ badUpperKilledPairs m p d = total := by
    ext ab
    simp only [upperKilledPairs, badUpperKilledPairs, total, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint (upperKilledPairs m p d) (badUpperKilledPairs m p d) := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    simp only [upperKilledPairs, badUpperKilledPairs, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    exact h2.2.2 h1.2.2
  rw [← Finset.card_union_of_disjoint hdisj, hpart]
  have hprod : total =
      (Finset.univ.filter fun α : BinaryWord m => wordWeight α = p) ×ˢ
        (Finset.univ.filter fun β : BinaryWord m => wordWeight β = p + d) := by
    ext ⟨α, β⟩
    simp [total]
  rw [hprod, Finset.card_product, wordWeight_filter_card, wordWeight_filter_card]

theorem card_badUpperKilledPairs_zero (m d : ℕ) :
    (badUpperKilledPairs m 0 d).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ⟨α, β⟩ hab
  simp only [badUpperKilledPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
  have hα0 : ∀ i : Fin m, α i = 0 := by
    have hsum : ∑ i : Fin m, (α i : ℕ) = 0 := hab.1
    rw [Finset.sum_eq_zero_iff] at hsum
    intro i
    exact Fin.ext (hsum i (Finset.mem_univ i))
  apply hab.2.2
  rw [prefixBound_iff_forall_prefix]
  intro k _
  calc
    prefixDiff α β k = ∑ i : Fin m, if (i : ℕ) < k then (β i : ℤ) else 0 := by
      unfold prefixDiff
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hα0 i]
    _ ≤ ∑ i : Fin m, (β i : ℤ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs <;> omega
    _ = (wordWeight β : ℤ) := by simp [wordWeight]
    _ = (d : ℤ) := by omega

theorem card_badUpperKilledPairs_succ (m p d : ℕ) :
    (badUpperKilledPairs m (p + 1) d).card =
      Nat.choose m (p + d + 2) * Nat.choose m p := by
  let tgt : Finset (BinaryWord m × BinaryWord m) :=
    Finset.univ.filter fun ab => wordWeight ab.1 = p + d + 2 ∧ wordWeight ab.2 = p
  have htgt : tgt.card = Nat.choose m (p + d + 2) * Nat.choose m p := by
    have hprod : tgt =
        (Finset.univ.filter fun α : BinaryWord m => wordWeight α = p + d + 2) ×ˢ
          (Finset.univ.filter fun β : BinaryWord m => wordWeight β = p) := by
      ext ⟨α, β⟩
      simp [tgt]
    rw [hprod, Finset.card_product, wordWeight_filter_card, wordWeight_filter_card]
  rw [← htgt]
  refine Finset.card_bij (fun ab _ => reflectPair (d : ℤ) ab) ?_ ?_ ?_
  · rintro ⟨α, β⟩ hab
    simp only [badUpperKilledPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    obtain ⟨hw1, hw2, _⟩ := reflectPair_props (d : ℤ) α β (by omega) hab.2.2
    simp only [tgt, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · rintro ⟨α₁, β₁⟩ h1 ⟨α₂, β₂⟩ h2 heq
    simp only [badUpperKilledPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have h1' := (reflectPair_props (d : ℤ) α₁ β₁ (by omega) h1.2.2).2.2
    have h2' := (reflectPair_props (d : ℤ) α₂ β₂ (by omega) h2.2.2).2.2
    rw [← h1', ← h2', heq]
  · rintro ⟨α', β'⟩ hab'
    simp only [tgt, Finset.mem_filter, Finset.mem_univ, true_and] at hab'
    set e : ℤ := -((d : ℤ) + 1)
    have he_neg : e < 0 := by dsimp [e]; omega
    have hlt : (wordWeight β' : ℤ) - (wordWeight α' : ℤ) < e := by dsimp [e]; omega
    obtain ⟨hw1, hw2, hbad, hinv⟩ := unreflectPair_props e α' β' he_neg hlt
    have hd_eq : -e - 1 = (d : ℤ) := by dsimp [e]; omega
    rw [hd_eq] at hbad hinv
    rcases hpair : unreflectPair e (α', β') with ⟨α, β⟩
    rw [hpair] at hw1 hw2 hbad hinv
    refine ⟨(α, β), ?_, hinv⟩
    simp only [badUpperKilledPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    have hw1' : (wordWeight α : ℤ) = (wordWeight α' : ℤ) - ((d : ℤ) + 1) := by
      dsimp [e] at hw1; linarith
    have hw2' : (wordWeight β : ℤ) = (wordWeight β' : ℤ) + ((d : ℤ) + 1) := by
      dsimp [e] at hw2; linarith
    refine ⟨by omega, by omega, hbad⟩

/-- Exact Narayana / Ballot identity for `upperKilledPairs`. -/
theorem narayana_mul_eq (m p d : ℕ) :
    (m + 1) * (upperKilledPairs m p d).card =
      (d + 1) * (Nat.choose (m + 1) p * Nat.choose (m + 1) (p + d + 1)) := by
  cases p with
  | zero =>
      have hsum := card_upperKilledPairs_add_bad m 0 d
      rw [card_badUpperKilledPairs_zero, add_zero, Nat.choose_zero_right, one_mul] at hsum
      rw [hsum, Nat.choose_zero_right, one_mul]
      simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq m d)
  | succ p' =>
      by_cases hbig : m < p' + d + 1
      · have hz1 : Nat.choose m (p' + 1 + d) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hz2 : Nat.choose (m + 1) (p' + 1 + d + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hz3 : (upperKilledPairs m (p' + 1) d).card = 0 := by
          have h := card_upperKilledPairs_add_bad m (p' + 1) d
          rw [hz1, mul_zero] at h
          omega
        rw [hz3, hz2]
        simp
      · have hle : p' + d + 1 ≤ m := by omega
        have hp_le : p' ≤ m := by omega
        have htotal := card_upperKilledPairs_add_bad m (p' + 1) d
        rw [card_badUpperKilledPairs_succ] at htotal
        set M : ℕ := (p' + 1) * (p' + d + 2)
        have hM_pos : 0 < M := by dsimp [M]; positivity
        have hA1 : (p' + 1) * Nat.choose m (p' + 1) = (m - p') * Nat.choose m p' := by
          simpa [Nat.mul_comm] using Nat.choose_succ_right_eq m p'
        have hA2 : (m + 1) * Nat.choose m p' = (p' + 1) * Nat.choose (m + 1) (p' + 1) := by
          simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq m p'
        have hB1 : (p' + d + 2) * Nat.choose m (p' + d + 2) =
            (m - (p' + d + 1)) * Nat.choose m (p' + d + 1) := by
          simpa [Nat.mul_comm] using Nat.choose_succ_right_eq m (p' + d + 1)
        have hB2 : (m + 1) * Nat.choose m (p' + d + 1) =
            (p' + d + 2) * Nat.choose (m + 1) (p' + d + 2) := by
          simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq m (p' + d + 1)
        have hpoly :
            (m - p') * (p' + d + 2) =
              (p' + 1) * (m - (p' + d + 1)) + (m + 1) * (d + 1) := by
          zify [hp_le, hle]
          ring
        have hAB :
            M * ((m + 1) * (upperKilledPairs m (p' + 1) d).card +
                  (m + 1) * (Nat.choose m (p' + d + 2) * Nat.choose m p')) =
              M * ((d + 1) * (Nat.choose (m + 1) (p' + 1) * Nat.choose (m + 1) (p' + d + 2)) +
                  (m + 1) * (Nat.choose m (p' + d + 2) * Nat.choose m p')) := by
          have hlhs :
              M * ((m + 1) * (upperKilledPairs m (p' + 1) d).card +
                    (m + 1) * (Nat.choose m (p' + d + 2) * Nat.choose m p')) =
                (m + 1) * (((p' + 1) * Nat.choose m (p' + 1)) *
                  ((p' + d + 2) * Nat.choose m (p' + d + 1))) := by
            have htot :
                (upperKilledPairs m (p' + 1) d).card +
                  Nat.choose m (p' + d + 2) * Nat.choose m p' =
                Nat.choose m (p' + 1) * Nat.choose m (p' + 1 + d) := htotal
            calc
              M * ((m + 1) * (upperKilledPairs m (p' + 1) d).card +
                    (m + 1) * (Nat.choose m (p' + d + 2) * Nat.choose m p')) =
                  M * (m + 1) * ((upperKilledPairs m (p' + 1) d).card +
                    Nat.choose m (p' + d + 2) * Nat.choose m p') := by ring
              _ = M * (m + 1) * (Nat.choose m (p' + 1) * Nat.choose m (p' + 1 + d)) := by
                rw [htot]
              _ = (m + 1) * (((p' + 1) * Nat.choose m (p' + 1)) *
                    ((p' + d + 2) * Nat.choose m (p' + d + 1))) := by
                dsimp [M]; rw [show p' + 1 + d = p' + d + 1 by omega]; ring
          have hrhs1 :
              M * ((d + 1) * (Nat.choose (m + 1) (p' + 1) * Nat.choose (m + 1) (p' + d + 2))) =
                (d + 1) * (((p' + 1) * Nat.choose (m + 1) (p' + 1)) *
                  ((p' + d + 2) * Nat.choose (m + 1) (p' + d + 2))) := by
            dsimp [M]; ring
          have hrhs2 :
              M * ((m + 1) * (Nat.choose m (p' + d + 2) * Nat.choose m p')) =
                (m + 1) * (p' + 1) * ((p' + d + 2) * Nat.choose m (p' + d + 2)) *
                  Nat.choose m p' := by
            dsimp [M]; ring
          rw [hlhs, hA1, mul_add M, hrhs1, ← hA2, ← hB2, hrhs2, hB1]
          have hgoal :
              (m + 1) * (((m - p') * Nat.choose m p') * ((p' + d + 2) * Nat.choose m (p' + d + 1))) =
                (d + 1) * (((m + 1) * Nat.choose m p') * ((m + 1) * Nat.choose m (p' + d + 1))) +
                  (m + 1) * (p' + 1) * ((m - (p' + d + 1)) * Nat.choose m (p' + d + 1)) *
                    Nat.choose m p' := by
            calc
              (m + 1) * (((m - p') * Nat.choose m p') * ((p' + d + 2) * Nat.choose m (p' + d + 1))) =
                  (m + 1) * ((m - p') * (p' + d + 2)) * (Nat.choose m p' * Nat.choose m (p' + d + 1)) := by
                ring
              _ = (m + 1) * ((p' + 1) * (m - (p' + d + 1)) + (m + 1) * (d + 1)) *
                    (Nat.choose m p' * Nat.choose m (p' + d + 1)) := by rw [hpoly]
              _ = (d + 1) * (((m + 1) * Nat.choose m p') * ((m + 1) * Nat.choose m (p' + d + 1))) +
                    (m + 1) * (p' + 1) * ((m - (p' + d + 1)) * Nat.choose m (p' + d + 1)) *
                      Nat.choose m p' := by ring
          exact hgoal
        have hAB' := Nat.eq_of_mul_eq_mul_left hM_pos hAB
        have hfin := Nat.add_right_cancel hAB'
        simpa [show p' + d + 2 = (p' + 1) + d + 1 by omega] using hfin

/-- Upper-barrier killed real matrix `B_{m, d}`. -/
def upperKilledRealMatrix (m d : ℕ) : Matrix (BinaryWord m) (BinaryWord m) ℝ :=
  fun α β => if upperKilled (d : ℤ) α β then ((2 : ℝ) ^ m)⁻¹ else 0

/-- Upper-barrier killed C⋆-matrix `B_{m, d}`. -/
def upperKilledCStarMatrix (m d : ℕ) : CStarMatrix (BinaryWord m) (BinaryWord m) ℂ :=
  CStarMatrix.ofMatrix (complexifyMatrix (upperKilledRealMatrix m d))

theorem upperKilledRealMatrix_nonneg (m d : ℕ) (α β : BinaryWord m) :
    0 ≤ upperKilledRealMatrix m d α β := by
  unfold upperKilledRealMatrix
  split_ifs <;> positivity

theorem upperKilledCStarMatrix_eq_zero_of_lt {m d : ℕ} (hmd : m < d) :
    upperKilledCStarMatrix m d = 0 := by
  ext α β
  have hfalse : ¬ upperKilled (d : ℤ) α β := by
    rintro ⟨hw, _⟩
    have h1 := wordWeight_le α
    have h2 := wordWeight_le β
    omega
  rw [upperKilledCStarMatrix]
  change (complexifyMatrix (upperKilledRealMatrix m d)) α β = 0
  simp [complexifyMatrix, upperKilledRealMatrix, hfalse]

theorem norm_complexify_upperKilledRealMatrix_le_of_bound (m d : ℕ) {B : ℝ}
    (hB : 0 ≤ B)
    (hcard : ∀ p : ℕ, p + d ≤ m → ((upperKilledPairs m p d).card : ℝ) ≤ B) :
    ‖complexifyMatrix (upperKilledRealMatrix m d)‖ ≤ Real.sqrt B / (2 : ℝ) ^ m := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let T := Matrix.toEuclideanCLM (n := BinaryWord m) (𝕜 := ℂ)
    (complexifyMatrix (upperKilledRealMatrix m d))
  have hnonneg : 0 ≤ (Real.sqrt B / (2 : ℝ) ^ m) * ‖v‖ := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) hnonneg).mp ?_
  have hsq : ‖T v‖ ^ 2 ≤ (B / (4 : ℝ) ^ m) * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpart :
        (∑ α : BinaryWord m, ‖T v α‖ ^ 2) =
          ∑ p ∈ Finset.range (m + 1),
            ∑ α ∈ Finset.univ.filter (fun α : BinaryWord m => wordWeight α = p), ‖T v α‖ ^ 2 := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun α _ => ?_) _
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (wordWeight_le α)
    rw [hpart]
    have hfiber :
        ∀ p ∈ Finset.range (m + 1),
          (∑ α ∈ Finset.univ.filter (fun α : BinaryWord m => wordWeight α = p), ‖T v α‖ ^ 2) ≤
            (B / (4 : ℝ) ^ m) *
              ∑ β ∈ Finset.univ.filter (fun β : BinaryWord m => wordWeight β = p + d), ‖v β‖ ^ 2 := by
      intro p _
      by_cases hpd : p + d ≤ m
      · set Sp := Finset.univ.filter (fun α : BinaryWord m => wordWeight α = p)
        set Sq := Finset.univ.filter (fun β : BinaryWord m => wordWeight β = p + d)
        have hrow : ∀ α ∈ Sp,
            ‖T v α‖ ^ 2 ≤
              (∑ β ∈ Sq, (upperKilledRealMatrix m d α β) ^ 2) * (∑ β ∈ Sq, ‖v β‖ ^ 2) := by
          intro α hα
          have hwα : wordWeight α = p := (Finset.mem_filter.mp hα).2
          have hsum_eq :
              T v α = ∑ β ∈ Sq, (upperKilledRealMatrix m d α β : ℂ) * v β := by
            change (∑ β : BinaryWord m, (upperKilledRealMatrix m d α β : ℂ) * v β) = _
            rw [← Finset.sum_subset (Finset.subset_univ Sq)]
            intro β _ hβ
            by_cases hu : upperKilled (d : ℤ) α β
            · exfalso
              apply hβ
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              have hw := hu.1
              omega
            · simp [upperKilledRealMatrix, hu]
          calc
            ‖T v α‖ ^ 2 = ‖∑ β ∈ Sq, (upperKilledRealMatrix m d α β : ℂ) * v β‖ ^ 2 := by
              rw [hsum_eq]
            _ ≤ (∑ β ∈ Sq, ‖(upperKilledRealMatrix m d α β : ℂ) * v β‖) ^ 2 := by
              gcongr
              exact norm_sum_le _ _
            _ = (∑ β ∈ Sq, upperKilledRealMatrix m d α β * ‖v β‖) ^ 2 := by
              congr 1
              refine Finset.sum_congr rfl fun β _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (upperKilledRealMatrix_nonneg m d α β)]
            _ ≤ (∑ β ∈ Sq, upperKilledRealMatrix m d α β ^ 2) * (∑ β ∈ Sq, ‖v β‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Sq _ _
        calc
          ∑ α ∈ Sp, ‖T v α‖ ^ 2 ≤
              ∑ α ∈ Sp, (∑ β ∈ Sq, upperKilledRealMatrix m d α β ^ 2) * (∑ β ∈ Sq, ‖v β‖ ^ 2) :=
            Finset.sum_le_sum hrow
          _ = (∑ α ∈ Sp, ∑ β ∈ Sq, upperKilledRealMatrix m d α β ^ 2) * (∑ β ∈ Sq, ‖v β‖ ^ 2) := by
            rw [← Finset.sum_mul]
          _ ≤ (B / (4 : ℝ) ^ m) * (∑ β ∈ Sq, ‖v β‖ ^ 2) := by
            gcongr
            have hsq_eq :
                (∑ α ∈ Sp, ∑ β ∈ Sq, upperKilledRealMatrix m d α β ^ 2) =
                  ((upperKilledPairs m p d).card : ℝ) / (4 : ℝ) ^ m := by
              rw [← Finset.sum_product']
              have hprod :
                  Sp ×ˢ Sq = Finset.univ.filter fun ab : BinaryWord m × BinaryWord m =>
                    wordWeight ab.1 = p ∧ wordWeight ab.2 = p + d := by
                ext ⟨α, β⟩; simp [Sp, Sq]
              rw [hprod, Finset.sum_filter]
              have hpt :
                  ∀ ab : BinaryWord m × BinaryWord m,
                    (if wordWeight ab.1 = p ∧ wordWeight ab.2 = p + d then
                        upperKilledRealMatrix m d ab.1 ab.2 ^ 2 else 0) =
                      if ab ∈ upperKilledPairs m p d then ((4 : ℝ) ^ m)⁻¹ else 0 := by
                intro ⟨α, β⟩
                by_cases h1 : wordWeight α = p ∧ wordWeight β = p + d
                · by_cases h2 : prefixBound (d : ℤ) α β
                  · have hwt : (wordWeight β : ℤ) - (wordWeight α : ℤ) = (d : ℤ) := by
                      rw [h1.1, h1.2]; push_cast; ring
                    have hu : upperKilled (d : ℤ) α β := ⟨hwt, h2⟩
                    have hmem : (α, β) ∈ upperKilledPairs m p d := by
                      simp [upperKilledPairs, h1.1, h1.2, h2]
                    simp only [h1, hmem, and_self, ↓reduceIte, upperKilledRealMatrix, hu, inv_pow]
                    have h4m : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by
                      rw [pow_two, ← mul_pow]; congr 1; norm_num
                    rw [h4m]
                  · have hu : ¬ upperKilled (d : ℤ) α β := fun h => h2 h.2
                    have hmem : (α, β) ∉ upperKilledPairs m p d := by
                      simp [upperKilledPairs, h1.1, h1.2, h2]
                    simp only [h1, hmem, and_self, ↓reduceIte, upperKilledRealMatrix, hu]
                    norm_num
                · have hmem : (α, β) ∉ upperKilledPairs m p d := by
                    simp only [upperKilledPairs, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact fun h => h1 ⟨h.1, h.2.1⟩
                  simp only [h1, hmem, ↓reduceIte]
              simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
                div_eq_mul_inv]
            rw [hsq_eq]
            exact div_le_div_of_nonneg_right (hcard p hpd) (by positivity)
      · have hzero :
            ∑ α ∈ Finset.univ.filter (fun α : BinaryWord m => wordWeight α = p), ‖T v α‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun α hα => ?_
          have hwα : wordWeight α = p := (Finset.mem_filter.mp hα).2
          have hT0 : T v α = 0 := by
            change (∑ β : BinaryWord m, (upperKilledRealMatrix m d α β : ℂ) * v β) = 0
            refine Finset.sum_eq_zero fun β _ => ?_
            have hu : ¬ upperKilled (d : ℤ) α β := by
              rintro ⟨hw, _⟩
              have := wordWeight_le β
              omega
            simp [upperKilledRealMatrix, hu]
          simp [hT0]
        rw [hzero]
        positivity
    calc
      ∑ p ∈ Finset.range (m + 1),
          ∑ α ∈ Finset.univ.filter (fun α : BinaryWord m => wordWeight α = p), ‖T v α‖ ^ 2 ≤
          ∑ p ∈ Finset.range (m + 1),
            (B / (4 : ℝ) ^ m) *
              ∑ β ∈ Finset.univ.filter (fun β : BinaryWord m => wordWeight β = p + d), ‖v β‖ ^ 2 :=
        Finset.sum_le_sum hfiber
      _ = (B / (4 : ℝ) ^ m) *
            ∑ p ∈ Finset.range (m + 1),
              ∑ β ∈ Finset.univ.filter (fun β : BinaryWord m => wordWeight β = p + d), ‖v β‖ ^ 2 := by
        rw [← Finset.mul_sum]
      _ ≤ (B / (4 : ℝ) ^ m) * ∑ β : BinaryWord m, ‖v β‖ ^ 2 := by
        gcongr
        have hdisj :
            (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint
              fun p => Finset.univ.filter (fun β : BinaryWord m => wordWeight β = p + d) := by
          intro p₁ _ p₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro β h1 h2
          simp only [Finset.mem_filter] at h1 h2
          exact hne (by omega)
        rw [← Finset.sum_biUnion hdisj]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = (B / (4 : ℝ) ^ m) * ‖v‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  calc
    ‖T v‖ ^ 2 ≤ (B / (4 : ℝ) ^ m) * ‖v‖ ^ 2 := hsq
    _ = ((Real.sqrt B / (2 : ℝ) ^ m) * ‖v‖) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hB]
      have h4m : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by rw [pow_two, ← mul_pow]; norm_num
      rw [h4m]

theorem norm_upperKilledCStarMatrix_zero_le (m : ℕ) :
    ‖upperKilledCStarMatrix m 0‖ ≤ 2 / (m + 1 : ℝ) := by
  have hisom : ‖upperKilledCStarMatrix m 0‖ = ‖complexifyMatrix (upperKilledRealMatrix m 0)‖ :=
    norm_cstarMatrix_ofMatrix_complex _
  rw [hisom]
  have hB : 0 ≤ (4 * (4 : ℝ) ^ m) / (m + 1 : ℝ) ^ 2 := by positivity
  have hcard : ∀ p : ℕ, p + 0 ≤ m →
      ((upperKilledPairs m p 0).card : ℝ) ≤ (4 * (4 : ℝ) ^ m) / (m + 1 : ℝ) ^ 2 := by
    intro p _
    have hnar := narayana_mul_eq m p 0
    have hdiff := choose_sq_diffusive_bound (m + 1) ((m + 1) / 2)
    have hp1 : Nat.choose (m + 1) p ≤ Nat.choose (m + 1) ((m + 1) / 2) :=
      Nat.choose_le_middle p (m + 1)
    have hp2 : Nat.choose (m + 1) (p + 1) ≤ Nat.choose (m + 1) ((m + 1) / 2) :=
      Nat.choose_le_middle (p + 1) (m + 1)
    have hnat : (m + 1) ^ 2 * (upperKilledPairs m p 0).card ≤ 4 * 4 ^ m := by
      calc
        (m + 1) ^ 2 * (upperKilledPairs m p 0).card =
            (m + 1) * ((m + 1) * (upperKilledPairs m p 0).card) := by ring
        _ = (m + 1) * (Nat.choose (m + 1) p * Nat.choose (m + 1) (p + 1)) := by
          rw [hnar]; simp
        _ ≤ (m + 1) * (Nat.choose (m + 1) ((m + 1) / 2) ^ 2) := by
          gcongr
          rw [pow_two]
          exact Nat.mul_le_mul hp1 hp2
        _ ≤ (m + 2) * Nat.choose (m + 1) ((m + 1) / 2) ^ 2 := by gcongr; omega
        _ ≤ 4 ^ (m + 1) := hdiff
        _ = 4 * 4 ^ m := by rw [pow_succ]; ring
    have hreal : (m + 1 : ℝ) ^ 2 * ((upperKilledPairs m p 0).card : ℝ) ≤ 4 * (4 : ℝ) ^ m := by
      exact_mod_cast hnat
    exact (le_div_iff₀ (by positivity)).2 (by linarith)
  refine (norm_complexify_upperKilledRealMatrix_le_of_bound m 0 hB hcard).trans_eq ?_
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  have hsqrt4 : Real.sqrt 4 = 2 := by norm_num
  have hsqrt4m : Real.sqrt ((4 : ℝ) ^ m) = (2 : ℝ) ^ m := by
    rw [show (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 by rw [pow_two, ← mul_pow]; norm_num,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt4, hsqrt4m, Real.sqrt_sq (by positivity)]
  have hnz : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp

theorem norm_upperKilledCStarMatrix_le_quartic (m d : ℕ) :
    ‖upperKilledCStarMatrix m d‖ ≤
      2 * Real.sqrt (d + 1 : ℝ) /
        (Real.sqrt ((m + 1 : ℝ) * (m + 2 : ℝ)) *
          (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 2) := by
  by_cases hdm : m < d
  · rw [upperKilledCStarMatrix_eq_zero_of_lt hdm, norm_zero]
    positivity
  · have hisom : ‖upperKilledCStarMatrix m d‖ = ‖complexifyMatrix (upperKilledRealMatrix m d)‖ :=
      norm_cstarMatrix_ofMatrix_complex _
    rw [hisom]
    let denom : ℝ := (m + 1 : ℝ) * (m + 2 : ℝ) * (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 4
    let B : ℝ := (4 * (d + 1 : ℝ) * (4 : ℝ) ^ m) / denom
    have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
    have hB_nonneg : 0 ≤ B := by dsimp [B]; positivity
    have hcard : ∀ p : ℕ, p + d ≤ m → ((upperKilledPairs m p d).card : ℝ) ≤ B := by
      intro p hpd
      have hnar := narayana_mul_eq m p d
      have hq := quartic_choose_product_bound m p d (by omega)
      have hnar_r :
          (m + 1 : ℝ) * ((upperKilledPairs m p d).card : ℝ) =
            (d + 1 : ℝ) * ((Nat.choose (m + 1) p : ℝ) * Nat.choose (m + 1) (p + d + 1)) := by
        exact_mod_cast hnar
      have hq_r :
          (m + 2 : ℝ) * (16 * (m + 1 : ℝ) + (d : ℝ) ^ 2) ^ 4 *
              ((Nat.choose (m + 1) p : ℝ) * Nat.choose (m + 1) (p + d + 1)) ≤
            4 * (16 * (m + 1 : ℝ)) ^ 4 * (4 : ℝ) ^ m := by
        exact_mod_cast hq
      have hfac :
          1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ)) =
            (16 * (m + 1 : ℝ) + (d : ℝ) ^ 2) / (16 * (m + 1 : ℝ)) := by
        field_simp
      rw [le_div_iff₀ hdenom_pos]
      dsimp [denom]
      rw [hfac, div_pow]
      have hm1_pos : (0 : ℝ) < m + 1 := by positivity
      calc
        ((upperKilledPairs m p d).card : ℝ) *
            ((m + 1 : ℝ) * (m + 2 : ℝ) *
              ((16 * (m + 1 : ℝ) + (d : ℝ) ^ 2) ^ 4 / (16 * (m + 1 : ℝ)) ^ 4)) =
            (m + 2 : ℝ) * (16 * (m + 1 : ℝ) + (d : ℝ) ^ 2) ^ 4 *
              ((m + 1 : ℝ) * ((upperKilledPairs m p d).card : ℝ)) / (16 * (m + 1 : ℝ)) ^ 4 := by
          ring
        _ = (d + 1 : ℝ) * ((m + 2 : ℝ) * (16 * (m + 1 : ℝ) + (d : ℝ) ^ 2) ^ 4 *
              ((Nat.choose (m + 1) p : ℝ) * Nat.choose (m + 1) (p + d + 1))) /
            (16 * (m + 1 : ℝ)) ^ 4 := by
          rw [hnar_r]; ring
        _ ≤ (d + 1 : ℝ) * (4 * (16 * (m + 1 : ℝ)) ^ 4 * (4 : ℝ) ^ m) /
            (16 * (m + 1 : ℝ)) ^ 4 := by gcongr
        _ = 4 * (d + 1 : ℝ) * (4 : ℝ) ^ m := by
          have hnz : (16 * (m + 1 : ℝ)) ^ 4 ≠ 0 := by positivity
          field_simp
    refine (norm_complexify_upperKilledRealMatrix_le_of_bound m d hB_nonneg hcard).trans_eq ?_
    have hsqrt_denom :
        Real.sqrt denom =
          Real.sqrt ((m + 1 : ℝ) * (m + 2 : ℝ)) *
            (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 2 := by
      dsimp [denom]
      rw [Real.sqrt_mul (by positivity),
        show (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 4 =
            ((1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hsqrt_num :
        Real.sqrt (4 * (d + 1 : ℝ) * (4 : ℝ) ^ m) =
          2 * Real.sqrt (d + 1 : ℝ) * (2 : ℝ) ^ m := by
      have h4m : Real.sqrt ((4 : ℝ) ^ m) = (2 : ℝ) ^ m := by
        rw [show (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 by
          rw [pow_two, ← mul_pow]; congr 1; norm_num, Real.sqrt_sq (by positivity)]
      have h4 : Real.sqrt (4 : ℝ) = 2 := by norm_num
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), h4, h4m]
    dsimp [B]
    rw [Real.sqrt_div (by positivity), hsqrt_denom, hsqrt_num]
    have hnz : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp

theorem norm_upperKilledCStarMatrix_le_q4 (m d : ℕ) :
    ‖upperKilledCStarMatrix m d‖ ≤
      2 * Real.sqrt 2 / (Real.sqrt (m + 1 : ℝ) * q4 (m + 1 : ℝ)) := by
  refine (norm_upperKilledCStarMatrix_le_quartic m d).trans ?_
  have hm1_pos : (0 : ℝ) < m + 1 := by positivity
  have ht_poly : ∀ t : ℝ, 16 * t ≤ (1 + t) ^ 8 := by
    intro t
    by_cases ht : 0 ≤ t
    · have hexp : (1 + t) ^ 8 =
          1 + 8 * t + 28 * t ^ 2 + (56 * t ^ 3 + 70 * t ^ 4 + 56 * t ^ 5 + 28 * t ^ 6 + 8 * t ^ 7 + t ^ 8) := by
        ring
      have hnn : 0 ≤ 56 * t ^ 3 + 70 * t ^ 4 + 56 * t ^ 5 + 28 * t ^ 6 + 8 * t ^ 7 + t ^ 8 := by
        positivity
      have hquad : 16 * t ≤ 1 + 8 * t + 28 * t ^ 2 := by
        nlinarith [sq_nonneg (1 - 4 * t), sq_nonneg t]
      linarith
    · have ht' : t < 0 := lt_of_not_ge ht
      have hpos : 0 ≤ (1 + t) ^ 8 := by positivity
      linarith
  have hnum : Real.sqrt (d + 1 : ℝ) ≤
      Real.sqrt 2 * q4 (m + 1 : ℝ) * (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 2 := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (q4_nonneg _)) (sq_nonneg _))).mp ?_
    have hsq :
        (Real.sqrt 2 * q4 (m + 1 : ℝ) * (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 2) ^ 2 =
          2 * Real.sqrt (m + 1 : ℝ) * (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 4 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), q4_sq hm1_pos.le]
      ring
    rw [Real.sq_sqrt (by positivity), hsq]
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp only [Nat.cast_zero, zero_add, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero,
        one_pow, mul_one]
      have h1 : (1 : ℝ) ≤ Real.sqrt (m + 1 : ℝ) :=
        (Real.le_sqrt (by positivity) (by positivity)).2 (by linarith)
      linarith
    · have hd1 : (d + 1 : ℝ) ≤ 2 * (d : ℝ) := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
        linarith
      have ht := ht_poly ((d : ℝ) ^ 2 / (16 * (m + 1 : ℝ)))
      have ht' : (d : ℝ) ^ 2 / (m + 1 : ℝ) ≤ (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 8 := by
        calc
          (d : ℝ) ^ 2 / (m + 1 : ℝ) = 16 * ((d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) := by
            field_simp
          _ ≤ (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 8 := ht
      have hd_sq : (d : ℝ) ^ 2 ≤ (m + 1 : ℝ) * (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 8 := by
        have h := (div_le_iff₀ hm1_pos).1 ht'
        linarith
      have hd_le : (d : ℝ) ≤ Real.sqrt (m + 1 : ℝ) * (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 4 := by
        refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
        calc
          (d : ℝ) ^ 2 ≤ (m + 1 : ℝ) * (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 8 := hd_sq
          _ = (Real.sqrt (m + 1 : ℝ) * (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 4) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hm1_pos.le]; ring
      linarith
  have hden : (m + 1 : ℝ) ≤ Real.sqrt ((m + 1 : ℝ) * (m + 2 : ℝ)) := by
    refine (Real.le_sqrt (by positivity) (by positivity)).2 ?_
    nlinarith
  have hden' : Real.sqrt (m + 1 : ℝ) * Real.sqrt (m + 1 : ℝ) = (m + 1 : ℝ) :=
    Real.mul_self_sqrt hm1_pos.le
  calc
    2 * Real.sqrt (d + 1 : ℝ) /
        (Real.sqrt ((m + 1 : ℝ) * (m + 2 : ℝ)) *
          (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 2) ≤
        2 * (Real.sqrt 2 * q4 (m + 1 : ℝ) * (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 2) /
          ((m + 1 : ℝ) * (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 2) := by
      gcongr
      exact mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (q4_nonneg _)) (sq_nonneg _))
    _ = 2 * Real.sqrt 2 * q4 (m + 1 : ℝ) / (Real.sqrt (m + 1 : ℝ) * Real.sqrt (m + 1 : ℝ)) := by
      have hnz : (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 2 ≠ 0 := by positivity
      rw [hden']
      field_simp
    _ = 2 * Real.sqrt 2 * q4 (m + 1 : ℝ) / (Real.sqrt (m + 1 : ℝ) * (q4 (m + 1 : ℝ) ^ 2)) := by
      rw [q4_sq hm1_pos.le]
    _ = 2 * Real.sqrt 2 / (Real.sqrt (m + 1 : ℝ) * q4 (m + 1 : ℝ)) := by
      have hq4_nz : q4 (m + 1 : ℝ) ≠ 0 := (q4_pos hm1_pos).ne'
      field_simp

private lemma sum_inv_cube_tail_le (M m : ℕ) (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Ico (M + 1) (m + 1), (1 : ℝ) / (d : ℝ) ^ 3 ≤
      1 / (2 * (M : ℝ) ^ 2) := by
  by_cases hle : m + 1 ≤ M + 1
  · simp [Finset.Ico_eq_empty_of_le hle]
  · have hlt : M + 1 ≤ m := by omega
    have hpt : ∀ d ∈ Finset.Ico (M + 1) (m + 1),
        (1 : ℝ) / (d : ℝ) ^ 3 ≤
          (1 / (2 * ((d - 1 : ℕ) : ℝ) ^ 2) - 1 / (2 * (d : ℝ) ^ 2)) := by
      intro d hd
      rw [Finset.mem_Ico] at hd
      have hd1 : 1 ≤ d := by omega
      have hdr : (d : ℝ) ≥ 2 := by exact_mod_cast (by omega : 2 ≤ d)
      have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd1]; norm_num
      rw [hsub]
      have hd_pos : (0 : ℝ) < d := by positivity
      have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      have hrhs :
          1 / (2 * ((d : ℝ) - 1) ^ 2) - 1 / (2 * (d : ℝ) ^ 2) =
            (2 * (d : ℝ) - 1) / (2 * ((d : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2) := by
        field_simp; ring
      rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : 2 * ((d : ℝ) - 1) ^ 2 ≤ (d : ℝ) * (2 * (d : ℝ) - 1) := by nlinarith
      calc
        1 * (2 * ((d : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2) =
            (2 * ((d : ℝ) - 1) ^ 2) * (d : ℝ) ^ 2 := by ring
        _ ≤ ((d : ℝ) * (2 * (d : ℝ) - 1)) * (d : ℝ) ^ 2 := by
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (2 * (d : ℝ) - 1) * (d : ℝ) ^ 3 := by ring
    calc
      ∑ d ∈ Finset.Ico (M + 1) (m + 1), (1 : ℝ) / (d : ℝ) ^ 3 ≤
          ∑ d ∈ Finset.Ico (M + 1) (m + 1),
            (1 / (2 * ((d - 1 : ℕ) : ℝ) ^ 2) - 1 / (2 * (d : ℝ) ^ 2)) :=
        Finset.sum_le_sum hpt
      _ = 1 / (2 * (M : ℝ) ^ 2) - 1 / (2 * (m : ℝ) ^ 2) := by
        have hsub : Finset.Ico (M + 1) (m + 1) = (Finset.range (m - M)).image (fun k => M + k + 1) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; refine ⟨x - M - 1, by omega, by omega⟩
          · rintro ⟨k, hk, rfl⟩; omega
        rw [hsub, Finset.sum_image]
        · simp_rw [Nat.add_sub_cancel]
          have htel := Finset.sum_range_sub'
            (fun k : ℕ => 1 / (2 * ((M + k : ℕ) : ℝ) ^ 2)) (m - M)
          simpa [Nat.add_assoc, show M + (m - M) = m by omega] using htel
        · intro a _ b _ h
          dsimp only at h
          omega
      _ ≤ 1 / (2 * (M : ℝ) ^ 2) := by
        have : 0 ≤ 1 / (2 * (m : ℝ) ^ 2) := by positivity
        linarith

theorem sum_norm_upperKilledCStarMatrix_le (m : ℕ) :
    ∑ d ∈ Finset.range (m + 1), ‖upperKilledCStarMatrix m d‖ ≤
      45 / q4 (m + 1 : ℝ) := by
  set K : ℕ := m + 1
  set M : ℕ := Nat.sqrt (16 * K)
  have hK_pos : (0 : ℝ) < K := by positivity
  have hq4_pos : 0 < q4 (K : ℝ) := q4_pos hK_pos
  have hM_ge4 : 4 ≤ M := by
    have : 4 ^ 2 ≤ 16 * K := by dsimp [K]; omega
    exact Nat.le_sqrt.2 this
  have hM_sq_le : M ^ 2 ≤ 16 * K := by simpa [pow_two] using Nat.sqrt_le (16 * K)
  have hM_lt : 16 * K < (M + 1) ^ 2 := by
    simpa [pow_two, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (16 * K)
  have hM_le_4sqrt : (M : ℝ) ≤ 4 * Real.sqrt (K : ℝ) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    have : (M : ℝ) ^ 2 ≤ 16 * (K : ℝ) := by exact_mod_cast hM_sq_le
    nlinarith [Real.sq_sqrt hK_pos.le]
  have h4sqrt_lt : 4 * Real.sqrt (K : ℝ) ≤ (M : ℝ) + 1 := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    have : 16 * (K : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by
      exact_mod_cast hM_lt.le
    nlinarith [Real.sq_sqrt hK_pos.le]
  have hM1_le : (M : ℝ) + 1 ≤ 5 * Real.sqrt (K : ℝ) := by
    have h4M : (4 : ℝ) ≤ M := by exact_mod_cast hM_ge4
    linarith
  have hM_ge_16_5 : (16 : ℝ) / 5 * Real.sqrt (K : ℝ) ≤ (M : ℝ) := by
    have h4M : (4 : ℝ) ≤ M := by exact_mod_cast hM_ge4
    linarith
  have hsqrt5 : Real.sqrt 5 ≤ 9 / 4 := by
    refine (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    refine (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hhead_le :
      ∑ d ∈ (Finset.range (m + 1)).filter (· ≤ M), ‖upperKilledCStarMatrix m d‖ ≤
        (45 / 2 : ℝ) / q4 (K : ℝ) := by
    have hsum_term :
        ∀ d ∈ (Finset.range (m + 1)).filter (· ≤ M),
          ‖upperKilledCStarMatrix m d‖ ≤
            2 * Real.sqrt ((M : ℝ) + 1) / (K : ℝ) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      have hd_le : (d : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : d + 1 ≤ M + 1)
      have hden_ge : (K : ℝ) ≤ Real.sqrt ((K : ℝ) * ((K : ℝ) + 1)) := by
        refine (Real.le_sqrt (by positivity) (by positivity)).2 ?_
        nlinarith
      have hden_ge' : (K : ℝ) ≤ Real.sqrt ((m + 1 : ℝ) * (m + 2 : ℝ)) *
          (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 2 := by
        have h1 : 1 ≤ (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 2 := by
          have : 0 ≤ (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ)) := by positivity
          nlinarith
        calc
          (K : ℝ) ≤ Real.sqrt ((K : ℝ) * ((K : ℝ) + 1)) := hden_ge
          _ = Real.sqrt ((m + 1 : ℝ) * (m + 2 : ℝ)) := by
            congr 1; dsimp [K]; push_cast; ring
          _ ≤ Real.sqrt ((m + 1 : ℝ) * (m + 2 : ℝ)) *
              (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 2 :=
            le_mul_of_one_le_right (Real.sqrt_nonneg _) h1
      calc
        ‖upperKilledCStarMatrix m d‖ ≤
            2 * Real.sqrt (d + 1 : ℝ) /
              (Real.sqrt ((m + 1 : ℝ) * (m + 2 : ℝ)) *
                (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 2) :=
          norm_upperKilledCStarMatrix_le_quartic m d
        _ ≤ 2 * Real.sqrt ((M : ℝ) + 1) / (K : ℝ) := by
          gcongr
    have hcard_le : ((Finset.range (m + 1)).filter (· ≤ M)).card ≤ M + 1 := by
      calc
        ((Finset.range (m + 1)).filter (· ≤ M)).card ≤
            (Finset.range (M + 1)).card := by
          refine Finset.card_le_card fun x hx => ?_
          rw [Finset.mem_filter] at hx
          rw [Finset.mem_range]
          omega
        _ = M + 1 := Finset.card_range _
    calc
      ∑ d ∈ (Finset.range (m + 1)).filter (· ≤ M), ‖upperKilledCStarMatrix m d‖ ≤
          ((Finset.range (m + 1)).filter (· ≤ M)).card •
            (2 * Real.sqrt ((M : ℝ) + 1) / (K : ℝ)) := by
        simpa using Finset.sum_le_card_nsmul _ _ _ hsum_term
      _ ≤ ((M : ℝ) + 1) * (2 * Real.sqrt ((M : ℝ) + 1) / (K : ℝ)) := by
        rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast hcard_le
      _ ≤ (5 * Real.sqrt (K : ℝ)) * (2 * Real.sqrt (5 * Real.sqrt (K : ℝ)) / (K : ℝ)) := by
        gcongr
      _ = 10 * Real.sqrt 5 * (Real.sqrt (K : ℝ) * q4 (K : ℝ)) / (K : ℝ) := by
        have hs5 : Real.sqrt (5 * Real.sqrt (K : ℝ)) = Real.sqrt 5 * q4 (K : ℝ) := by
          rw [Real.sqrt_mul (by norm_num)]; rfl
        rw [hs5]
        dsimp [q4]
        ring
      _ = 10 * Real.sqrt 5 / q4 (K : ℝ) := by
        calc
          10 * Real.sqrt 5 * (Real.sqrt (K : ℝ) * q4 (K : ℝ)) / (K : ℝ) =
              10 * Real.sqrt 5 * (q4 (K : ℝ) ^ 2 * q4 (K : ℝ)) / (q4 (K : ℝ) ^ 4) := by
            rw [q4_sq hK_pos.le, q4_pow_four hK_pos.le]
          _ = 10 * Real.sqrt 5 / q4 (K : ℝ) := by
            have hnz : q4 (K : ℝ) ≠ 0 := hq4_pos.ne'
            field_simp
      _ ≤ (45 / 2 : ℝ) / q4 (K : ℝ) := by
        gcongr
        linarith
  have htail_le :
      ∑ d ∈ (Finset.range (m + 1)).filter (fun d => ¬ d ≤ M), ‖upperKilledCStarMatrix m d‖ ≤
        (45 / 2 : ℝ) / q4 (K : ℝ) := by
    have hsub : (Finset.range (m + 1)).filter (fun d => ¬ d ≤ M) ⊆ Finset.Ico (M + 1) (m + 1) := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_range] at hd
      rw [Finset.mem_Ico]
      omega
    have hterm :
        ∀ d ∈ Finset.Ico (M + 1) (m + 1),
          ‖upperKilledCStarMatrix m d‖ ≤
            (512 * Real.sqrt 2 * (K : ℝ) / Real.sqrt (M : ℝ)) * ((1 : ℝ) / (d : ℝ) ^ 3) := by
      intro d hd
      rw [Finset.mem_Ico] at hd
      have hd_pos : 0 < d := by omega
      have hd1 : (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
        linarith
      have hM_le_d : Real.sqrt (M : ℝ) ≤ Real.sqrt (d : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : M ≤ d))
      have hden_ge :
          (K : ℝ) * ((d : ℝ) ^ 2 / (16 * (K : ℝ))) ^ 2 ≤
            Real.sqrt ((m + 1 : ℝ) * (m + 2 : ℝ)) *
              (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 2 := by
        have h1 : (K : ℝ) ≤ Real.sqrt ((m + 1 : ℝ) * (m + 2 : ℝ)) := by
          refine (Real.le_sqrt (by positivity) (by positivity)).2 ?_
          dsimp [K]; push_cast; nlinarith
        have h2 : ((d : ℝ) ^ 2 / (16 * (K : ℝ))) ^ 2 ≤
            (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 2 := by
          gcongr
          dsimp [K]; push_cast; linarith
        exact mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)
      calc
        ‖upperKilledCStarMatrix m d‖ ≤
            2 * Real.sqrt (d + 1 : ℝ) /
              (Real.sqrt ((m + 1 : ℝ) * (m + 2 : ℝ)) *
                (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 2) :=
          norm_upperKilledCStarMatrix_le_quartic m d
        _ ≤ 2 * Real.sqrt (2 * (d : ℝ)) / ((K : ℝ) * ((d : ℝ) ^ 2 / (16 * (K : ℝ))) ^ 2) := by
          gcongr
        _ = 512 * Real.sqrt 2 * (K : ℝ) / (Real.sqrt (d : ℝ) * (d : ℝ) ^ 3) := by
          have hd_nz : (d : ℝ) ≠ 0 := by positivity
          have hK_nz : (K : ℝ) ≠ 0 := hK_pos.ne'
          have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
            Real.mul_self_sqrt (by positivity)
          rw [Real.sqrt_mul (by norm_num), div_eq_div_iff (by positivity) (by positivity)]
          calc
            2 * (Real.sqrt 2 * Real.sqrt (d : ℝ)) * (Real.sqrt (d : ℝ) * (d : ℝ) ^ 3) =
                2 * Real.sqrt 2 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (d : ℝ) ^ 3 := by ring
            _ = 2 * Real.sqrt 2 * (d : ℝ) ^ 4 := by rw [hsq]; ring
            _ = 512 * Real.sqrt 2 * (K : ℝ) *
                  ((K : ℝ) * ((d : ℝ) ^ 2 / (16 * (K : ℝ))) ^ 2) := by
                field_simp; ring
        _ ≤ 512 * Real.sqrt 2 * (K : ℝ) / (Real.sqrt (M : ℝ) * (d : ℝ) ^ 3) := by
          gcongr
        _ = (512 * Real.sqrt 2 * (K : ℝ) / Real.sqrt (M : ℝ)) * ((1 : ℝ) / (d : ℝ) ^ 3) := by
          ring
    have hden_eq :
        ((16 / 5 : ℝ) * Real.sqrt (K : ℝ)) ^ 2 * Real.sqrt ((16 / 5 : ℝ) * Real.sqrt (K : ℝ)) =
          (1024 / (25 * Real.sqrt 5)) * ((K : ℝ) * q4 (K : ℝ)) := by
      have hsqK : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hK_pos.le
      have h16_5 : Real.sqrt (16 / 5 : ℝ) = 4 / Real.sqrt 5 := by
        rw [Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by norm_num]
      rw [Real.sqrt_mul (by norm_num), h16_5]
      change ((16 / 5 : ℝ) * Real.sqrt (K : ℝ)) ^ 2 * ((4 / Real.sqrt 5) * q4 (K : ℝ)) = _
      calc
        ((16 / 5 : ℝ) * Real.sqrt (K : ℝ)) ^ 2 * ((4 / Real.sqrt 5) * q4 (K : ℝ)) =
            (1024 / (25 * Real.sqrt 5)) * ((Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) * q4 (K : ℝ)) := by
          ring
        _ = (1024 / (25 * Real.sqrt 5)) * ((K : ℝ) * q4 (K : ℝ)) := by rw [hsqK]
    calc
      ∑ d ∈ (Finset.range (m + 1)).filter (fun d => ¬ d ≤ M), ‖upperKilledCStarMatrix m d‖ ≤
          ∑ d ∈ Finset.Ico (M + 1) (m + 1), ‖upperKilledCStarMatrix m d‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
      _ ≤ ∑ d ∈ Finset.Ico (M + 1) (m + 1),
            (512 * Real.sqrt 2 * (K : ℝ) / Real.sqrt (M : ℝ)) * ((1 : ℝ) / (d : ℝ) ^ 3) :=
        Finset.sum_le_sum hterm
      _ = (512 * Real.sqrt 2 * (K : ℝ) / Real.sqrt (M : ℝ)) *
            ∑ d ∈ Finset.Ico (M + 1) (m + 1), (1 : ℝ) / (d : ℝ) ^ 3 := by
        rw [← Finset.mul_sum]
      _ ≤ (512 * Real.sqrt 2 * (K : ℝ) / Real.sqrt (M : ℝ)) * (1 / (2 * (M : ℝ) ^ 2)) := by
        gcongr
        exact sum_inv_cube_tail_le M m (by omega)
      _ = 256 * Real.sqrt 2 * (K : ℝ) / ((M : ℝ) ^ 2 * Real.sqrt (M : ℝ)) := by ring
      _ ≤ 256 * Real.sqrt 2 * (K : ℝ) /
            (((16 / 5 : ℝ) * Real.sqrt (K : ℝ)) ^ 2 * Real.sqrt ((16 / 5 : ℝ) * Real.sqrt (K : ℝ))) := by
        gcongr
      _ = (25 / 4 * Real.sqrt 2 * Real.sqrt 5) / q4 (K : ℝ) := by
        rw [hden_eq]
        have hK_nz : (K : ℝ) ≠ 0 := hK_pos.ne'
        have hq4_nz : q4 (K : ℝ) ≠ 0 := hq4_pos.ne'
        have hs5_nz : Real.sqrt 5 ≠ 0 := by positivity
        field_simp
        ring
      _ ≤ (45 / 2 : ℝ) / q4 (K : ℝ) := by
        gcongr
        calc
          25 / 4 * Real.sqrt 2 * Real.sqrt 5 ≤ 25 / 4 * (3 / 2) * (9 / 4) := by gcongr
          _ ≤ 45 / 2 := by norm_num
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (· ≤ M)
    (fun d => ‖upperKilledCStarMatrix m d‖)
  have hK_eq : (K : ℝ) = (m + 1 : ℝ) := by dsimp [K]; push_cast; rfl
  rw [hK_eq] at hhead_le htail_le
  calc
    ∑ d ∈ Finset.range (m + 1), ‖upperKilledCStarMatrix m d‖ =
        ∑ d ∈ (Finset.range (m + 1)).filter (· ≤ M), ‖upperKilledCStarMatrix m d‖ +
          ∑ d ∈ (Finset.range (m + 1)).filter (fun d => ¬ d ≤ M),
            ‖upperKilledCStarMatrix m d‖ := hsplit.symm
    _ ≤ (45 / 2 : ℝ) / q4 (m + 1 : ℝ) + (45 / 2 : ℝ) / q4 (m + 1 : ℝ) :=
      add_le_add hhead_le htail_le
    _ = 45 / q4 (m + 1 : ℝ) := by ring

def killedPathWordRealMatrix (n j r m : ℕ) : Matrix (BinaryWord m) (BinaryWord m) ℝ :=
  fun α β => if pathReaches n j r α β then ((2 : ℝ) ^ m)⁻¹ else 0

theorem killedPathCStarMatrix_eq_word (n j r m : ℕ) :
    killedPathCStarMatrix n j r m =
      CStarMatrix.ofMatrix (complexifyMatrix (killedPathWordRealMatrix n j r m)) := by
  ext α β
  rw [killedPathCStarMatrix_apply]
  change _ = (complexifyMatrix (killedPathWordRealMatrix n j r m)) α β
  simp only [complexifyMatrix, Matrix.map_apply, killedPathWordRealMatrix]
  split_ifs <;> norm_num

theorem norm_killedPathCStarMatrix_top_le (n r m : ℕ) :
    ‖killedPathCStarMatrix n n r m‖ ≤ if r ≤ n then ‖upperKilledCStarMatrix m (n - r)‖ else 0 := by
  by_cases hrn : r ≤ n
  · simp only [hrn, ↓reduceIte]
    rw [killedPathCStarMatrix_eq_word, upperKilledCStarMatrix,
      norm_cstarMatrix_ofMatrix_complex, norm_cstarMatrix_ofMatrix_complex]
    refine norm_complexifyMatrix_mono _ _
      (fun α β => by unfold killedPathWordRealMatrix; split_ifs <;> positivity)
      (fun α β => ?_)
    unfold killedPathWordRealMatrix upperKilledRealMatrix
    by_cases hp : pathReaches n n r α β
    · have hu := (upperKilled_of_pathReaches_top hp).2
      have hcast : ((n : ℤ) - (r : ℤ)) = ((n - r : ℕ) : ℤ) := by omega
      rw [hcast] at hu
      simp [hp, hu]
    · simp only [hp, ↓reduceIte]
      split_ifs <;> positivity
  · simp only [hrn, ↓reduceIte]
    have hzero : killedPathCStarMatrix n n r m = 0 := by
      ext α β
      rw [killedPathCStarMatrix_apply]
      have hfalse : ¬ pathReaches n n r α β := fun hp => hrn (upperKilled_of_pathReaches_top hp).1
      simp [hfalse]
    rw [hzero, norm_zero]

theorem norm_killedPathCStarMatrix_top_q4_le (n r m : ℕ) :
    ‖killedPathCStarMatrix n n r m‖ ≤
      2 * Real.sqrt 2 / (Real.sqrt (m + 1 : ℝ) * q4 (m + 1 : ℝ)) := by
  refine (norm_killedPathCStarMatrix_top_le n r m).trans ?_
  split_ifs
  · exact norm_upperKilledCStarMatrix_le_q4 m (n - r)
  · exact div_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (q4_nonneg _))

theorem norm_killedPathCStarMatrix_top_self_le (n m : ℕ) :
    ‖killedPathCStarMatrix n n n m‖ ≤ 2 / (m + 1 : ℝ) := by
  refine (norm_killedPathCStarMatrix_top_le n n m).trans ?_
  simp only [le_refl, ↓reduceIte, Nat.sub_self]
  exact norm_upperKilledCStarMatrix_zero_le m

theorem norm_killedPathCStarMatrix_right_le (n j m : ℕ) :
    ‖killedPathCStarMatrix n j n m‖ ≤ if j ≤ n then ‖upperKilledCStarMatrix m (n - j)‖ else 0 := by
  by_cases hjn : j ≤ n
  · simp only [hjn, ↓reduceIte]
    let M : CStarMatrix (BinaryWord m) (BinaryWord m) ℂ :=
      CStarMatrix.reindexₐ ℂ ℂ (revWordEquiv m) (star (killedPathCStarMatrix n j n m))
    have hnorm : ‖killedPathCStarMatrix n j n m‖ = ‖M‖ := by
      rw [← norm_star (killedPathCStarMatrix n j n m)]
      symm
      exact NonUnitalStarAlgHom.norm_map
        (CStarMatrix.reindexₐ ℂ ℂ (revWordEquiv m))
        (CStarMatrix.reindexₐ ℂ ℂ (revWordEquiv m)).injective _
    let Mreal : Matrix (BinaryWord m) (BinaryWord m) ℝ :=
      fun α β => if pathReaches n j n (revWord β) (revWord α) then ((2 : ℝ) ^ m)⁻¹ else 0
    have hMeq : M = CStarMatrix.ofMatrix (complexifyMatrix Mreal) := by
      ext α β
      change (star (killedPathCStarMatrix n j n m)) ((revWordEquiv m).symm α) ((revWordEquiv m).symm β) =
        ((Mreal α β : ℝ) : ℂ)
      rw [CStarMatrix.star_apply, killedPathCStarMatrix_apply]
      change star (if pathReaches n j n (revWord β) (revWord α) then (((2 : ℝ) ^ m)⁻¹ : ℂ) else 0) =
        ((Mreal α β : ℝ) : ℂ)
      dsimp only [Mreal]
      by_cases hp : pathReaches n j n (revWord β) (revWord α)
      · simp [hp]
      · simp [hp]
    rw [hnorm, hMeq, upperKilledCStarMatrix,
      norm_cstarMatrix_ofMatrix_complex, norm_cstarMatrix_ofMatrix_complex]
    refine norm_complexifyMatrix_mono _ _ (fun α β => by dsimp [Mreal]; split_ifs <;> positivity)
      (fun α β => ?_)
    dsimp [Mreal]
    unfold upperKilledRealMatrix
    by_cases hp : pathReaches n j n (revWord β) (revWord α)
    · have hu := (upperKilled_revWord_of_pathReaches_right hp).2
      have hcast : ((n : ℤ) - (j : ℤ)) = ((n - j : ℕ) : ℤ) := by omega
      rw [hcast] at hu
      have hrev1 : revWord (revWord α) = α := (revWordEquiv m).left_inv α
      have hrev2 : revWord (revWord β) = β := (revWordEquiv m).left_inv β
      rw [hrev1, hrev2] at hu
      simp [hp, hu]
    · simp only [hp, ↓reduceIte]
      split_ifs <;> positivity
  · simp only [hjn, ↓reduceIte]
    have hzero : killedPathCStarMatrix n j n m = 0 := by
      ext α β
      rw [killedPathCStarMatrix_apply]
      have hfalse : ¬ pathReaches n j n α β := fun hp => hjn (pathReaches_end_bounds hp).2
      simp [hfalse]
    rw [hzero, norm_zero]

theorem norm_iterated_walk_scalarPointSource_top_q4_le
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (n m : ℕ) (u v : A) (h : IsCuntzPair u v) :
    ‖(walkOperator n u v)^[m] (scalarPointSource n n)‖ ≤
      2 * Real.sqrt 2 / (Real.sqrt (m + 1 : ℝ) * q4 (m + 1 : ℝ)) := by
  rw [pi_norm_le_iff_of_nonneg (div_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) (q4_nonneg _)))]
  intro k
  rw [← extended_fin n ((walkOperator n u v)^[m] (scalarPointSource n n)) k,
    ← IsCuntzPair.norm_iteratedBlock h m,
    iteratedBlock_scalarPointSource_eq_killedPath n n (k + 2) m u v h,
    norm_scalarCStarMatrixHom]
  exact norm_killedPathCStarMatrix_top_q4_le n (k + 2) m

theorem norm_iterated_walk_scalarPointSource_top_last_le
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (n m : ℕ) (u v : A) (h : IsCuntzPair u v) :
    ‖extended n ((walkOperator n u v)^[m] (scalarPointSource n n)) n‖ ≤
      2 / (m + 1 : ℝ) := by
  rw [← IsCuntzPair.norm_iteratedBlock h m,
    iteratedBlock_scalarPointSource_eq_killedPath n n n m u v h,
    norm_scalarCStarMatrixHom]
  exact norm_killedPathCStarMatrix_top_self_le n m

private theorem pathEntry_eq_sum_Icc {A : Type*} [CStarAlgebra A] (n : ℕ) (x : YVector n A) :
    ∀ {m : ℕ} (r : ℕ) (α β : BinaryWord m),
      pathEntry n x r α β =
        ∑ j ∈ Finset.Icc 2 n,
          if pathReaches n j r α β then ((2 : ℂ) ^ m)⁻¹ • extended n x j else 0
  | 0, r, α, β => by
      simp only [pathEntry, pow_zero, inv_one, one_smul]
      by_cases hr : 2 ≤ r ∧ r ≤ n
      · rw [Finset.sum_eq_single r]
        · simp [pathReaches, hr]
        · intro j _ hjr
          have hfalse : ¬ pathReaches n j r α β := fun hp => hjr hp.2.2.symm
          simp [hfalse]
        · intro hmem
          exfalso
          exact hmem (Finset.mem_Icc.2 hr)
      · have hzero : extended n x r = 0 := by rw [extended]; simp [hr]
        rw [hzero]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        have hfalse : ¬ pathReaches n j r α β := fun hp => hr ⟨hp.1, hp.2.1⟩
        simp [hfalse]
  | m + 1, r, α, β => by
      by_cases hr : 2 ≤ r ∧ r ≤ n
      · rw [pathEntry]
        simp only [hr, and_self, ↓reduceIte]
        rw [pathEntry_eq_sum_Icc n x (shiftCoordinate r (α 0) (β 0)) (Fin.tail α) (Fin.tail β)]
        have hsmul :
            (1 / 2 : ℂ) •
                ∑ j ∈ Finset.Icc 2 n,
                  (if pathReaches n j (shiftCoordinate r (α 0) (β 0)) (Fin.tail α) (Fin.tail β)
                    then ((2 : ℂ) ^ m)⁻¹ • extended n x j else 0) =
              ∑ j ∈ Finset.Icc 2 n,
                (1 / 2 : ℂ) •
                  (if pathReaches n j (shiftCoordinate r (α 0) (β 0)) (Fin.tail α) (Fin.tail β)
                    then ((2 : ℂ) ^ m)⁻¹ • extended n x j else 0) :=
          Finset.smul_sum
        rw [hsmul]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hp : pathReaches n j (shiftCoordinate r (α 0) (β 0)) (Fin.tail α) (Fin.tail β)
        · have hp' : pathReaches n j r α β := ⟨hr.1, hr.2, hp⟩
          simp only [hp, hp', ↓reduceIte, smul_smul]
          congr 1
          rw [pow_succ, mul_inv, one_div]
          ring
        · have hp' : ¬ pathReaches n j r α β := fun h => hp h.2.2
          simp [hp, hp']
      · rw [pathEntry]
        simp only [hr, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        have hfalse : ¬ pathReaches n j r α β := fun hp => hr ⟨hp.1, hp.2.1⟩
        simp [hfalse]

theorem norm_iterated_walk_any_last_le
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
    (n m : ℕ) (u v : A) (h : IsCuntzPair u v) (x : YVector n A) :
    ‖extended n ((walkOperator n u v)^[m] x) n‖ ≤
      (45 / q4 (m + 1 : ℝ)) * ‖x‖ := by
  have him :
      IsCuntzPair.iteratedBlockStarAlgHom h m (extended n ((walkOperator n u v)^[m] x) n) =
        ∑ j ∈ Finset.Icc 2 n,
          scalarCStarMatrixHom (A := A) (killedPathCStarMatrix n j n m) *
            cstarDiagonal (extended n x j) := by
    ext α β
    rw [IsCuntzPair.iteratedBlockStarAlgHom_apply, iterated_walk_path n u v h,
      pathEntry_eq_sum_Icc]
    have hsum_apply :
        ∀ (s : Finset ℕ) (f : ℕ → CStarMatrix (BinaryWord m) (BinaryWord m) A),
          (∑ j ∈ s, f j) α β = ∑ j ∈ s, f j α β := by
      intro s f
      induction s using Finset.induction with
      | empty => rfl
      | @insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj]
          change f j α β + (∑ x ∈ s, f x) α β = f j α β + ∑ x ∈ s, f x α β
          rw [ih]
    rw [hsum_apply (Finset.Icc 2 n)
      (fun j => scalarCStarMatrixHom (A := A) (killedPathCStarMatrix n j n m) *
        cstarDiagonal (extended n x j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [CStarMatrix.mul_apply, scalarCStarMatrixHom_apply,
      killedPathCStarMatrix_apply, cstarDiagonal_apply]
    rw [Finset.sum_eq_single β]
    · simp only [↓reduceIte]
      split_ifs
      · rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      · simp
    · intro γ _ hγ
      simp [hγ]
    · simp
  have hstep :
      ‖extended n ((walkOperator n u v)^[m] x) n‖ ≤
        ∑ j ∈ Finset.Icc 2 n, ‖killedPathCStarMatrix n j n m‖ * ‖extended n x j‖ := by
    rw [← IsCuntzPair.norm_iteratedBlock h m, him]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    refine (norm_mul_le _ _).trans ?_
    rw [norm_scalarCStarMatrixHom, norm_cstarDiagonal]
  have hsub :
      ∑ j ∈ Finset.Icc 2 n, ‖killedPathCStarMatrix n j n m‖ * ‖extended n x j‖ ≤
        (∑ d ∈ Finset.range (n - 1), ‖upperKilledCStarMatrix m d‖) * ‖x‖ := by
    have hpt :
        ∀ j ∈ Finset.Icc 2 n,
          ‖killedPathCStarMatrix n j n m‖ * ‖extended n x j‖ ≤
            ‖upperKilledCStarMatrix m (n - j)‖ * ‖x‖ := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hx : ‖extended n x j‖ ≤ ‖x‖ := by
        rw [extended_apply n x j hj.1 hj.2]
        exact norm_le_pi_norm x _
      have hk := norm_killedPathCStarMatrix_right_le n j m
      simp only [hj.2, ↓reduceIte] at hk
      exact mul_le_mul hk hx (norm_nonneg _) (norm_nonneg _)
    calc
      ∑ j ∈ Finset.Icc 2 n, ‖killedPathCStarMatrix n j n m‖ * ‖extended n x j‖ ≤
          ∑ j ∈ Finset.Icc 2 n, ‖upperKilledCStarMatrix m (n - j)‖ * ‖x‖ :=
        Finset.sum_le_sum hpt
      _ = (∑ j ∈ Finset.Icc 2 n, ‖upperKilledCStarMatrix m (n - j)‖) * ‖x‖ := by
        rw [← Finset.sum_mul]
      _ = (∑ d ∈ Finset.range (n - 1), ‖upperKilledCStarMatrix m d‖) * ‖x‖ := by
        congr 1
        refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro j hj
          rw [Finset.mem_Icc] at hj
          rw [Finset.mem_range]
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          rw [Finset.mem_Icc] at hj₁ hj₂
          omega
        · intro d hd
          rw [Finset.mem_range] at hd
          refine ⟨n - d, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
  have hsum_le :
      ∑ d ∈ Finset.range (n - 1), ‖upperKilledCStarMatrix m d‖ ≤
        ∑ d ∈ Finset.range (m + 1), ‖upperKilledCStarMatrix m d‖ := by
    have hsplit :
        ∑ d ∈ Finset.range (n - 1), ‖upperKilledCStarMatrix m d‖ =
          ∑ d ∈ (Finset.range (n - 1)).filter (· < m + 1), ‖upperKilledCStarMatrix m d‖ := by
      symm
      refine Finset.sum_filter_of_ne fun d _ hzero => ?_
      by_contra hge
      rw [upperKilledCStarMatrix_eq_zero_of_lt (by omega), norm_zero] at hzero
      exact hzero rfl
    rw [hsplit]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun d hd => by rw [Finset.mem_filter] at hd; exact Finset.mem_range.2 hd.2)
      (fun _ _ _ => norm_nonneg _)
  calc
    ‖extended n ((walkOperator n u v)^[m] x) n‖ ≤
        (∑ d ∈ Finset.range (n - 1), ‖upperKilledCStarMatrix m d‖) * ‖x‖ :=
      hstep.trans hsub
    _ ≤ (∑ d ∈ Finset.range (m + 1), ‖upperKilledCStarMatrix m d‖) * ‖x‖ := by
      gcongr
    _ ≤ (45 / q4 (m + 1 : ℝ)) * ‖x‖ := by
      gcongr
      exact sum_norm_upperKilledCStarMatrix_le m

end UpperBarrierAndNarayana

end Optim.Commutators
