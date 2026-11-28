module

public import C85a.Nonlinear
public import C85a.IncidenceBound
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Tactic

@[expose] public section

/-!
# The finite matrix template

This file develops the finite-dimensional matrix construction from Sections 2
and 6 of the paper.  We first record norm estimates for diagonal, shift, and
single-column matrices over an arbitrary unital C⋆-algebra.
-/

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace Optim.Commutators

open CStarMatrix WithCStarModule

open scoped ComplexOrder Classical

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The scalar lower shift, written as a cut-down cyclic permutation. -/
def scalarLowerShift (n : ℕ) : CStarMatrix (Fin n) (Fin n) ℂ :=
  CStarMatrix.ofMatrix
    (Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) = 0 then 0 else 1) *
      Equiv.Perm.permMatrix ℂ (finRotate n).symm)

@[simp]
theorem scalarLowerShift_apply (n : ℕ) (i j : Fin n) :
    scalarLowerShift n i j = if (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := by
  rw [scalarLowerShift]
  change (Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) = 0 then (0 : ℂ) else 1) *
    Equiv.Perm.permMatrix ℂ (finRotate n).symm) i j = _
  rw [Matrix.diagonal_mul]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  by_cases hi : (i : ℕ) = 0
  · simp [hi]
  · haveI : NeZero n := i.neZero
    have hi' : i ≠ 0 := by
      intro h
      apply hi
      simpa [h]
    have hrot : ((finRotate n).symm i : ℕ) = (i : ℕ) - 1 :=
      coe_finRotate_symm_of_ne_zero hi'
    simp only [hi, if_false, one_mul]
    have hiff : ((finRotate n).symm i = j) ↔
        (j : ℕ) + 1 = (i : ℕ) := by
      rw [Fin.ext_iff, hrot]
      omega
    simp only [hiff]

/-- The lower shift is a contraction. -/
theorem norm_scalarLowerShift_le (n : ℕ) : ‖scalarLowerShift n‖ ≤ 1 := by
  rw [scalarLowerShift, norm_cstarMatrix_ofMatrix_complex]
  calc
    ‖Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) = 0 then 0 else 1) *
        Equiv.Perm.permMatrix ℂ (finRotate n).symm‖
        ≤ ‖Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) = 0 then 0 else 1)‖ *
            ‖Equiv.Perm.permMatrix ℂ (finRotate n).symm‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * 1 := by
      gcongr
      · rw [Matrix.l2_opNorm_diagonal]
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        split_ifs <;> simp
      · exact Matrix.permMatrix_l2_opNorm_le _
    _ = 1 := one_mul 1

/-- The weighted upper shift whose nonzero weights are `1, ..., n-1`. -/
def scalarWeightedUpperShift (n : ℕ) : CStarMatrix (Fin n) (Fin n) ℂ :=
  CStarMatrix.ofMatrix
    (Matrix.diagonal (fun i : Fin n ↦
        if (i : ℕ) + 1 < n then (((i : ℕ) + 1 : ℕ) : ℂ) else 0) *
      Equiv.Perm.permMatrix ℂ (finRotate n))

@[simp]
theorem scalarWeightedUpperShift_apply (n : ℕ) (i j : Fin n) :
    scalarWeightedUpperShift n i j =
      if (i : ℕ) + 1 = (j : ℕ) then (((i : ℕ) + 1 : ℕ) : ℂ) else 0 := by
  rw [scalarWeightedUpperShift]
  change (Matrix.diagonal (fun i : Fin n ↦
      if (i : ℕ) + 1 < n then (((i : ℕ) + 1 : ℕ) : ℂ) else 0) *
    Equiv.Perm.permMatrix ℂ (finRotate n)) i j = _
  rw [Matrix.diagonal_mul]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  by_cases hi : (i : ℕ) + 1 < n
  · have hrot : (finRotate n i : ℕ) = (i : ℕ) + 1 := by
      cases n with
      | zero => omega
      | succ m =>
          apply coe_finRotate_of_ne_last
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
    simp only [hi, if_true]
    have hiff : (finRotate n i = j) ↔ (i : ℕ) + 1 = (j : ℕ) := by
      rw [Fin.ext_iff, hrot]
    simp only [hiff]
    simp
  · have hj : ¬(i : ℕ) + 1 = (j : ℕ) := by omega
    simp [hi, hj]

/-- The weighted upper shift has norm at most `n`. -/
theorem norm_scalarWeightedUpperShift_le (n : ℕ) :
    ‖scalarWeightedUpperShift n‖ ≤ n := by
  rw [scalarWeightedUpperShift, norm_cstarMatrix_ofMatrix_complex]
  calc
    ‖Matrix.diagonal (fun i : Fin n ↦
          if (i : ℕ) + 1 < n then (((i : ℕ) + 1 : ℕ) : ℂ) else 0) *
        Equiv.Perm.permMatrix ℂ (finRotate n)‖
        ≤ ‖Matrix.diagonal (fun i : Fin n ↦
            if (i : ℕ) + 1 < n then (((i : ℕ) + 1 : ℕ) : ℂ) else 0)‖ *
            ‖Equiv.Perm.permMatrix ℂ (finRotate n)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ n * 1 := by
      gcongr
      · rw [Matrix.l2_opNorm_diagonal]
        rw [pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
        intro i
        split_ifs with hi
        · rw [Complex.norm_natCast]
          exact_mod_cast Nat.le_of_lt hi
        · simp
      · exact Matrix.permMatrix_l2_opNorm_le _
    _ = n := mul_one _

/-- A coarse but dimension-explicit estimate by the sum of entry norms. -/
theorem norm_cstarMatrix_le_sum_entry_norm {m n : Type*} [Fintype m] [Fintype n]
    (M : CStarMatrix m n A) :
    ‖M‖ ≤ ∑ j : n, ∑ i : m, ‖M i j‖ := by
  rw [norm_def]
  refine (toCLM M).opNorm_le_bound (by positivity) fun v ↦ ?_
  simp only [toCLM_apply_eq_sum, Finset.sum_mul]
  apply pi_norm_le_sum_norm _ |>.trans
  gcongr with i _
  apply norm_sum_le _ _ |>.trans
  gcongr with j _
  apply norm_mul_le _ _ |>.trans
  rw [mul_comm]
  gcongr
  exact norm_apply_le_norm v j

/-- A matrix supported in one column has norm bounded by the sum of the
norms in that column. -/
theorem norm_cstarMatrix_le_sum_column_norm {n : ℕ} (j₀ : Fin n)
    (M : CStarMatrix (Fin n) (Fin n) A)
    (hM : ∀ i j, j ≠ j₀ → M i j = 0) :
    ‖M‖ ≤ ∑ i, ‖M i j₀‖ := by
  calc
    ‖M‖ ≤ ∑ j : Fin n, ∑ i : Fin n, ‖M i j‖ :=
      norm_cstarMatrix_le_sum_entry_norm M
    _ = ∑ i, ‖M i j₀‖ := by
      rw [Finset.sum_eq_single j₀]
      · intro j _ hj
        simp [hM _ j hj]
      · simp

/-- The final coordinate of `Fin n`, with positivity supplied explicitly. -/
def lastIndex (n : ℕ) (hn : 0 < n) : Fin n := ⟨n - 1, by omega⟩

@[simp]
theorem lastIndex_val (n : ℕ) (hn : 0 < n) : (lastIndex n hn : ℕ) = n - 1 := rfl

/-- A matrix supported in its final column. -/
def lastColumn {n : ℕ} (hn : 0 < n) (a : Fin n → A) :
    CStarMatrix (Fin n) (Fin n) A :=
  CStarMatrix.ofMatrix fun i j ↦ if j = lastIndex n hn then a i else 0

@[simp]
theorem lastColumn_apply {n : ℕ} (hn : 0 < n) (a : Fin n → A) (i j : Fin n) :
    lastColumn hn a i j = if j = lastIndex n hn then a i else 0 := rfl

theorem norm_lastColumn_le {n : ℕ} (hn : 0 < n) (a : Fin n → A) :
    ‖lastColumn hn a‖ ≤ ∑ i, ‖a i‖ := by
  calc
    ‖lastColumn hn a‖ ≤ ∑ i, ‖lastColumn hn a i (lastIndex n hn)‖ := by
      apply norm_cstarMatrix_le_sum_column_norm (lastIndex n hn)
      intro i j hj
      change (if j = lastIndex n hn then a i else 0) = 0
      simp [hj]
    _ = ∑ i, ‖a i‖ := by simp

theorem norm_lastColumn_le_card_mul {n : ℕ} (hn : 0 < n) (a : Fin n → A) :
    ‖lastColumn hn a‖ ≤ n * ‖a‖ := by
  calc
    ‖lastColumn hn a‖ ≤ ∑ i, ‖a i‖ := norm_lastColumn_le hn a
    _ ≤ ∑ _i : Fin n, ‖a‖ := by
      gcongr with i
      exact norm_le_pi_norm a i
    _ = n * ‖a‖ := by simp

/-- The lower shift with constant coefficient `a`. -/
def lowerShiftWith {n : ℕ} (a : A) : CStarMatrix (Fin n) (Fin n) A :=
  scalarCStarMatrixHom (A := A) (scalarLowerShift n) * cstarDiagonal a

@[simp]
theorem lowerShiftWith_apply {n : ℕ} (a : A) (i j : Fin n) :
    lowerShiftWith (n := n) a i j =
      if (j : ℕ) + 1 = (i : ℕ) then a else 0 := by
  rw [lowerShiftWith, CStarMatrix.mul_apply]
  simp only [cstarDiagonal_apply]
  rw [Finset.sum_eq_single j]
  · rw [scalarCStarMatrixHom_apply, scalarLowerShift_apply]
    split_ifs <;> simp_all
  · intro k _ hkj
    simp [hkj]
  · simp

theorem norm_lowerShiftWith_le [Nontrivial A] {n : ℕ} (hn : 0 < n) (a : A) :
    ‖lowerShiftWith (n := n) a‖ ≤ ‖a‖ := by
  letI : Nonempty (Fin n) := ⟨lastIndex n hn⟩
  calc
    ‖lowerShiftWith (n := n) a‖ ≤
        ‖scalarCStarMatrixHom (A := A) (scalarLowerShift n)‖ *
          ‖cstarDiagonal (κ := Fin n) a‖ := norm_mul_le _ _
    _ = ‖scalarLowerShift n‖ * ‖a‖ := by
      rw [norm_scalarCStarMatrixHom, norm_cstarDiagonal]
    _ ≤ 1 * ‖a‖ := by
      gcongr
      exact norm_scalarLowerShift_le n
    _ = ‖a‖ := one_mul _

/-- The weighted upper shift, amplified from scalars to `A`. -/
def weightedUpperShift (n : ℕ) : CStarMatrix (Fin n) (Fin n) A :=
  scalarCStarMatrixHom (A := A) (scalarWeightedUpperShift n)

@[simp]
theorem weightedUpperShift_apply (n : ℕ) (i j : Fin n) :
    weightedUpperShift (A := A) n i j =
      if (i : ℕ) + 1 = (j : ℕ) then
        (((i : ℕ) + 1 : ℕ) : ℂ) • (1 : A) else 0 := by
  rw [weightedUpperShift, scalarCStarMatrixHom_apply,
    scalarWeightedUpperShift_apply]
  split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]

theorem norm_weightedUpperShift_le [Nontrivial A] (n : ℕ) :
    ‖weightedUpperShift (A := A) n‖ ≤ n := by
  rw [weightedUpperShift, norm_scalarCStarMatrixHom]
  exact norm_scalarWeightedUpperShift_le n

/-- The matrix `X` from equation (2.1), in zero-based coordinates. -/
def templateX {n : ℕ} (hn : 0 < n) (δ : ℝ) (b : XVector n A) :
    CStarMatrix (Fin n) (Fin n) A :=
  lowerShiftWith (n := n) (1 : A) + (δ : ℂ) • lastColumn hn b

@[simp]
theorem templateX_apply {n : ℕ} (hn : 0 < n) (δ : ℝ) (b : XVector n A)
    (i j : Fin n) :
    templateX hn δ b i j =
      (if (j : ℕ) + 1 = (i : ℕ) then 1 else 0) +
        (δ : ℂ) • (if j = lastIndex n hn then b i else 0) := by
  rw [templateX, CStarMatrix.add_apply, lowerShiftWith_apply,
    CStarMatrix.smul_apply, lastColumn_apply]

/-- The matrix `D` from equation (2.2), in zero-based coordinates. -/
def templateD {n : ℕ} (hn : 0 < n) (δ : ℝ) (u v : A) (b : XVector n A) :
    CStarMatrix (Fin n) (Fin n) A :=
  ((δ : ℂ)⁻¹) • lowerShiftWith (n := n) u +
    ((δ : ℂ)⁻¹) • cstarDiagonal (κ := Fin n) v +
    weightedUpperShift (A := A) n +
    lastColumn hn (fun i ↦ b i * u)

@[simp]
theorem templateD_apply {n : ℕ} (hn : 0 < n) (δ : ℝ) (u v : A)
    (b : XVector n A) (i j : Fin n) :
    templateD hn δ u v b i j =
      ((δ : ℂ)⁻¹) • (if (j : ℕ) + 1 = (i : ℕ) then u else 0) +
      ((δ : ℂ)⁻¹) • (if i = j then v else 0) +
      (if (i : ℕ) + 1 = (j : ℕ) then
        (((i : ℕ) + 1 : ℕ) : ℂ) • (1 : A) else 0) +
      (if j = lastIndex n hn then b i * u else 0) := by
  simp [templateD]

theorem norm_templateX_le [Nontrivial A] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (b : XVector n A) :
    ‖templateX hn δ b‖ ≤ 1 + |δ| * (n * ‖b‖) := by
  calc
    ‖templateX hn δ b‖ ≤ ‖lowerShiftWith (n := n) (1 : A)‖ +
        ‖(δ : ℂ) • lastColumn hn b‖ := norm_add_le _ _
    _ ≤ 1 + |δ| * (n * ‖b‖) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      · simpa using norm_lowerShiftWith_le (A := A) hn (1 : A)
      · exact norm_lastColumn_le_card_mul hn b

theorem norm_templateD_le [Nontrivial A] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (u v : A) (b : XVector n A) :
    ‖templateD hn δ u v b‖ ≤
      ‖(δ : ℂ)⁻¹‖ * ‖u‖ + ‖(δ : ℂ)⁻¹‖ * ‖v‖ + n +
        n * ‖b‖ * ‖u‖ := by
  letI : Nonempty (Fin n) := ⟨lastIndex n hn⟩
  calc
    ‖templateD hn δ u v b‖ ≤
        ‖((δ : ℂ)⁻¹) • lowerShiftWith (n := n) u‖ +
          ‖((δ : ℂ)⁻¹) • cstarDiagonal (κ := Fin n) v‖ +
          ‖weightedUpperShift (A := A) n‖ +
          ‖lastColumn hn (fun i ↦ b i * u)‖ := by
            unfold templateD
            calc
              ‖_ + _ + _ + _‖ ≤ ‖_ + _ + _‖ + ‖_‖ := norm_add_le _ _
              _ ≤ (‖_ + _‖ + ‖_‖) + ‖_‖ := by gcongr; exact norm_add_le _ _
              _ ≤ ((‖_‖ + ‖_‖) + ‖_‖) + ‖_‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖(δ : ℂ)⁻¹‖ * ‖u‖ + ‖(δ : ℂ)⁻¹‖ * ‖v‖ + n +
        n * ‖b‖ * ‖u‖ := by
      rw [norm_smul, norm_smul, norm_cstarDiagonal]
      gcongr
      · exact norm_lowerShiftWith_le (A := A) hn u
      · exact norm_weightedUpperShift_le (A := A) n
      · calc
          ‖lastColumn hn (fun i ↦ b i * u)‖ ≤ ∑ i, ‖b i * u‖ :=
            norm_lastColumn_le hn _
          _ ≤ ∑ _i : Fin n, ‖b‖ * ‖u‖ := by
            gcongr with i
            exact (norm_mul_le _ _).trans <|
              mul_le_mul_of_nonneg_right (norm_le_pi_norm b i) (norm_nonneg _)
          _ = n * ‖b‖ * ‖u‖ := by simp [mul_assoc]

/-! ## Algebra of the shift and final-column pieces -/

theorem mul_lowerShiftWith_one_apply {n : ℕ}
    (M : CStarMatrix (Fin n) (Fin n) A) (i j : Fin n) :
    (M * lowerShiftWith (n := n) (1 : A)) i j =
      if hj : (j : ℕ) + 1 < n then M i ⟨(j : ℕ) + 1, hj⟩ else 0 := by
  rw [CStarMatrix.mul_apply]
  by_cases hj : (j : ℕ) + 1 < n
  · simp only [hj, ↓reduceDIte]
    let k : Fin n := ⟨(j : ℕ) + 1, hj⟩
    rw [Finset.sum_eq_single k]
    · simp [lowerShiftWith_apply, k]
    · intro l _ hl
      have hne : ¬(j : ℕ) + 1 = (l : ℕ) := by
        intro h
        apply hl
        apply Fin.ext
        simpa [k] using h.symm
      simp [lowerShiftWith_apply, hne]
    · simp
  · simp only [hj, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro k _
    have hne : ¬(j : ℕ) + 1 = (k : ℕ) := by
      intro h
      apply hj
      simpa [h] using k.isLt
    simp [lowerShiftWith_apply, hne]

theorem lowerShiftWith_one_mul_apply {n : ℕ}
    (M : CStarMatrix (Fin n) (Fin n) A) (i j : Fin n) :
    (lowerShiftWith (n := n) (1 : A) * M) i j =
      if hi : 0 < (i : ℕ) then M ⟨(i : ℕ) - 1, by omega⟩ j else 0 := by
  rw [CStarMatrix.mul_apply]
  by_cases hi : 0 < (i : ℕ)
  · simp only [hi, ↓reduceDIte]
    let k : Fin n := ⟨(i : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single k]
    · have hik : (k : ℕ) + 1 = (i : ℕ) := by simp [k]; omega
      simp only [lowerShiftWith_apply, hik, if_true, one_mul]
      congr 2
    · intro l _ hl
      have hne : ¬(l : ℕ) + 1 = (i : ℕ) := by
        intro h
        apply hl
        apply Fin.ext
        simpa [k] using (by omega : (l : ℕ) = (i : ℕ) - 1)
      simp [lowerShiftWith_apply, hne]
    · simp
  · simp only [hi, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro k _
    have hne : ¬(k : ℕ) + 1 = (i : ℕ) := by omega
    simp [lowerShiftWith_apply, hne]

theorem mul_lastColumn_apply {n : ℕ} (hn : 0 < n)
    (M : CStarMatrix (Fin n) (Fin n) A) (a : Fin n → A) (i j : Fin n) :
    (M * lastColumn hn a) i j =
      if j = lastIndex n hn then ∑ k, M i k * a k else 0 := by
  rw [CStarMatrix.mul_apply]
  by_cases hj : j = lastIndex n hn
  · subst j
    simp [lastColumn_apply]
  · simp [lastColumn_apply, hj]

theorem lastColumn_mul_apply {n : ℕ} (hn : 0 < n)
    (a : Fin n → A) (M : CStarMatrix (Fin n) (Fin n) A) (i j : Fin n) :
    (lastColumn hn a * M) i j = a i * M (lastIndex n hn) j := by
  rw [CStarMatrix.mul_apply]
  rw [Finset.sum_eq_single (lastIndex n hn)]
  · simp [lastColumn_apply]
  · intro k _ hk
    simp [lastColumn_apply, hk]
  · simp

/-- The preceding coordinate, extended by zero at the first row. -/
def previousValue {n : ℕ} (b : Fin n → A) (i : Fin n) : A :=
  if hi : 0 < (i : ℕ) then b ⟨(i : ℕ) - 1, by omega⟩ else 0

/-- The weighted following coordinate, extended by zero at the final row. -/
def nextWeightedValue {n : ℕ} (b : Fin n → A) (i : Fin n) : A :=
  if hi : (i : ℕ) + 1 < n then
    (((i : ℕ) + 1 : ℕ) : ℂ) • b ⟨(i : ℕ) + 1, hi⟩
  else 0

theorem lowerShiftWith_mul_lastColumn_apply {n : ℕ} (hn : 0 < n)
    (u : A) (b : Fin n → A) (i j : Fin n) :
    (lowerShiftWith (n := n) u * lastColumn hn b) i j =
      if j = lastIndex n hn then u * previousValue b i else 0 := by
  rw [mul_lastColumn_apply]
  by_cases hj : j = lastIndex n hn
  · subst j
    simp only [↓reduceIte]
    by_cases hi : 0 < (i : ℕ)
    · rw [previousValue]; simp only [hi, ↓reduceDIte]
      let k : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      rw [Finset.sum_eq_single k]
      · have hik : (k : ℕ) + 1 = (i : ℕ) := by simp [k]; omega
        simp only [lowerShiftWith_apply, hik, if_true]
        congr 2
      · intro l _ hl
        have hne : ¬(l : ℕ) + 1 = (i : ℕ) := by
          intro h
          apply hl
          apply Fin.ext
          simpa [k] using (by omega : (l : ℕ) = (i : ℕ) - 1)
        simp [lowerShiftWith_apply, hne]
      · simp
    · rw [previousValue]; simp only [hi, ↓reduceDIte]
      simp only [mul_zero]
      apply Finset.sum_eq_zero
      intro k _
      have hne : ¬(k : ℕ) + 1 = (i : ℕ) := by omega
      simp [lowerShiftWith_apply, hne]
  · simp [hj]

theorem lowerShiftWith_commutes_one {n : ℕ} (u : A) :
    lowerShiftWith (n := n) u * lowerShiftWith (n := n) (1 : A) =
      lowerShiftWith (n := n) (1 : A) * lowerShiftWith (n := n) u := by
  ext i j
  rw [mul_lowerShiftWith_one_apply, lowerShiftWith_one_mul_apply]
  split_ifs with h₁ h₂
  all_goals simp only [lowerShiftWith_apply]
  all_goals split_ifs
  all_goals first | rfl | (exfalso; omega)

theorem cstarDiagonal_commutes_lowerShiftWith_one {n : ℕ} (v : A) :
    cstarDiagonal (κ := Fin n) v * lowerShiftWith (n := n) (1 : A) =
      lowerShiftWith (n := n) (1 : A) * cstarDiagonal (κ := Fin n) v := by
  ext i j
  rw [mul_lowerShiftWith_one_apply, lowerShiftWith_one_mul_apply]
  split_ifs with h₁ h₂
  all_goals simp only [cstarDiagonal_apply]
  all_goals split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem cstarDiagonal_mul_lastColumn {n : ℕ} (hn : 0 < n)
    (v : A) (b : Fin n → A) :
    cstarDiagonal (κ := Fin n) v * lastColumn hn b =
      lastColumn hn (fun i ↦ v * b i) := by
  ext i j
  rw [mul_lastColumn_apply]
  by_cases hj : j = lastIndex n hn
  · simp only [hj, ↓reduceIte, lastColumn_apply]
    rw [Finset.sum_eq_single i]
    · simp [cstarDiagonal_apply]
    · intro k _ hki
      simp [cstarDiagonal_apply, Ne.symm hki]
    · simp
  · simp only [hj, ↓reduceIte, lastColumn_apply]

theorem lastColumn_mul_cstarDiagonal {n : ℕ} (hn : 0 < n)
    (b : Fin n → A) (v : A) :
    lastColumn hn b * cstarDiagonal (κ := Fin n) v =
      lastColumn hn (fun i ↦ b i * v) := by
  ext i j
  rw [lastColumn_mul_apply, cstarDiagonal_apply, lastColumn_apply]
  by_cases hj : j = lastIndex n hn
  · subst j
    simp
  · simp [hj, Ne.symm hj]

theorem weightedUpperShift_mul_lastColumn {n : ℕ} (hn : 0 < n)
    (b : Fin n → A) :
    weightedUpperShift (A := A) n * lastColumn hn b =
      lastColumn hn (nextWeightedValue b) := by
  ext i j
  rw [mul_lastColumn_apply]
  by_cases hj : j = lastIndex n hn
  · simp only [hj, ↓reduceIte, lastColumn_apply]
    by_cases hi : (i : ℕ) + 1 < n
    · rw [nextWeightedValue]; simp only [hi, ↓reduceDIte]
      let k : Fin n := ⟨(i : ℕ) + 1, hi⟩
      rw [Finset.sum_eq_single k]
      · simp [weightedUpperShift_apply, k]
      · intro l _ hl
        have hne : ¬(i : ℕ) + 1 = (l : ℕ) := by
          intro h
          apply hl
          apply Fin.ext
          simpa [k] using h.symm
        simp [weightedUpperShift_apply, hne]
      · simp
    · rw [nextWeightedValue]; simp only [hi, ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro k _
      have hne : ¬(i : ℕ) + 1 = (k : ℕ) := by
        intro h
        apply hi
        simpa [h] using k.isLt
      simp [weightedUpperShift_apply, hne]
  · simp only [hj, ↓reduceIte, lastColumn_apply]

theorem lastColumn_mul_weightedUpperShift {n : ℕ} (hn : 0 < n)
    (b : Fin n → A) :
    lastColumn hn b * weightedUpperShift (A := A) n = 0 := by
  ext i j
  rw [lastColumn_mul_apply, weightedUpperShift_apply]
  have hne : ¬((lastIndex n hn : Fin n) : ℕ) + 1 = (j : ℕ) := by
    simp [lastIndex]
    omega
  simp only [hne, ↓reduceIte]
  simp

theorem weightedUpperShift_commutator_lowerShift {n : ℕ} (hn : 0 < n)
    (hn2 : 2 ≤ n) :
    weightedUpperShift (A := A) n * lowerShiftWith (n := n) (1 : A) -
        lowerShiftWith (n := n) (1 : A) * weightedUpperShift (A := A) n =
      1 - lastColumn hn (fun i ↦
        if i = lastIndex n hn then (n : ℂ) • (1 : A) else 0) := by
  ext i j
  rw [CStarMatrix.sub_apply, mul_lowerShiftWith_one_apply,
    lowerShiftWith_one_mul_apply, CStarMatrix.sub_apply,
    CStarMatrix.one_apply, lastColumn_apply]
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  all_goals try simp only [weightedUpperShift_apply]
  all_goals try split_ifs
  all_goals try simp_all [Fin.ext_iff]
  all_goals
    try { exfalso; omega }
  all_goals first
    | (have hn' : n = 1 := by omega; subst n; simp)
    | module
  all_goals norm_cast at *
  all_goals omega

theorem shift_lastColumn_combination {n : ℕ} (hn : 0 < n)
    (u : A) (b : Fin n → A) :
    lowerShiftWith (n := n) u * lastColumn hn b -
        lastColumn hn b * lowerShiftWith (n := n) u +
        lastColumn hn (fun i ↦ b i * u) * lowerShiftWith (n := n) (1 : A) -
        lowerShiftWith (n := n) (1 : A) * lastColumn hn (fun i ↦ b i * u) =
      lastColumn hn (fun i ↦ commutator u (previousValue b i)) := by
  ext i j
  rw [CStarMatrix.sub_apply, CStarMatrix.add_apply, CStarMatrix.sub_apply,
    lowerShiftWith_mul_lastColumn_apply, lastColumn_mul_apply,
    lastColumn_mul_apply, lowerShiftWith_mul_lastColumn_apply, lastColumn_apply]
  by_cases hj : j = lastIndex n hn
  · subst j
    have hlast : ¬((lastIndex n hn : Fin n) : ℕ) + 1 =
        (lastIndex n hn : ℕ) := by omega
    have hprev : previousValue (fun i ↦ b i * u) i = previousValue b i * u := by
      unfold previousValue
      split_ifs <;> simp
    rw [hprev]
    simp [lowerShiftWith_apply, hlast, commutator]
  · simp [hj, lowerShiftWith_apply]
    split_ifs <;> simp_all <;> try noncomm_ring

theorem diagonal_lastColumn_commutator {n : ℕ} (hn : 0 < n)
    (v : A) (b : Fin n → A) :
    cstarDiagonal (κ := Fin n) v * lastColumn hn b -
        lastColumn hn b * cstarDiagonal (κ := Fin n) v =
      lastColumn hn (fun i ↦ commutator v (b i)) := by
  rw [cstarDiagonal_mul_lastColumn, lastColumn_mul_cstarDiagonal]
  ext i j
  by_cases hj : j = lastIndex n hn
  · subst j
    simp [commutator, lastColumn_apply]
  · simp [commutator, lastColumn_apply, hj]

theorem weighted_lastColumn_commutator {n : ℕ} (hn : 0 < n)
    (b : Fin n → A) :
    weightedUpperShift (A := A) n * lastColumn hn b -
        lastColumn hn b * weightedUpperShift (A := A) n =
      lastColumn hn (nextWeightedValue b) := by
  rw [weightedUpperShift_mul_lastColumn, lastColumn_mul_weightedUpperShift, sub_zero]

theorem lastColumn_mul_lastColumn {n : ℕ} (hn : 0 < n)
    (a b : Fin n → A) :
    lastColumn hn a * lastColumn hn b =
      lastColumn hn (fun i ↦ a i * b (lastIndex n hn)) := by
  ext i j
  rw [lastColumn_mul_apply, lastColumn_apply, lastColumn_apply]
  split_ifs <;> simp

theorem nonlinear_lastColumn_commutator {n : ℕ} (hn : 0 < n)
    (u : A) (b : Fin n → A) :
    lastColumn hn (fun i ↦ b i * u) * lastColumn hn b -
        lastColumn hn b * lastColumn hn (fun i ↦ b i * u) =
      lastColumn hn (fun i ↦ b i * commutator u (b (lastIndex n hn))) := by
  rw [lastColumn_mul_lastColumn, lastColumn_mul_lastColumn]
  ext i j
  simp [commutator, lastColumn_apply]
  split_ifs <;> noncomm_ring

/-- The final-column error in the finite matrix commutator. -/
def templateResidual {n : ℕ} (hn : 0 < n) (δ : ℝ) (u v : A)
    (b : Fin n → A) (i : Fin n) : A :=
  commutator v (b i) + commutator u (previousValue b i) +
    (δ : ℂ) • nextWeightedValue b i +
    (δ : ℂ) • (b i * commutator u (b (lastIndex n hn))) -
    (if i = lastIndex n hn then (n : ℂ) • (1 : A) else 0)

/-- Equation (2.3): the commutator of the finite template is the identity
plus one explicitly described final column. -/
theorem commutator_templateD_templateX {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n)
    (δ : ℝ) (hδ : δ ≠ 0) (u v : A) (b : XVector n A) :
    commutator (templateD hn δ u v b) (templateX hn δ b) =
      1 + lastColumn hn (templateResidual hn δ u v b) := by
  let L := lowerShiftWith (n := n) (1 : A)
  let Lu := lowerShiftWith (n := n) u
  let V := cstarDiagonal (κ := Fin n) v
  let N := weightedUpperShift (A := A) n
  let Cb := lastColumn hn b
  let Cbu := lastColumn hn (fun i ↦ b i * u)
  have hδC : ((δ : ℂ)⁻¹) * (δ : ℂ) = 1 := by
    apply inv_mul_cancel₀
    exact_mod_cast hδ
  have hδC' : (δ : ℂ) * ((δ : ℂ)⁻¹) = 1 := by
    apply mul_inv_cancel₀
    exact_mod_cast hδ
  have hexpand :
      commutator (templateD hn δ u v b) (templateX hn δ b) =
        ((δ : ℂ)⁻¹) • (Lu * L - L * Lu) +
        ((δ : ℂ)⁻¹) • (V * L - L * V) +
        (Lu * Cb - Cb * Lu + Cbu * L - L * Cbu) +
        (V * Cb - Cb * V) +
        (N * L - L * N) +
        (δ : ℂ) • (N * Cb - Cb * N) +
        (δ : ℂ) • (Cbu * Cb - Cb * Cbu) := by
    dsimp [L, Lu, V, N, Cb, Cbu]
    unfold commutator templateD templateX
    simp only [CStarMatrix.add_mul, CStarMatrix.mul_add, CStarMatrix.smul_mul,
      CStarMatrix.mul_smul]
    match_scalars <;> simp [hδC, hδC']
  rw [hexpand]
  have hLu : Lu * L - L * Lu = 0 := by
    rw [lowerShiftWith_commutes_one, sub_self]
  have hV : V * L - L * V = 0 := by
    rw [cstarDiagonal_commutes_lowerShiftWith_one, sub_self]
  rw [hLu, hV]
  simp only [smul_zero, zero_add]
  rw [show Lu * Cb - Cb * Lu + Cbu * L - L * Cbu =
      lastColumn hn (fun i ↦ commutator u (previousValue b i)) by
        exact shift_lastColumn_combination hn u b]
  rw [show V * Cb - Cb * V =
      lastColumn hn (fun i ↦ commutator v (b i)) by
        exact diagonal_lastColumn_commutator hn v b]
  rw [show N * L - L * N =
      1 - lastColumn hn (fun i ↦
        if i = lastIndex n hn then (n : ℂ) • (1 : A) else 0) by
        exact weightedUpperShift_commutator_lowerShift hn hn2]
  rw [show N * Cb - Cb * N = lastColumn hn (nextWeightedValue b) by
    exact weighted_lastColumn_commutator hn b]
  rw [show Cbu * Cb - Cb * Cbu =
      lastColumn hn (fun i ↦ b i * commutator u (b (lastIndex n hn))) by
        exact nonlinear_lastColumn_commutator hn u b]
  ext i j
  simp only [CStarMatrix.add_apply, CStarMatrix.sub_apply, CStarMatrix.one_apply,
    CStarMatrix.smul_apply, lastColumn_apply]
  by_cases hj : j = lastIndex n hn
  · subst j
    simp [templateResidual]
    module
  · simp [hj]

section NonlinearSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

/-- Every row after the first vanishes when `b` solves the nonlinear system. -/
theorem templateResidual_eq_zero_of_system {n : ℕ} (hn : 3 ≤ n)
    (δ : ℝ) (u v : H →L[ℂ] H) (b : XVector n (H →L[ℂ] H))
    (hsys : commutatorMap n u v b =
      nonlinearSource n + (δ : ℂ) • nonlinearF n b +
        (δ : ℂ) • nonlinearG n (by omega) u b b)
    (i : Fin n) (hi : 0 < (i : ℕ)) :
    templateResidual (by omega) δ u v b i = 0 := by
  let k : Fin (n - 1) := ⟨(i : ℕ) - 1, by omega⟩
  have hik : (k : ℕ) + 1 = (i : ℕ) := by simp [k]; omega
  have heq := congrFun hsys k
  simp only [commutatorMap, Pi.add_apply, Pi.smul_apply] at heq
  rw [show (⟨(k : ℕ) + 1, by omega⟩ : Fin n) = i by
    apply Fin.ext
    exact hik] at heq
  rw [show (⟨(k : ℕ), by omega⟩ : Fin n) =
      ⟨(i : ℕ) - 1, by omega⟩ by
    apply Fin.ext
    simp [k]] at heq
  unfold nonlinearSource scalarPointSource nonlinearF nonlinearG at heq
  have hki : (⟨(k : ℕ) + 1, by omega⟩ : Fin n) = i := by
    apply Fin.ext
    exact hik
  rw [hki] at heq
  have hlastIndex : (⟨n - 1, by omega⟩ : Fin n) = lastIndex n (by omega) := by
    apply Fin.ext
    rfl
  rw [hlastIndex] at heq
  unfold templateResidual previousValue nextWeightedValue
  simp only [hi, ↓reduceDIte]
  by_cases hnext : (i : ℕ) + 1 < n
  · simp only [hnext, ↓reduceDIte]
    have hkF : (k : ℕ) + 2 < n := by omega
    simp only [hkF, ↓reduceDIte] at heq
    have hsource : ¬(k : ℕ) + 2 = n := by omega
    simp only [Pi.smul_apply, hsource, if_false, smul_zero, zero_add] at heq
    have hlast : i ≠ lastIndex n (by omega) := by
      intro h
      have hv := congrArg Fin.val h
      simp [lastIndex] at hv
      omega
    simp only [hlast, ↓reduceIte]
    rw [show (⟨(k : ℕ) + 2, hkF⟩ : Fin n) =
        ⟨(i : ℕ) + 1, hnext⟩ by
      apply Fin.ext
      simp only [Fin.val_mk]
      simp [k] at hik ⊢
      omega] at heq
    have hweight : ((((k : ℕ) + 2 : ℕ) : ℕ) : ℂ) =
        (((i : ℕ) + 1 : ℕ) : ℂ) := by
      exact_mod_cast (by omega : (k : ℕ) + 2 = (i : ℕ) + 1)
    rw [hweight] at heq
    rw [heq]
    simp only [smul_zero, add_zero, smul_neg, neg_mul, neg_smul]
    module
  · simp only [hnext, ↓reduceDIte]
    have hkF : ¬(k : ℕ) + 2 < n := by omega
    simp only [hkF, ↓reduceDIte] at heq
    have hlast : i = lastIndex n (by omega) := by
      apply Fin.ext
      simp [lastIndex]
      omega
    simp only [hlast, ↓reduceIte]
    have hsource : (k : ℕ) + 2 = n := by omega
    simp only [Pi.smul_apply, hsource, ↓reduceIte, hlast] at heq
    rw [heq]
    simp only [smul_zero, add_zero, smul_neg, neg_mul, neg_smul]
    module

/-- The surviving first-row residual. -/
theorem templateResidual_zero_apply {n : ℕ} (hn : 3 ≤ n)
    (δ : ℝ) (u v : H →L[ℂ] H) (b : XVector n (H →L[ℂ] H)) :
    templateResidual (by omega) δ u v b ⟨0, by omega⟩ =
      commutator v (b ⟨0, by omega⟩) + (δ : ℂ) • b ⟨1, by omega⟩ +
        (δ : ℂ) • (b ⟨0, by omega⟩ *
          commutator u (b (lastIndex n (by omega)))) := by
  unfold templateResidual previousValue nextWeightedValue
  simp [lastIndex, show 1 < n by omega, show 0 ≠ n - 1 by omega]

end NonlinearSystem

/-! ## Diagonal similarity -/

/-- The diagonal weight used in Section 6. -/
def similarityWeight {n : ℕ} (μ : ℝ) (i : Fin n) : ℂ :=
  (μ : ℂ) ^ (n - 1 - (i : ℕ))

theorem similarityWeight_ne_zero {n : ℕ} {μ : ℝ} (hμ : μ ≠ 0) (i : Fin n) :
    similarityWeight μ i ≠ 0 := by
  unfold similarityWeight
  exact pow_ne_zero _ (by exact_mod_cast hμ)

/-- Entrywise description of conjugation by the diagonal weight matrix. -/
def matrixSimilarity {n : ℕ} (μ : ℝ) (M : CStarMatrix (Fin n) (Fin n) A) :
    CStarMatrix (Fin n) (Fin n) A :=
  CStarMatrix.ofMatrix fun i j ↦
    (similarityWeight μ i * (similarityWeight μ j)⁻¹) • M i j

@[simp]
theorem matrixSimilarity_apply {n : ℕ} (μ : ℝ)
    (M : CStarMatrix (Fin n) (Fin n) A) (i j : Fin n) :
    matrixSimilarity μ M i j =
      (similarityWeight μ i * (similarityWeight μ j)⁻¹) • M i j := rfl

theorem matrixSimilarity_add {n : ℕ} (μ : ℝ)
    (M N : CStarMatrix (Fin n) (Fin n) A) :
    matrixSimilarity μ (M + N) = matrixSimilarity μ M + matrixSimilarity μ N := by
  ext i j
  simp [matrixSimilarity_apply, smul_add]

theorem matrixSimilarity_sub {n : ℕ} (μ : ℝ)
    (M N : CStarMatrix (Fin n) (Fin n) A) :
    matrixSimilarity μ (M - N) = matrixSimilarity μ M - matrixSimilarity μ N := by
  ext i j
  simp [matrixSimilarity_apply, smul_sub]

theorem matrixSimilarity_smul {n : ℕ} (μ : ℝ) (c : ℂ)
    (M : CStarMatrix (Fin n) (Fin n) A) :
    matrixSimilarity μ (c • M) = c • matrixSimilarity μ M := by
  ext i j
  simp only [matrixSimilarity_apply, CStarMatrix.smul_apply, smul_smul]
  congr 1
  ring

theorem matrixSimilarity_one {n : ℕ} (hn : 0 < n) (μ : ℝ) (hμ : μ ≠ 0) :
    matrixSimilarity (A := A) μ (1 : CStarMatrix (Fin n) (Fin n) A) = 1 := by
  ext i j
  rw [matrixSimilarity_apply, CStarMatrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp only [↓reduceIte, mul_inv_cancel₀ (similarityWeight_ne_zero hμ i)]
    simp
  · simp [hij]

theorem matrixSimilarity_mul {n : ℕ} (μ : ℝ) (hμ : μ ≠ 0)
    (M N : CStarMatrix (Fin n) (Fin n) A) :
    matrixSimilarity μ (M * N) = matrixSimilarity μ M * matrixSimilarity μ N := by
  ext i j
  rw [matrixSimilarity_apply, CStarMatrix.mul_apply, CStarMatrix.mul_apply]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [matrixSimilarity_apply, matrixSimilarity_apply]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  rw [smul_smul]
  congr 1
  field_simp [similarityWeight_ne_zero hμ i,
    similarityWeight_ne_zero hμ j, similarityWeight_ne_zero hμ k]

theorem matrixSimilarity_lowerShiftWith {n : ℕ} (μ : ℝ) (hμ : μ ≠ 0)
    (a : A) :
    matrixSimilarity μ (lowerShiftWith (n := n) a) =
      ((μ : ℂ)⁻¹) • lowerShiftWith (n := n) a := by
  ext i j
  rw [matrixSimilarity_apply, CStarMatrix.smul_apply,
    lowerShiftWith_apply]
  by_cases hij : (j : ℕ) + 1 = (i : ℕ)
  · congr 1
    unfold similarityWeight
    have hexp : n - 1 - (j : ℕ) = n - 1 - (i : ℕ) + 1 := by omega
    rw [hexp, pow_succ]
    field_simp [show (μ : ℂ) ≠ 0 by exact_mod_cast hμ]
  · simp [hij]

theorem matrixSimilarity_cstarDiagonal {n : ℕ} (μ : ℝ) (hμ : μ ≠ 0)
    (a : A) :
    matrixSimilarity μ (cstarDiagonal (κ := Fin n) a) = cstarDiagonal a := by
  ext i j
  rw [matrixSimilarity_apply, cstarDiagonal_apply]
  by_cases hij : i = j
  · subst j
    rw [mul_inv_cancel₀ (similarityWeight_ne_zero hμ i)]
    simp
  · simp [hij]

theorem matrixSimilarity_weightedUpperShift {n : ℕ} (μ : ℝ) (hμ : μ ≠ 0) :
    matrixSimilarity μ (weightedUpperShift (A := A) n) =
      (μ : ℂ) • weightedUpperShift (A := A) n := by
  ext i j
  rw [matrixSimilarity_apply, CStarMatrix.smul_apply,
    weightedUpperShift_apply]
  by_cases hij : (i : ℕ) + 1 = (j : ℕ)
  · simp only [hij, ↓reduceIte]
    congr 1
    unfold similarityWeight
    have hexp : n - 1 - (i : ℕ) = n - 1 - (j : ℕ) + 1 := by omega
    rw [hexp, pow_succ]
    field_simp [show (μ : ℂ) ≠ 0 by exact_mod_cast hμ]
  · simp [hij]

theorem matrixSimilarity_lastColumn {n : ℕ} (hn : 0 < n) (μ : ℝ)
    (a : Fin n → A) :
    matrixSimilarity μ (lastColumn hn a) =
      lastColumn hn (fun i ↦ similarityWeight μ i • a i) := by
  ext i j
  rw [matrixSimilarity_apply, lastColumn_apply, lastColumn_apply]
  by_cases hj : j = lastIndex n hn
  · subst j
    simp only [↓reduceIte]
    have hw : similarityWeight μ (lastIndex n hn) = 1 := by
      unfold similarityWeight lastIndex
      simp
    rw [hw, inv_one, mul_one]
  · simp [hj]

theorem norm_similarityWeight_half_le_one {n : ℕ} (i : Fin n) :
    ‖similarityWeight (1 / 2 : ℝ) i‖ ≤ 1 := by
  unfold similarityWeight
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem norm_lastColumn_similarityWeight_half_le {n : ℕ} (hn : 0 < n)
    (a : Fin n → A) :
    ‖lastColumn hn (fun i ↦ similarityWeight (1 / 2 : ℝ) i • a i)‖ ≤
      n * ‖a‖ := by
  calc
    ‖lastColumn hn (fun i ↦ similarityWeight (1 / 2 : ℝ) i • a i)‖ ≤
        ∑ i, ‖similarityWeight (1 / 2 : ℝ) i • a i‖ := norm_lastColumn_le hn _
    _ ≤ ∑ _i : Fin n, ‖a‖ := by
      gcongr with i
      rw [norm_smul]
      calc
        ‖similarityWeight (1 / 2 : ℝ) i‖ * ‖a i‖ ≤ 1 * ‖a‖ := by
          gcongr
          · exact norm_similarityWeight_half_le_one i
          · exact norm_le_pi_norm a i
        _ = ‖a‖ := one_mul _
    _ = n * ‖a‖ := by simp

theorem norm_lastColumn_similarityWeight_half_mul_le {n : ℕ} (hn : 0 < n)
    (a : Fin n → A) (u : A) :
    ‖lastColumn hn (fun i ↦ similarityWeight (1 / 2 : ℝ) i • (a i * u))‖ ≤
      n * ‖a‖ * ‖u‖ := by
  calc
    ‖lastColumn hn (fun i ↦ similarityWeight (1 / 2 : ℝ) i • (a i * u))‖ ≤
        ∑ i, ‖similarityWeight (1 / 2 : ℝ) i • (a i * u)‖ :=
      norm_lastColumn_le hn _
    _ ≤ ∑ _i : Fin n, ‖a‖ * ‖u‖ := by
      gcongr with i
      rw [norm_smul]
      calc
        ‖similarityWeight (1 / 2 : ℝ) i‖ * ‖a i * u‖ ≤
            1 * (‖a‖ * ‖u‖) := by
          gcongr
          · exact norm_similarityWeight_half_le_one i
          · exact (norm_mul_le _ _).trans <|
              mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (norm_nonneg _)
        _ = ‖a‖ * ‖u‖ := one_mul _
    _ = n * ‖a‖ * ‖u‖ := by simp [mul_assoc]

theorem matrixSimilarity_templateX {n : ℕ} (hn : 0 < n)
    (μ : ℝ) (hμ : μ ≠ 0) (δ : ℝ) (b : XVector n A) :
    matrixSimilarity μ (templateX hn δ b) =
      ((μ : ℂ)⁻¹) • lowerShiftWith (n := n) (1 : A) +
        (δ : ℂ) • lastColumn hn (fun i ↦ similarityWeight μ i • b i) := by
  unfold templateX
  rw [matrixSimilarity_add, matrixSimilarity_lowerShiftWith μ hμ,
    matrixSimilarity_smul, matrixSimilarity_lastColumn]

theorem matrixSimilarity_templateD {n : ℕ} (hn : 0 < n)
    (μ : ℝ) (hμ : μ ≠ 0) (δ : ℝ) (u v : A) (b : XVector n A) :
    matrixSimilarity μ (templateD hn δ u v b) =
      ((δ : ℂ)⁻¹) • (((μ : ℂ)⁻¹) • lowerShiftWith (n := n) u) +
      ((δ : ℂ)⁻¹) • cstarDiagonal (κ := Fin n) v +
      (μ : ℂ) • weightedUpperShift (A := A) n +
      lastColumn hn (fun i ↦ similarityWeight μ i • (b i * u)) := by
  unfold templateD
  rw [matrixSimilarity_add, matrixSimilarity_add, matrixSimilarity_add,
    matrixSimilarity_smul, matrixSimilarity_smul,
    matrixSimilarity_lowerShiftWith μ hμ,
    matrixSimilarity_cstarDiagonal μ hμ,
    matrixSimilarity_weightedUpperShift μ hμ,
    matrixSimilarity_lastColumn]

/-- The two rescaled matrices from Section 6. -/
def scaledTemplateD {n : ℕ} (hn : 0 < n) (μ δ : ℝ) (u v : A)
    (b : XVector n A) : CStarMatrix (Fin n) (Fin n) A :=
  ((μ : ℂ)⁻¹) • matrixSimilarity μ (templateD hn δ u v b)

def scaledTemplateX {n : ℕ} (hn : 0 < n) (μ δ : ℝ)
    (b : XVector n A) : CStarMatrix (Fin n) (Fin n) A :=
  (μ : ℂ) • matrixSimilarity μ (templateX hn δ b)

theorem scaledTemplateX_half_eq {n : ℕ} (hn : 0 < n) (δ : ℝ)
    (b : XVector n A) :
    scaledTemplateX hn (1 / 2) δ b =
      lowerShiftWith (n := n) (1 : A) +
        ((δ / 2 : ℝ) : ℂ) •
          lastColumn hn (fun i ↦ similarityWeight (1 / 2 : ℝ) i • b i) := by
  unfold scaledTemplateX
  rw [matrixSimilarity_templateX hn (1 / 2) (by norm_num) δ b]
  match_scalars <;> norm_num <;> ring

theorem scaledTemplateD_half_eq {n : ℕ} (hn : 0 < n) (δ : ℝ)
    (u v : A) (b : XVector n A) :
    scaledTemplateD hn (1 / 2) δ u v b =
      (4 * (δ : ℂ)⁻¹) • lowerShiftWith (n := n) u +
      (2 * (δ : ℂ)⁻¹) • cstarDiagonal (κ := Fin n) v +
      weightedUpperShift (A := A) n +
      (2 : ℂ) • lastColumn hn
        (fun i ↦ similarityWeight (1 / 2 : ℝ) i • (b i * u)) := by
  unfold scaledTemplateD
  rw [matrixSimilarity_templateD hn (1 / 2) (by norm_num) δ u v b]
  match_scalars <;> norm_num <;> ring

theorem norm_scaledTemplateX_half_le [Nontrivial A] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (b : XVector n A) :
    ‖scaledTemplateX hn (1 / 2) δ b‖ ≤ 1 + |δ| * (n * ‖b‖) := by
  rw [scaledTemplateX_half_eq]
  calc
    ‖lowerShiftWith (n := n) (1 : A) +
        ((δ / 2 : ℝ) : ℂ) •
          lastColumn hn (fun i ↦ similarityWeight (1 / 2 : ℝ) i • b i)‖ ≤
        ‖lowerShiftWith (n := n) (1 : A)‖ +
          ‖((δ / 2 : ℝ) : ℂ) •
            lastColumn hn (fun i ↦ similarityWeight (1 / 2 : ℝ) i • b i)‖ :=
      norm_add_le _ _
    _ ≤ 1 + |δ| * (n * ‖b‖) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hhalf : |δ / 2| ≤ |δ| := by
        rw [abs_div]
        norm_num
      gcongr
      · simpa using norm_lowerShiftWith_le (A := A) hn (1 : A)
      · exact (norm_lastColumn_similarityWeight_half_le hn b).trans <|
          mul_le_mul_of_nonneg_right le_rfl (by positivity)

theorem norm_scaledTemplateD_half_le [Nontrivial A] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (u v : A) (b : XVector n A) :
    ‖scaledTemplateD hn (1 / 2) δ u v b‖ ≤
      4 * ‖(δ : ℂ)⁻¹‖ * ‖u‖ + 2 * ‖(δ : ℂ)⁻¹‖ * ‖v‖ + n +
        2 * (n * ‖b‖ * ‖u‖) := by
  letI : Nonempty (Fin n) := ⟨lastIndex n hn⟩
  rw [scaledTemplateD_half_eq]
  calc
    ‖(4 * (δ : ℂ)⁻¹) • lowerShiftWith (n := n) u +
        (2 * (δ : ℂ)⁻¹) • cstarDiagonal (κ := Fin n) v +
        weightedUpperShift (A := A) n +
        (2 : ℂ) • lastColumn hn
          (fun i ↦ similarityWeight (1 / 2 : ℝ) i • (b i * u))‖ ≤
      ‖(4 * (δ : ℂ)⁻¹) • lowerShiftWith (n := n) u‖ +
        ‖(2 * (δ : ℂ)⁻¹) • cstarDiagonal (κ := Fin n) v‖ +
        ‖weightedUpperShift (A := A) n‖ +
        ‖(2 : ℂ) • lastColumn hn
          (fun i ↦ similarityWeight (1 / 2 : ℝ) i • (b i * u))‖ := by
        calc
          ‖_ + _ + _ + _‖ ≤ ‖_ + _ + _‖ + ‖_‖ := norm_add_le _ _
          _ ≤ (‖_ + _‖ + ‖_‖) + ‖_‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ((‖_‖ + ‖_‖) + ‖_‖) + ‖_‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 4 * ‖(δ : ℂ)⁻¹‖ * ‖u‖ + 2 * ‖(δ : ℂ)⁻¹‖ * ‖v‖ + n +
        2 * (n * ‖b‖ * ‖u‖) := by
      rw [norm_smul, norm_smul, norm_smul, norm_cstarDiagonal]
      norm_num [norm_mul]
      gcongr
      · exact norm_lowerShiftWith_le (A := A) hn u
      · exact norm_weightedUpperShift_le (A := A) n
      · exact norm_lastColumn_similarityWeight_half_mul_le hn b u

theorem commutator_scaledTemplate {n : ℕ} (hn : 0 < n)
    (μ : ℝ) (hμ : μ ≠ 0) (δ : ℝ) (u v : A) (b : XVector n A) :
    commutator (scaledTemplateD hn μ δ u v b) (scaledTemplateX hn μ δ b) =
      matrixSimilarity μ (commutator (templateD hn δ u v b) (templateX hn δ b)) := by
  unfold scaledTemplateD scaledTemplateX commutator
  rw [CStarMatrix.smul_mul, CStarMatrix.mul_smul,
    CStarMatrix.smul_mul, CStarMatrix.mul_smul]
  rw [← matrixSimilarity_mul μ hμ, ← matrixSimilarity_mul μ hμ]
  have hμC : ((μ : ℂ)⁻¹) * (μ : ℂ) = 1 := by
    apply inv_mul_cancel₀
    exact_mod_cast hμ
  have hμC' : (μ : ℂ) * ((μ : ℂ)⁻¹) = 1 := by
    apply mul_inv_cancel₀
    exact_mod_cast hμ
  simp only [smul_smul, hμC, hμC', one_smul]
  exact (matrixSimilarity_sub μ _ _).symm

section ScaledNonlinearError

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

theorem norm_scaledTemplate_half_error_le_of_system {n : ℕ} (hn : 3 ≤ n)
    (δ : ℝ) (hδ : δ ≠ 0) (u v : H →L[ℂ] H)
    (b : XVector n (H →L[ℂ] H))
    (hsys : commutatorMap n u v b =
      nonlinearSource n + (δ : ℂ) • nonlinearF n b +
        (δ : ℂ) • nonlinearG n (by omega) u b b) :
    ‖commutator (scaledTemplateD (by omega) (1 / 2) δ u v b)
        (scaledTemplateX (by omega) (1 / 2) δ b) - 1‖ ≤
      (1 / 2 : ℝ) ^ (n - 1) *
        ‖templateResidual (by omega) δ u v b ⟨0, by omega⟩‖ := by
  let z : Fin n := ⟨0, by omega⟩
  have heq :
      commutator (scaledTemplateD (by omega) (1 / 2) δ u v b)
          (scaledTemplateX (by omega) (1 / 2) δ b) - 1 =
        lastColumn (by omega) (fun i ↦
          similarityWeight (1 / 2 : ℝ) i •
            templateResidual (by omega) δ u v b i) := by
    rw [commutator_scaledTemplate (by omega) (1 / 2) (by norm_num) δ u v b]
    rw [commutator_templateD_templateX (by omega) (by omega) δ hδ u v b]
    rw [matrixSimilarity_add, matrixSimilarity_one (by omega) _ (by norm_num),
      matrixSimilarity_lastColumn]
    abel
  rw [heq]
  calc
    ‖lastColumn (by omega) (fun i ↦ similarityWeight (1 / 2 : ℝ) i •
        templateResidual (by omega) δ u v b i)‖ ≤
      ∑ i, ‖similarityWeight (1 / 2 : ℝ) i •
        templateResidual (by omega) δ u v b i‖ := norm_lastColumn_le _ _
    _ = ‖similarityWeight (1 / 2 : ℝ) z •
        templateResidual (by omega) δ u v b z‖ := by
      rw [Finset.sum_eq_single z]
      · intro i _ hiz
        have hi : 0 < (i : ℕ) := by
          have : (i : ℕ) ≠ 0 := by
            intro h
            apply hiz
            apply Fin.ext
            simpa [z] using h
          omega
        rw [templateResidual_eq_zero_of_system hn δ u v b hsys i hi]
        simp
      · simp
    _ = (1 / 2 : ℝ) ^ (n - 1) *
        ‖templateResidual (by omega) δ u v b ⟨0, by omega⟩‖ := by
      rw [norm_smul]
      have hz : z = (⟨0, by omega⟩ : Fin n) := rfl
      subst z
      congr 1
      unfold similarityWeight
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      norm_num

theorem norm_templateResidual_zero_le {n : ℕ} (hn : 3 ≤ n)
    (δ B : ℝ) (hδ : 0 ≤ δ) (u v : H →L[ℂ] H) (h : IsCuntzPair u v)
    (b : XVector n (H →L[ℂ] H)) (hb : ‖b‖ ≤ B) :
    ‖templateResidual (by omega) δ u v b ⟨0, by omega⟩‖ ≤
      2 * B + δ * B + 2 * δ * B ^ 2 := by
  have hu : ‖u‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    simp [h.norm_u_apply]
  have hv : ‖v‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    simp [h.norm_v_apply]
  have hB : 0 ≤ B := (norm_nonneg b).trans hb
  rw [templateResidual_zero_apply hn]
  calc
    ‖commutator v (b ⟨0, by omega⟩) + (δ : ℂ) • b ⟨1, by omega⟩ +
        (δ : ℂ) • (b ⟨0, by omega⟩ *
          commutator u (b (lastIndex n (by omega))))‖ ≤
      ‖commutator v (b ⟨0, by omega⟩)‖ +
        ‖(δ : ℂ) • b ⟨1, by omega⟩‖ +
        ‖(δ : ℂ) • (b ⟨0, by omega⟩ *
          commutator u (b (lastIndex n (by omega))))‖ := by
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 2 * B + δ * B + 2 * δ * B ^ 2 := by
      rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hδ]
      have hb0 := norm_le_pi_norm b (⟨0, by omega⟩ : Fin n)
      have hb1 := norm_le_pi_norm b (⟨1, by omega⟩ : Fin n)
      have hblast := norm_le_pi_norm b (lastIndex n (by omega))
      have hcv := norm_commutator_u_le v (b ⟨0, by omega⟩) hv
      have hcu := norm_commutator_u_le u (b (lastIndex n (by omega))) hu
      have hmul := norm_mul_le (b ⟨0, by omega⟩)
        (commutator u (b (lastIndex n (by omega))))
      have hb0B : ‖b ⟨0, by omega⟩‖ ≤ B := hb0.trans hb
      have hb1B : ‖b ⟨1, by omega⟩‖ ≤ B := hb1.trans hb
      have hblastB : ‖b (lastIndex n (by omega))‖ ≤ B := hblast.trans hb
      have hcvB : ‖commutator v (b ⟨0, by omega⟩)‖ ≤ 2 * B :=
        hcv.trans (by linarith)
      have hcuB : ‖commutator u (b (lastIndex n (by omega)))‖ ≤ 2 * B :=
        hcu.trans (by linarith)
      have hmulB :
          ‖b ⟨0, by omega⟩ * commutator u (b (lastIndex n (by omega)))‖ ≤
            2 * B ^ 2 := by
        refine hmul.trans ?_
        calc
          ‖b ⟨0, by omega⟩‖ * ‖commutator u (b (lastIndex n (by omega)))‖ ≤
              B * (2 * B) := mul_le_mul hb0B hcuB (norm_nonneg _) hB
          _ = 2 * B ^ 2 := by ring
      have hδb1 : δ * ‖b ⟨1, by omega⟩‖ ≤ δ * B :=
        mul_le_mul_of_nonneg_left hb1B hδ
      have hδmul :
          δ * ‖b ⟨0, by omega⟩ * commutator u (b (lastIndex n (by omega)))‖ ≤
            δ * (2 * B ^ 2) := mul_le_mul_of_nonneg_left hmulB hδ
      linarith

end ScaledNonlinearError


section TightHalfWeights

private theorem sum_norm_similarityWeight_half_le (n : ℕ) :
    ∑ i : Fin n, ‖similarityWeight (1 / 2 : ℝ) i‖ ≤ 2 := by
  have hpt : ∀ i : Fin n, ‖similarityWeight (1 / 2 : ℝ) i‖ = (1 / 2 : ℝ) ^ (n - 1 - (i : ℕ)) := by
    intro i
    unfold similarityWeight
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  simp_rw [hpt]
  have hbij :
      (∑ i : Fin n, (1 / 2 : ℝ) ^ (n - 1 - (i : ℕ))) =
        ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := by
    refine Finset.sum_bij (fun i _ => n - 1 - (i : ℕ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _; rw [Finset.mem_range]; omega
    · intro i₁ _ i₂ _ h; apply Fin.ext; omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨n - 1 - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  rw [hbij, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hge : ((1 / 2 : ℝ) ^ n - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ n := by ring
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  rw [hge]
  linarith

theorem norm_lastColumn_similarityWeight_half_tight_le [Nontrivial A] {n : ℕ} (hn : 0 < n)
    (a : Fin n → A) :
    ‖lastColumn hn (fun i => similarityWeight (1 / 2 : ℝ) i • a i)‖ ≤ 2 * ‖a‖ := by
  calc
    ‖lastColumn hn (fun i => similarityWeight (1 / 2 : ℝ) i • a i)‖ ≤
        ∑ i : Fin n, ‖similarityWeight (1 / 2 : ℝ) i • a i‖ := norm_lastColumn_le hn _
    _ ≤ ∑ i : Fin n, ‖similarityWeight (1 / 2 : ℝ) i‖ * ‖a‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm a i) (norm_nonneg _)
    _ = (∑ i : Fin n, ‖similarityWeight (1 / 2 : ℝ) i‖) * ‖a‖ := by rw [← Finset.sum_mul]
    _ ≤ 2 * ‖a‖ := mul_le_mul_of_nonneg_right (sum_norm_similarityWeight_half_le n) (norm_nonneg _)

theorem norm_lastColumn_similarityWeight_half_mul_tight_le [Nontrivial A] {n : ℕ} (hn : 0 < n)
    (a : Fin n → A) (u : A) :
    ‖lastColumn hn (fun i => similarityWeight (1 / 2 : ℝ) i • (a i * u))‖ ≤ 2 * ‖a‖ * ‖u‖ := by
  calc
    ‖lastColumn hn (fun i => similarityWeight (1 / 2 : ℝ) i • (a i * u))‖ ≤
        ∑ i : Fin n, ‖similarityWeight (1 / 2 : ℝ) i • (a i * u)‖ := norm_lastColumn_le hn _
    _ ≤ ∑ i : Fin n, ‖similarityWeight (1 / 2 : ℝ) i‖ * (‖a‖ * ‖u‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm a i) (norm_nonneg _)))
        (norm_nonneg _)
    _ = (∑ i : Fin n, ‖similarityWeight (1 / 2 : ℝ) i‖) * (‖a‖ * ‖u‖) := by rw [← Finset.sum_mul]
    _ ≤ 2 * (‖a‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_right (sum_norm_similarityWeight_half_le n) (by positivity)
    _ = 2 * ‖a‖ * ‖u‖ := by ring

theorem norm_scaledTemplateX_half_tight_le [Nontrivial A] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (b : XVector n A) :
    ‖scaledTemplateX hn (1 / 2) δ b‖ ≤ 1 + |δ| * ‖b‖ := by
  rw [scaledTemplateX_half_eq]
  calc
    ‖lowerShiftWith (n := n) (1 : A) +
        ((δ / 2 : ℝ) : ℂ) • lastColumn hn (fun i => similarityWeight (1 / 2 : ℝ) i • b i)‖ ≤
        ‖lowerShiftWith (n := n) (1 : A)‖ +
          ‖((δ / 2 : ℝ) : ℂ) • lastColumn hn (fun i => similarityWeight (1 / 2 : ℝ) i • b i)‖ :=
      norm_add_le _ _
    _ ≤ 1 + |δ / 2| * (2 * ‖b‖) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      · simpa using norm_lowerShiftWith_le (A := A) hn (1 : A)
      · exact norm_lastColumn_similarityWeight_half_tight_le hn b
    _ = 1 + |δ| * ‖b‖ := by rw [abs_div]; norm_num; ring

theorem norm_scaledTemplateD_half_tight_le [Nontrivial A] {n : ℕ} (hn : 0 < n)
    (δ : ℝ) (u v : A) (b : XVector n A) :
    ‖scaledTemplateD hn (1 / 2) δ u v b‖ ≤
      4 * ‖(δ : ℂ)⁻¹‖ * ‖u‖ + 2 * ‖(δ : ℂ)⁻¹‖ * ‖v‖ + n + 4 * ‖b‖ * ‖u‖ := by
  letI : Nonempty (Fin n) := ⟨lastIndex n hn⟩
  rw [scaledTemplateD_half_eq]
  calc
    ‖(4 * (δ : ℂ)⁻¹) • lowerShiftWith (n := n) u +
        (2 * (δ : ℂ)⁻¹) • cstarDiagonal (κ := Fin n) v +
        weightedUpperShift (A := A) n +
        (2 : ℂ) • lastColumn hn
          (fun i => similarityWeight (1 / 2 : ℝ) i • (b i * u))‖ ≤
      ‖(4 * (δ : ℂ)⁻¹) • lowerShiftWith (n := n) u‖ +
        ‖(2 * (δ : ℂ)⁻¹) • cstarDiagonal (κ := Fin n) v‖ +
        ‖weightedUpperShift (A := A) n‖ +
        ‖(2 : ℂ) • lastColumn hn
          (fun i => similarityWeight (1 / 2 : ℝ) i • (b i * u))‖ := by
        calc
          ‖_ + _ + _ + _‖ ≤ ‖_ + _ + _‖ + ‖_‖ := norm_add_le _ _
          _ ≤ (‖_ + _‖ + ‖_‖) + ‖_‖ := by gcongr; exact norm_add_le _ _
          _ ≤ ((‖_‖ + ‖_‖) + ‖_‖) + ‖_‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 4 * ‖(δ : ℂ)⁻¹‖ * ‖u‖ + 2 * ‖(δ : ℂ)⁻¹‖ * ‖v‖ + n + 2 * (2 * ‖b‖ * ‖u‖) := by
      rw [norm_smul, norm_smul, norm_smul, norm_cstarDiagonal]
      norm_num [norm_mul]
      gcongr
      · exact norm_lowerShiftWith_le (A := A) hn u
      · exact norm_weightedUpperShift_le (A := A) n
      · exact norm_lastColumn_similarityWeight_half_mul_tight_le hn b u
    _ = 4 * ‖(δ : ℂ)⁻¹‖ * ‖u‖ + 2 * ‖(δ : ℂ)⁻¹‖ * ‖v‖ + n + 4 * ‖b‖ * ‖u‖ := by ring

theorem norm_templateResidual_zero_twoScale_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {n : ℕ} (hn : 3 ≤ n)
    (δ B Bn : ℝ) (hδ : 0 ≤ δ) (u v : H →L[ℂ] H) (h : IsCuntzPair u v)
    (b : XVector n (H →L[ℂ] H)) (hb : ‖b‖ ≤ B)
    (hblast : ‖b (lastIndex n (by omega))‖ ≤ Bn) :
    ‖templateResidual (by omega) δ u v b ⟨0, by omega⟩‖ ≤
      2 * B + δ * B + 2 * δ * B * Bn := by
  have hu : ‖u‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x; simp [h.norm_u_apply]
  have hv : ‖v‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x; simp [h.norm_v_apply]
  have hB : 0 ≤ B := (norm_nonneg b).trans hb
  have hBn : 0 ≤ Bn := (norm_nonneg _).trans hblast
  rw [templateResidual_zero_apply hn]
  calc
    ‖commutator v (b ⟨0, by omega⟩) + (δ : ℂ) • b ⟨1, by omega⟩ +
        (δ : ℂ) • (b ⟨0, by omega⟩ * commutator u (b (lastIndex n (by omega))))‖ ≤
        ‖commutator v (b ⟨0, by omega⟩)‖ + ‖(δ : ℂ) • b ⟨1, by omega⟩‖ +
          ‖(δ : ℂ) • (b ⟨0, by omega⟩ * commutator u (b (lastIndex n (by omega))))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 2 * B + δ * B + 2 * δ * B * Bn := by
      rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
      have hb0B : ‖b ⟨0, by omega⟩‖ ≤ B := (norm_le_pi_norm b _).trans hb
      have hb1B : ‖b ⟨1, by omega⟩‖ ≤ B := (norm_le_pi_norm b _).trans hb
      have hcvB : ‖commutator v (b ⟨0, by omega⟩)‖ ≤ 2 * B :=
        (norm_commutator_u_le v _ hv).trans (by linarith)
      have hcuBn : ‖commutator u (b (lastIndex n (by omega)))‖ ≤ 2 * Bn :=
        (norm_commutator_u_le u _ hu).trans (by linarith)
      have hmul : ‖b ⟨0, by omega⟩ * commutator u (b (lastIndex n (by omega)))‖ ≤ 2 * B * Bn := by
        refine (norm_mul_le _ _).trans ?_
        calc
          ‖b ⟨0, by omega⟩‖ * ‖commutator u (b (lastIndex n (by omega)))‖ ≤ B * (2 * Bn) :=
            mul_le_mul hb0B hcuBn (norm_nonneg _) hB
          _ = 2 * B * Bn := by ring
      have hδb1 : δ * ‖b ⟨1, by omega⟩‖ ≤ δ * B := mul_le_mul_of_nonneg_left hb1B hδ
      have hδmul : δ * ‖b ⟨0, by omega⟩ * commutator u (b (lastIndex n (by omega)))‖ ≤
          δ * (2 * B * Bn) := mul_le_mul_of_nonneg_left hmul hδ
      linarith

end TightHalfWeights

end Optim.Commutators
