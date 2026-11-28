module

public import C85a.MatrixTemplate
public import Mathlib.Analysis.CStarAlgebra.Hom

@[expose] public section

/-!
# Collapsing finite operator matrices

A finite Cuntz family identifies a matrix algebra over a C⋆-algebra with a
subalgebra of the original algebra.  We record the explicit homomorphism and
its norm preservation.
-/

noncomputable section

namespace Optim.Commutators

/-- The finite analogue of the Cuntz relations. -/
structure IsCuntzFamily {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [Ring A] [StarRing A] (s : ι → A) : Prop where
  star_mul_eq : ∀ i j, star (s i) * s j = if i = j then 1 else 0
  sum_range : ∑ i, s i * star (s i) = 1

namespace IsCuntzFamily

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {s : ι → A} (h : IsCuntzFamily s)

/-- Collapse a matrix along a finite Cuntz family. -/
def collapse (h : IsCuntzFamily s) (M : CStarMatrix ι ι A) : A :=
  ∑ i, ∑ j, s i * M i j * star (s j)

@[simp]
theorem star_mul_apply (h : IsCuntzFamily s) (i j : ι) :
    star (s i) * s j = if i = j then 1 else 0 :=
  IsCuntzFamily.star_mul_eq h i j

theorem corner_collapse (M : CStarMatrix ι ι A) (i j : ι) :
    star (s i) * h.collapse M * s j = M i j := by
  classical
  simp only [collapse, Finset.mul_sum, Finset.sum_mul]
  simp [IsCuntzFamily.star_mul_eq h, mul_assoc]
  calc
    ∑ x, star (s i) * (s x * M x j) =
        ∑ x, (star (s i) * s x) * M x j := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [mul_assoc]
    _ = M i j := by simp [IsCuntzFamily.star_mul_eq h]

theorem corner_ext (h : IsCuntzFamily s) {x y : A}
    (hxy : ∀ i j, star (s i) * x * s j = star (s i) * y * s j) : x = y := by
  calc
    x = (∑ i, s i * star (s i)) * x := by
      rw [IsCuntzFamily.sum_range h]
      simp
    _ = ∑ i, s i * (star (s i) * x) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_assoc]
    _ = ∑ i, ∑ j, s i * (star (s i) * x * s j) * star (s j) := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        s i * (star (s i) * x) = s i * (star (s i) * x) * 1 := by simp
        _ = s i * (star (s i) * x) * (∑ j, s j * star (s j)) := by
          rw [IsCuntzFamily.sum_range h]
        _ = ∑ j, s i * (star (s i) * x * s j) * star (s j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          noncomm_ring
    _ = ∑ i, ∑ j, s i * (star (s i) * y * s j) * star (s j) := by
      simp_rw [hxy]
    _ = ∑ i, s i * (star (s i) * y) := by
      apply Finset.sum_congr rfl
      intro i _
      symm
      calc
        s i * (star (s i) * y) = s i * (star (s i) * y) * 1 := by simp
        _ = s i * (star (s i) * y) * (∑ j, s j * star (s j)) := by
          rw [IsCuntzFamily.sum_range h]
        _ = ∑ j, s i * (star (s i) * y * s j) * star (s j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          noncomm_ring
    _ = (∑ i, s i * star (s i)) * y := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [mul_assoc]
    _ = y := by rw [IsCuntzFamily.sum_range h]; simp

/-- The collapse map as a unital star-algebra homomorphism. -/
def collapseStarAlgHom : CStarMatrix ι ι A →⋆ₐ[ℂ] A where
  toFun := h.collapse
  map_zero' := by simp [collapse]
  map_one' := by
    classical
    simp [collapse, CStarMatrix.one_apply, IsCuntzFamily.sum_range h]
  map_add' M N := by
    simp [collapse, Finset.sum_add_distrib, mul_add, add_mul]
  map_mul' M N := by
    classical
    apply h.corner_ext
    intro i j
    rw [corner_collapse]
    simp only [CStarMatrix.mul_apply]
    calc
      ∑ k, M i k * N k j =
          ∑ k, (star (s i) * h.collapse M * s k) *
            (star (s k) * h.collapse N * s j) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [h.corner_collapse M i k, h.corner_collapse N k j]
      _ = star (s i) * h.collapse M *
          (∑ k, s k * star (s k)) * h.collapse N * s j := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        noncomm_ring
      _ = star (s i) * (h.collapse M * h.collapse N) * s j := by
        rw [IsCuntzFamily.sum_range h]
        noncomm_ring
  commutes' z := by
    classical
    apply h.corner_ext
    intro i j
    rw [corner_collapse]
    rw [CStarMatrix.algebraMap_apply]
    simp [IsCuntzFamily.star_mul_eq h, Algebra.algebraMap_eq_smul_one]
  map_star' M := by
    classical
    apply h.corner_ext
    intro i j
    rw [corner_collapse]
    rw [CStarMatrix.star_apply]
    calc
      star (M j i) = star (star (s j) * h.collapse M * s i) := by
        rw [h.corner_collapse M j i]
      _ = star (s i) * star (h.collapse M) * s j := by
        simp [star_mul, mul_assoc]

/-- A Cuntz collapse is injective because its matrix corners recover every entry. -/
theorem collapseStarAlgHom_injective : Function.Injective h.collapseStarAlgHom := by
  intro M N hMN
  change h.collapse M = h.collapse N at hMN
  ext i j
  rw [← h.corner_collapse M i j, ← h.corner_collapse N i j, hMN]

/-- Cuntz collapse preserves the C⋆ norm. -/
theorem norm_collapse (M : CStarMatrix ι ι A) : ‖h.collapse M‖ = ‖M‖ := by
  have hn := NonUnitalStarAlgHom.norm_map h.collapseStarAlgHom
    h.collapseStarAlgHom_injective M
  change ‖h.collapse M‖ = ‖M‖ at hn
  exact hn

end IsCuntzFamily

end Optim.Commutators
