module

public import C85a.Words
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Tactic

@[expose] public section

/-!
# Isometry of iterated Cuntz block coordinates

The paper identifies an operator with its matrix of Cuntz-word corners.  In
Lean this is most efficiently expressed as an injective star algebra
homomorphism into `CStarMatrix`; the general C⋆-algebra theorem then gives the
required equality of norms.
-/

noncomputable section

namespace Optim.Commutators.IsCuntzPair

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {u v : A}

/-- The iterated Cuntz block map as a star algebra homomorphism into the
C⋆-matrix algebra. -/
def iteratedBlockStarAlgHom (h : IsCuntzPair u v) (m : ℕ) :
    A →⋆ₐ[ℂ] CStarMatrix (BinaryWord m) (BinaryWord m) A where
  toFun z := CStarMatrix.ofMatrix (iteratedBlock m u v z)
  map_zero' := by ext; simp [iteratedBlock]
  map_add' x y := by
    ext α β
    simp [iteratedBlock, mul_add, add_mul]
  map_one' := by
    ext α β
    simpa [iteratedBlock, CStarMatrix.one_apply] using
      star_wordOperator_mul_wordOperator h α β
  map_mul' x y := by
    ext α β
    rw [CStarMatrix.mul_apply]
    change star (wordOperator u v α) * (x * y) * wordOperator u v β = _
    calc
      _ = star (wordOperator u v α) * x * 1 * y * wordOperator u v β := by
        simp [mul_assoc]
      _ = star (wordOperator u v α) * x *
          (∑ γ : BinaryWord m,
            wordOperator u v γ * star (wordOperator u v γ)) *
          y * wordOperator u v β := by
            rw [sum_wordOperator_mul_star_wordOperator h m]
      _ = _ := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro γ _
        change star (wordOperator u v α) * x *
            (wordOperator u v γ * star (wordOperator u v γ)) * y *
            wordOperator u v β =
          (star (wordOperator u v α) * x * wordOperator u v γ) *
            (star (wordOperator u v γ) * y * wordOperator u v β)
        noncomm_ring
  commutes' r := by
    ext α β
    rw [CStarMatrix.algebraMap_apply]
    change star (wordOperator u v α) * (algebraMap ℂ A r) *
        wordOperator u v β = _
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, one_mul, mul_one]
    rw [star_wordOperator_mul_wordOperator h]
    split_ifs <;> simp_all
  map_star' z := by
    ext α β
    simp [CStarMatrix.star_apply, iteratedBlock, star_mul, mul_assoc]

@[simp]
theorem iteratedBlockStarAlgHom_apply (h : IsCuntzPair u v) (m : ℕ) (z : A)
    (α β : BinaryWord m) :
    iteratedBlockStarAlgHom h m z α β =
      star (wordOperator u v α) * z * wordOperator u v β := rfl

theorem iteratedBlockStarAlgHom_injective (h : IsCuntzPair u v) (m : ℕ) :
    Function.Injective (iteratedBlockStarAlgHom h m) := by
  intro x y hxy
  apply iteratedBlock_injective h m
  ext α β
  exact congrFun (congrFun hxy α) β

/-- Equation (4.3): iterated block coordinates preserve the C⋆ norm. -/
theorem norm_iteratedBlock (h : IsCuntzPair u v) (m : ℕ) (z : A) :
    ‖iteratedBlockStarAlgHom h m z‖ = ‖z‖ :=
  NonUnitalStarAlgHom.norm_map (iteratedBlockStarAlgHom h m)
    (iteratedBlockStarAlgHom_injective h m) z

end Optim.Commutators.IsCuntzPair
