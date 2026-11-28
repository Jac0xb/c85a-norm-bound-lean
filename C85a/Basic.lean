module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/-!
# Tao's commutator construction

This file fixes the formal statement of the paper's main result and records
the algebraic identities about commutators and Cuntz pairs that are used by
the construction.  Analytic estimates are developed in subsequent files.
-/

noncomputable section

namespace Optim.Commutators

/-- The (additive) commutator convention used in the paper: `[a,b] = ab-ba`. -/
def commutator {A : Type*} [Mul A] [Sub A] (a b : A) : A := a * b - b * a

@[simp]
theorem commutator_zero_left {A : Type*} [NonUnitalNonAssocRing A] (a : A) :
    commutator 0 a = 0 := by
  simp [commutator]

@[simp]
theorem commutator_zero_right {A : Type*} [NonUnitalNonAssocRing A] (a : A) :
    commutator a 0 = 0 := by
  simp [commutator]

theorem commutator_add_right {A : Type*} [NonUnitalNonAssocRing A] (a b c : A) :
    commutator a (b + c) = commutator a b + commutator a c := by
  simp [commutator, mul_add, add_mul]
  abel

theorem commutator_add_left {A : Type*} [NonUnitalNonAssocRing A] (a b c : A) :
    commutator (a + b) c = commutator a c + commutator b c := by
  simp [commutator, mul_add, add_mul]
  abel

/-- Two elements satisfying the Cuntz relations used throughout the paper. -/
structure IsCuntzPair {A : Type*} [Ring A] [StarRing A] (u v : A) : Prop where
  star_mul_u : star u * u = 1
  star_mul_v : star v * v = 1
  star_u_mul_v : star u * v = 0
  star_v_mul_u : star v * u = 0
  range_sum : u * star u + v * star v = 1

namespace IsCuntzPair

variable {A : Type*} [Ring A] [StarRing A] {u v : A}

/-- The four Cuntz corners reconstruct the original element. -/
theorem corner_reconstruction (h : IsCuntzPair u v) (z : A) :
    v * (star v * z * v) * star v + v * (star v * z * u) * star u +
        u * (star u * z * v) * star v + u * (star u * z * u) * star u = z := by
  calc
    _ = (v * star v + u * star u) * z * (v * star v + u * star u) := by
      noncomm_ring
    _ = z := by rw [add_comm (v * star v), h.range_sum]; simp

/-- Multiplication of Cuntz corners agrees with matrix multiplication. -/
theorem corner_mul (h : IsCuntzPair u v) (x y : A) :
    star v * (x * y) * v =
        (star v * x * v) * (star v * y * v) +
        (star v * x * u) * (star u * y * v) := by
  calc
    star v * (x * y) * v = star v * x * 1 * y * v := by simp [mul_assoc]
    _ = star v * x * (u * star u + v * star v) * y * v := by rw [h.range_sum]
    _ = _ := by noncomm_ring

/-- The two Cuntz letters, ordered as in the paper (`0` corresponds to `v`). -/
def letter (u v : A) : Fin 2 → A
  | 0 => v
  | 1 => u

@[simp] theorem letter_zero : letter u v 0 = v := rfl
@[simp] theorem letter_one : letter u v 1 = u := rfl

/-- The block-coordinate map `z ↦ (sᵢ⋆ z sⱼ)`. -/
def block (u v z : A) : Matrix (Fin 2) (Fin 2) A :=
  fun i j ↦ star (letter u v i) * z * letter u v j

@[simp]
theorem block_apply (z : A) (i j : Fin 2) :
    block u v z i j = star (letter u v i) * z * letter u v j := rfl

/-- The Cuntz block-coordinate map is a unital ring homomorphism. -/
def blockHom (h : IsCuntzPair u v) : A →+* Matrix (Fin 2) (Fin 2) A where
  toFun := block u v
  map_zero' := by
    ext i j
    simp [block]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [block, Matrix.one_apply, h.star_mul_u, h.star_mul_v,
        h.star_u_mul_v, h.star_v_mul_u]
  map_add' x y := by
    ext i j
    simp [block, mul_add, add_mul]
  map_mul' x y := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [block_apply, letter_zero, letter_one]
    calc
      star (letter u v i) * (x * y) * letter u v j =
          star (letter u v i) * x * 1 * y * letter u v j := by
            simp [mul_assoc]
      _ = star (letter u v i) * x * (u * star u + v * star v) * y *
          letter u v j := by rw [h.range_sum]
      _ = _ := by noncomm_ring

@[simp]
theorem blockHom_apply (h : IsCuntzPair u v) (z : A) :
    blockHom h z = block u v z := rfl

end IsCuntzPair

/-- Bounded operators on a complex normed space. -/
abbrev BoundedOperator (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :=
  H →L[ℂ] H

def HasLogThreeLogLogCommutators (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∃ D X : BoundedOperator H,
      ‖commutator D X - 1‖ ≤ ε ∧
      ‖D‖ * ‖X‖ ≤ C * (Real.log (1 / ε)) ^ 3 * Real.log (34 * Real.log (1 / ε))

noncomputable def m_H (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] (ε : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ D X : BoundedOperator H, ‖commutator D X - 1‖ ≤ ε ∧ r = ‖D‖ * ‖X‖}

noncomputable def C85a (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] : ℝ :=
  Filter.limsup
    (fun ε : ℝ => Real.log (m_H H ε) / Real.log (Real.log (1 / ε)))
    (nhdsWithin 0 (Set.Ioi 0))

end Optim.Commutators
