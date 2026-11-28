module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Order.LiminfLimsup

@[expose] public section

namespace Optim.Commutators

/-- Additive commutator `[D, X] = D * X - X * D`. -/
def commutator {A : Type*} [Mul A] [Sub A] (a b : A) : A := a * b - b * a

/-- Bounded operators on a complex normed space. -/
abbrev BoundedOperator (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :=
  H →L[ℂ] H

/-- Quantitative `O(log³(1/ε) log log(1/ε))` commutator bound on a fixed space `H`. -/
def HasLogThreeLogLogCommutators (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∃ D X : BoundedOperator H,
      ‖commutator D X - 1‖ ≤ ε ∧
      ‖D‖ * ‖X‖ ≤ C * (Real.log (1 / ε)) ^ 3 * Real.log (34 * Real.log (1 / ε))

/-- Minimum norm product `m_H(ε) = inf { ‖D‖ ‖X‖ : ‖[D, X] - 1‖ ≤ ε }`. -/
noncomputable def m_H (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] (ε : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ D X : BoundedOperator H, ‖commutator D X - 1‖ ≤ ε ∧ r = ‖D‖ * ‖X‖}

/-- Exponent `C_85` for commutators close to the identity:
`limsup_{ε → 0⁺} log(m_H(ε)) / log(log(1/ε))`. -/
noncomputable def C85a (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] : ℝ :=
  Filter.limsup
    (fun ε : ℝ => Real.log (m_H H ε) / Real.log (Real.log (1 / ε)))
    (nhdsWithin 0 (Set.Ioi 0))

/-- Explicit quantitative commutator approximation with `‖D‖ * ‖X‖ = O(log³(1/ε) log log(1/ε))`. -/
theorem mainTheorem_log3 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        ¬Module.Finite ℂ H → HasLogThreeLogLogCommutators H C := by
  sorry

/-- Non-degeneracy (`1/4 ≤ m_H(ε)`) and explicit upper bound on `m_H(ε)` for all `0 < ε ≤ 1/2`. -/
theorem m_H_pos_and_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        ¬Module.Finite ℂ H →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
          (1 / 4 : ℝ) ≤ m_H H ε ∧
          m_H H ε ≤ C * (Real.log (1 / ε)) ^ 3 * Real.log (34 * Real.log (1 / ε)) := by
  sorry

/-- World-record exponent upper bound `C_85 ≤ 3` (improving `[Bil26]`'s `4`),
together with boundedness above so `Filter.limsup` is non-vacuous. -/
theorem c85a_le_three (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hH : ¬Module.Finite ℂ H) :
    Filter.IsBoundedUnder (· ≤ ·) (nhdsWithin 0 (Set.Ioi 0))
        (fun ε : ℝ => Real.log (m_H H ε) / Real.log (Real.log (1 / ε))) ∧
      C85a H ≤ 3 := by
  sorry

end Optim.Commutators
