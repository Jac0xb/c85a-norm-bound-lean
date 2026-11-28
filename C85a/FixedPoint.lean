module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Tactic

@[expose] public section

/-!
# Closed-ball contraction principle

Section 5 applies Banach's fixed-point theorem on a closed ball rather than
on the whole Banach space.  This file packages exactly that form, with a
norm inequality as its interface.
-/

noncomputable section

namespace Optim.Commutators

open Function Metric Set

variable {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]

/-- Banach's fixed-point theorem on a closed ball, stated in the norm form
used by the nonlinear commutator construction. -/
theorem exists_fixedPoint_in_closedBall (ψ : X → X) (r : ℝ) (K : NNReal)
    (hr : 0 ≤ r) (hK : K < 1)
    (hmap : MapsTo ψ (closedBall 0 r) (closedBall 0 r))
    (hlip : ∀ x ∈ closedBall (0 : X) r, ∀ y ∈ closedBall 0 r,
      ‖ψ x - ψ y‖ ≤ (K : ℝ) * ‖x - y‖) :
    ∃ x : X, ‖x‖ ≤ r ∧ ψ x = x := by
  have hcontract : ContractingWith K (hmap.restrict ψ (closedBall 0 r) (closedBall 0 r)) := by
    refine ⟨hK, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm, Subtype.dist_eq]
    change ‖ψ (x : X) - ψ (y : X)‖ ≤ (K : ℝ) * ‖(x : X) - (y : X)‖
    exact hlip x x.2 y y.2
  have hzero : (0 : X) ∈ closedBall 0 r := by
    simpa [mem_closedBall] using hr
  have hfinite : edist (0 : X) (ψ 0) ≠ ⊤ := edist_ne_top _ _
  obtain ⟨x, hx, hfix, _⟩ := hcontract.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmap hzero hfinite
  exact ⟨x, by simpa [mem_closedBall] using hx, hfix⟩

/-- Polarization of a bilinear diagonal.  This is the algebraic identity
used to estimate `G(b,b)-G(c,c)` in Proposition 5.1. -/
theorem bilinear_diagonal_sub
    {𝕜 Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]
    (G : X →L[𝕜] X →L[𝕜] Y) (b c : X) :
    G b b - G c c = G (b - c) b + G c (b - c) := by
  simp only [map_sub, ContinuousLinearMap.sub_apply]
  abel

end Optim.Commutators
