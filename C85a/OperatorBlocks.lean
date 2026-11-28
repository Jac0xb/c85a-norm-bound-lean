module

public import C85a.SpectralGap
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Tactic

@[expose] public section

/-!
# The Hilbert-space Cuntz block estimate

This file supplies the operator-valued input to the weighted spectral-gap
argument.  It proves the sharp Frobenius estimate for the `2 × 2` Cuntz
block directly on the Hilbert space, then packages it as
`WalkLocalQuadraticBound`.
-/

namespace Optim.Commutators

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem IsCuntzPair.norm_v_apply {u v : H →L[ℂ] H} (h : IsCuntzPair u v) :
    ∀ z : H, ‖v z‖ = ‖z‖ := by
  apply (ContinuousLinearMap.norm_map_iff_adjoint_comp_self v).2
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact h.star_mul_v

theorem IsCuntzPair.norm_u_apply {u v : H →L[ℂ] H} (h : IsCuntzPair u v) :
    ∀ z : H, ‖u z‖ = ‖z‖ := by
  apply (ContinuousLinearMap.norm_map_iff_adjoint_comp_self u).2
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact h.star_mul_u

theorem IsCuntzPair.inner_v_apply_u_apply {u v : H →L[ℂ] H}
    (h : IsCuntzPair u v) (p q : H) : inner ℂ (v p) (u q) = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right v]
  rw [← ContinuousLinearMap.star_eq_adjoint]
  have hz := congrArg (fun T : H →L[ℂ] H ↦ T q) h.star_v_mul_u
  have hz' : (star v) (u q) = 0 := by simpa using hz
  rw [hz']
  simp

/-- Scalar Cauchy--Schwarz applied to the norms of two operator-vector
products. -/
theorem norm_operator_pair_apply_sq_le (a b : H →L[ℂ] H) (p q : H) :
    ‖a p + b q‖ ^ 2 ≤
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
  have ha := a.le_opNorm p
  have hb := b.le_opNorm q
  have ht := norm_add_le (a p) (b q)
  have hn : ‖a p + b q‖ ≤ ‖a‖ * ‖p‖ + ‖b‖ * ‖q‖ :=
    ht.trans (add_le_add ha hb)
  have hnon : 0 ≤ ‖a p + b q‖ := norm_nonneg _
  have hsum : 0 ≤ ‖a‖ * ‖p‖ + ‖b‖ * ‖q‖ := by positivity
  have hcs : (‖a‖ * ‖p‖ + ‖b‖ * ‖q‖) ^ 2 ≤
      (‖a‖ ^ 2 + ‖b‖ ^ 2) * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a‖ * ‖q‖ - ‖b‖ * ‖p‖)]
  nlinarith [sq_nonneg (‖a p + b q‖ - (‖a‖ * ‖p‖ + ‖b‖ * ‖q‖))]

theorem IsCuntzPair.norm_v_add_u_sq {u v : H →L[ℂ] H}
    (h : IsCuntzPair u v) (p q : H) :
    ‖v p + u q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
  have ho := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (v p) (u q) (h.inner_v_apply_u_apply p q)
  simpa [pow_two, h.norm_v_apply p, h.norm_u_apply q] using ho

theorem IsCuntzPair.norm_adjoint_v_sq_add_adjoint_u_sq {u v : H →L[ℂ] H}
    (h : IsCuntzPair u v) (z : H) :
    ‖(star v) z‖ ^ 2 + ‖(star u) z‖ ^ 2 = ‖z‖ ^ 2 := by
  have hz := congrArg (fun T : H →L[ℂ] H ↦ T z) h.range_sum
  have hz' : u ((star u) z) + v ((star v) z) = z := by simpa using hz
  calc
    ‖(star v) z‖ ^ 2 + ‖(star u) z‖ ^ 2 =
        ‖v ((star v) z) + u ((star u) z)‖ ^ 2 :=
      (h.norm_v_add_u_sq _ _).symm
    _ = ‖z‖ ^ 2 := by rw [add_comm, hz']

/-- The operator norm of a four-entry Cuntz block is at most its Frobenius
norm.  This is the analytic estimate used in equation (3.6) of the paper. -/
theorem norm_cuntzBlock_sq_le (u v a b c d : H →L[ℂ] H)
    (h : IsCuntzPair u v) :
    ‖(1 / 2 : ℂ) •
        (v * a * star v + v * b * star u + u * c * star v + u * d * star u)‖ ^ 2 ≤
      (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) / 4 := by
  let S : ℝ := ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hop :
      ‖(1 / 2 : ℂ) •
          (v * a * star v + v * b * star u + u * c * star v + u * d * star u)‖ ≤
        Real.sqrt (S / 4) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro z
    let p := (star v) z
    let q := (star u) z
    let P := a p + b q
    let Q := c p + d q
    have hP := norm_operator_pair_apply_sq_le a b p q
    have hQ := norm_operator_pair_apply_sq_le c d p q
    have hpq : ‖p‖ ^ 2 + ‖q‖ ^ 2 = ‖z‖ ^ 2 :=
      h.norm_adjoint_v_sq_add_adjoint_u_sq z
    have hout : ‖v P + u Q‖ ^ 2 = ‖P‖ ^ 2 + ‖Q‖ ^ 2 :=
      h.norm_v_add_u_sq P Q
    have hpoint : ‖v P + u Q‖ ^ 2 ≤ S * ‖z‖ ^ 2 := by
      rw [hout]
      dsimp [P, Q] at hP hQ ⊢
      dsimp [S]
      nlinarith
    have happly :
        ((1 / 2 : ℂ) •
          (v * a * star v + v * b * star u + u * c * star v + u * d * star u)) z =
          (1 / 2 : ℂ) • (v P + u Q) := by
      dsimp [P, Q, p, q]
      change (1 / 2 : ℂ) •
          (v (a ((star v) z)) + v (b ((star u) z)) +
            u (c ((star v) z)) + u (d ((star u) z))) = _
      rw [map_add, map_add]
      module
    rw [happly, norm_smul]
    rw [show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have hsqrt : (Real.sqrt (S / 4)) ^ 2 = S / 4 := by
      rw [Real.sq_sqrt]
      positivity
    have hl : 0 ≤ (1 / 2 : ℝ) * ‖v P + u Q‖ := by positivity
    have hr : 0 ≤ Real.sqrt (S / 4) * ‖z‖ := by positivity
    apply (sq_le_sq₀ hl hr).mp
    rw [mul_pow, mul_pow, hsqrt]
    nlinarith
  have hsqrt : (Real.sqrt (S / 4)) ^ 2 = S / 4 := by
    rw [Real.sq_sqrt]
    positivity
  have hn := norm_nonneg ((1 / 2 : ℂ) •
    (v * a * star v + v * b * star u + u * c * star v + u * d * star u))
  dsimp [S] at hsqrt ⊢
  nlinarith

/-- The sharp local estimate required by the weighted spectral-gap
argument, specialized to bounded operators on a Hilbert space. -/
theorem walkLocalQuadraticBound_boundedOperator
    (n : ℕ) (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    WalkLocalQuadraticBound n u v := by
  intro x k
  simpa [walkOperator, add_assoc] using
    norm_cuntzBlock_sq_le u v
      (extended n x (k + 2)) (extended n x (k + 3))
      (extended n x (k + 1)) (extended n x (k + 2)) h

end

end Optim.Commutators
