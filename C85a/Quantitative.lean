module

public import C85a.HilbertCuntz
public import Mathlib.Tactic

@[expose] public section

namespace Optim.Commutators

open scoped ComplexOrder

private theorem norm_nonlinearDelta3_inv {n : ℕ} (hn : 3 ≤ n) :
    ‖((nonlinearDelta3 n : ℝ) : ℂ)⁻¹‖ = 250000 * (n : ℝ) ^ 3 * Real.log n := by
  have hlog : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) (one_le_log_of_three_le hn)
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (nonlinearDelta3_pos hn), nonlinearDelta3]
  norm_num

theorem exists_quantitative_matrices_log3 {n : ℕ} (hn : 3 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H]
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    ∃ D X : CStarMatrix (Fin n) (Fin n) (H →L[ℂ] H),
      ‖commutator D X - 1‖ ≤ 180 * (n : ℝ) * Real.sqrt n * (1 / 2 : ℝ) ^ (n - 1) ∧
      ‖D‖ ≤ 1500200 * (n : ℝ) ^ 3 * Real.log n ∧
      ‖X‖ ≤ 2 := by
  obtain ⟨b, hb_inf, hb_last, hsys⟩ := exists_nonlinear_solution_log3 hn u v h
  rw [smul_add, ← add_assoc] at hsys
  refine ⟨scaledTemplateD (by omega) (1 / 2) (nonlinearDelta3 n) u v b,
    scaledTemplateX (by omega) (1 / 2) (nonlinearDelta3 n) b, ?_, ?_, ?_⟩
  · refine (norm_scaledTemplate_half_error_le_of_system hn (nonlinearDelta3 n)
      (nonlinearDelta3_pos hn).ne' u v b hsys).trans ?_
    have hr := norm_templateResidual_zero_twoScale_le hn (nonlinearDelta3 n)
      (boundInf n) (boundLast n) (nonlinearDelta3_pos hn).le u v h b hb_inf hb_last
    have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) :=
      (Real.sqrt_le_iff).2 ⟨Nat.cast_nonneg n, by nlinarith⟩
    calc
      (1 / 2 : ℝ) ^ (n - 1) *
          ‖templateResidual (by omega) (nonlinearDelta3 n) u v b ⟨0, by omega⟩‖ ≤
          (1 / 2 : ℝ) ^ (n - 1) *
            (2 * boundInf n + nonlinearDelta3 n * boundInf n +
              2 * nonlinearDelta3 n * boundInf n * boundLast n) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ (n - 1) * (180 * (n : ℝ) * Real.sqrt n) := by
        gcongr
        unfold nonlinearDelta3 boundInf boundLast
        have hn_pos : (0 : ℝ) < n := by positivity
        have hnz_pos : 0 < 250000 * (n : ℝ) ^ 3 * Real.log (n : ℝ) := by positivity
        have hnz : 250000 * (n : ℝ) ^ 3 * Real.log (n : ℝ) ≠ 0 := hnz_pos.ne'
        have h1 :
            1 / (250000 * (n : ℝ) ^ 3 * Real.log (n : ℝ)) * (88 * (n : ℝ) * Real.sqrt n) ≤
              (n : ℝ) * Real.sqrt n := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hnz_pos]
          have hpow3 : (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) * (n : ℝ) := by ring
          have hn3_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by rw [hpow3]; nlinarith
          have hn3log : (1 : ℝ) ≤ (n : ℝ) ^ 3 * Real.log (n : ℝ) := by nlinarith
          have hbig : (88 : ℝ) ≤ 250000 * ((n : ℝ) ^ 3 * Real.log (n : ℝ)) := by linarith
          calc
            1 * (88 * (n : ℝ) * Real.sqrt n) = 88 * ((n : ℝ) * Real.sqrt n) := by ring
            _ ≤ (250000 * ((n : ℝ) ^ 3 * Real.log (n : ℝ))) * ((n : ℝ) * Real.sqrt n) :=
              mul_le_mul_of_nonneg_right hbig (by positivity)
            _ = (n : ℝ) * Real.sqrt n * (250000 * (n : ℝ) ^ 3 * Real.log (n : ℝ)) := by ring
        have h2 :
            2 * (1 / (250000 * (n : ℝ) ^ 3 * Real.log (n : ℝ))) *
                (88 * (n : ℝ) * Real.sqrt n) * (42 * (n : ℝ) * Real.log (n : ℝ)) ≤
              3 * (n : ℝ) * Real.sqrt n := by
          have hlhs :
              2 * (1 / (250000 * (n : ℝ) ^ 3 * Real.log (n : ℝ))) *
                  (88 * (n : ℝ) * Real.sqrt n) * (42 * (n : ℝ) * Real.log (n : ℝ)) =
                (7392 * Real.sqrt n) / (250000 * (n : ℝ)) := by
            field_simp
            ring
          rw [hlhs, div_le_iff₀ (by positivity)]
          have hnsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          nlinarith [Real.sqrt_nonneg n]
        linarith
      _ = 180 * (n : ℝ) * Real.sqrt n * (1 / 2 : ℝ) ^ (n - 1) := by ring
  · refine (norm_scaledTemplateD_half_tight_le (A := H →L[ℂ] H) (by omega)
      (nonlinearDelta3 n) u v b).trans ?_
    have hu : ‖u‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro z; simp [h.norm_u_apply]
    have hv : ‖v‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro z; simp [h.norm_v_apply]
    rw [norm_nonlinearDelta3_inv hn]
    have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) :=
      (Real.sqrt_le_iff).2 ⟨Nat.cast_nonneg n, by nlinarith⟩
    calc
      4 * (250000 * (n : ℝ) ^ 3 * Real.log n) * ‖u‖ +
            2 * (250000 * (n : ℝ) ^ 3 * Real.log n) * ‖v‖ + n +
            4 * ‖b‖ * ‖u‖ ≤
          4 * (250000 * (n : ℝ) ^ 3 * Real.log n) * 1 +
            2 * (250000 * (n : ℝ) ^ 3 * Real.log n) * 1 + n +
            4 * boundInf n * 1 := by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) le_rfl) ?_
        · exact mul_le_mul_of_nonneg_left hu (by positivity)
        · exact mul_le_mul_of_nonneg_left hv (by positivity)
        · exact mul_le_mul (mul_le_mul_of_nonneg_left hb_inf (by norm_num)) hu
            (norm_nonneg _) (mul_nonneg (by norm_num) (boundInf_pos hn).le)
      _ = 1500000 * (n : ℝ) ^ 3 * Real.log n + (n : ℝ) + 352 * (n : ℝ) * Real.sqrt n := by
        unfold boundInf; ring
      _ ≤ 1500200 * (n : ℝ) ^ 3 * Real.log n := by
        have hpow2 : (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) := by ring
        have hpow3 : (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) * (n : ℝ) := by ring
        have hn3_ge : (n : ℝ) ≤ (n : ℝ) ^ 3 := by rw [hpow3]; nlinarith
        have h1 : (n : ℝ) ≤ (n : ℝ) ^ 3 * Real.log n := by nlinarith
        have h2 : (n : ℝ) * Real.sqrt n ≤ (n : ℝ) ^ 2 := by
          rw [hpow2]; nlinarith [Real.sqrt_nonneg n]
        have h3 : 3 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by rw [hpow2, hpow3]; nlinarith
        have h4 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 * Real.log n := by nlinarith
        nlinarith
  · refine (norm_scaledTemplateX_half_tight_le (A := H →L[ℂ] H) (by omega)
      (nonlinearDelta3 n) b).trans ?_
    rw [abs_of_pos (nonlinearDelta3_pos hn)]
    have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) :=
      (Real.sqrt_le_iff).2 ⟨Nat.cast_nonneg n, by nlinarith⟩
    have hmul : nonlinearDelta3 n * ‖b‖ ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left hb_inf (nonlinearDelta3_pos hn).le).trans ?_
      unfold nonlinearDelta3 boundInf
      have hnz_pos : 0 < 250000 * (n : ℝ) ^ 3 * Real.log (n : ℝ) := by positivity
      rw [div_mul_eq_mul_div, div_le_one hnz_pos]
      have hpow2 : (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) := by ring
      have hpow3 : (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) * (n : ℝ) := by ring
      have h1 : 88 * (n : ℝ) * Real.sqrt n ≤ 88 * (n : ℝ) ^ 2 := by
        rw [hpow2]; nlinarith [Real.sqrt_nonneg n]
      have h2 : 88 * (n : ℝ) ^ 2 ≤ 250000 * (n : ℝ) ^ 3 := by
        rw [hpow2, hpow3]; nlinarith
      have h3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 * Real.log (n : ℝ) := by
        have hn3_nn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
        nlinarith
      nlinarith
    linarith

theorem exists_quantitative_operators_log3 {n : ℕ} (hn : 3 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (hH : ¬ Module.Finite ℂ H) :
    ∃ D X : H →L[ℂ] H,
      ‖commutator D X - 1‖ ≤ 180 * (n : ℝ) * Real.sqrt n * (1 / 2 : ℝ) ^ (n - 1) ∧
      ‖D‖ * ‖X‖ ≤ 3000400 * (n : ℝ) ^ 3 * Real.log n := by
  obtain ⟨u, v, huv⟩ := exists_cuntzPair_of_not_module_finite hH
  obtain ⟨Dm, Xm, herr, hD, hX⟩ := exists_quantitative_matrices_log3 hn u v huv
  obtain ⟨s, hs⟩ := exists_cuntzFamily_fin n (by omega) hH
  let D := hs.collapse Dm
  let X := hs.collapse Xm
  refine ⟨D, X, ?_, ?_⟩
  · have heq : hs.collapse (commutator Dm Xm - 1) = commutator D X - 1 := by
      change hs.collapseStarAlgHom (commutator Dm Xm - 1) = _
      rw [map_sub, map_one]
      unfold commutator
      rw [map_sub, map_mul, map_mul]
      rfl
    rw [← heq, hs.norm_collapse]
    exact herr
  · change ‖hs.collapse Dm‖ * ‖hs.collapse Xm‖ ≤ _
    rw [hs.norm_collapse Dm, hs.norm_collapse Xm]
    calc
      ‖Dm‖ * ‖Xm‖ ≤ (1500200 * (n : ℝ) ^ 3 * Real.log n) * 2 :=
        mul_le_mul hD hX (norm_nonneg _) (by positivity)
      _ = 3000400 * (n : ℝ) ^ 3 * Real.log n := by ring

end Optim.Commutators
