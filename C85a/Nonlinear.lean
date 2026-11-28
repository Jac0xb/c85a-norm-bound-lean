module

public import C85a.GreenFunction
public import C85a.FixedPoint
public import Mathlib.Tactic

@[expose] public section

/-!
# The nonlinear system

This file encodes the maps `F` and `G` from Section 5 and proves the
supremum-norm estimates used in the contraction argument.
-/

namespace Optim.Commutators

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

/-- The linear shift term from equation (5.1), with zero-based Lean
coordinates. -/
def nonlinearF (n : ℕ) (b : XVector n (H →L[ℂ] H)) :
    YVector n (H →L[ℂ] H) := fun k =>
  if hk : (k : ℕ) + 2 < n then
    -((((k : ℕ) + 2 : ℕ) : ℂ)) • b ⟨(k : ℕ) + 2, hk⟩
  else 0

/-- The bilinear end-coordinate term from equation (5.2). -/
def nonlinearG (n : ℕ) (hn : 0 < n) (u : H →L[ℂ] H)
    (b c : XVector n (H →L[ℂ] H)) : YVector n (H →L[ℂ] H) := fun k =>
  -b ⟨(k : ℕ) + 1, by omega⟩ *
    commutator u (c ⟨n - 1, by omega⟩)

theorem norm_nonlinearF_le (n : ℕ) (b : XVector n (H →L[ℂ] H)) :
    ‖nonlinearF n b‖ ≤ n * ‖b‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
  intro k
  rw [nonlinearF]
  split_ifs with hk
  · rw [norm_smul, norm_neg]
    have hcast : ‖(((k : ℕ) + 2 : ℕ) : ℂ)‖ = (((k : ℕ) + 2 : ℕ) : ℝ) :=
      Complex.norm_natCast ((k : ℕ) + 2)
    rw [hcast]
    calc
      (((k : ℕ) + 2 : ℕ) : ℝ) * ‖b ⟨(k : ℕ) + 2, hk⟩‖ ≤
          (n : ℝ) * ‖b‖ := by
        exact mul_le_mul (by exact_mod_cast (Nat.le_of_lt hk))
          (norm_le_pi_norm b _) (norm_nonneg _) (by positivity)
      _ = n * ‖b‖ := rfl
  · simp [mul_nonneg]

theorem nonlinearF_sub (n : ℕ) (b c : XVector n (H →L[ℂ] H)) :
    nonlinearF n (b - c) = nonlinearF n b - nonlinearF n c := by
  funext k
  simp [nonlinearF]
  split_ifs <;> module

theorem norm_commutator_u_le (u z : H →L[ℂ] H) (hu : ‖u‖ ≤ 1) :
    ‖commutator u z‖ ≤ 2 * ‖z‖ := by
  calc
    ‖commutator u z‖ = ‖u * z - z * u‖ := rfl
    _ ≤ ‖u * z‖ + ‖z * u‖ := norm_sub_le _ _
    _ ≤ (‖u‖ * ‖z‖) + (‖z‖ * ‖u‖) :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ 2 * ‖z‖ := by nlinarith [norm_nonneg z]

theorem norm_nonlinearG_le {n : ℕ} (hn : 0 < n) (u : H →L[ℂ] H)
    (hu : ‖u‖ ≤ 1) (b c : XVector n (H →L[ℂ] H)) :
    ‖nonlinearG n hn u b c‖ ≤ 2 * ‖b‖ * ‖c‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  rw [nonlinearG]
  calc
    ‖-b ⟨(k : ℕ) + 1, by omega⟩ * commutator u (c ⟨n - 1, by omega⟩)‖ ≤
        ‖b ⟨(k : ℕ) + 1, by omega⟩‖ *
          ‖commutator u (c ⟨n - 1, by omega⟩)‖ := by
      simpa only [norm_neg] using
        norm_mul_le (-b ⟨(k : ℕ) + 1, by omega⟩)
          (commutator u (c ⟨n - 1, by omega⟩))
    _ ≤ ‖b‖ * (2 * ‖c‖) := by
      exact mul_le_mul (norm_le_pi_norm b _)
        ((norm_commutator_u_le u _ hu).trans <|
          mul_le_mul_of_nonneg_left (norm_le_pi_norm c _) (by norm_num))
        (norm_nonneg _) (norm_nonneg _)
    _ = 2 * ‖b‖ * ‖c‖ := by ring

theorem nonlinearG_add_left {n : ℕ} (hn : 0 < n) (u : H →L[ℂ] H)
    (a b c : XVector n (H →L[ℂ] H)) :
    nonlinearG n hn u (a + b) c =
      nonlinearG n hn u a c + nonlinearG n hn u b c := by
  funext k
  simp [nonlinearG, add_mul]
  abel

theorem nonlinearG_add_right {n : ℕ} (hn : 0 < n) (u : H →L[ℂ] H)
    (a b c : XVector n (H →L[ℂ] H)) :
    nonlinearG n hn u a (b + c) =
      nonlinearG n hn u a b + nonlinearG n hn u a c := by
  funext k
  simp [nonlinearG, commutator, mul_add, add_mul]
  noncomm_ring

/-- Polarization of the concrete nonlinear diagonal. -/
theorem nonlinearG_diagonal_sub {n : ℕ} (hn : 0 < n) (u : H →L[ℂ] H)
    (b c : XVector n (H →L[ℂ] H)) :
    nonlinearG n hn u b b - nonlinearG n hn u c c =
      nonlinearG n hn u (b - c) b + nonlinearG n hn u c (b - c) := by
  funext k
  simp [nonlinearG, commutator, mul_add, add_mul, mul_sub, sub_mul]
  noncomm_ring

def pointGreenConstant : ℝ := 2 + 8 * Real.sqrt 2

def resolventConstant : ℝ := 8 * Real.sqrt 2

/-- A conservative absolute constant for the nonlinear scale. -/
def nonlinearScaleConstant : ℝ := 1 / 100000

def nonlinearDelta (n : ℕ) : ℝ := nonlinearScaleConstant / (n : ℝ) ^ 4

theorem pointGreenConstant_nonneg : 0 ≤ pointGreenConstant := by
  unfold pointGreenConstant
  positivity

theorem pointGreenConstant_le_eighteen : pointGreenConstant ≤ 18 := by
  have hs0 := Real.sqrt_nonneg 2
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  unfold pointGreenConstant
  nlinarith

theorem resolventConstant_nonneg : 0 ≤ resolventConstant := by
  unfold resolventConstant
  positivity

theorem resolventConstant_le_sixteen : resolventConstant ≤ 16 := by
  have hs0 := Real.sqrt_nonneg 2
  have hs2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  unfold resolventConstant
  nlinarith

theorem nonlinearDelta_pos {n : ℕ} (hn : 0 < n) : 0 < nonlinearDelta n := by
  unfold nonlinearDelta nonlinearScaleConstant
  positivity

private theorem nonlinear_numeric_conditions_real (N C R : ℝ)
    (hN : 3 ≤ N) (hC0 : 0 ≤ C) (hC : C ≤ 18)
    (hR0 : 0 ≤ R) (hR : R ≤ 16) :
    let M := C * N ^ 2
    let d := nonlinearScaleConstant / N ^ 4
    C * N ^ 2 + d * (R * N ^ 2) *
        (N * (2 * M) + 2 * (2 * M) ^ 2) ≤ 2 * M ∧
      d * (R * N ^ 2) * (N + 4 * (2 * M)) ≤ 1 / 2 := by
  dsimp
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hN_sq : N ≤ N ^ 2 := by nlinarith
  have hN2 : 0 ≤ N ^ 2 := sq_nonneg _
  have hM0 : 0 ≤ C * N ^ 2 := mul_nonneg hC0 hN2
  have hMle : C * N ^ 2 ≤ 18 * N ^ 2 := mul_le_mul_of_nonneg_right hC hN2
  have hp1 : 2 * N + 8 * (C * N ^ 2) ≤ 146 * N ^ 2 := by nlinarith
  have hp2 : N + 8 * (C * N ^ 2) ≤ 145 * N ^ 2 := by nlinarith
  have hd0 : 0 ≤ nonlinearScaleConstant / N ^ 4 := by
    unfold nonlinearScaleConstant
    positivity
  have hRN0 : 0 ≤ R * N ^ 2 := mul_nonneg hR0 hN2
  have hc1 :
      (nonlinearScaleConstant / N ^ 4) * (R * N ^ 2) *
          (2 * N + 8 * (C * N ^ 2)) ≤ 1 := by
    calc
      _ ≤ (nonlinearScaleConstant / N ^ 4) * (16 * N ^ 2) *
          (146 * N ^ 2) := by gcongr
      _ = (2336 : ℝ) / 100000 := by
        unfold nonlinearScaleConstant
        field_simp
        ring
      _ ≤ 1 := by norm_num
  have hc2 :
      (nonlinearScaleConstant / N ^ 4) * (R * N ^ 2) *
          (N + 8 * (C * N ^ 2)) ≤ 1 / 2 := by
    calc
      _ ≤ (nonlinearScaleConstant / N ^ 4) * (16 * N ^ 2) *
          (145 * N ^ 2) := by gcongr
      _ = (2320 : ℝ) / 100000 := by
        unfold nonlinearScaleConstant
        field_simp
        ring
      _ ≤ 1 / 2 := by norm_num
  constructor
  · have hm := mul_le_mul_of_nonneg_left hc1 hM0
    nlinarith
  · convert hc2 using 1 <;> ring

theorem nonlinear_numeric_conditions {n : ℕ} (hn : 3 ≤ n) :
    let M := pointGreenConstant * (n : ℝ) ^ 2
    pointGreenConstant * (n : ℝ) ^ 2 +
        nonlinearDelta n * (resolventConstant * (n : ℝ) ^ 2) *
          ((n : ℝ) * (2 * M) + 2 * (2 * M) ^ 2) ≤ 2 * M ∧
      nonlinearDelta n * (resolventConstant * (n : ℝ) ^ 2) *
        ((n : ℝ) + 4 * (2 * M)) ≤ 1 / 2 := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  simpa [nonlinearDelta] using nonlinear_numeric_conditions_real
    (n : ℝ) pointGreenConstant resolventConstant hnR
      pointGreenConstant_nonneg pointGreenConstant_le_eighteen
      resolventConstant_nonneg resolventConstant_le_sixteen

def nonlinearSource (n : ℕ) : YVector n (H →L[ℂ] H) :=
  (((n : ℕ) : ℂ)) • scalarPointSource n n

theorem norm_rightInverseCLM_nonlinearSource_le {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    ‖rightInverseCLM hn u v h (nonlinearSource n)‖ ≤
      pointGreenConstant * n ^ 2 := by
  rw [nonlinearSource, map_smul, norm_smul, Complex.norm_natCast]
  calc
    (n : ℝ) * ‖rightInverseCLM hn u v h (scalarPointSource n n)‖ ≤
        (n : ℝ) * (pointGreenConstant * n) := by
      exact mul_le_mul_of_nonneg_left
        (by simpa [rightInverseCLM_apply, pointGreenConstant] using
          norm_rightInverseVector_scalarPointSource_le hn n u v h)
        (by positivity)
    _ = pointGreenConstant * n ^ 2 := by
      push_cast
      ring

def nonlinearPsi {n : ℕ} (hn : 3 ≤ n) (u v : H →L[ℂ] H)
    (h : IsCuntzPair u v) (δ : ℝ) (b : XVector n (H →L[ℂ] H)) :
    XVector n (H →L[ℂ] H) :=
  rightInverseCLM hn u v h (nonlinearSource n) +
    (δ : ℂ) • rightInverseCLM hn u v h
      (nonlinearF n b + nonlinearG n (by omega) u b b)

theorem nonlinearPsi_eq_rightInverseCLM {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) (δ : ℝ)
    (b : XVector n (H →L[ℂ] H)) :
    nonlinearPsi hn u v h δ b =
      rightInverseCLM hn u v h
        (nonlinearSource n + (δ : ℂ) •
          (nonlinearF n b + nonlinearG n (by omega) u b b)) := by
  rw [nonlinearPsi]
  symm
  rw [map_add, map_smul, map_add, smul_add]

theorem norm_nonlinearPsi_le {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) (δ B : ℝ)
    (hδ : 0 ≤ δ) (b : XVector n (H →L[ℂ] H)) (hb : ‖b‖ ≤ B) :
    ‖nonlinearPsi hn u v h δ b‖ ≤
      pointGreenConstant * n ^ 2 +
        δ * (resolventConstant * n ^ 2) * (n * B + 2 * B ^ 2) := by
  have hu : ‖u‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    simp [h.norm_u_apply]
  have hB : 0 ≤ B := (norm_nonneg b).trans hb
  have hR := norm_rightInverseCLM_le hn u v h
  have hnonlin :
      ‖nonlinearF n b + nonlinearG n (by omega) u b b‖ ≤ n * B + 2 * B ^ 2 := by
    calc
      _ ≤ ‖nonlinearF n b‖ + ‖nonlinearG n (by omega) u b b‖ := norm_add_le _ _
      _ ≤ n * ‖b‖ + 2 * ‖b‖ * ‖b‖ :=
        add_le_add (norm_nonlinearF_le n b) (norm_nonlinearG_le (by omega) u hu b b)
      _ ≤ n * B + 2 * B ^ 2 := by nlinarith [norm_nonneg b]
  rw [nonlinearPsi]
  calc
    ‖rightInverseCLM hn u v h (nonlinearSource n) +
        (δ : ℂ) • rightInverseCLM hn u v h
          (nonlinearF n b + nonlinearG n (by omega) u b b)‖ ≤
        ‖rightInverseCLM hn u v h (nonlinearSource n)‖ +
          ‖(δ : ℂ) • rightInverseCLM hn u v h
            (nonlinearF n b + nonlinearG n (by omega) u b b)‖ := norm_add_le _ _
    _ ≤ pointGreenConstant * n ^ 2 +
        δ * (resolventConstant * n ^ 2) * (n * B + 2 * B ^ 2) := by
      apply add_le_add (norm_rightInverseCLM_nonlinearSource_le hn u v h)
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
      calc
        δ * ‖rightInverseCLM hn u v h
            (nonlinearF n b + nonlinearG n (by omega) u b b)‖ ≤
            δ * (‖rightInverseCLM hn u v h‖ *
              ‖nonlinearF n b + nonlinearG n (by omega) u b b‖) := by
          gcongr
          exact (rightInverseCLM hn u v h).le_opNorm _
        _ ≤ δ * ((resolventConstant * n ^ 2) * (n * B + 2 * B ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ hδ
          exact mul_le_mul (by simpa [resolventConstant] using hR) hnonlin
            (norm_nonneg _) (by dsimp [resolventConstant]; positivity)
        _ = δ * (resolventConstant * n ^ 2) * (n * B + 2 * B ^ 2) := by ring

theorem norm_nonlinearPsi_sub_le {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) (δ B : ℝ)
    (hδ : 0 ≤ δ) (b c : XVector n (H →L[ℂ] H))
    (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B) :
    ‖nonlinearPsi hn u v h δ b - nonlinearPsi hn u v h δ c‖ ≤
      δ * (resolventConstant * n ^ 2) * (n + 4 * B) * ‖b - c‖ := by
  have hu : ‖u‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    simp [h.norm_u_apply]
  have hB : 0 ≤ B := (norm_nonneg b).trans hb
  let d := b - c
  have hnonlin :
      ‖nonlinearF n d +
          (nonlinearG n (by omega) u d b + nonlinearG n (by omega) u c d)‖ ≤
        (n + 4 * B) * ‖d‖ := by
    calc
      _ ≤ ‖nonlinearF n d‖ +
          (‖nonlinearG n (by omega) u d b‖ +
            ‖nonlinearG n (by omega) u c d‖) := by
        exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ n * ‖d‖ + (2 * ‖d‖ * ‖b‖ + 2 * ‖c‖ * ‖d‖) := by
        exact add_le_add (norm_nonlinearF_le n d)
          (add_le_add (norm_nonlinearG_le (by omega) u hu d b)
            (norm_nonlinearG_le (by omega) u hu c d))
      _ ≤ (n + 4 * B) * ‖d‖ := by
        nlinarith [norm_nonneg d, norm_nonneg b, norm_nonneg c]
  have hinside :
      (nonlinearF n b + nonlinearG n (by omega) u b b) -
          (nonlinearF n c + nonlinearG n (by omega) u c c) =
        nonlinearF n d +
          (nonlinearG n (by omega) u d b + nonlinearG n (by omega) u c d) := by
    dsimp [d]
    rw [add_sub_add_comm, ← nonlinearF_sub,
      nonlinearG_diagonal_sub (by omega) u b c]
  have hpsi :
      nonlinearPsi hn u v h δ b - nonlinearPsi hn u v h δ c =
        (δ : ℂ) • rightInverseCLM hn u v h
          (nonlinearF n d +
            (nonlinearG n (by omega) u d b + nonlinearG n (by omega) u c d)) := by
    rw [nonlinearPsi, nonlinearPsi]
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, hinside]
  rw [hpsi, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
  calc
    δ * ‖rightInverseCLM hn u v h
        (nonlinearF n d +
          (nonlinearG n (by omega) u d b + nonlinearG n (by omega) u c d))‖ ≤
        δ * (‖rightInverseCLM hn u v h‖ *
          ‖nonlinearF n d +
            (nonlinearG n (by omega) u d b + nonlinearG n (by omega) u c d)‖) := by
      gcongr
      exact (rightInverseCLM hn u v h).le_opNorm _
    _ ≤ δ * ((resolventConstant * n ^ 2) * ((n + 4 * B) * ‖d‖)) := by
      apply mul_le_mul_of_nonneg_left _ hδ
      exact mul_le_mul
        (by simpa [resolventConstant] using norm_rightInverseCLM_le hn u v h)
        hnonlin (norm_nonneg _) (by dsimp [resolventConstant]; positivity)
    _ = δ * (resolventConstant * n ^ 2) * (n + 4 * B) * ‖b - c‖ := by
      dsimp [d]
      ring

/-- The closed-ball contraction step from Proposition 5.1, with its two
numerical smallness conditions exposed explicitly. -/
theorem exists_fixedPoint_nonlinearPsi {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) (δ M : ℝ)
    (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hmapNum :
      pointGreenConstant * n ^ 2 +
          δ * (resolventConstant * n ^ 2) *
            (n * (2 * M) + 2 * (2 * M) ^ 2) ≤ 2 * M)
    (hlipNum :
      δ * (resolventConstant * n ^ 2) * (n + 4 * (2 * M)) ≤ 1 / 2) :
    ∃ b : XVector n (H →L[ℂ] H),
      ‖b‖ ≤ 2 * M ∧ nonlinearPsi hn u v h δ b = b := by
  have hr : 0 ≤ 2 * M := by positivity
  have hK : (1 / 2 : NNReal) < 1 := by norm_num
  apply exists_fixedPoint_in_closedBall
    (nonlinearPsi hn u v h δ) (2 * M) (1 / 2 : NNReal) hr hK
  · intro b hb
    have hb' : ‖b‖ ≤ 2 * M := by simpa [Metric.mem_closedBall] using hb
    have hnorm := norm_nonlinearPsi_le hn u v h δ (2 * M) hδ b hb'
    exact (by simpa [Metric.mem_closedBall] using hnorm.trans hmapNum)
  · intro b hb c hc
    have hb' : ‖b‖ ≤ 2 * M := by simpa [Metric.mem_closedBall] using hb
    have hc' : ‖c‖ ≤ 2 * M := by simpa [Metric.mem_closedBall] using hc
    calc
      ‖nonlinearPsi hn u v h δ b - nonlinearPsi hn u v h δ c‖ ≤
          (δ * (resolventConstant * n ^ 2) * (n + 4 * (2 * M))) * ‖b - c‖ :=
        norm_nonlinearPsi_sub_le hn u v h δ (2 * M) hδ b c hb' hc'
      _ ≤ (1 / 2 : ℝ) * ‖b - c‖ :=
        mul_le_mul_of_nonneg_right hlipNum (norm_nonneg _)
      _ = ((1 / 2 : NNReal) : ℝ) * ‖b - c‖ := by norm_num

theorem fixedPoint_nonlinearPsi_solves_system {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) (δ : ℝ)
    (b : XVector n (H →L[ℂ] H))
    (hfix : nonlinearPsi hn u v h δ b = b) :
    commutatorMap n u v b =
      nonlinearSource n + (δ : ℂ) • nonlinearF n b +
        (δ : ℂ) • nonlinearG n (by omega) u b b := by
  calc
    commutatorMap n u v b =
        commutatorMap n u v (nonlinearPsi hn u v h δ b) := by rw [hfix]
    _ = commutatorMap n u v
        (rightInverseCLM hn u v h
          (nonlinearSource n + (δ : ℂ) •
            (nonlinearF n b + nonlinearG n (by omega) u b b))) := by
      rw [nonlinearPsi_eq_rightInverseCLM]
    _ = nonlinearSource n + (δ : ℂ) •
        (nonlinearF n b + nonlinearG n (by omega) u b b) := by
      rw [rightInverseCLM_apply]
      exact commutatorMap_rightInverseVector hn u v h _
    _ = nonlinearSource n + (δ : ℂ) • nonlinearF n b +
        (δ : ℂ) • nonlinearG n (by omega) u b b := by
      rw [smul_add, add_assoc]

/-- Proposition 5.1 at the explicit absolute scale
`δ = 10⁻⁵ n⁻⁴`. -/
theorem exists_nonlinear_solution {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    ∃ b : XVector n (H →L[ℂ] H),
      ‖b‖ ≤ 2 * pointGreenConstant * n ^ 2 ∧
      commutatorMap n u v b =
        nonlinearSource n + (nonlinearDelta n : ℂ) • nonlinearF n b +
          (nonlinearDelta n : ℂ) • nonlinearG n (by omega) u b b := by
  let M : ℝ := pointGreenConstant * (n : ℝ) ^ 2
  have hM : 0 ≤ M := mul_nonneg pointGreenConstant_nonneg (sq_nonneg _)
  have hδ : 0 ≤ nonlinearDelta n := (nonlinearDelta_pos (by omega)).le
  have hnum := nonlinear_numeric_conditions hn
  obtain ⟨b, hb, hfix⟩ := exists_fixedPoint_nonlinearPsi hn u v h
    (nonlinearDelta n) M hδ hM (by simpa [M] using hnum.1)
      (by simpa [M] using hnum.2)
  refine ⟨b, ?_, fixedPoint_nonlinearPsi_solves_system hn u v h
    (nonlinearDelta n) b hfix⟩
  simpa [M, mul_assoc] using hb

end


section TwoScaleLogThreeNonlinear

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

theorem norm_nonlinearG_last_le {n : ℕ} (hn : 0 < n) (u : H →L[ℂ] H)
    (hu : ‖u‖ ≤ 1) (b c : XVector n (H →L[ℂ] H)) :
    ‖nonlinearG n hn u b c‖ ≤ 2 * ‖b‖ * ‖c ⟨n - 1, by omega⟩‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  rw [nonlinearG]
  calc
    ‖-b ⟨(k : ℕ) + 1, by omega⟩ * commutator u (c ⟨n - 1, by omega⟩)‖ ≤
        ‖b ⟨(k : ℕ) + 1, by omega⟩‖ * ‖commutator u (c ⟨n - 1, by omega⟩)‖ := by
      simpa only [norm_neg] using
        norm_mul_le (-b ⟨(k : ℕ) + 1, by omega⟩) (commutator u (c ⟨n - 1, by omega⟩))
    _ ≤ ‖b‖ * (2 * ‖c ⟨n - 1, by omega⟩‖) :=
      mul_le_mul (norm_le_pi_norm b _) (norm_commutator_u_le u _ hu)
        (norm_nonneg _) (norm_nonneg _)
    _ = 2 * ‖b‖ * ‖c ⟨n - 1, by omega⟩‖ := by ring

/-- Refined `δ = 1 / (250000 n^3 log n)` for the `log^3 * log log` bound. -/
noncomputable def nonlinearDelta3 (n : ℕ) : ℝ :=
  1 / (250000 * (n : ℝ) ^ 3 * Real.log n)

/-- Global supremum bound `M_∞ = 88 n^{3/2}`. -/
noncomputable def boundInf (n : ℕ) : ℝ := 88 * (n : ℝ) * Real.sqrt n

/-- Boundary-coordinate bound `M_n = 42 n log n`. -/
noncomputable def boundLast (n : ℕ) : ℝ := 42 * (n : ℝ) * Real.log n

lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) ≤ Real.log n := by
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : Real.exp 1 ≤ (n : ℝ) :=
    (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hn3
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp

theorem nonlinearDelta3_pos {n : ℕ} (hn : 3 ≤ n) : 0 < nonlinearDelta3 n := by
  unfold nonlinearDelta3
  have hlog : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) (one_le_log_of_three_le hn)
  positivity

theorem boundInf_pos {n : ℕ} (hn : 3 ≤ n) : 0 < boundInf n := by
  unfold boundInf
  have hn0 : (0 : ℝ) < n := by positivity
  positivity

theorem boundLast_pos {n : ℕ} (hn : 3 ≤ n) : 0 < boundLast n := by
  unfold boundLast
  have hlog : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by norm_num) (one_le_log_of_three_le hn)
  positivity

private theorem norm_rightInverseVector_nonlinearSource_top_le {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    ‖rightInverseVector u v (nonlinearSource n)‖ ≤ 44 * (n : ℝ) * Real.sqrt n := by
  rw [nonlinearSource, ← rightInverseCLM_apply hn u v h, map_smul,
    rightInverseCLM_apply, norm_smul, Complex.norm_natCast]
  calc
    (n : ℝ) * ‖rightInverseVector u v (scalarPointSource n n)‖ ≤
        (n : ℝ) * (44 * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left (norm_rightInverseVector_scalarPointSource_top_le hn u v h)
        (by positivity)
    _ = 44 * (n : ℝ) * Real.sqrt n := by ring

private theorem norm_rightInverseVector_nonlinearSource_last_le {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    ‖rightInverseVector u v (nonlinearSource n) ⟨n - 1, by omega⟩‖ ≤
      21 * (n : ℝ) * Real.log n := by
  rw [nonlinearSource, ← rightInverseCLM_apply hn u v h, map_smul,
    rightInverseCLM_apply, Pi.smul_apply, norm_smul, Complex.norm_natCast]
  calc
    (n : ℝ) * ‖rightInverseVector u v (scalarPointSource n n) ⟨n - 1, by omega⟩‖ ≤
        (n : ℝ) * (21 * Real.log n) :=
      mul_le_mul_of_nonneg_left (norm_rightInverseVector_scalarPointSource_top_last_le hn u v h)
        (by positivity)
    _ = 21 * (n : ℝ) * Real.log n := by ring

private theorem rightInverse_norm_le_twelve {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) (x : YVector n (H →L[ℂ] H)) :
    ‖rightInverseVector u v x‖ ≤ 12 * (n : ℝ) ^ 2 * ‖x‖ := by
  have hclm := (rightInverseCLM hn u v h).le_opNorm x
  rw [rightInverseCLM_apply] at hclm
  have hnorm : ‖rightInverseCLM hn u v h‖ ≤ 8 * Real.sqrt 2 * (n : ℝ) ^ 2 :=
    norm_rightInverseCLM_le hn u v h
  have h8 : 8 * Real.sqrt 2 ≤ 12 := by
    refine (sq_le_sq₀ (by positivity) (by norm_num)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hle : ‖rightInverseCLM hn u v h‖ ≤ 12 * (n : ℝ) ^ 2 :=
    hnorm.trans (by gcongr)
  exact hclm.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg x))

theorem twoScale_closure {n : ℕ} (hn : 3 ≤ n) (u v : H →L[ℂ] H) (h : IsCuntzPair u v)
    (b : XVector n (H →L[ℂ] H))
    (hb : ‖b‖ ≤ boundInf n)
    (hblast : ‖b ⟨n - 1, by omega⟩‖ ≤ boundLast n) :
    ‖nonlinearPsi hn u v h (nonlinearDelta3 n) b‖ ≤ boundInf n ∧
      ‖nonlinearPsi hn u v h (nonlinearDelta3 n) b ⟨n - 1, by omega⟩‖ ≤ boundLast n := by
  have hu : ‖u‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z; simp [h.norm_u_apply]
  have hδ : 0 ≤ nonlinearDelta3 n := (nonlinearDelta3_pos hn).le
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
  have hM_nn : 0 ≤ boundInf n := (boundInf_pos hn).le
  have hMn_nn : 0 ≤ boundLast n := (boundLast_pos hn).le
  have hnl :
      ‖nonlinearF n b + nonlinearG n (by omega) u b b‖ ≤
        boundInf n * ((n : ℝ) + 2 * boundLast n) := by
    calc
      ‖nonlinearF n b + nonlinearG n (by omega) u b b‖ ≤
          ‖nonlinearF n b‖ + ‖nonlinearG n (by omega) u b b‖ := norm_add_le _ _
      _ ≤ (n : ℝ) * ‖b‖ + 2 * ‖b‖ * ‖b ⟨n - 1, by omega⟩‖ :=
        add_le_add (norm_nonlinearF_le n b) (norm_nonlinearG_last_le (by omega) u hu b b)
      _ ≤ (n : ℝ) * boundInf n + 2 * boundInf n * boundLast n := by gcongr
      _ = boundInf n * ((n : ℝ) + 2 * boundLast n) := by ring
  have hprod_factor :
      nonlinearDelta3 n * 12 * (n : ℝ) ^ 2 * ((n : ℝ) + 2 * boundLast n) ≤ 1 / 2 := by
    unfold nonlinearDelta3 boundLast
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hnz : 250000 * (n : ℝ) ^ 3 * Real.log (n : ℝ) ≠ 0 := by positivity
    rw [show 1 / (250000 * (n : ℝ) ^ 3 * Real.log (n : ℝ)) * 12 * (n : ℝ) ^ 2 *
          ((n : ℝ) + 2 * (42 * (n : ℝ) * Real.log (n : ℝ))) =
        (12 * (1 + 84 * Real.log (n : ℝ))) / (250000 * Real.log (n : ℝ)) by field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hinf : ‖nonlinearPsi hn u v h (nonlinearDelta3 n) b‖ ≤ boundInf n := by
    rw [nonlinearPsi]
    calc
      ‖rightInverseCLM hn u v h (nonlinearSource n) +
          (nonlinearDelta3 n : ℂ) • rightInverseCLM hn u v h
            (nonlinearF n b + nonlinearG n (by omega) u b b)‖ ≤
          ‖rightInverseCLM hn u v h (nonlinearSource n)‖ +
            nonlinearDelta3 n * ‖rightInverseCLM hn u v h
              (nonlinearF n b + nonlinearG n (by omega) u b b)‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
      _ ≤ 44 * (n : ℝ) * Real.sqrt n +
            nonlinearDelta3 n * (12 * (n : ℝ) ^ 2 *
              (boundInf n * ((n : ℝ) + 2 * boundLast n))) := by
        gcongr
        · simpa [rightInverseCLM_apply] using norm_rightInverseVector_nonlinearSource_top_le hn u v h
        · simpa [rightInverseCLM_apply] using (rightInverse_norm_le_twelve hn u v h _).trans
            (mul_le_mul_of_nonneg_left hnl (by positivity))
      _ = (1 / 2 : ℝ) * boundInf n +
            (nonlinearDelta3 n * 12 * (n : ℝ) ^ 2 * ((n : ℝ) + 2 * boundLast n)) * boundInf n := by
        unfold boundInf; ring
      _ ≤ (1 / 2 : ℝ) * boundInf n + (1 / 2 : ℝ) * boundInf n := by gcongr
      _ = boundInf n := by ring
  have hbd_factor :
      nonlinearDelta3 n * 285 * (n : ℝ) * Real.sqrt n * boundInf n *
          ((n : ℝ) + 2 * boundLast n) ≤ (1 / 2 : ℝ) * boundLast n := by
    unfold nonlinearDelta3 boundInf boundLast
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hlhs :
        1 / (250000 * (n : ℝ) ^ 3 * Real.log (n : ℝ)) * 285 * (n : ℝ) * Real.sqrt n *
            (88 * (n : ℝ) * Real.sqrt n) * ((n : ℝ) + 2 * (42 * (n : ℝ) * Real.log (n : ℝ))) =
          (25080 * (1 + 84 * Real.log (n : ℝ))) / (250000 * Real.log (n : ℝ)) * (n : ℝ) := by
      have hnz : 250000 * (n : ℝ) ^ 3 * Real.log (n : ℝ) ≠ 0 := by positivity
      field_simp
      rw [Real.sq_sqrt hn_pos.le]
      ring
    rw [hlhs]
    have hnum : (25080 * (1 + 84 * Real.log (n : ℝ))) / (250000 * Real.log (n : ℝ)) ≤ 21 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hlogsq : 1 ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hfin : (25080 * (1 + 84 * Real.log (n : ℝ))) / (250000 * Real.log (n : ℝ)) * (n : ℝ) ≤
        (21 * Real.log (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hnum hn_pos.le
    linarith
  have hlast : ‖nonlinearPsi hn u v h (nonlinearDelta3 n) b ⟨n - 1, by omega⟩‖ ≤ boundLast n := by
    rw [nonlinearPsi, Pi.add_apply, Pi.smul_apply, rightInverseCLM_apply, rightInverseCLM_apply]
    calc
      ‖rightInverseVector u v (nonlinearSource n) ⟨n - 1, by omega⟩ +
          (nonlinearDelta3 n : ℂ) • rightInverseVector u v
            (nonlinearF n b + nonlinearG n (by omega) u b b) ⟨n - 1, by omega⟩‖ ≤
          ‖rightInverseVector u v (nonlinearSource n) ⟨n - 1, by omega⟩‖ +
            nonlinearDelta3 n * ‖rightInverseVector u v
              (nonlinearF n b + nonlinearG n (by omega) u b b) ⟨n - 1, by omega⟩‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
      _ ≤ 21 * (n : ℝ) * Real.log n +
            nonlinearDelta3 n * (285 * (n : ℝ) * Real.sqrt n *
              (boundInf n * ((n : ℝ) + 2 * boundLast n))) := by
        gcongr
        · exact norm_rightInverseVector_nonlinearSource_last_le hn u v h
        · exact (norm_rightInverseVector_any_last_le hn u v h _).trans
            (mul_le_mul_of_nonneg_left hnl (by positivity))
      _ = (1 / 2 : ℝ) * boundLast n +
            nonlinearDelta3 n * 285 * (n : ℝ) * Real.sqrt n * boundInf n *
              ((n : ℝ) + 2 * boundLast n) := by
        unfold boundLast; ring
      _ ≤ (1 / 2 : ℝ) * boundLast n + (1 / 2 : ℝ) * boundLast n := by gcongr
      _ = boundLast n := by ring
  exact ⟨hinf, hlast⟩

theorem twoScale_contraction {n : ℕ} (hn : 3 ≤ n) (u v : H →L[ℂ] H) (h : IsCuntzPair u v)
    (b c : XVector n (H →L[ℂ] H))
    (hb : ‖b‖ ≤ boundInf n) (hblast : ‖b ⟨n - 1, by omega⟩‖ ≤ boundLast n)
    (hc : ‖c‖ ≤ boundInf n) (hclast : ‖c ⟨n - 1, by omega⟩‖ ≤ boundLast n) :
    let W := max (‖b - c‖ / boundInf n) (‖(b - c) ⟨n - 1, by omega⟩‖ / boundLast n)
    ‖nonlinearPsi hn u v h (nonlinearDelta3 n) b -
        nonlinearPsi hn u v h (nonlinearDelta3 n) c‖ ≤ (1 / 2 : ℝ) * W * boundInf n ∧
      ‖(nonlinearPsi hn u v h (nonlinearDelta3 n) b -
        nonlinearPsi hn u v h (nonlinearDelta3 n) c) ⟨n - 1, by omega⟩‖ ≤
        (1 / 2 : ℝ) * W * boundLast n := by
  intro W
  have hu : ‖u‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z; simp [h.norm_u_apply]
  have hδ : 0 ≤ nonlinearDelta3 n := (nonlinearDelta3_pos hn).le
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
  have hM_pos : 0 < boundInf n := boundInf_pos hn
  have hMn_pos : 0 < boundLast n := boundLast_pos hn
  have hW_nonneg : 0 ≤ W := le_trans (by positivity) (le_max_left _ _)
  have hbc : ‖b - c‖ ≤ W * boundInf n := by
    have := le_max_left (‖b - c‖ / boundInf n) (‖(b - c) ⟨n - 1, by omega⟩‖ / boundLast n)
    exact (div_le_iff₀ hM_pos).1 this
  have hbc_last : ‖(b - c) ⟨n - 1, by omega⟩‖ ≤ W * boundLast n := by
    have := le_max_right (‖b - c‖ / boundInf n) (‖(b - c) ⟨n - 1, by omega⟩‖ / boundLast n)
    exact (div_le_iff₀ hMn_pos).1 this
  have hdiff_eq :
      nonlinearPsi hn u v h (nonlinearDelta3 n) b -
          nonlinearPsi hn u v h (nonlinearDelta3 n) c =
        (nonlinearDelta3 n : ℂ) • rightInverseVector u v
          (nonlinearF n (b - c) +
            nonlinearG n (by omega) u (b - c) b +
            nonlinearG n (by omega) u c (b - c)) := by
    rw [nonlinearPsi, nonlinearPsi]
    have hlin :
        (rightInverseCLM hn u v h (nonlinearSource n) +
            (nonlinearDelta3 n : ℂ) • rightInverseCLM hn u v h
              (nonlinearF n b + nonlinearG n (by omega) u b b)) -
          (rightInverseCLM hn u v h (nonlinearSource n) +
            (nonlinearDelta3 n : ℂ) • rightInverseCLM hn u v h
              (nonlinearF n c + nonlinearG n (by omega) u c c)) =
          (nonlinearDelta3 n : ℂ) • rightInverseCLM hn u v h
            ((nonlinearF n b - nonlinearF n c) +
              (nonlinearG n (by omega) u b b - nonlinearG n (by omega) u c c)) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub]
      congr 2
      abel
    rw [hlin, ← nonlinearF_sub, nonlinearG_diagonal_sub, rightInverseCLM_apply]
    simp only [add_assoc]
  have hnl :
      ‖nonlinearF n (b - c) + nonlinearG n (by omega) u (b - c) b +
          nonlinearG n (by omega) u c (b - c)‖ ≤
        W * boundInf n * ((n : ℝ) + 4 * boundLast n) := by
    calc
      ‖nonlinearF n (b - c) + nonlinearG n (by omega) u (b - c) b +
          nonlinearG n (by omega) u c (b - c)‖ ≤
          ‖nonlinearF n (b - c)‖ + ‖nonlinearG n (by omega) u (b - c) b‖ +
            ‖nonlinearG n (by omega) u c (b - c)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (n : ℝ) * ‖b - c‖ + 2 * ‖b - c‖ * ‖b ⟨n - 1, by omega⟩‖ +
            2 * ‖c‖ * ‖(b - c) ⟨n - 1, by omega⟩‖ := by
        refine add_le_add (add_le_add (norm_nonlinearF_le n (b - c))
          (norm_nonlinearG_last_le (by omega) u hu (b - c) b))
          (norm_nonlinearG_last_le (by omega) u hu c (b - c))
      _ ≤ (n : ℝ) * (W * boundInf n) + 2 * (W * boundInf n) * boundLast n +
            2 * boundInf n * (W * boundLast n) := by gcongr
      _ = W * boundInf n * ((n : ℝ) + 4 * boundLast n) := by ring
  have hinf_fac :
      nonlinearDelta3 n * 12 * (n : ℝ) ^ 2 * ((n : ℝ) + 4 * boundLast n) ≤ 1 / 2 := by
    unfold nonlinearDelta3 boundLast
    have hn_pos : (0 : ℝ) < n := by positivity
    have hnz : 250000 * (n : ℝ) ^ 3 * Real.log (n : ℝ) ≠ 0 := by positivity
    rw [show 1 / (250000 * (n : ℝ) ^ 3 * Real.log (n : ℝ)) * 12 * (n : ℝ) ^ 2 *
          ((n : ℝ) + 4 * (42 * (n : ℝ) * Real.log (n : ℝ))) =
        (12 * (1 + 168 * Real.log (n : ℝ))) / (250000 * Real.log (n : ℝ)) by field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hbd_fac :
      nonlinearDelta3 n * 285 * (n : ℝ) * Real.sqrt n * boundInf n *
          ((n : ℝ) + 4 * boundLast n) ≤ (1 / 2 : ℝ) * boundLast n := by
    unfold nonlinearDelta3 boundInf boundLast
    have hn_pos : (0 : ℝ) < n := by positivity
    have hnz : 250000 * (n : ℝ) ^ 3 * Real.log (n : ℝ) ≠ 0 := by positivity
    have hlhs :
        1 / (250000 * (n : ℝ) ^ 3 * Real.log (n : ℝ)) * 285 * (n : ℝ) * Real.sqrt n *
            (88 * (n : ℝ) * Real.sqrt n) * ((n : ℝ) + 4 * (42 * (n : ℝ) * Real.log (n : ℝ))) =
          (25080 * (1 + 168 * Real.log (n : ℝ))) / (250000 * Real.log (n : ℝ)) * (n : ℝ) := by
      field_simp
      rw [Real.sq_sqrt hn_pos.le]
      ring
    rw [hlhs]
    have hnum : (25080 * (1 + 168 * Real.log (n : ℝ))) / (250000 * Real.log (n : ℝ)) ≤
        21 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hlogsq : 1 ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hfin := mul_le_mul_of_nonneg_right hnum hn_pos.le
    linarith
  refine ⟨?_, ?_⟩
  · rw [hdiff_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
    calc
      nonlinearDelta3 n * ‖rightInverseVector u v _‖ ≤
          nonlinearDelta3 n * (12 * (n : ℝ) ^ 2 *
            (W * boundInf n * ((n : ℝ) + 4 * boundLast n))) := by
        gcongr
        exact (rightInverse_norm_le_twelve hn u v h _).trans
          (mul_le_mul_of_nonneg_left hnl (by positivity))
      _ = (nonlinearDelta3 n * 12 * (n : ℝ) ^ 2 * ((n : ℝ) + 4 * boundLast n)) *
            W * boundInf n := by ring
      _ ≤ (1 / 2 : ℝ) * W * boundInf n := by gcongr
  · rw [hdiff_eq, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
    calc
      nonlinearDelta3 n * ‖rightInverseVector u v _ ⟨n - 1, by omega⟩‖ ≤
          nonlinearDelta3 n * (285 * (n : ℝ) * Real.sqrt n *
            (W * boundInf n * ((n : ℝ) + 4 * boundLast n))) := by
        gcongr
        exact (norm_rightInverseVector_any_last_le hn u v h _).trans
          (mul_le_mul_of_nonneg_left hnl (by positivity))
      _ = W * (nonlinearDelta3 n * 285 * (n : ℝ) * Real.sqrt n * boundInf n *
            ((n : ℝ) + 4 * boundLast n)) := by ring
      _ ≤ W * ((1 / 2 : ℝ) * boundLast n) := by gcongr
      _ = (1 / 2 : ℝ) * W * boundLast n := by ring

theorem exists_nonlinear_solution_log3 {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    ∃ b : XVector n (H →L[ℂ] H),
      ‖b‖ ≤ boundInf n ∧
      ‖b ⟨n - 1, by omega⟩‖ ≤ boundLast n ∧
      commutatorMap n u v b =
        nonlinearSource n + (nonlinearDelta3 n : ℂ) •
          (nonlinearF n b + nonlinearG n (by omega) u b b) := by
  let Ψ : XVector n (H →L[ℂ] H) → XVector n (H →L[ℂ] H) :=
    nonlinearPsi hn u v h (nonlinearDelta3 n)
  let bseq : ℕ → XVector n (H →L[ℂ] H) := fun k => Ψ^[k] 0
  have hM_pos : 0 < boundInf n := boundInf_pos hn
  have hMn_pos : 0 < boundLast n := boundLast_pos hn
  have hinv : ∀ k : ℕ, ‖bseq k‖ ≤ boundInf n ∧ ‖bseq k ⟨n - 1, by omega⟩‖ ≤ boundLast n := by
    intro k
    induction k with
    | zero =>
        simp only [bseq, Function.iterate_zero, id_eq, Pi.zero_apply, norm_zero]
        exact ⟨hM_pos.le, hMn_pos.le⟩
    | succ k ih =>
        simpa [bseq, Function.iterate_succ_apply'] using
          twoScale_closure hn u v h (bseq k) ih.1 ih.2
  have hstepW : ∀ k : ℕ,
      max (‖bseq (k + 1) - bseq k‖ / boundInf n)
          (‖(bseq (k + 1) - bseq k) ⟨n - 1, by omega⟩‖ / boundLast n) ≤
        (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
        simp only [pow_zero, bseq, Function.iterate_zero, Function.iterate_one, id_eq, sub_zero]
        have h1 := hinv 1
        simp only [bseq, Function.iterate_one] at h1
        exact max_le ((div_le_one hM_pos).2 h1.1) ((div_le_one hMn_pos).2 h1.2)
    | succ k ih =>
        have hk := hinv k
        have hk1 := hinv (k + 1)
        have hcon := twoScale_contraction hn u v h (bseq (k + 1)) (bseq k)
          hk1.1 hk1.2 hk.1 hk.2
        have heq1 : bseq (k + 2) - bseq (k + 1) = Ψ (bseq (k + 1)) - Ψ (bseq k) := by
          simp only [bseq, Function.iterate_succ_apply']
        rw [heq1]
        refine max_le ?_ ?_
        · rw [div_le_iff₀ hM_pos]
          calc
            ‖Ψ (bseq (k + 1)) - Ψ (bseq k)‖ ≤
                (1 / 2 : ℝ) * max (‖bseq (k + 1) - bseq k‖ / boundInf n)
                  (‖(bseq (k + 1) - bseq k) ⟨n - 1, by omega⟩‖ / boundLast n) * boundInf n :=
              hcon.1
            _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * boundInf n := by gcongr
            _ = (1 / 2 : ℝ) ^ (k + 1) * boundInf n := by rw [pow_succ]; ring
        · rw [div_le_iff₀ hMn_pos]
          calc
            ‖(Ψ (bseq (k + 1)) - Ψ (bseq k)) ⟨n - 1, by omega⟩‖ ≤
                (1 / 2 : ℝ) * max (‖bseq (k + 1) - bseq k‖ / boundInf n)
                  (‖(bseq (k + 1) - bseq k) ⟨n - 1, by omega⟩‖ / boundLast n) * boundLast n :=
              hcon.2
            _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * boundLast n := by gcongr
            _ = (1 / 2 : ℝ) ^ (k + 1) * boundLast n := by rw [pow_succ]; ring
  have hcauchy : CauchySeq bseq := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) (boundInf n) (by norm_num) fun k => ?_
    rw [dist_eq_norm, norm_sub_rev]
    have hk := (div_le_iff₀ hM_pos).1 ((le_max_left _ _).trans (hstepW k))
    linarith
  obtain ⟨b, hb_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hb_inf : ‖b‖ ≤ boundInf n :=
    isClosed_le continuous_norm continuous_const |>.mem_of_tendsto hb_lim
      (Filter.Eventually.of_forall fun k => (hinv k).1)
  have hb_last : ‖b ⟨n - 1, by omega⟩‖ ≤ boundLast n := by
    have hpt : Filter.Tendsto (fun k => bseq k ⟨n - 1, by omega⟩) Filter.atTop
        (nhds (b ⟨n - 1, by omega⟩)) :=
      tendsto_pi_nhds.1 hb_lim _
    exact isClosed_le continuous_norm continuous_const |>.mem_of_tendsto hpt
      (Filter.Eventually.of_forall fun k => (hinv k).2)
  have hΨ_cont : Continuous Ψ := by
    unfold Ψ
    apply Continuous.add continuous_const
    refine Continuous.const_smul ?_ ((nonlinearDelta3 n : ℂ))
    refine (rightInverseCLM hn u v h).continuous.comp ?_
    apply Continuous.add
    · refine continuous_pi fun k => ?_
      dsimp [nonlinearF]
      split_ifs with hk
      · exact (continuous_apply (A := fun _ : Fin n => H →L[ℂ] H)
          ⟨(k : ℕ) + 2, hk⟩).const_smul (-((((k : ℕ) + 2 : ℕ) : ℂ)))
      · exact continuous_const
    · refine continuous_pi fun k => ?_
      dsimp [nonlinearG, commutator]
      exact (continuous_apply _).neg.mul
        ((continuous_const.mul (continuous_apply _)).sub ((continuous_apply _).mul continuous_const))
  have hb_shift : Filter.Tendsto (fun k => Ψ (bseq k)) Filter.atTop (nhds b) := by
    have hsucc : Filter.Tendsto (fun k => bseq (k + 1)) Filter.atTop (nhds b) :=
      hb_lim.comp (Filter.tendsto_add_atTop_nat 1)
    simpa [bseq, Function.iterate_succ_apply'] using hsucc
  have hb_fix : Ψ b = b :=
    tendsto_nhds_unique (hΨ_cont.continuousAt.tendsto.comp hb_lim) hb_shift
  refine ⟨b, hb_inf, hb_last, ?_⟩
  have hsol := congrArg (commutatorMap n u v) hb_fix
  rw [← hsol]
  dsimp [Ψ]
  rw [nonlinearPsi_eq_rightInverseCLM]
  exact commutatorMap_rightInverseVector hn u v h _

end TwoScaleLogThreeNonlinear

end Optim.Commutators
