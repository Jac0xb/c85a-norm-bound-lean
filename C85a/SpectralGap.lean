module

public import C85a.RightInverse
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-!
# Scalar inequalities for the weighted spectral gap

This file isolates the real-variable calculation behind Lemma 3.2.  Keeping
it separate from the operator-norm argument makes all boundary and constant
calculations explicit.
-/

namespace Optim.Commutators

noncomputable section

/-- The weight `wᵢ = 2 - i²/n²` used in the primed norm. -/
def spectralWeight (n i : ℕ) : ℝ := 2 - (i : ℝ) ^ 2 / (n : ℝ) ^ 2

theorem spectralWeight_pos {n i : ℕ} (hn : 3 ≤ n) (hi : i ≤ n + 1) :
    0 < spectralWeight n i := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hiR : (i : ℝ) ≤ n + 1 := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn0
  have hisq : (i : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) + 1 - i)]
  rw [spectralWeight, sub_pos, div_lt_iff₀ hn2]
  nlinarith [sq_nonneg ((n : ℝ) - 3)]

theorem spectralWeight_le_two (n i : ℕ) : spectralWeight n i ≤ 2 := by
  unfold spectralWeight
  have : 0 ≤ (i : ℝ) ^ 2 / (n : ℝ) ^ 2 := by positivity
  linarith

theorem one_le_spectralWeight {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) :
    1 ≤ spectralWeight n i := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn0
  have hiR : (i : ℝ) ≤ n := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hisq : (i : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
  rw [spectralWeight]
  have : (i : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ 1 := (div_le_one hn2).2 hisq
  linarith

/-- The exact second-difference calculation used in Lemma 3.2. -/
theorem spectralWeight_average {n i : ℕ} (hn : 0 < n) (hi : 0 < i) :
    (spectralWeight n i + spectralWeight n (i + 1) +
          spectralWeight n (i - 1) + spectralWeight n i) / 4 =
      spectralWeight n i - 1 / (2 * (n : ℝ) ^ 2) := by
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hi' : (i - 1 : ℕ) + 1 = i := Nat.sub_add_cancel hi
  unfold spectralWeight
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ i)]
  field_simp
  ring

/-- The numerical loss `1/(8n²)` is compatible with the exact decrement
`1/(2n²)` for every interior weight. -/
theorem spectralWeight_contraction_square {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) :
    spectralWeight n i - 1 / (2 * (n : ℝ) ^ 2) ≤
      (1 - 1 / (8 * (n : ℝ) ^ 2)) ^ 2 * spectralWeight n i := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn0
  have hw0 : 0 ≤ spectralWeight n i := (one_le_spectralWeight hn hi).trans' zero_le_one
  have hw2 : spectralWeight n i ≤ 2 := spectralWeight_le_two n i
  have hden : 0 < 4 * (n : ℝ) ^ 2 := by positivity
  have hquarter : spectralWeight n i / (4 * (n : ℝ) ^ 2) ≤
      1 / (2 * (n : ℝ) ^ 2) := by
    rw [show (1 : ℝ) / (2 * (n : ℝ) ^ 2) = 2 / (4 * (n : ℝ) ^ 2) by
      field_simp
      norm_num]
    exact (div_le_div_iff_of_pos_right hden).2 hw2
  have hexpand :
      (1 - 1 / (8 * (n : ℝ) ^ 2)) ^ 2 * spectralWeight n i =
        spectralWeight n i - spectralWeight n i / (4 * (n : ℝ) ^ 2) +
          spectralWeight n i / (64 * (n : ℝ) ^ 4) := by
    field_simp
    ring
  rw [hexpand]
  have hlast : 0 ≤ spectralWeight n i / (64 * (n : ℝ) ^ 4) := by positivity
  linarith

/-- The contraction factor from Tao's weighted norm argument. -/
def spectralRate (n : ℕ) : ℝ := 1 - 1 / (8 * (n : ℝ) ^ 2)

theorem spectralRate_pos {n : ℕ} (hn : 1 ≤ n) : 0 < spectralRate n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold spectralRate
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have : 1 / (8 * (n : ℝ) ^ 2) ≤ (1 : ℝ) / 8 := by
    gcongr
    nlinarith
  linarith

theorem spectralRate_le_one {n : ℕ} (hn : 1 ≤ n) : spectralRate n ≤ 1 := by
  unfold spectralRate
  have hn0 : (0 : ℝ) < n := by positivity
  have : 0 ≤ 1 / (8 * (n : ℝ) ^ 2) := by positivity
  linarith

theorem spectralRate_lt_one {n : ℕ} (hn : 1 ≤ n) : spectralRate n < 1 := by
  unfold spectralRate
  have hn0 : (0 : ℝ) < n := by positivity
  have : 0 < 1 / (8 * (n : ℝ) ^ 2) := by positivity
  linarith

theorem summable_spectralRate_pow {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun m : ℕ ↦ spectralRate n ^ m) :=
  summable_geometric_of_lt_one (spectralRate_pos hn).le (spectralRate_lt_one hn)

theorem tsum_spectralRate_pow {n : ℕ} (hn : 1 ≤ n) :
    ∑' m : ℕ, spectralRate n ^ m = 8 * (n : ℝ) ^ 2 := by
  rw [tsum_geometric_of_lt_one (spectralRate_pos hn).le (spectralRate_lt_one hn)]
  unfold spectralRate
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Tao's weighted supremum norm on `Yₙ`. -/
def weightedVectorNorm {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (n : ℕ) (x : YVector n A) : ℝ :=
  ‖fun k : Fin (n - 1) ↦
    ((Real.sqrt (spectralWeight n (k + 2)))⁻¹ : ℂ) • x k‖

theorem weightedVectorNorm_nonneg {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (n : ℕ) (x : YVector n A) : 0 ≤ weightedVectorNorm n x := norm_nonneg _

theorem weightedVectorNorm_le_norm {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    {n : ℕ} (hn : 1 ≤ n) (x : YVector n A) :
    weightedVectorNorm n x ≤ ‖x‖ := by
  rw [weightedVectorNorm, pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro k
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hk : (k : ℕ) + 2 ≤ n := by omega
  have hw : 1 ≤ spectralWeight n (k + 2) := one_le_spectralWeight hn hk
  have hsqrt : 1 ≤ Real.sqrt (spectralWeight n (k + 2)) := by
    have hw0 : 0 ≤ spectralWeight n (k + 2) := by linarith
    nlinarith [Real.sq_sqrt hw0, Real.sqrt_nonneg (spectralWeight n (k + 2))]
  have hinv : (Real.sqrt (spectralWeight n (k + 2)))⁻¹ ≤ 1 := by
    exact (inv_le_one₀ (by positivity)).2 hsqrt
  calc
    (Real.sqrt (spectralWeight n (↑k + 2)))⁻¹ * ‖x k‖ ≤ 1 * ‖x k‖ := by
      gcongr
    _ ≤ ‖x‖ := by simpa using norm_le_pi_norm x k

theorem norm_le_sqrtTwo_mul_weightedVectorNorm {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A]
    {n : ℕ} (hn : 1 ≤ n) (x : YVector n A) :
    ‖x‖ ≤ Real.sqrt 2 * weightedVectorNorm n x := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (weightedVectorNorm_nonneg n x))]
  intro k
  have hk : (k : ℕ) + 2 ≤ n := by omega
  have hwpos : 0 < spectralWeight n (k + 2) :=
    (one_le_spectralWeight hn hk).trans_lt' zero_lt_one
  have hwle : spectralWeight n (k + 2) ≤ 2 := spectralWeight_le_two _ _
  have hsqrtle : Real.sqrt (spectralWeight n (k + 2)) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt hwle
  have hcoord :
      ‖((Real.sqrt (spectralWeight n (k + 2)))⁻¹ : ℂ) • x k‖ ≤
        weightedVectorNorm n x := by
    exact norm_le_pi_norm
      (fun l : Fin (n - 1) ↦
        ((Real.sqrt (spectralWeight n (l + 2)))⁻¹ : ℂ) • x l) k
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hcoord
  have hsqrtpos : 0 < Real.sqrt (spectralWeight n (k + 2)) := Real.sqrt_pos.2 hwpos
  calc
    ‖x k‖ = Real.sqrt (spectralWeight n (k + 2)) *
        ((Real.sqrt (spectralWeight n (k + 2)))⁻¹ * ‖x k‖) := by
          field_simp
    _ ≤ Real.sqrt 2 * weightedVectorNorm n x := by
      exact mul_le_mul hsqrtle hcoord (by positivity) (Real.sqrt_nonneg _)

theorem norm_extended_sq_le_weight_mul_weightedVectorNorm_sq {A : Type*}
    [CStarAlgebra A]
    {n : ℕ} (hn : 3 ≤ n) (x : YVector n A) (r : ℕ)
    (hr₁ : 1 ≤ r) (hr₂ : r ≤ n + 1) :
    ‖extended n x r‖ ^ 2 ≤ spectralWeight n r * weightedVectorNorm n x ^ 2 := by
  by_cases hlo : r < 2
  · rw [extended_below n x r hlo, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    exact mul_nonneg (spectralWeight_pos hn hr₂).le (sq_nonneg _)
  by_cases hhi : n < r
  · rw [extended_above n x r hhi, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    exact mul_nonneg (spectralWeight_pos hn hr₂).le (sq_nonneg _)
  have hrlo : 2 ≤ r := by omega
  have hrhi : r ≤ n := by omega
  let k : Fin (n - 1) := ⟨r - 2, by omega⟩
  have hk : (k : ℕ) + 2 = r := by dsimp [k]; omega
  have hwpos : 0 < spectralWeight n r := spectralWeight_pos hn (by omega)
  have hcoord :
      ‖((Real.sqrt (spectralWeight n (k + 2)))⁻¹ : ℂ) • x k‖ ≤
        weightedVectorNorm n x := by
    exact norm_le_pi_norm
      (fun l : Fin (n - 1) ↦
        ((Real.sqrt (spectralWeight n (l + 2)))⁻¹ : ℂ) • x l) k
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), hk] at hcoord
  have hsqrtpos : 0 < Real.sqrt (spectralWeight n r) := Real.sqrt_pos.2 hwpos
  have hx : ‖x k‖ ≤ Real.sqrt (spectralWeight n r) * weightedVectorNorm n x := by
    calc
      ‖x k‖ = Real.sqrt (spectralWeight n r) *
          ((Real.sqrt (spectralWeight n r))⁻¹ * ‖x k‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hcoord hsqrtpos.le
  rw [extended_apply n x r hrlo hrhi]
  change ‖x k‖ ^ 2 ≤ _
  calc
    ‖x k‖ ^ 2 ≤
        (Real.sqrt (spectralWeight n r) * weightedVectorNorm n x) ^ 2 := by
      exact sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
        (weightedVectorNorm_nonneg n x)) |>.2 hx
    _ = spectralWeight n r * weightedVectorNorm n x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hwpos.le]

/-- The operator-valued input to the weighted spectral-gap argument.  For
operators on a Hilbert space this follows by identifying the four entries
with a `2 × 2` Cuntz block and bounding its operator norm by its Frobenius
norm. -/
def WalkLocalQuadraticBound {A : Type*} [CStarAlgebra A]
    (n : ℕ) (u v : A) : Prop :=
  ∀ (x : YVector n A) (k : Fin (n - 1)),
    ‖walkOperator n u v x k‖ ^ 2 ≤
      (‖extended n x (k + 2)‖ ^ 2 + ‖extended n x (k + 3)‖ ^ 2 +
          ‖extended n x (k + 1)‖ ^ 2 + ‖extended n x (k + 2)‖ ^ 2) / 4

/-- The local four-entry quadratic estimate implies contraction in Tao's
weighted supremum norm. -/
theorem weightedVectorNorm_walkOperator_le_of_local {A : Type*} [CStarAlgebra A]
    {n : ℕ} (hn : 3 ≤ n) (u v : A) (hlocal : WalkLocalQuadraticBound n u v)
    (x : YVector n A) :
    weightedVectorNorm n (walkOperator n u v x) ≤
      spectralRate n * weightedVectorNorm n x := by
  have hn1 : 1 ≤ n := by omega
  have hqpos : 0 < spectralRate n := spectralRate_pos hn1
  rw [weightedVectorNorm, pi_norm_le_iff_of_nonneg
    (mul_nonneg hqpos.le (weightedVectorNorm_nonneg n x))]
  intro k
  let i : ℕ := (k : ℕ) + 2
  have hi0 : 0 < i := by dsimp [i]; omega
  have hi : i ≤ n := by dsimp [i]; omega
  have him1 : 1 ≤ i - 1 := by dsimp [i]; omega
  have him1hi : i - 1 ≤ n + 1 := by omega
  have hip1 : 1 ≤ i + 1 := by omega
  have hip1hi : i + 1 ≤ n + 1 := by omega
  have hihi : i ≤ n + 1 := by omega
  have h₁ := norm_extended_sq_le_weight_mul_weightedVectorNorm_sq
    (A := A) hn x (i - 1) him1 him1hi
  have h₂ := norm_extended_sq_le_weight_mul_weightedVectorNorm_sq
    (A := A) hn x i (by omega) hihi
  have h₃ := norm_extended_sq_le_weight_mul_weightedVectorNorm_sq
    (A := A) hn x (i + 1) hip1 hip1hi
  have havg :
      (‖extended n x i‖ ^ 2 + ‖extended n x (i + 1)‖ ^ 2 +
          ‖extended n x (i - 1)‖ ^ 2 + ‖extended n x i‖ ^ 2) / 4 ≤
        (spectralWeight n i + spectralWeight n (i + 1) +
            spectralWeight n (i - 1) + spectralWeight n i) / 4 *
          weightedVectorNorm n x ^ 2 := by
    have hW : 0 ≤ weightedVectorNorm n x ^ 2 := sq_nonneg _
    nlinarith
  have hlocal' :
      ‖walkOperator n u v x k‖ ^ 2 ≤
        (spectralWeight n i + spectralWeight n (i + 1) +
            spectralWeight n (i - 1) + spectralWeight n i) / 4 *
          weightedVectorNorm n x ^ 2 := by
    calc
      ‖walkOperator n u v x k‖ ^ 2 ≤
          (‖extended n x (k + 2)‖ ^ 2 + ‖extended n x (k + 3)‖ ^ 2 +
              ‖extended n x (k + 1)‖ ^ 2 + ‖extended n x (k + 2)‖ ^ 2) / 4 :=
        hlocal x k
      _ = (‖extended n x i‖ ^ 2 + ‖extended n x (i + 1)‖ ^ 2 +
              ‖extended n x (i - 1)‖ ^ 2 + ‖extended n x i‖ ^ 2) / 4 := by
        congr 2 <;> dsimp [i] <;> congr <;> omega
      _ ≤ _ := havg
  have hcontract :
      ‖walkOperator n u v x k‖ ^ 2 ≤
        spectralRate n ^ 2 * spectralWeight n i * weightedVectorNorm n x ^ 2 := by
    rw [spectralWeight_average (by omega : 0 < n) hi0] at hlocal'
    calc
      ‖walkOperator n u v x k‖ ^ 2 ≤
          (spectralWeight n i - 1 / (2 * (n : ℝ) ^ 2)) *
            weightedVectorNorm n x ^ 2 := hlocal'
      _ ≤ (spectralRate n ^ 2 * spectralWeight n i) *
            weightedVectorNorm n x ^ 2 := by
        gcongr
        simpa [spectralRate] using spectralWeight_contraction_square hn1 hi
      _ = _ := by ring
  have hwpos : 0 < spectralWeight n i := spectralWeight_pos hn hihi
  have hsqrtpos : 0 < Real.sqrt (spectralWeight n i) := Real.sqrt_pos.2 hwpos
  have hscaled_sq :
      ((Real.sqrt (spectralWeight n i))⁻¹ * ‖walkOperator n u v x k‖) ^ 2 ≤
        (spectralRate n * weightedVectorNorm n x) ^ 2 := by
    calc
      ((Real.sqrt (spectralWeight n i))⁻¹ * ‖walkOperator n u v x k‖) ^ 2 =
          ‖walkOperator n u v x k‖ ^ 2 / spectralWeight n i := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hwpos.le]
        ring
      _ ≤ (spectralRate n ^ 2 * spectralWeight n i *
            weightedVectorNorm n x ^ 2) / spectralWeight n i := by
        exact div_le_div_of_nonneg_right hcontract hwpos.le
      _ = (spectralRate n * weightedVectorNorm n x) ^ 2 := by
        field_simp
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hleft :
      0 ≤ (Real.sqrt (spectralWeight n i))⁻¹ * ‖walkOperator n u v x k‖ := by
    positivity
  have hright : 0 ≤ spectralRate n * weightedVectorNorm n x :=
    mul_nonneg hqpos.le (weightedVectorNorm_nonneg n x)
  have : (Real.sqrt (spectralWeight n i))⁻¹ * ‖walkOperator n u v x k‖ ≤
      spectralRate n * weightedVectorNorm n x := by
    nlinarith
  simpa [i] using this

/-- Iteration of the weighted one-step contraction. -/
theorem weightedVectorNorm_iterate_walkOperator_le_of_local {A : Type*}
    [CStarAlgebra A] {n : ℕ} (hn : 3 ≤ n) (u v : A)
    (hlocal : WalkLocalQuadraticBound n u v) (m : ℕ) (x : YVector n A) :
    weightedVectorNorm n ((walkOperator n u v)^[m] x) ≤
      spectralRate n ^ m * weightedVectorNorm n x := by
  have hq : 0 ≤ spectralRate n := (spectralRate_pos (by omega : 1 ≤ n)).le
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply]
      calc
        weightedVectorNorm n ((walkOperator n u v)^[m] (walkOperator n u v x)) ≤
            spectralRate n ^ m * weightedVectorNorm n (walkOperator n u v x) :=
          ih (walkOperator n u v x)
        _ ≤ spectralRate n ^ m *
            (spectralRate n * weightedVectorNorm n x) := by
          exact mul_le_mul_of_nonneg_left
            (weightedVectorNorm_walkOperator_le_of_local hn u v hlocal x)
            (pow_nonneg hq m)
        _ = spectralRate n ^ (m + 1) * weightedVectorNorm n x := by
          rw [pow_succ]
          ring

/-- The weighted contraction transferred back to the ordinary supremum norm. -/
theorem norm_iterate_walkOperator_le_of_local {A : Type*} [CStarAlgebra A]
    {n : ℕ} (hn : 3 ≤ n) (u v : A) (hlocal : WalkLocalQuadraticBound n u v)
    (m : ℕ) (x : YVector n A) :
    ‖(walkOperator n u v)^[m] x‖ ≤
      Real.sqrt 2 * spectralRate n ^ m * ‖x‖ := by
  have hq : 0 ≤ spectralRate n := (spectralRate_pos (by omega : 1 ≤ n)).le
  calc
    ‖(walkOperator n u v)^[m] x‖ ≤
        Real.sqrt 2 * weightedVectorNorm n ((walkOperator n u v)^[m] x) :=
      norm_le_sqrtTwo_mul_weightedVectorNorm (by omega) _
    _ ≤ Real.sqrt 2 *
        (spectralRate n ^ m * weightedVectorNorm n x) := by
      exact mul_le_mul_of_nonneg_left
        (weightedVectorNorm_iterate_walkOperator_le_of_local hn u v hlocal m x)
        (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 2 * spectralRate n ^ m * ‖x‖ := by
      have hp : 0 ≤ Real.sqrt 2 * spectralRate n ^ m :=
        mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq m)
      simpa [mul_assoc] using
        mul_le_mul_of_nonneg_left (weightedVectorNorm_le_norm (by omega) x) hp
    _ = _ := by ring

end

end Optim.Commutators
