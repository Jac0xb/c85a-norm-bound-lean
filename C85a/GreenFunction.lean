module

public import C85a.OperatorBlocks
public import C85a.IncidenceBound
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Tactic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Green functions and the point-source right inverse

This file combines the diffusive killed-walk estimate with the weighted
spectral gap. Splitting the series at time `n²` gives an explicit `O(n)`
bound for a scalar point-source Green vector. The Neumann series is then
shown to solve `(I - E)G = I`, and composing with the elementary lift gives
Tao's exact right inverse.
-/

noncomputable section
namespace Optim.Commutators

lemma one_div_sqrt_succ_le_two_mul_sqrt_sub (k : ℕ) :
    1 / Real.sqrt (k + 1 : ℝ) ≤
      2 * (Real.sqrt (k + 1 : ℝ) - Real.sqrt (k : ℝ)) := by
  have ha : 0 < Real.sqrt (k + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hb : 0 ≤ Real.sqrt (k : ℝ) := Real.sqrt_nonneg _
  have hab : Real.sqrt (k : ℝ) ≤ Real.sqrt (k + 1 : ℝ) := by
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [div_le_iff₀ ha]
  have ha_sq : Real.sqrt (k + 1 : ℝ) ^ 2 = (k : ℝ) + 1 :=
    Real.sq_sqrt (by positivity)
  have hb_sq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) :=
    Real.sq_sqrt (by positivity)
  nlinarith [sq_nonneg (Real.sqrt (k + 1 : ℝ) - Real.sqrt (k : ℝ))]

lemma sum_one_div_sqrt_succ_le (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / Real.sqrt (k + 1 : ℝ) ≤ 2 * Real.sqrt N := by
  calc
    _ ≤ ∑ k ∈ Finset.range N,
        2 * (Real.sqrt (k + 1 : ℝ) - Real.sqrt (k : ℝ)) := by
      exact Finset.sum_le_sum fun k _ => one_div_sqrt_succ_le_two_mul_sqrt_sub k
    _ = 2 * Real.sqrt N := by
      rw [← Finset.mul_sum]
      congr 1
      convert Finset.sum_range_sub (fun k : ℕ => Real.sqrt (k : ℝ)) N using 1 <;>
        norm_num

lemma one_div_sqrt_nat_sq_add_one_le {n : ℕ} (hn : 1 ≤ n) :
    1 / Real.sqrt ((n : ℝ) ^ 2 + 1) ≤ 1 / (n : ℝ) := by
  apply one_div_le_one_div_of_le (by positivity)
  apply (Real.le_sqrt (by positivity) (by positivity)).2
  norm_num

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

lemma norm_iterated_walk_scalarPointSource_tail_le {n : ℕ} (hn : 3 ≤ n)
    (j r : ℕ) (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    ‖(walkOperator n u v)^[r + n ^ 2] (scalarPointSource n j)‖ ≤
      (Real.sqrt 2 / (n : ℝ)) * spectralRate n ^ r := by
  have hq : 0 ≤ spectralRate n := (spectralRate_pos (by omega : 1 ≤ n)).le
  have hdiff := norm_iterated_walk_scalarPointSource_vector_le
    n j (n ^ 2) u v h
  have hden : 1 / Real.sqrt ((n : ℝ) ^ 2 + 1) ≤ 1 / (n : ℝ) :=
    one_div_sqrt_nat_sq_add_one_le (by omega)
  have hdiff' : ‖(walkOperator n u v)^[n ^ 2] (scalarPointSource n j)‖ ≤
      1 / Real.sqrt ((n : ℝ) ^ 2 + 1) := by
    convert hdiff using 1 <;> norm_num
  rw [Function.iterate_add_apply]
  calc
    ‖(walkOperator n u v)^[r]
        ((walkOperator n u v)^[n ^ 2] (scalarPointSource n j))‖ ≤
        Real.sqrt 2 * spectralRate n ^ r *
          ‖(walkOperator n u v)^[n ^ 2] (scalarPointSource n j)‖ :=
      norm_iterate_walkOperator_le_of_local hn u v
        (walkLocalQuadraticBound_boundedOperator n u v h) r _
    _ ≤ Real.sqrt 2 * spectralRate n ^ r *
        (1 / Real.sqrt ((n : ℝ) ^ 2 + 1)) := by
      exact mul_le_mul_of_nonneg_left hdiff'
        (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq r))
    _ ≤ Real.sqrt 2 * spectralRate n ^ r * (1 / (n : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hden
        (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq r))
    _ = (Real.sqrt 2 / (n : ℝ)) * spectralRate n ^ r := by ring

theorem tsum_norm_iterated_walk_scalarPointSource_le {n : ℕ} (hn : 3 ≤ n)
    (j : ℕ) (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    ∑' m : ℕ, ‖(walkOperator n u v)^[m] (scalarPointSource n j)‖ ≤
      (2 + 8 * Real.sqrt 2) * n := by
  let f : ℕ → ℝ := fun m =>
    ‖(walkOperator n u v)^[m] (scalarPointSource n j)‖
  have hq : 0 ≤ spectralRate n := (spectralRate_pos (by omega : 1 ≤ n)).le
  have hgeom : Summable (fun m : ℕ =>
      (Real.sqrt 2 * ‖scalarPointSource (A := H →L[ℂ] H) n j‖) *
        spectralRate n ^ m) :=
    (summable_spectralRate_pow (by omega : 1 ≤ n)).mul_left _
  have hf : Summable f := by
    apply Summable.of_nonneg_of_le (fun m => norm_nonneg _)
      (fun m => ?_) hgeom
    calc
      ‖(walkOperator n u v)^[m] (scalarPointSource n j)‖ ≤
          Real.sqrt 2 * spectralRate n ^ m * ‖scalarPointSource n j‖ :=
        norm_iterate_walkOperator_le_of_local hn u v
          (walkLocalQuadraticBound_boundedOperator n u v h) m _
      _ = (Real.sqrt 2 * ‖scalarPointSource n j‖) * spectralRate n ^ m := by ring
  rw [← hf.sum_add_tsum_nat_add (n ^ 2)]
  have hinitial :
      ∑ m ∈ Finset.range (n ^ 2), f m ≤ 2 * (n : ℝ) := by
    calc
      ∑ m ∈ Finset.range (n ^ 2), f m ≤
          ∑ m ∈ Finset.range (n ^ 2), 1 / Real.sqrt (m + 1 : ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        exact norm_iterated_walk_scalarPointSource_vector_le n j m u v h
      _ ≤ 2 * Real.sqrt (n ^ 2 : ℕ) := sum_one_div_sqrt_succ_le (n ^ 2)
      _ = 2 * (n : ℝ) := by
        rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]
  have htailSummable : Summable (fun r : ℕ =>
      (Real.sqrt 2 / (n : ℝ)) * spectralRate n ^ r) :=
    (summable_spectralRate_pow (by omega : 1 ≤ n)).mul_left _
  have htail :
      ∑' r : ℕ, f (r + n ^ 2) ≤ 8 * Real.sqrt 2 * n := by
    calc
      ∑' r : ℕ, f (r + n ^ 2) ≤
          ∑' r : ℕ, (Real.sqrt 2 / (n : ℝ)) * spectralRate n ^ r := by
        exact Summable.tsum_le_tsum
          (fun r => norm_iterated_walk_scalarPointSource_tail_le hn j r u v h)
          ((summable_nat_add_iff (n ^ 2)).2 hf) htailSummable
      _ = (Real.sqrt 2 / (n : ℝ)) *
          ∑' r : ℕ, spectralRate n ^ r := by
        rw [← (summable_spectralRate_pow (by omega : 1 ≤ n)).tsum_mul_left]
      _ = 8 * Real.sqrt 2 * n := by
        rw [tsum_spectralRate_pow (by omega : 1 ≤ n)]
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp
  calc
    ∑ m ∈ Finset.range (n ^ 2), f m + ∑' r : ℕ, f (r + n ^ 2) ≤
        2 * n + 8 * Real.sqrt 2 * n := add_le_add hinitial htail
    _ = (2 + 8 * Real.sqrt 2) * n := by ring

def walkOperatorLinearMap {A : Type*} [CStarAlgebra A]
    (n : ℕ) (u v : A) : YVector n A →ₗ[ℂ] YVector n A where
  toFun := walkOperator n u v
  map_add' x y := by
    funext k
    simp [walkOperator, extended, mul_add, add_mul]
    split_ifs <;> module
  map_smul' c x := by
    funext k
    simp [walkOperator, extended, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    split_ifs <;> module

def walkOperatorCLM (n : ℕ) (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    YVector n (H →L[ℂ] H) →L[ℂ] YVector n (H →L[ℂ] H) :=
  (walkOperatorLinearMap n u v).mkContinuous 1 (by
    intro x
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    have hext (r : ℕ) : ‖extended n x r‖ ≤ ‖x‖ := by
      by_cases hr : 2 ≤ r ∧ r ≤ n
      · rw [extended_apply n x r hr.1 hr.2]
        exact norm_le_pi_norm x _
      · rw [extended]
        simp [hr]
    have hsq := walkLocalQuadraticBound_boundedOperator n u v h x k
    have hnon : 0 ≤ ‖walkOperator n u v x k‖ := norm_nonneg _
    have hxnon : 0 ≤ ‖x‖ := norm_nonneg _
    have h1 := hext (k + 1)
    have h2 := hext (k + 2)
    have h3 := hext (k + 3)
    have h1sq : ‖extended n x (k + 1)‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hxnon).2 h1
    have h2sq : ‖extended n x (k + 2)‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hxnon).2 h2
    have h3sq : ‖extended n x (k + 3)‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hxnon).2 h3
    change ‖walkOperator n u v x k‖ ≤ 1 * ‖x‖
    nlinarith)

@[simp]
theorem walkOperatorCLM_apply (n : ℕ) (u v : H →L[ℂ] H) (h : IsCuntzPair u v)
    (x : YVector n (H →L[ℂ] H)) :
    walkOperatorCLM n u v h x = walkOperator n u v x := rfl

theorem summable_norm_iterated_walkOperator {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v)
    (x : YVector n (H →L[ℂ] H)) :
    Summable (fun m : ℕ => ‖(walkOperator n u v)^[m] x‖) := by
  have hgeom : Summable (fun m : ℕ =>
      (Real.sqrt 2 * ‖x‖) * spectralRate n ^ m) :=
    (summable_spectralRate_pow (by omega : 1 ≤ n)).mul_left _
  exact Summable.of_nonneg_of_le (fun m => norm_nonneg _)
    (fun m => by
      calc
        ‖(walkOperator n u v)^[m] x‖ ≤
            Real.sqrt 2 * spectralRate n ^ m * ‖x‖ :=
          norm_iterate_walkOperator_le_of_local hn u v
            (walkLocalQuadraticBound_boundedOperator n u v h) m x
        _ = (Real.sqrt 2 * ‖x‖) * spectralRate n ^ m := by ring)
    hgeom

theorem summable_iterated_walkOperator {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v)
    (x : YVector n (H →L[ℂ] H)) :
    Summable (fun m : ℕ => (walkOperator n u v)^[m] x) :=
  (summable_norm_iterated_walkOperator hn u v h x).of_norm

/-- The Neumann-series inverse of `I - E`, evaluated at a vector. -/
def greenVector {n : ℕ} (u v : H →L[ℂ] H) (x : YVector n (H →L[ℂ] H)) :
    YVector n (H →L[ℂ] H) :=
  ∑' m : ℕ, (walkOperator n u v)^[m] x

theorem norm_greenVector_le {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v)
    (x : YVector n (H →L[ℂ] H)) :
    ‖greenVector u v x‖ ≤ 8 * Real.sqrt 2 * n ^ 2 * ‖x‖ := by
  have hqsum := summable_spectralRate_pow (by omega : 1 ≤ n)
  calc
    ‖greenVector u v x‖ ≤
        ∑' m : ℕ, ‖(walkOperator n u v)^[m] x‖ :=
      norm_tsum_le_tsum_norm (summable_norm_iterated_walkOperator hn u v h x)
    _ ≤ ∑' m : ℕ, Real.sqrt 2 * spectralRate n ^ m * ‖x‖ := by
      exact Summable.tsum_le_tsum
        (fun m => norm_iterate_walkOperator_le_of_local hn u v
          (walkLocalQuadraticBound_boundedOperator n u v h) m x)
        (summable_norm_iterated_walkOperator hn u v h x)
        ((hqsum.mul_left (Real.sqrt 2)).mul_right ‖x‖)
    _ = Real.sqrt 2 * (∑' m : ℕ, spectralRate n ^ m) * ‖x‖ := by
      rw [← hqsum.tsum_mul_left, ← (hqsum.mul_left (Real.sqrt 2)).tsum_mul_right]
    _ = 8 * Real.sqrt 2 * n ^ 2 * ‖x‖ := by
      rw [tsum_spectralRate_pow (by omega : 1 ≤ n)]
      ring

theorem iterate_walkOperator_add (n m : ℕ) (u v : H →L[ℂ] H)
    (x y : YVector n (H →L[ℂ] H)) :
    (walkOperator n u v)^[m] (x + y) =
      (walkOperator n u v)^[m] x + (walkOperator n u v)^[m] y := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih]
      exact (walkOperatorLinearMap n u v).map_add _ _

theorem iterate_walkOperator_smul (n m : ℕ) (u v : H →L[ℂ] H)
    (c : ℂ) (x : YVector n (H →L[ℂ] H)) :
    (walkOperator n u v)^[m] (c • x) = c • (walkOperator n u v)^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (walkOperatorLinearMap n u v).map_smul c _

def greenLinearMap {n : ℕ} (hn : 3 ≤ n) (u v : H →L[ℂ] H)
    (h : IsCuntzPair u v) :
    YVector n (H →L[ℂ] H) →ₗ[ℂ] YVector n (H →L[ℂ] H) where
  toFun := greenVector u v
  map_add' x y := by
    rw [greenVector, greenVector, greenVector,
      ← (summable_iterated_walkOperator hn u v h x).tsum_add
        (summable_iterated_walkOperator hn u v h y)]
    apply tsum_congr
    intro m
    exact iterate_walkOperator_add n m u v x y
  map_smul' c x := by
    change greenVector u v (c • x) = c • greenVector u v x
    rw [greenVector, greenVector,
      ← (summable_iterated_walkOperator hn u v h x).tsum_const_smul c]
    apply tsum_congr
    intro m
    exact iterate_walkOperator_smul n m u v c x

def greenCLM {n : ℕ} (hn : 3 ≤ n) (u v : H →L[ℂ] H)
    (h : IsCuntzPair u v) :
    YVector n (H →L[ℂ] H) →L[ℂ] YVector n (H →L[ℂ] H) :=
  (greenLinearMap hn u v h).mkContinuous (8 * Real.sqrt 2 * n ^ 2)
    (norm_greenVector_le hn u v h)

@[simp]
theorem greenCLM_apply {n : ℕ} (hn : 3 ≤ n) (u v : H →L[ℂ] H)
    (h : IsCuntzPair u v) (x : YVector n (H →L[ℂ] H)) :
    greenCLM hn u v h x = greenVector u v x := rfl

theorem greenVector_sub_walkOperator {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v)
    (x : YVector n (H →L[ℂ] H)) :
    greenVector u v x - walkOperator n u v (greenVector u v x) = x := by
  let f : ℕ → YVector n (H →L[ℂ] H) :=
    fun m => (walkOperator n u v)^[m] x
  have hf : Summable f := summable_iterated_walkOperator hn u v h x
  have htail : x + ∑' m : ℕ, f (m + 1) = ∑' m : ℕ, f m := by
    simpa [f] using hf.sum_add_tsum_nat_add 1
  have hwalk : walkOperator n u v (greenVector u v x) =
      ∑' m : ℕ, f (m + 1) := by
    rw [greenVector, ← walkOperatorCLM_apply n u v h]
    rw [(walkOperatorCLM n u v h).map_tsum hf]
    apply tsum_congr
    intro m
    rw [walkOperatorCLM_apply]
    exact (Function.iterate_succ_apply' (walkOperator n u v) m x).symm
  rw [hwalk]
  change (∑' m : ℕ, f m) - (∑' m : ℕ, f (m + 1)) = x
  rw [← htail]
  abel

theorem norm_greenVector_scalarPointSource_le {n : ℕ} (hn : 3 ≤ n)
    (j : ℕ) (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    ‖greenVector u v (scalarPointSource n j)‖ ≤
      (2 + 8 * Real.sqrt 2) * n := by
  calc
    ‖greenVector u v (scalarPointSource n j)‖ ≤
        ∑' m : ℕ, ‖(walkOperator n u v)^[m] (scalarPointSource n j)‖ := by
      exact norm_tsum_le_tsum_norm
        (summable_norm_iterated_walkOperator hn u v h (scalarPointSource n j))
    _ ≤ (2 + 8 * Real.sqrt 2) * n :=
      tsum_norm_iterated_walk_scalarPointSource_le hn j u v h

theorem norm_elementaryLift_le (n : ℕ) (u v : H →L[ℂ] H)
    (h : IsCuntzPair u v) (x : YVector n (H →L[ℂ] H)) :
    ‖elementaryLift n u v x‖ ≤ ‖x‖ := by
  have hu : ‖u‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    simp [h.norm_u_apply]
  have hv : ‖v‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    simp [h.norm_v_apply]
  have hustar : ‖star u‖ ≤ 1 := by simpa only [norm_star] using hu
  have hvstar : ‖star v‖ ≤ 1 := by simpa only [norm_star] using hv
  have hext (r : ℕ) : ‖extended n x r‖ ≤ ‖x‖ := by
    by_cases hr : 2 ≤ r ∧ r ≤ n
    · rw [extended_apply n x r hr.1 hr.2]
      exact norm_le_pi_norm x _
    · rw [extended]
      simp [hr]
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  rw [elementaryLift]
  calc
    ‖-(1 / 2 : ℂ) • (extended n x (↑i + 1) * star v) -
        (1 / 2 : ℂ) • (extended n x (↑i + 2) * star u)‖ ≤
        ‖-(1 / 2 : ℂ) • (extended n x (↑i + 1) * star v)‖ +
          ‖(1 / 2 : ℂ) • (extended n x (↑i + 2) * star u)‖ := by
      exact norm_sub_le
        (-(1 / 2 : ℂ) • (extended n x (↑i + 1) * star v))
        ((1 / 2 : ℂ) • (extended n x (↑i + 2) * star u))
    _ ≤ (1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖x‖ := by
      rw [norm_smul, norm_smul]
      norm_num [Complex.norm_real]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          ‖extended n x (↑i + 1) * star v‖ ≤
              ‖extended n x (↑i + 1)‖ * ‖star v‖ := norm_mul_le _ _
          _ ≤ ‖x‖ * 1 := mul_le_mul (hext (i + 1)) hvstar
            (norm_nonneg _) (norm_nonneg _)
          _ = ‖x‖ := mul_one _
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          ‖extended n x (↑i + 2) * star u‖ ≤
              ‖extended n x (↑i + 2)‖ * ‖star u‖ := norm_mul_le _ _
          _ ≤ ‖x‖ * 1 := mul_le_mul (hext (i + 2)) hustar
            (norm_nonneg _) (norm_nonneg _)
          _ = ‖x‖ := mul_one _
    _ = ‖x‖ := by ring

theorem extended_add_operator (n r : ℕ)
    (x y : YVector n (H →L[ℂ] H)) :
    extended n (x + y) r = extended n x r + extended n y r := by
  simp [extended]
  split_ifs <;> simp

theorem extended_smul_operator (n r : ℕ) (c : ℂ)
    (x : YVector n (H →L[ℂ] H)) :
    extended n (c • x) r = c • extended n x r := by
  simp [extended]

def elementaryLiftLinearMap (n : ℕ) (u v : H →L[ℂ] H) :
    YVector n (H →L[ℂ] H) →ₗ[ℂ] XVector n (H →L[ℂ] H) where
  toFun := elementaryLift n u v
  map_add' x y := by
    funext i
    simp only [elementaryLift, Pi.add_apply, extended_add_operator, add_mul]
    rw [smul_add, smul_add]
    abel
  map_smul' c x := by
    funext i
    simp only [elementaryLift, Pi.smul_apply, extended_smul_operator,
      Algebra.smul_mul_assoc, smul_smul, smul_sub, RingHom.id_apply]
    congr 1 <;> ring

def elementaryLiftCLM (n : ℕ) (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    YVector n (H →L[ℂ] H) →L[ℂ] XVector n (H →L[ℂ] H) :=
  (elementaryLiftLinearMap n u v).mkContinuous 1 (by
    intro x
    change ‖elementaryLift n u v x‖ ≤ 1 * ‖x‖
    simpa using norm_elementaryLift_le n u v h x)

@[simp]
theorem elementaryLiftCLM_apply (n : ℕ) (u v : H →L[ℂ] H) (h : IsCuntzPair u v)
    (x : YVector n (H →L[ℂ] H)) :
    elementaryLiftCLM n u v h x = elementaryLift n u v x := rfl

/-- Tao's right inverse, written as the elementary lift of the Neumann
series. -/
def rightInverseVector {n : ℕ} (u v : H →L[ℂ] H)
    (x : YVector n (H →L[ℂ] H)) : XVector n (H →L[ℂ] H) :=
  elementaryLift n u v (greenVector u v x)

def rightInverseCLM {n : ℕ} (hn : 3 ≤ n) (u v : H →L[ℂ] H)
    (h : IsCuntzPair u v) :
    YVector n (H →L[ℂ] H) →L[ℂ] XVector n (H →L[ℂ] H) :=
  (elementaryLiftCLM n u v h).comp (greenCLM hn u v h)

@[simp]
theorem rightInverseCLM_apply {n : ℕ} (hn : 3 ≤ n) (u v : H →L[ℂ] H)
    (h : IsCuntzPair u v) (x : YVector n (H →L[ℂ] H)) :
    rightInverseCLM hn u v h x = rightInverseVector u v x := rfl

theorem norm_rightInverseCLM_le {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    ‖rightInverseCLM hn u v h‖ ≤ 8 * Real.sqrt 2 * n ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [rightInverseCLM_apply, rightInverseVector]
  exact (norm_elementaryLift_le n u v h _).trans (norm_greenVector_le hn u v h x)

theorem commutatorMap_rightInverseVector {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v)
    (x : YVector n (H →L[ℂ] H)) :
    commutatorMap n u v (rightInverseVector u v x) = x := by
  rw [rightInverseVector, commutatorMap_elementaryLift n u v h]
  exact greenVector_sub_walkOperator hn u v h x

theorem norm_rightInverseVector_scalarPointSource_le {n : ℕ} (hn : 3 ≤ n)
    (j : ℕ) (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    ‖rightInverseVector u v (scalarPointSource n j)‖ ≤
      (2 + 8 * Real.sqrt 2) * n := by
  exact (norm_elementaryLift_le n u v h _).trans
    (norm_greenVector_scalarPointSource_le hn j u v h)


section LogThreeGreenBounds

lemma one_div_sqrt_q4_le_four_sub (k : ℕ) :
    1 / (Real.sqrt (k + 1 : ℝ) * q4 (k + 1 : ℝ)) ≤
      4 * (q4 (k + 1 : ℝ) - q4 (k : ℝ)) := by
  set a : ℝ := q4 (k + 1 : ℝ)
  set b : ℝ := q4 (k : ℝ)
  have ha_pos : 0 < a := q4_pos (by positivity)
  have hb_nonneg : 0 ≤ b := q4_nonneg _
  have hab : b ≤ a := q4_le_q4 (by linarith)
  have ha2 : a ^ 2 = Real.sqrt (k + 1 : ℝ) := q4_sq (by positivity)
  have ha4 : a ^ 4 = (k : ℝ) + 1 := q4_pow_four (by positivity)
  have hb4 : b ^ 4 = (k : ℝ) := q4_pow_four (by positivity)
  have hden_pos : 0 < Real.sqrt (k + 1 : ℝ) * a := mul_pos (Real.sqrt_pos.2 (by positivity)) ha_pos
  rw [← ha2, div_le_iff₀ (by positivity)]
  have h1 : a ^ 4 - b ^ 4 = 1 := by linarith
  have hfac : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
  have hab2 : b ^ 2 ≤ a ^ 2 := by nlinarith
  have hab3 : b ^ 3 ≤ a ^ 3 := by nlinarith
  have hsum : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 * a ^ 3 := by nlinarith
  calc
    (1 : ℝ) = a ^ 4 - b ^ 4 := h1.symm
    _ = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := hfac
    _ ≤ (a - b) * (4 * a ^ 3) := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hab)
    _ = 4 * (a - b) * (a ^ 2 * a) := by ring

lemma sum_one_div_sqrt_q4_le (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / (Real.sqrt (k + 1 : ℝ) * q4 (k + 1 : ℝ)) ≤ 4 * q4 (N : ℝ) := by
  calc
    ∑ k ∈ Finset.range N, 1 / (Real.sqrt (k + 1 : ℝ) * q4 (k + 1 : ℝ)) ≤
        ∑ k ∈ Finset.range N, 4 * (q4 (k + 1 : ℝ) - q4 (k : ℝ)) :=
      Finset.sum_le_sum fun k _ => one_div_sqrt_q4_le_four_sub k
    _ = 4 * q4 (N : ℝ) := by
      rw [← Finset.mul_sum]
      congr 1
      convert Finset.sum_range_sub (fun k : ℕ => q4 (k : ℝ)) N using 1 <;>
        simp [q4]

lemma one_div_q4_le_four_thirds_cube_sub (k : ℕ) :
    1 / q4 (k + 1 : ℝ) ≤ (4 / 3 : ℝ) * (q4 (k + 1 : ℝ) ^ 3 - q4 (k : ℝ) ^ 3) := by
  set a : ℝ := q4 (k + 1 : ℝ)
  set b : ℝ := q4 (k : ℝ)
  have ha_pos : 0 < a := q4_pos (by positivity)
  have hb_nonneg : 0 ≤ b := q4_nonneg _
  have ha4 : a ^ 4 = (k : ℝ) + 1 := q4_pow_four (by positivity)
  have hb4 : b ^ 4 = (k : ℝ) := q4_pow_four (by positivity)
  rw [div_le_iff₀ ha_pos]
  have h1 : a ^ 4 - b ^ 4 = 1 := by linarith
  have hpoly : 4 * a * (a ^ 3 - b ^ 3) - 3 * (a ^ 4 - b ^ 4) =
      (a - b) ^ 2 * (a ^ 2 + 2 * a * b + 3 * b ^ 2) := by ring
  have hnn : 0 ≤ (a - b) ^ 2 * (a ^ 2 + 2 * a * b + 3 * b ^ 2) := by positivity
  linarith

lemma sum_one_div_q4_le (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / q4 (k + 1 : ℝ) ≤ (4 / 3 : ℝ) * q4 (N : ℝ) ^ 3 := by
  calc
    ∑ k ∈ Finset.range N, 1 / q4 (k + 1 : ℝ) ≤
        ∑ k ∈ Finset.range N, (4 / 3 : ℝ) * (q4 (k + 1 : ℝ) ^ 3 - q4 (k : ℝ) ^ 3) :=
      Finset.sum_le_sum fun k _ => one_div_q4_le_four_thirds_cube_sub k
    _ = (4 / 3 : ℝ) * q4 (N : ℝ) ^ 3 := by
      rw [← Finset.mul_sum]
      congr 1
      convert Finset.sum_range_sub (fun k : ℕ => q4 (k : ℝ) ^ 3) N using 1 <;>
        simp [q4]

lemma sum_inv_succ_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.range N, (1 : ℝ) / (m + 1 : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  have hsplit : Finset.range N = insert 0 ((Finset.range (N - 1)).image (· + 1)) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hm
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · left; rfl
      · right; exact ⟨m - 1, by omega, by omega⟩
    · rintro (rfl | ⟨a, ha, rfl⟩) <;> omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image (fun a _ b _ h => Nat.succ.inj h)]
  norm_num
  have hlog : ∀ k ∈ Finset.range (N - 1),
      (1 : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) ≤ Real.log ((k + 1 : ℕ) + 1 : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
    intro k _
    have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hx_pos : (0 : ℝ) < (((k + 1 : ℕ) + 1 : ℝ) / (k + 1 : ℕ)) := by positivity
    have h1 := Real.one_sub_inv_le_log_of_pos hx_pos
    rw [Real.log_div (by positivity) hk_pos.ne'] at h1
    have hlhs : 1 - ((((k + 1 : ℕ) + 1 : ℝ) / (k + 1 : ℕ))⁻¹) =
        (1 : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) := by
      field_simp
      ring
    linarith
  have hsum : ∑ k ∈ Finset.range (N - 1), ((k : ℝ) + 1 + 1)⁻¹ ≤ Real.log (N : ℝ) := by
    calc
      ∑ k ∈ Finset.range (N - 1), ((k : ℝ) + 1 + 1)⁻¹ ≤
          ∑ k ∈ Finset.range (N - 1),
            (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        simpa [one_div, Nat.cast_add, Nat.cast_one, add_assoc,
          show (1 : ℝ) + 1 = 2 by norm_num] using hlog k hk
      _ = Real.log (N : ℝ) - Real.log 1 := by
        convert Finset.sum_range_sub (fun k : ℕ => Real.log ((k + 1 : ℕ) : ℝ)) (N - 1) using 1
        · simp [Nat.sub_add_cancel hN]
      _ = Real.log (N : ℝ) := by simp
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H]

theorem norm_greenVector_scalarPointSource_top_le {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    ‖greenVector u v (scalarPointSource n n)‖ ≤ 44 * Real.sqrt n := by
  let f : ℕ → ℝ := fun m => ‖(walkOperator n u v)^[m] (scalarPointSource n n)‖
  have hf : Summable f := summable_norm_iterated_walkOperator hn u v h _
  have htsum : ‖greenVector u v (scalarPointSource n n)‖ ≤ ∑' m : ℕ, f m :=
    norm_tsum_le_tsum_norm hf
  rw [← hf.sum_add_tsum_nat_add (n ^ 2)] at htsum
  have hinitial : ∑ m ∈ Finset.range (n ^ 2), f m ≤ 12 * Real.sqrt n := by
    calc
      ∑ m ∈ Finset.range (n ^ 2), f m ≤
          ∑ m ∈ Finset.range (n ^ 2),
            2 * Real.sqrt 2 / (Real.sqrt (m + 1 : ℝ) * q4 (m + 1 : ℝ)) := by
        refine Finset.sum_le_sum fun m _ => ?_
        exact norm_iterated_walk_scalarPointSource_top_q4_le n m u v h
      _ = 2 * Real.sqrt 2 *
            ∑ m ∈ Finset.range (n ^ 2), 1 / (Real.sqrt (m + 1 : ℝ) * q4 (m + 1 : ℝ)) := by
        simp_rw [div_eq_mul_inv, ← Finset.mul_sum, one_mul]
      _ ≤ 2 * Real.sqrt 2 * (4 * q4 ((n ^ 2 : ℕ) : ℝ)) := by
        gcongr
        exact sum_one_div_sqrt_q4_le (n ^ 2)
      _ = 8 * Real.sqrt 2 * Real.sqrt n := by
        have hq : q4 ((n ^ 2 : ℕ) : ℝ) = Real.sqrt n := by
          dsimp [q4]
          rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]
        rw [hq]; ring
      _ ≤ 12 * Real.sqrt n := by
        have hs2 : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
        gcongr
        linarith
  have htail_point : ∀ r : ℕ,
      f (r + n ^ 2) ≤ (4 / ((n : ℝ) * Real.sqrt n)) * spectralRate n ^ r := by
    intro r
    have hq4_le : Real.sqrt n ≤ q4 ((n ^ 2 : ℕ) + 1 : ℝ) := by
      have hsq : Real.sqrt n = q4 ((n ^ 2 : ℕ) : ℝ) := by
        dsimp [q4]; rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]
      rw [hsq]
      exact q4_le_q4 (by linarith)
    have hsqrt_le : (n : ℝ) ≤ Real.sqrt ((n ^ 2 : ℕ) + 1 : ℝ) := by
      refine (Real.le_sqrt (by positivity) (by positivity)).2 ?_
      rw [Nat.cast_pow]; linarith
    have hn2_le : ‖(walkOperator n u v)^[n ^ 2] (scalarPointSource n n)‖ ≤
        2 * Real.sqrt 2 / ((n : ℝ) * Real.sqrt n) := by
      refine (norm_iterated_walk_scalarPointSource_top_q4_le n (n ^ 2) u v h).trans ?_
      have hpos : 0 < (n : ℝ) * Real.sqrt n := by positivity
      have hdiv :
          2 * Real.sqrt 2 / (Real.sqrt ((n ^ 2 : ℕ) + 1 : ℝ) * q4 ((n ^ 2 : ℕ) + 1 : ℝ)) ≤
            2 * Real.sqrt 2 / ((n : ℝ) * Real.sqrt n) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)) hpos
          (mul_le_mul hsqrt_le hq4_le (Real.sqrt_nonneg _) (by positivity))
      simpa [Nat.cast_pow] using hdiv
    dsimp [f]
    rw [Function.iterate_add_apply]
    calc
      ‖(walkOperator n u v)^[r] ((walkOperator n u v)^[n ^ 2] (scalarPointSource n n))‖ ≤
          Real.sqrt 2 * spectralRate n ^ r *
            ‖(walkOperator n u v)^[n ^ 2] (scalarPointSource n n)‖ :=
        norm_iterate_walkOperator_le_of_local hn u v
          (walkLocalQuadraticBound_boundedOperator n u v h) r _
      _ ≤ Real.sqrt 2 * spectralRate n ^ r * (2 * Real.sqrt 2 / ((n : ℝ) * Real.sqrt n)) := by
        have hq : 0 ≤ spectralRate n := (spectralRate_pos (by omega : 1 ≤ n)).le
        gcongr
      _ = (4 / ((n : ℝ) * Real.sqrt n)) * spectralRate n ^ r := by
        have : Real.sqrt 2 * (2 * Real.sqrt 2) = 4 := by
          calc
            Real.sqrt 2 * (2 * Real.sqrt 2) = 2 * (Real.sqrt 2 * Real.sqrt 2) := by ring
            _ = 2 * 2 := by rw [Real.mul_self_sqrt (by norm_num)]
            _ = 4 := by norm_num
        calc
          Real.sqrt 2 * spectralRate n ^ r * (2 * Real.sqrt 2 / ((n : ℝ) * Real.sqrt n)) =
              (Real.sqrt 2 * (2 * Real.sqrt 2)) / ((n : ℝ) * Real.sqrt n) * spectralRate n ^ r := by
            ring
          _ = (4 / ((n : ℝ) * Real.sqrt n)) * spectralRate n ^ r := by rw [this]
  have htailSum : Summable (fun r : ℕ => (4 / ((n : ℝ) * Real.sqrt n)) * spectralRate n ^ r) :=
    (summable_spectralRate_pow (by omega : 1 ≤ n)).mul_left _
  have htail : ∑' r : ℕ, f (r + n ^ 2) ≤ 32 * Real.sqrt n := by
    calc
      ∑' r : ℕ, f (r + n ^ 2) ≤
          ∑' r : ℕ, (4 / ((n : ℝ) * Real.sqrt n)) * spectralRate n ^ r :=
        Summable.tsum_le_tsum htail_point ((summable_nat_add_iff (n ^ 2)).2 hf) htailSum
      _ = (4 / ((n : ℝ) * Real.sqrt n)) * ∑' r : ℕ, spectralRate n ^ r := by
        rw [← (summable_spectralRate_pow (by omega : 1 ≤ n)).tsum_mul_left]
      _ = 32 * Real.sqrt n := by
        rw [tsum_spectralRate_pow (by omega : 1 ≤ n)]
        have hn_pos : (0 : ℝ) < n := by positivity
        have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        field_simp
        nlinarith
  linarith

theorem norm_rightInverseVector_scalarPointSource_top_le {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    ‖rightInverseVector u v (scalarPointSource n n)‖ ≤ 44 * Real.sqrt n :=
  (norm_elementaryLift_le n u v h _).trans (norm_greenVector_scalarPointSource_top_le hn u v h)

theorem norm_greenVector_scalarPointSource_top_last_le {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    ‖extended n (greenVector u v (scalarPointSource n n)) n‖ ≤ 42 * Real.log n := by
  let klast : Fin (n - 1) := ⟨n - 2, by omega⟩
  have hlast_ext : ∀ y : YVector n (H →L[ℂ] H), extended n y n = y klast := by
    intro y
    exact extended_apply n y n (by omega) le_rfl
  let f : ℕ → ℝ := fun m => ‖extended n ((walkOperator n u v)^[m] (scalarPointSource n n)) n‖
  have hsum_all : Summable (fun m : ℕ => (walkOperator n u v)^[m] (scalarPointSource n n)) :=
    summable_iterated_walkOperator hn u v h _
  have hsum_k : Summable (fun m : ℕ => ((walkOperator n u v)^[m] (scalarPointSource n n)) klast) :=
    Pi.summable.1 hsum_all klast
  have hsum_norm : Summable f := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (summable_norm_iterated_walkOperator hn u v h (scalarPointSource n n))
    dsimp [f]; rw [hlast_ext]; exact norm_le_pi_norm _ _
  have htsum : ‖extended n (greenVector u v (scalarPointSource n n)) n‖ ≤ ∑' m : ℕ, f m := by
    rw [hlast_ext]
    unfold greenVector
    rw [Pi.tsum_apply hsum_all]
    have hsum_k_norm :
        Summable (fun m : ℕ => ‖((walkOperator n u v)^[m] (scalarPointSource n n)) klast‖) := by
      simpa [f, hlast_ext] using hsum_norm
    simpa [f, hlast_ext] using norm_tsum_le_tsum_norm hsum_k_norm
  rw [← hsum_norm.sum_add_tsum_nat_add (n ^ 4)] at htsum
  have hinitial : ∑ m ∈ Finset.range (n ^ 4), f m ≤ 2 + 8 * Real.log n := by
    calc
      ∑ m ∈ Finset.range (n ^ 4), f m ≤
          ∑ m ∈ Finset.range (n ^ 4), 2 / (m + 1 : ℝ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        exact norm_iterated_walk_scalarPointSource_top_last_le n m u v h
      _ = 2 * ∑ m ∈ Finset.range (n ^ 4), (1 : ℝ) / (m + 1 : ℝ) := by
        simp_rw [div_eq_mul_inv, ← Finset.mul_sum, one_mul]
      _ ≤ 2 * (1 + Real.log ((n ^ 4 : ℕ) : ℝ)) := by
        gcongr
        exact sum_inv_succ_le_one_add_log (n ^ 4) (Nat.one_le_pow 4 n (by omega))
      _ = 2 + 8 * Real.log n := by
        rw [Nat.cast_pow, Real.log_pow]
        ring
  have htail_pt : ∀ r : ℕ, f (r + n ^ 4) ≤ (4 / (n : ℝ) ^ 3) * spectralRate n ^ r := by
    intro r
    have hq4_le : (n : ℝ) ≤ q4 ((n ^ 4 : ℕ) + 1 : ℝ) := by
      have hsq : (n : ℝ) = q4 ((n ^ 4 : ℕ) : ℝ) := by
        dsimp [q4]
        rw [Nat.cast_pow, show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
      rw [hsq]
      exact q4_le_q4 (by linarith)
    have hsqrt_le : (n : ℝ) ^ 2 ≤ Real.sqrt ((n ^ 4 : ℕ) + 1 : ℝ) := by
      refine (Real.le_sqrt (by positivity) (by positivity)).2 ?_
      rw [Nat.cast_pow]; linarith
    have hn4_le : ‖(walkOperator n u v)^[n ^ 4] (scalarPointSource n n)‖ ≤
        2 * Real.sqrt 2 / (n : ℝ) ^ 3 := by
      refine (norm_iterated_walk_scalarPointSource_top_q4_le n (n ^ 4) u v h).trans ?_
      have hpos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
      have hmul : (n : ℝ) ^ 3 ≤ Real.sqrt ((n ^ 4 : ℕ) + 1 : ℝ) * q4 ((n ^ 4 : ℕ) + 1 : ℝ) := by
        calc
          (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * (n : ℝ) := by ring
          _ ≤ Real.sqrt ((n ^ 4 : ℕ) + 1 : ℝ) * q4 ((n ^ 4 : ℕ) + 1 : ℝ) :=
            mul_le_mul hsqrt_le hq4_le (by positivity) (by positivity)
      have hdiv :
          2 * Real.sqrt 2 / (Real.sqrt ((n ^ 4 : ℕ) + 1 : ℝ) * q4 ((n ^ 4 : ℕ) + 1 : ℝ)) ≤
            2 * Real.sqrt 2 / (n : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)) hpos hmul
      simpa [Nat.cast_pow] using hdiv
    dsimp [f]
    rw [hlast_ext]
    refine (norm_le_pi_norm _ _).trans ?_
    rw [Function.iterate_add_apply]
    calc
      ‖(walkOperator n u v)^[r] ((walkOperator n u v)^[n ^ 4] (scalarPointSource n n))‖ ≤
          Real.sqrt 2 * spectralRate n ^ r *
            ‖(walkOperator n u v)^[n ^ 4] (scalarPointSource n n)‖ :=
        norm_iterate_walkOperator_le_of_local hn u v
          (walkLocalQuadraticBound_boundedOperator n u v h) r _
      _ ≤ Real.sqrt 2 * spectralRate n ^ r * (2 * Real.sqrt 2 / (n : ℝ) ^ 3) := by
        have hq : 0 ≤ spectralRate n := (spectralRate_pos (by omega : 1 ≤ n)).le
        gcongr
      _ = (4 / (n : ℝ) ^ 3) * spectralRate n ^ r := by
        have : Real.sqrt 2 * (2 * Real.sqrt 2) = 4 := by
          calc
            Real.sqrt 2 * (2 * Real.sqrt 2) = 2 * (Real.sqrt 2 * Real.sqrt 2) := by ring
            _ = 2 * 2 := by rw [Real.mul_self_sqrt (by norm_num)]
            _ = 4 := by norm_num
        calc
          Real.sqrt 2 * spectralRate n ^ r * (2 * Real.sqrt 2 / (n : ℝ) ^ 3) =
              (Real.sqrt 2 * (2 * Real.sqrt 2)) / (n : ℝ) ^ 3 * spectralRate n ^ r := by ring
          _ = (4 / (n : ℝ) ^ 3) * spectralRate n ^ r := by rw [this]
  have htailSum : Summable (fun r : ℕ => (4 / (n : ℝ) ^ 3) * spectralRate n ^ r) :=
    (summable_spectralRate_pow (by omega : 1 ≤ n)).mul_left _
  have htail : ∑' r : ℕ, f (r + n ^ 4) ≤ 32 / (n : ℝ) := by
    calc
      ∑' r : ℕ, f (r + n ^ 4) ≤
          ∑' r : ℕ, (4 / (n : ℝ) ^ 3) * spectralRate n ^ r :=
        Summable.tsum_le_tsum htail_pt ((summable_nat_add_iff (n ^ 4)).2 hsum_norm) htailSum
      _ = (4 / (n : ℝ) ^ 3) * ∑' r : ℕ, spectralRate n ^ r := by
        rw [← (summable_spectralRate_pow (by omega : 1 ≤ n)).tsum_mul_left]
      _ = 32 / (n : ℝ) := by
        rw [tsum_spectralRate_pow (by omega : 1 ≤ n)]
        have hn_pos : (0 : ℝ) < n := by positivity
        field_simp
        ring
  have h32 : 32 / (n : ℝ) ≤ 11 := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp : Real.exp 1 ≤ (n : ℝ) :=
      (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hn3
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  linarith

theorem norm_rightInverseVector_scalarPointSource_top_last_le {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) :
    ‖rightInverseVector u v (scalarPointSource n n) ⟨n - 1, by omega⟩‖ ≤ 21 * Real.log n := by
  have hv : ‖star v‖ ≤ 1 := by
    rw [norm_star]
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    simp [h.norm_v_apply]
  have hidx1 : (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n := by dsimp; omega
  have hidx2 : (⟨n - 1, by omega⟩ : Fin n).1 + 2 = n + 1 := by dsimp; omega
  have hext2 : extended n (greenVector u v (scalarPointSource n n)) (n + 1) = 0 := by
    rw [extended]
    have : ¬ (2 ≤ n + 1 ∧ n + 1 ≤ n) := by omega
    simp [this]
  rw [rightInverseVector, elementaryLift, hidx1, hidx2, hext2]
  simp only [zero_mul, smul_zero, sub_zero, norm_neg, norm_smul]
  norm_num [Complex.norm_real]
  calc
    (1 / 2 : ℝ) * ‖extended n (greenVector u v (scalarPointSource n n)) n * star v‖ ≤
        (1 / 2 : ℝ) * (‖extended n (greenVector u v (scalarPointSource n n)) n‖ * ‖star v‖) := by
      gcongr; exact norm_mul_le _ _
    _ ≤ (1 / 2 : ℝ) * (42 * Real.log n * 1) := by
      gcongr
      exact norm_greenVector_scalarPointSource_top_last_le hn u v h
    _ = 21 * Real.log n := by ring

theorem norm_greenVector_any_last_le {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) (x : YVector n (H →L[ℂ] H)) :
    ‖extended n (greenVector u v x) n‖ ≤ 570 * (n : ℝ) * Real.sqrt n * ‖x‖ := by
  let klast : Fin (n - 1) := ⟨n - 2, by omega⟩
  have hlast_ext : ∀ y : YVector n (H →L[ℂ] H), extended n y n = y klast := by
    intro y
    exact extended_apply n y n (by omega) le_rfl
  let f : ℕ → ℝ := fun m => ‖extended n ((walkOperator n u v)^[m] x) n‖
  have hsum_all : Summable (fun m : ℕ => (walkOperator n u v)^[m] x) :=
    summable_iterated_walkOperator hn u v h x
  have hsum_k : Summable (fun m : ℕ => ((walkOperator n u v)^[m] x) klast) :=
    Pi.summable.1 hsum_all klast
  have hsum_norm : Summable f := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (summable_norm_iterated_walkOperator hn u v h x)
    dsimp [f]; rw [hlast_ext]; exact norm_le_pi_norm _ _
  have htsum : ‖extended n (greenVector u v x) n‖ ≤ ∑' m : ℕ, f m := by
    rw [hlast_ext]
    unfold greenVector
    rw [Pi.tsum_apply hsum_all]
    have hsum_k_norm : Summable (fun m : ℕ => ‖((walkOperator n u v)^[m] x) klast‖) := by
      simpa [f, hlast_ext] using hsum_norm
    simpa [f, hlast_ext] using norm_tsum_le_tsum_norm hsum_k_norm
  rw [← hsum_norm.sum_add_tsum_nat_add (n ^ 2)] at htsum
  have hinitial : ∑ m ∈ Finset.range (n ^ 2), f m ≤ 60 * (n : ℝ) * Real.sqrt n * ‖x‖ := by
    calc
      ∑ m ∈ Finset.range (n ^ 2), f m ≤
          ∑ m ∈ Finset.range (n ^ 2), (45 / q4 (m + 1 : ℝ)) * ‖x‖ := by
        refine Finset.sum_le_sum fun m _ => ?_
        exact norm_iterated_walk_any_last_le n m u v h x
      _ = ∑ m ∈ Finset.range (n ^ 2), 45 * ‖x‖ * (1 / q4 (m + 1 : ℝ)) := by
        refine Finset.sum_congr rfl fun m _ => by ring
      _ = 45 * ‖x‖ * ∑ m ∈ Finset.range (n ^ 2), 1 / q4 (m + 1 : ℝ) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ 45 * ‖x‖ * ((4 / 3 : ℝ) * q4 ((n ^ 2 : ℕ) : ℝ) ^ 3) := by
        gcongr
        exact sum_one_div_q4_le (n ^ 2)
      _ = 60 * (n : ℝ) * Real.sqrt n * ‖x‖ := by
        have hq : q4 ((n ^ 2 : ℕ) : ℝ) = Real.sqrt n := by
          dsimp [q4]; rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]
        rw [hq]
        have hsq : Real.sqrt n ^ 3 = (n : ℝ) * Real.sqrt n := by
          calc
            Real.sqrt n ^ 3 = Real.sqrt n ^ 2 * Real.sqrt n := by ring
            _ = (n : ℝ) * Real.sqrt n := by rw [Real.sq_sqrt (by positivity)]
        rw [hsq]; ring
  have htail_pt : ∀ r : ℕ,
      f (r + n ^ 2) ≤ ((45 * Real.sqrt 2 / Real.sqrt n) * ‖x‖) * spectralRate n ^ r := by
    intro r
    have hq4_le : Real.sqrt n ≤ q4 ((n ^ 2 : ℕ) + 1 : ℝ) := by
      have hsq : Real.sqrt n = q4 ((n ^ 2 : ℕ) : ℝ) := by
        dsimp [q4]; rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]
      rw [hsq]
      exact q4_le_q4 (by linarith)
    dsimp [f]
    rw [add_comm r (n ^ 2), Function.iterate_add_apply]
    calc
      ‖extended n ((walkOperator n u v)^[n ^ 2] ((walkOperator n u v)^[r] x)) n‖ ≤
          (45 / q4 ((n ^ 2 : ℕ) + 1 : ℝ)) * ‖(walkOperator n u v)^[r] x‖ := by
        have hstep := norm_iterated_walk_any_last_le n (n ^ 2) u v h ((walkOperator n u v)^[r] x)
        simpa [Nat.cast_pow] using hstep
      _ ≤ (45 / Real.sqrt n) * (Real.sqrt 2 * spectralRate n ^ r * ‖x‖) := by
        have hwalk := norm_iterate_walkOperator_le_of_local hn u v
          (walkLocalQuadraticBound_boundedOperator n u v h) r x
        have hdiv : 45 / q4 ((n ^ 2 : ℕ) + 1 : ℝ) ≤ 45 / Real.sqrt n :=
          div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (by positivity)) hq4_le
        exact mul_le_mul hdiv hwalk (norm_nonneg _) (by positivity)
      _ = ((45 * Real.sqrt 2 / Real.sqrt n) * ‖x‖) * spectralRate n ^ r := by ring
  have htailSum : Summable (fun r : ℕ => ((45 * Real.sqrt 2 / Real.sqrt n) * ‖x‖) * spectralRate n ^ r) :=
    (summable_spectralRate_pow (by omega : 1 ≤ n)).mul_left _
  have htail : ∑' r : ℕ, f (r + n ^ 2) ≤ 510 * (n : ℝ) * Real.sqrt n * ‖x‖ := by
    calc
      ∑' r : ℕ, f (r + n ^ 2) ≤
          ∑' r : ℕ, ((45 * Real.sqrt 2 / Real.sqrt n) * ‖x‖) * spectralRate n ^ r :=
        Summable.tsum_le_tsum htail_pt ((summable_nat_add_iff (n ^ 2)).2 hsum_norm) htailSum
      _ = ((45 * Real.sqrt 2 / Real.sqrt n) * ‖x‖) * ∑' r : ℕ, spectralRate n ^ r := by
        rw [← (summable_spectralRate_pow (by omega : 1 ≤ n)).tsum_mul_left]
      _ = 360 * Real.sqrt 2 * (n : ℝ) * Real.sqrt n * ‖x‖ := by
        rw [tsum_spectralRate_pow (by omega : 1 ≤ n)]
        have hn_pos : (0 : ℝ) < n := by positivity
        have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
        have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        calc
          ((45 * Real.sqrt 2 / Real.sqrt n) * ‖x‖) * (8 * (n : ℝ) ^ 2)
              = 360 * Real.sqrt 2 * ‖x‖ * ((n : ℝ) * (n : ℝ) / Real.sqrt n) := by ring
          _ = 360 * Real.sqrt 2 * ‖x‖ * ((Real.sqrt n * Real.sqrt n) * (n : ℝ) / Real.sqrt n) := by
            rw [hsq]
          _ = 360 * Real.sqrt 2 * (n : ℝ) * Real.sqrt n * ‖x‖ := by
            field_simp [hsqrt_pos.ne']
      _ ≤ 510 * (n : ℝ) * Real.sqrt n * ‖x‖ := by
        have h360 : 360 * Real.sqrt 2 ≤ 510 := by
          refine (sq_le_sq₀ (by positivity) (by norm_num)).mp ?_
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        gcongr
  linarith

theorem norm_rightInverseVector_any_last_le {n : ℕ} (hn : 3 ≤ n)
    (u v : H →L[ℂ] H) (h : IsCuntzPair u v) (x : YVector n (H →L[ℂ] H)) :
    ‖rightInverseVector u v x ⟨n - 1, by omega⟩‖ ≤ 285 * (n : ℝ) * Real.sqrt n * ‖x‖ := by
  have hv : ‖star v‖ ≤ 1 := by
    rw [norm_star]
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    simp [h.norm_v_apply]
  have hidx1 : (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n := by dsimp; omega
  have hidx2 : (⟨n - 1, by omega⟩ : Fin n).1 + 2 = n + 1 := by dsimp; omega
  have hext2 : extended n (greenVector u v x) (n + 1) = 0 := by
    rw [extended]
    have : ¬ (2 ≤ n + 1 ∧ n + 1 ≤ n) := by omega
    simp [this]
  rw [rightInverseVector, elementaryLift, hidx1, hidx2, hext2]
  simp only [zero_mul, smul_zero, sub_zero, norm_neg, norm_smul]
  norm_num [Complex.norm_real]
  calc
    (1 / 2 : ℝ) * ‖extended n (greenVector u v x) n * star v‖ ≤
        (1 / 2 : ℝ) * (‖extended n (greenVector u v x) n‖ * ‖star v‖) := by
      gcongr; exact norm_mul_le _ _
    _ ≤ (1 / 2 : ℝ) * (570 * (n : ℝ) * Real.sqrt n * ‖x‖ * 1) := by
      gcongr
      exact norm_greenVector_any_last_le hn u v h x
    _ = 285 * (n : ℝ) * Real.sqrt n * ‖x‖ := by ring

end LogThreeGreenBounds

end Optim.Commutators
