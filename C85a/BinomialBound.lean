module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic

@[expose] public section

/-!
# Uniform central-binomial bounds

The diffusive estimate needs a uniform version of
`max_q (m.choose q) = O(2^m / sqrt (m+1))`.  We prove the convenient squared
inequality directly over `Nat`, avoiding any appeal to asymptotic notation.
-/

namespace Optim.Commutators

/-- The squared central binomial coefficient has the sharp elementary bound
`(2n+1) C(2n,n)^2 ≤ 16^n`. -/
theorem centralBinom_sq_bound (n : ℕ) :
    (2 * n + 1) * Nat.centralBinom n ^ 2 ≤ 16 ^ n := by
  induction n with
  | zero => norm_num [Nat.centralBinom]
  | succ n ih =>
      have hrec := Nat.succ_mul_centralBinom_succ n
      have hrec_sq := congrArg (fun x : ℕ ↦ x ^ 2) hrec
      simp only [mul_pow] at hrec_sq
      have hfactor : 4 * (2 * n + 3) * (2 * n + 1) ≤ 16 * (n + 1) ^ 2 := by
        nlinarith
      have hmul :
          (n + 1) ^ 2 * ((2 * (n + 1) + 1) * Nat.centralBinom (n + 1) ^ 2) ≤
            (n + 1) ^ 2 * 16 ^ (n + 1) := by
        calc
          (n + 1) ^ 2 * ((2 * (n + 1) + 1) * Nat.centralBinom (n + 1) ^ 2) =
              (2 * n + 3) * ((n + 1) ^ 2 * Nat.centralBinom (n + 1) ^ 2) := by
                ring
          _ = (2 * n + 3) *
              ((2 * (2 * n + 1) * Nat.centralBinom n) ^ 2) := by
                  rw [show (n + 1) ^ 2 * Nat.centralBinom (n + 1) ^ 2 =
                    (2 * (2 * n + 1) * Nat.centralBinom n) ^ 2 by
                      calc
                        _ = 2 ^ 2 * (2 * n + 1) ^ 2 * Nat.centralBinom n ^ 2 := hrec_sq
                        _ = 4 * ((2 * n + 1) ^ 2 * Nat.centralBinom n ^ 2) := by ring
                        _ = _ := by ring]
          _ = 4 * (2 * n + 3) * (2 * n + 1) *
                ((2 * n + 1) * Nat.centralBinom n ^ 2) := by ring
          _ ≤ 4 * (2 * n + 3) * (2 * n + 1) * 16 ^ n := by
                exact Nat.mul_le_mul_left _ ih
          _ ≤ (16 * (n + 1) ^ 2) * 16 ^ n := by
                exact Nat.mul_le_mul_right _ hfactor
          _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Every coefficient in an even binomial row satisfies the same squared
bound as its central coefficient. -/
theorem choose_even_sq_bound (n q : ℕ) :
    (2 * n + 1) * Nat.choose (2 * n) q ^ 2 ≤ 4 ^ (2 * n) := by
  calc
    (2 * n + 1) * Nat.choose (2 * n) q ^ 2 ≤
        (2 * n + 1) * Nat.centralBinom n ^ 2 := by
      gcongr
      exact Nat.choose_le_centralBinom q n
    _ ≤ 16 ^ n := centralBinom_sq_bound n
    _ = 4 ^ (2 * n) := by
      calc
        16 ^ n = (4 ^ 2) ^ n := by norm_num
        _ = 4 ^ (2 * n) := (pow_mul 4 2 n).symm

/-- The middle coefficient in an odd row, expressed without division. -/
theorem odd_middle_mul (n : ℕ) :
    (n + 1) * Nat.choose (2 * n + 1) n =
      (2 * n + 1) * Nat.centralBinom n := by
  calc
    (n + 1) * Nat.choose (2 * n + 1) n =
        Nat.choose (2 * n + 1) n * (2 * n + 1 - n) := by
          rw [show 2 * n + 1 - n = n + 1 by omega, mul_comm]
    _ = Nat.choose (2 * n) n * (2 * n + 1) := by
          rw [Nat.choose_mul_succ_eq]
    _ = (2 * n + 1) * Nat.centralBinom n := by
          simp [Nat.centralBinom, mul_comm]

/-- Every coefficient in an odd binomial row obeys the squared diffusive
bound. -/
theorem choose_odd_sq_bound (n q : ℕ) :
    (2 * n + 2) * Nat.choose (2 * n + 1) q ^ 2 ≤ 4 ^ (2 * n + 1) := by
  have hmiddle := Nat.choose_le_middle q (2 * n + 1)
  have hfloor : (2 * n + 1) / 2 = n := by omega
  rw [hfloor] at hmiddle
  have hrec_sq := congrArg (fun x : ℕ ↦ x ^ 2) (odd_middle_mul n)
  simp only [mul_pow] at hrec_sq
  have hcentral := centralBinom_sq_bound n
  have hmul :
      (n + 1) ^ 2 * ((2 * n + 2) * Nat.choose (2 * n + 1) q ^ 2) ≤
        (n + 1) ^ 2 * 4 ^ (2 * n + 1) := by
    calc
      (n + 1) ^ 2 * ((2 * n + 2) * Nat.choose (2 * n + 1) q ^ 2) ≤
          (n + 1) ^ 2 * ((2 * n + 2) * Nat.choose (2 * n + 1) n ^ 2) := by
            gcongr
      _ = 2 * (n + 1) * (2 * n + 1) *
            ((2 * n + 1) * Nat.centralBinom n ^ 2) := by
              calc
                (n + 1) ^ 2 * ((2 * n + 2) * Nat.choose (2 * n + 1) n ^ 2) =
                    (2 * n + 2) *
                      ((n + 1) ^ 2 * Nat.choose (2 * n + 1) n ^ 2) := by ring
                _ = (2 * n + 2) *
                    (((2 * n + 1) * Nat.centralBinom n) ^ 2) := by
                      rw [show (n + 1) ^ 2 * Nat.choose (2 * n + 1) n ^ 2 =
                        ((2 * n + 1) * Nat.centralBinom n) ^ 2 by
                          calc
                            _ = (2 * n + 1) ^ 2 * Nat.centralBinom n ^ 2 := hrec_sq
                            _ = _ := by ring]
                _ = _ := by ring
      _ ≤ 2 * (n + 1) * (2 * n + 1) * 16 ^ n := by
            exact Nat.mul_le_mul_left _ hcentral
      _ ≤ 4 * (n + 1) ^ 2 * 16 ^ n := by
            have hfactor : 2 * (n + 1) * (2 * n + 1) ≤ 4 * (n + 1) ^ 2 := by
              nlinarith
            exact Nat.mul_le_mul_right _ hfactor
      _ = (n + 1) ^ 2 * 4 ^ (2 * n + 1) := by
            have hp : 16 ^ n = 4 ^ (2 * n) := by
              calc
                16 ^ n = (4 ^ 2) ^ n := by norm_num
                _ = 4 ^ (2 * n) := (pow_mul 4 2 n).symm
            rw [hp, pow_succ]
            ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Uniform squared central-binomial estimate, in the exact form needed for
the incidence-matrix norm. -/
theorem choose_sq_diffusive_bound (m q : ℕ) :
    (m + 1) * Nat.choose m q ^ 2 ≤ 4 ^ m := by
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · simpa [Nat.two_mul] using choose_even_sq_bound n q
  · simpa [Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      choose_odd_sq_bound n q

/-- Product form of the bound, matching the norm of a constant rectangular
block. -/
theorem choose_product_diffusive_bound (m p q : ℕ) :
    (m + 1) * (Nat.choose m p * Nat.choose m q) ≤ 4 ^ m := by
  have hp := Nat.choose_le_middle p m
  have hq := Nat.choose_le_middle q m
  calc
    (m + 1) * (Nat.choose m p * Nat.choose m q) ≤
        (m + 1) * Nat.choose m (m / 2) ^ 2 := by
      gcongr
      rw [pow_two]
      exact Nat.mul_le_mul hp hq
    _ ≤ 4 ^ m := choose_sq_diffusive_bound m (m / 2)

/-- Real square-root form of the product estimate. -/
theorem sqrt_choose_product_div_pow_le (m p q : ℕ) :
    Real.sqrt ((Nat.choose m p : ℝ) * Nat.choose m q) / (2 : ℝ) ^ m ≤
      1 / Real.sqrt (m + 1 : ℝ) := by
  have hnat := choose_product_diffusive_bound m p q
  have hreal :
      (m + 1 : ℝ) * ((Nat.choose m p : ℝ) * Nat.choose m q) ≤ (4 : ℝ) ^ m := by
    exact_mod_cast hnat
  have hbase : 0 ≤ (Nat.choose m p : ℝ) * Nat.choose m q := by positivity
  have hsqrt : 0 < Real.sqrt (m + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hpow : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) _
  have hsquares :
      (Real.sqrt ((Nat.choose m p : ℝ) * Nat.choose m q) *
          Real.sqrt (m + 1 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 := by
    calc
      _ = (m + 1 : ℝ) * ((Nat.choose m p : ℝ) * Nat.choose m q) := by
        rw [mul_pow, Real.sq_sqrt hbase, Real.sq_sqrt (by positivity)]
        ring
      _ ≤ (4 : ℝ) ^ m := hreal
      _ = ((2 : ℝ) ^ m) ^ 2 := by
        rw [pow_two, ← mul_pow]
        norm_num
  have hprod :
      Real.sqrt ((Nat.choose m p : ℝ) * Nat.choose m q) *
          Real.sqrt (m + 1 : ℝ) ≤ (2 : ℝ) ^ m :=
    (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hpow.le).mp hsquares
  apply (div_le_iff₀ hpow).2
  have := (le_div_iff₀ hsqrt).2 hprod
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this


section QuarticTailBounds

/-- Fourth root `x^(1/4)` defined via iterated `Real.sqrt` to keep algebra elementary. -/
noncomputable def q4 (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

@[simp]
theorem q4_nonneg (x : ℝ) : 0 ≤ q4 x := Real.sqrt_nonneg _

theorem q4_pos {x : ℝ} (hx : 0 < x) : 0 < q4 x :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 hx)

theorem q4_sq {x : ℝ} (_hx : 0 ≤ x) : q4 x ^ 2 = Real.sqrt x :=
  Real.sq_sqrt (Real.sqrt_nonneg x)

theorem q4_pow_four {x : ℝ} (hx : 0 ≤ x) : q4 x ^ 4 = x := by
  calc
    q4 x ^ 4 = (q4 x ^ 2) ^ 2 := by ring
    _ = (Real.sqrt x) ^ 2 := by rw [q4_sq hx]
    _ = x := Real.sq_sqrt hx

theorem q4_le_q4 {x y : ℝ} (hxy : x ≤ y) : q4 x ≤ q4 y :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hxy)

/-- Centered deviation of index `j` from the middle `{⌊K/2⌋, ⌈K/2⌉}` of `0..K`. -/
def rDev (K j : ℕ) : ℕ := max (j - (K + 1) / 2) (K / 2 - j)

theorem rDev_symm {K j : ℕ} (hj : j ≤ K) : rDev K (K - j) = rDev K j := by
  unfold rDev
  rw [max_comm]
  congr 1 <;> omega

theorem two_mul_max_rDev_ge (K p d : ℕ) :
    d ≤ 2 * max (rDev K p) (rDev K (p + d + 1)) := by
  unfold rDev
  omega

private theorem quartic_step_algebra (a r e : ℕ) (ha : 1 ≤ a) :
    (4 * (2 * a + 2 * r + e) + (r + 1) ^ 2) ^ 4 * a ≤
      (4 * (2 * a + 2 * r + e) + r ^ 2) ^ 4 * (a + 2 * r + e + 1) := by
  set u : ℕ := 4 * (2 * a + 2 * r + e) + r ^ 2
  set v : ℕ := 2 * r + 1
  have huv_eq : 4 * (2 * a + 2 * r + e) + (r + 1) ^ 2 = u + v := by
    dsimp [u, v]
    ring
  have hu_a : 8 * a ≤ u := by
    dsimp [u]
    omega
  have hu_v : 4 * v ≤ u := by
    dsimp [u, v]
    omega
  have h1 : 512 * (4 * a * u ^ 3) ≤ 256 * u ^ 4 := by
    calc
      512 * (4 * a * u ^ 3) = 256 * (8 * a) * u ^ 3 := by ring
      _ ≤ 256 * u * u ^ 3 := by gcongr
      _ = 256 * u ^ 4 := by ring
  have h2 : 512 * (6 * a * u ^ 2 * v) ≤ 96 * u ^ 4 := by
    calc
      512 * (6 * a * u ^ 2 * v) = 96 * (8 * a) * (4 * v) * u ^ 2 := by ring
      _ ≤ 96 * u * u * u ^ 2 := by gcongr
      _ = 96 * u ^ 4 := by ring
  have h3 : 512 * (4 * a * u * v ^ 2) ≤ 16 * u ^ 4 := by
    calc
      512 * (4 * a * u * v ^ 2) = 16 * (8 * a) * (4 * v) ^ 2 * u := by ring
      _ ≤ 16 * u * u ^ 2 * u := by gcongr
      _ = 16 * u ^ 4 := by ring
  have h4 : 512 * (a * v ^ 3) ≤ u ^ 4 := by
    calc
      512 * (a * v ^ 3) = (8 * a) * (4 * v) ^ 3 := by ring
      _ ≤ u * u ^ 3 := by gcongr
      _ = u ^ 4 := by ring
  have h512 : 512 * (4 * a * u ^ 3 + 6 * a * u ^ 2 * v + 4 * a * u * v ^ 2 + a * v ^ 3) ≤
      512 * u ^ 4 := by
    omega
  have hmain : 4 * a * u ^ 3 + 6 * a * u ^ 2 * v + 4 * a * u * v ^ 2 + a * v ^ 3 ≤ u ^ 4 :=
    Nat.le_of_mul_le_mul_left h512 (by norm_num)
  rw [huv_eq]
  have hexp :
      (u + v) ^ 4 * a =
        u ^ 4 * a + v * (4 * a * u ^ 3 + 6 * a * u ^ 2 * v + 4 * a * u * v ^ 2 + a * v ^ 3) := by
    ring
  have hrhs : u ^ 4 * (a + 2 * r + e + 1) = u ^ 4 * a + v * u ^ 4 + e * u ^ 4 := by
    dsimp [v]
    ring
  rw [hexp, hrhs]
  have hmul : v * (4 * a * u ^ 3 + 6 * a * u ^ 2 * v + 4 * a * u * v ^ 2 + a * v ^ 3) ≤ v * u ^ 4 :=
    Nat.mul_le_mul_left v hmain
  omega

theorem quartic_binom_step {K r : ℕ} (hr : r + 1 ≤ K / 2) :
    (4 * K + (r + 1) ^ 2) ^ 4 * K.choose (K / 2 - (r + 1)) ≤
      (4 * K + r ^ 2) ^ 4 * K.choose (K / 2 - r) := by
  set a : ℕ := K / 2 - r
  set e : ℕ := K - 2 * (K / 2)
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hK : K = 2 * a + 2 * r + e := by dsimp [a, e]; omega
  have ha_sub : K / 2 - (r + 1) = a - 1 := by dsimp [a]; omega
  have hchoose := Nat.choose_succ_right_eq K (a - 1)
  have ha_succ : a - 1 + 1 = a := by omega
  have hK_sub : K - (a - 1) = a + 2 * r + e + 1 := by omega
  rw [ha_sub]
  rw [ha_succ, hK_sub] at hchoose
  have halg : (4 * K + (r + 1) ^ 2) ^ 4 * a ≤ (4 * K + r ^ 2) ^ 4 * (a + 2 * r + e + 1) := by
    rw [hK]
    exact quartic_step_algebra a r e ha
  have hmul : (a + 2 * r + e + 1) * ((4 * K + (r + 1) ^ 2) ^ 4 * K.choose (a - 1)) ≤
      (a + 2 * r + e + 1) * ((4 * K + r ^ 2) ^ 4 * K.choose a) := by
    calc
      (a + 2 * r + e + 1) * ((4 * K + (r + 1) ^ 2) ^ 4 * K.choose (a - 1)) =
          (4 * K + (r + 1) ^ 2) ^ 4 * (K.choose (a - 1) * (a + 2 * r + e + 1)) := by ring
      _ = (4 * K + (r + 1) ^ 2) ^ 4 * (K.choose a * a) := by rw [← hchoose]
      _ = ((4 * K + (r + 1) ^ 2) ^ 4 * a) * K.choose a := by ring
      _ ≤ ((4 * K + r ^ 2) ^ 4 * (a + 2 * r + e + 1)) * K.choose a := Nat.mul_le_mul_right _ halg
      _ = (a + 2 * r + e + 1) * ((4 * K + r ^ 2) ^ 4 * K.choose a) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

private theorem quartic_binom_tail_lower {K r : ℕ} (hr : r ≤ K / 2) :
    (4 * K + r ^ 2) ^ 4 * K.choose (K / 2 - r) ≤ (4 * K) ^ 4 * K.choose (K / 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
      exact le_trans (quartic_binom_step hr) (ih (by omega))

theorem quartic_binom_tail_nat {K j : ℕ} (hj : j ≤ K) :
    (4 * K + rDev K j ^ 2) ^ 4 * K.choose j ≤ (4 * K) ^ 4 * K.choose (K / 2) := by
  by_cases hle : j ≤ K / 2
  · have hrDev : rDev K j = K / 2 - j := by unfold rDev; omega
    have hj_eq : K / 2 - (K / 2 - j) = j := by omega
    rw [hrDev]
    simpa [hj_eq] using quartic_binom_tail_lower (K := K) (r := K / 2 - j) (by omega)
  · have hsymm : K - j ≤ K / 2 := by omega
    have hrDev : rDev K (K - j) = K / 2 - (K - j) := by unfold rDev; omega
    have hK_eq : K / 2 - (K / 2 - (K - j)) = K - j := by omega
    rw [← rDev_symm hj, ← Nat.choose_symm hj, hrDev]
    simpa [hK_eq] using quartic_binom_tail_lower (K := K) (r := K / 2 - (K - j)) (by omega)

theorem quartic_choose_product_bound (m p d : ℕ) (hm : p + d + 1 ≤ m + 1) :
    (m + 2) * (16 * (m + 1) + d ^ 2) ^ 4 *
        ((m + 1).choose p * (m + 1).choose (p + d + 1)) ≤
      4 * (16 * (m + 1)) ^ 4 * 4 ^ m := by
  set K : ℕ := m + 1
  set r : ℕ := max (rDev K p) (rDev K (p + d + 1))
  have hd : d ≤ 2 * r := two_mul_max_rDev_ge K p d
  have hd2 : d ^ 2 ≤ 4 * r ^ 2 := by
    calc
      d ^ 2 ≤ (2 * r) ^ 2 := Nat.pow_le_pow_left hd 2
      _ = 4 * r ^ 2 := by ring
  have h16 : 16 * K + d ^ 2 ≤ 4 * (4 * K + r ^ 2) := by omega
  have h16_4 : (16 * K + d ^ 2) ^ 4 ≤ 4 ^ 4 * (4 * K + r ^ 2) ^ 4 := by
    calc
      (16 * K + d ^ 2) ^ 4 ≤ (4 * (4 * K + r ^ 2)) ^ 4 := Nat.pow_le_pow_left h16 4
      _ = 4 ^ 4 * (4 * K + r ^ 2) ^ 4 := by ring
  have hp_le : p ≤ K := by dsimp [K]; omega
  have hq_le : p + d + 1 ≤ K := hm
  have hprod : (4 * K + r ^ 2) ^ 4 * (K.choose p * K.choose (p + d + 1)) ≤
      (4 * K) ^ 4 * K.choose (K / 2) ^ 2 := by
    rcases max_choice (rDev K p) (rDev K (p + d + 1)) with hrp | hrq
    · have hr_eq : r = rDev K p := hrp
      have hp := quartic_binom_tail_nat hp_le
      have hq := Nat.choose_le_middle (p + d + 1) K
      calc
        (4 * K + r ^ 2) ^ 4 * (K.choose p * K.choose (p + d + 1)) =
            ((4 * K + rDev K p ^ 2) ^ 4 * K.choose p) * K.choose (p + d + 1) := by
          rw [hr_eq]; ring
        _ ≤ ((4 * K) ^ 4 * K.choose (K / 2)) * K.choose (K / 2) :=
          Nat.mul_le_mul hp hq
        _ = (4 * K) ^ 4 * K.choose (K / 2) ^ 2 := by ring
    · have hr_eq : r = rDev K (p + d + 1) := hrq
      have hp := Nat.choose_le_middle p K
      have hq := quartic_binom_tail_nat hq_le
      calc
        (4 * K + r ^ 2) ^ 4 * (K.choose p * K.choose (p + d + 1)) =
            K.choose p * ((4 * K + rDev K (p + d + 1) ^ 2) ^ 4 * K.choose (p + d + 1)) := by
          rw [hr_eq]; ring
        _ ≤ K.choose (K / 2) * ((4 * K) ^ 4 * K.choose (K / 2)) :=
          Nat.mul_le_mul hp hq
        _ = (4 * K) ^ 4 * K.choose (K / 2) ^ 2 := by ring
  have hdiff := choose_sq_diffusive_bound (m + 1) ((m + 1) / 2)
  calc
    (m + 2) * (16 * K + d ^ 2) ^ 4 * (K.choose p * K.choose (p + d + 1)) ≤
        (m + 2) * (4 ^ 4 * (4 * K + r ^ 2) ^ 4) * (K.choose p * K.choose (p + d + 1)) := by
      gcongr
    _ = (m + 2) * 4 ^ 4 * ((4 * K + r ^ 2) ^ 4 * (K.choose p * K.choose (p + d + 1))) := by ring
    _ ≤ (m + 2) * 4 ^ 4 * ((4 * K) ^ 4 * K.choose (K / 2) ^ 2) := by gcongr
    _ = (16 * K) ^ 4 * ((m + 2) * (m + 1).choose ((m + 1) / 2) ^ 2) := by
      dsimp [K]; ring
    _ ≤ (16 * K) ^ 4 * 4 ^ (m + 1) := by gcongr
    _ = 4 * (16 * K) ^ 4 * 4 ^ m := by rw [pow_succ]; ring

theorem sqrt_quartic_choose_product_div_pow_le (m p d : ℕ) (hm : p + d + 1 ≤ m + 1) :
    (1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ))) ^ 2 *
        (Real.sqrt ((Nat.choose (m + 1) p : ℝ) * Nat.choose (m + 1) (p + d + 1)) / (2 : ℝ) ^ m) ≤
      2 / Real.sqrt (m + 2 : ℝ) := by
  have hnat := quartic_choose_product_bound m p d hm
  have hreal :
      (m + 2 : ℝ) * (16 * (m + 1 : ℝ) + (d : ℝ) ^ 2) ^ 4 *
          ((Nat.choose (m + 1) p : ℝ) * Nat.choose (m + 1) (p + d + 1)) ≤
        4 * (16 * (m + 1 : ℝ)) ^ 4 * (4 : ℝ) ^ m := by
    exact_mod_cast hnat
  have hm1_pos : (0 : ℝ) < m + 1 := by positivity
  have hm2_pos : (0 : ℝ) < m + 2 := by positivity
  have h16_pos : (0 : ℝ) < 16 * (m + 1 : ℝ) := by positivity
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hden_pos : (0 : ℝ) < Real.sqrt (m + 2 : ℝ) := Real.sqrt_pos.2 hm2_pos
  have hbase : 0 ≤ (Nat.choose (m + 1) p : ℝ) * Nat.choose (m + 1) (p + d + 1) := by positivity
  have hfactor :
      1 + (d : ℝ) ^ 2 / (16 * (m + 1 : ℝ)) =
        (16 * (m + 1 : ℝ) + (d : ℝ) ^ 2) / (16 * (m + 1 : ℝ)) := by
    field_simp
  rw [hfactor]
  have hlhs_nonneg :
      0 ≤ ((16 * (m + 1 : ℝ) + (d : ℝ) ^ 2) / (16 * (m + 1 : ℝ))) ^ 2 *
          (Real.sqrt ((Nat.choose (m + 1) p : ℝ) * Nat.choose (m + 1) (p + d + 1)) / (2 : ℝ) ^ m) *
          Real.sqrt (m + 2 : ℝ) := by positivity
  have hsq :
      (((16 * (m + 1 : ℝ) + (d : ℝ) ^ 2) / (16 * (m + 1 : ℝ))) ^ 2 *
          (Real.sqrt ((Nat.choose (m + 1) p : ℝ) * Nat.choose (m + 1) (p + d + 1)) / (2 : ℝ) ^ m) *
          Real.sqrt (m + 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    calc
      (((16 * (m + 1 : ℝ) + (d : ℝ) ^ 2) / (16 * (m + 1 : ℝ))) ^ 2 *
          (Real.sqrt ((Nat.choose (m + 1) p : ℝ) * Nat.choose (m + 1) (p + d + 1)) / (2 : ℝ) ^ m) *
          Real.sqrt (m + 2 : ℝ)) ^ 2 =
          ((m + 2 : ℝ) * (16 * (m + 1 : ℝ) + (d : ℝ) ^ 2) ^ 4 *
              ((Nat.choose (m + 1) p : ℝ) * Nat.choose (m + 1) (p + d + 1))) /
            ((16 * (m + 1 : ℝ)) ^ 4 * (4 : ℝ) ^ m) := by
        simp only [mul_pow, div_pow]
        rw [Real.sq_sqrt hbase, Real.sq_sqrt (by positivity)]
        have h4m : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by
          rw [pow_two, ← mul_pow]; norm_num
        rw [h4m]
        field_simp
      _ ≤ (4 * (16 * (m + 1 : ℝ)) ^ 4 * (4 : ℝ) ^ m) /
            ((16 * (m + 1 : ℝ)) ^ 4 * (4 : ℝ) ^ m) := by
        gcongr
      _ = (2 : ℝ) ^ 2 := by
        have hnz : (16 * (m + 1 : ℝ)) ^ 4 * (4 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
        norm_num
  have hprod :
      ((16 * (m + 1 : ℝ) + (d : ℝ) ^ 2) / (16 * (m + 1 : ℝ))) ^ 2 *
          (Real.sqrt ((Nat.choose (m + 1) p : ℝ) * Nat.choose (m + 1) (p + d + 1)) / (2 : ℝ) ^ m) *
          Real.sqrt (m + 2 : ℝ) ≤ 2 :=
    (sq_le_sq₀ hlhs_nonneg (by norm_num)).mp hsq
  exact (le_div_iff₀ hden_pos).2 hprod

end QuarticTailBounds

end Optim.Commutators
