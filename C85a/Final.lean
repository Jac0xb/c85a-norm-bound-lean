module

public import C85a.Quantitative
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

@[expose] public section

namespace Optim.Commutators

private theorem choose_template_size_log3 (ε : ℝ) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    ∃ n : ℕ, 3 ≤ n ∧
      180 * (n : ℝ) * Real.sqrt n * (1 / 2 : ℝ) ^ (n - 1) ≤ ε ∧
      (n : ℝ) ^ 3 * Real.log (n : ℝ) ≤
        34 ^ 3 * (Real.log (1 / ε)) ^ 3 * Real.log (34 * Real.log (1 / ε)) := by
  let L := Real.log (1 / ε)
  let n := ⌈32 * L⌉₊
  have hrecip : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).2 (by nlinarith)
  have hLlog : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hrecip
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hL : (0.6931471803 : ℝ) ≤ L := hlog2_gt.le.trans hLlog
  have hL0 : 0 ≤ L := by linarith
  have hnlow : 32 * L ≤ (n : ℝ) := Nat.le_ceil (32 * L)
  have hnupper0 : (n : ℝ) < 32 * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hnupper : (n : ℝ) ≤ 34 * L := by linarith
  have hn3 : 3 ≤ n := by exact_mod_cast (show (3 : ℝ) ≤ n by linarith)
  refine ⟨n, hn3, ?_, ?_⟩
  · have hn1 : 1 ≤ n := by omega
    have hnsub : 32 * L - 1 ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn1]; norm_num; linarith
    have hpow : (1 / 2 : ℝ) ^ (n - 1) ≤ Real.exp (-Real.log 2 * (32 * L - 1)) := by
      calc
        (1 / 2 : ℝ) ^ (n - 1) = (1 / 2 : ℝ) ^ (((n - 1 : ℕ) : ℝ)) :=
          (Real.rpow_natCast _ _).symm
        _ ≤ (1 / 2 : ℝ) ^ (32 * L - 1) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hnsub
        _ = Real.exp (-Real.log 2 * (32 * L - 1)) := by
          rw [Real.rpow_def_of_pos (by norm_num)]
          congr 2
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have hLexp : L ≤ Real.exp L := le_trans (by linarith) (Real.add_one_le_exp L)
    have hL2 : L ^ 2 ≤ Real.exp (2 * L) := by
      calc
        L ^ 2 ≤ (Real.exp L) ^ 2 := by simpa [pow_two] using mul_self_le_mul_self hL0 hLexp
        _ = Real.exp (2 * L) := by rw [← Real.exp_nat_mul]; norm_num
    have hconst : (208080 : ℝ) ≤ Real.exp (18 * Real.log 2) := by
      calc
        (208080 : ℝ) ≤ (2 : ℝ) ^ 18 := by norm_num
        _ = (Real.exp (Real.log 2)) ^ 18 := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        _ = Real.exp (18 * Real.log 2) := (Real.exp_nat_mul (Real.log 2) 18).symm
    have hexp : 18 * Real.log 2 + 2 * L - Real.log 2 * (32 * L - 1) ≤ -L := by
      nlinarith
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) :=
      (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith [show (3 : ℝ) ≤ n by exact_mod_cast hn3]⟩
    calc
      180 * (n : ℝ) * Real.sqrt n * (1 / 2 : ℝ) ^ (n - 1) ≤
          180 * (n : ℝ) * (n : ℝ) * (1 / 2 : ℝ) ^ (n - 1) := by gcongr
      _ ≤ 180 * (34 * L) * (34 * L) * Real.exp (-Real.log 2 * (32 * L - 1)) := by gcongr
      _ = 208080 * L ^ 2 * Real.exp (-Real.log 2 * (32 * L - 1)) := by ring
      _ ≤ Real.exp (18 * Real.log 2) * Real.exp (2 * L) *
          Real.exp (-Real.log 2 * (32 * L - 1)) := by gcongr
      _ = Real.exp (18 * Real.log 2 + 2 * L - Real.log 2 * (32 * L - 1)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr hexp
      _ = ε := by
        dsimp [L]
        rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 1 / ε)]
        field_simp
  · have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (34 * L) := Real.log_le_log hn_pos hnupper
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    calc
      (n : ℝ) ^ 3 * Real.log (n : ℝ) ≤ (34 * L) ^ 3 * Real.log (34 * L) := by gcongr
      _ = 34 ^ 3 * (Real.log (1 / ε)) ^ 3 * Real.log (34 * Real.log (1 / ε)) := by
        dsimp [L]; ring

theorem mainTheorem_log3 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        ¬Module.Finite ℂ H → HasLogThreeLogLogCommutators H C := by
  let C : ℝ := 3000400 * 34 ^ 3
  refine ⟨C, by positivity, ?_⟩
  intro H _ _ _ hH ε hε hεhalf
  obtain ⟨n, hn, herr, hn3log⟩ := choose_template_size_log3 ε hε hεhalf
  letI : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun hsub => by
    letI : Subsingleton H := hsub
    apply hH
    exact Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] H) fun _ => ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨D, X, hDX, hnorm⟩ := exists_quantitative_operators_log3 (H := H) hn hH
  refine ⟨D, X, hDX.trans herr, ?_⟩
  calc
    ‖D‖ * ‖X‖ ≤ 3000400 * (n : ℝ) ^ 3 * Real.log (n : ℝ) := hnorm
    _ = 3000400 * ((n : ℝ) ^ 3 * Real.log (n : ℝ)) := by ring
    _ ≤ 3000400 * (34 ^ 3 * (Real.log (1 / ε)) ^ 3 * Real.log (34 * Real.log (1 / ε))) := by
      gcongr
    _ = C * (Real.log (1 / ε)) ^ 3 * Real.log (34 * Real.log (1 / ε)) := by
      dsimp [C]; ring

theorem m_H_pos_and_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        ¬Module.Finite ℂ H →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
          (1 / 4 : ℝ) ≤ m_H H ε ∧
          m_H H ε ≤ C * (Real.log (1 / ε)) ^ 3 * Real.log (34 * Real.log (1 / ε)) := by
  obtain ⟨C, hC_pos, hmain⟩ := mainTheorem_log3
  refine ⟨C, hC_pos, ?_⟩
  intro H _ _ _ hH ε hε hεhalf
  let _ : Nontrivial H := not_subsingleton_iff_nontrivial.mp fun hsub => by
    let _ : Subsingleton H := hsub
    apply hH
    exact Module.Finite.of_surjective (0 : ℂ →ₗ[ℂ] H) fun _ => ⟨0, Subsingleton.elim _ _⟩
  let S : Set ℝ :=
    {r : ℝ | ∃ D X : BoundedOperator H, ‖commutator D X - 1‖ ≤ ε ∧ r = ‖D‖ * ‖X‖}
  obtain ⟨D₀, X₀, hDX₀, hnorm₀⟩ := hmain H hH ε hε hεhalf
  have hS_ne : S.Nonempty := ⟨‖D₀‖ * ‖X₀‖, D₀, X₀, hDX₀, rfl⟩
  have hS_lb : ∀ r ∈ S, (1 / 4 : ℝ) ≤ r := by
    rintro r ⟨D, X, hDX, rfl⟩
    have h1 : ‖(1 : BoundedOperator H)‖ = 1 := ContinuousLinearMap.norm_id
    have hcomm : ‖commutator D X‖ ≤ 2 * (‖D‖ * ‖X‖) := by
      calc
        ‖commutator D X‖ = ‖D * X - X * D‖ := rfl
        _ ≤ ‖D * X‖ + ‖X * D‖ := norm_sub_le _ _
        _ ≤ ‖D‖ * ‖X‖ + ‖X‖ * ‖D‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * (‖D‖ * ‖X‖) := by ring
    have htri : (1 : ℝ) ≤ ‖commutator D X‖ + ‖commutator D X - 1‖ := by
      rw [← h1]
      calc
        ‖(1 : BoundedOperator H)‖ = ‖commutator D X - (commutator D X - 1)‖ := by
          congr 1; abel
        _ ≤ ‖commutator D X‖ + ‖commutator D X - 1‖ := norm_sub_le _ _
    linarith [hDX.trans hεhalf]
  have hS_bdd : BddBelow S := ⟨1 / 4, hS_lb⟩
  refine ⟨le_csInf hS_ne hS_lb, ?_⟩
  exact (csInf_le hS_bdd ⟨D₀, X₀, hDX₀, rfl⟩).trans hnorm₀

theorem c85a_le_three (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hH : ¬Module.Finite ℂ H) :
    Filter.IsBoundedUnder (· ≤ ·) (nhdsWithin 0 (Set.Ioi 0))
        (fun ε : ℝ => Real.log (m_H H ε) / Real.log (Real.log (1 / ε))) ∧
      C85a H ≤ 3 := by
  obtain ⟨C, hC_pos, hmH⟩ := m_H_pos_and_le
  let f : ℝ → ℝ := fun ε => Real.log (m_H H ε) / Real.log (Real.log (1 / ε))
  have hinv_top : Filter.Tendsto (fun ε : ℝ => 1 / ε) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hL_top :
      Filter.Tendsto (fun ε : ℝ => Real.log (1 / ε)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  have hu_top :
      Filter.Tendsto (fun ε : ℝ => Real.log (Real.log (1 / ε)))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    Real.tendsto_log_atTop.comp hL_top
  have hε_pos : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have hε_half : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ≤ 1 / 2 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hu_ge :
      ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        max 1 (Real.log 34) ≤ Real.log (Real.log (1 / ε)) :=
    hu_top (Filter.Ici_mem_atTop _)
  have hL_ge :
      ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), Real.exp 1 ≤ Real.log (1 / ε) :=
    hL_top (Filter.Ici_mem_atTop _)
  let g : ℝ → ℝ := fun ε =>
    3 + (Real.log C + Real.log 2 + Real.log (Real.log (Real.log (1 / ε)))) /
        Real.log (Real.log (1 / ε))
  have hg_ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), f ε ≤ g ε := by
    filter_upwards [hε_pos, hε_half, hu_ge, hL_ge] with ε hε0 hε1 hu hL
    have hm := hmH H hH ε hε0 hε1
    have hL_pos : 0 < Real.log (1 / ε) := lt_of_lt_of_le (Real.exp_pos 1) hL
    have hu1 : (1 : ℝ) ≤ Real.log (Real.log (1 / ε)) := le_trans (le_max_left _ _) hu
    have hu_pos : 0 < Real.log (Real.log (1 / ε)) := by linarith
    have hm_pos : 0 < m_H H ε := lt_of_lt_of_le (by norm_num) hm.1
    have h34_pos : 0 < 34 * Real.log (1 / ε) := by positivity
    have hlog34_gt1 : 1 < 34 * Real.log (1 / ε) := by
      have : 1 < Real.exp 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
      linarith
    have hlog34_pos : 0 < Real.log (34 * Real.log (1 / ε)) := Real.log_pos hlog34_gt1
    have hlog34_eq : Real.log (34 * Real.log (1 / ε)) = Real.log 34 + Real.log (Real.log (1 / ε)) :=
      Real.log_mul (by norm_num) hL_pos.ne'
    have hlog34_le : Real.log (34 * Real.log (1 / ε)) ≤ 2 * Real.log (Real.log (1 / ε)) := by
      rw [hlog34_eq]
      linarith [le_trans (le_max_right 1 (Real.log 34)) hu]
    have hloglog34 :
        Real.log (Real.log (34 * Real.log (1 / ε))) ≤
          Real.log 2 + Real.log (Real.log (Real.log (1 / ε))) := by
      calc
        Real.log (Real.log (34 * Real.log (1 / ε))) ≤
            Real.log (2 * Real.log (Real.log (1 / ε))) :=
          Real.log_le_log hlog34_pos hlog34_le
        _ = Real.log 2 + Real.log (Real.log (Real.log (1 / ε))) :=
          Real.log_mul (by norm_num) hu_pos.ne'
    have hlogm :
        Real.log (m_H H ε) ≤
          Real.log C + 3 * Real.log (Real.log (1 / ε)) +
            (Real.log 2 + Real.log (Real.log (Real.log (1 / ε)))) := by
      calc
        Real.log (m_H H ε) ≤
            Real.log (C * (Real.log (1 / ε)) ^ 3 * Real.log (34 * Real.log (1 / ε))) :=
          Real.log_le_log hm_pos hm.2
        _ = Real.log C + Real.log ((Real.log (1 / ε)) ^ 3) +
              Real.log (Real.log (34 * Real.log (1 / ε))) := by
          rw [Real.log_mul (by positivity) hlog34_pos.ne',
            Real.log_mul hC_pos.ne' (pow_pos hL_pos 3).ne']
        _ = Real.log C + 3 * Real.log (Real.log (1 / ε)) +
              Real.log (Real.log (34 * Real.log (1 / ε))) := by
          rw [Real.log_pow]; ring
        _ ≤ _ := by linarith
    dsimp [f, g]
    rw [div_le_iff₀ hu_pos]
    have hdiv :
        (3 + (Real.log C + Real.log 2 + Real.log (Real.log (Real.log (1 / ε)))) /
              Real.log (Real.log (1 / ε))) * Real.log (Real.log (1 / ε)) =
          3 * Real.log (Real.log (1 / ε)) + Real.log C + Real.log 2 +
            Real.log (Real.log (Real.log (1 / ε))) := by
      field_simp
      ring
    linarith
  have hg_lim : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds 3) := by
    have h1 :
        Filter.Tendsto (fun ε : ℝ => (Real.log C + Real.log 2) / Real.log (Real.log (1 / ε)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds.div_atTop hu_top
    have h2 :
        Filter.Tendsto (fun ε : ℝ => Real.log (Real.log (Real.log (1 / ε))) / Real.log (Real.log (1 / ε)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hu_top
    have hsum :
        Filter.Tendsto
          (fun ε : ℝ =>
            3 + ((Real.log C + Real.log 2) / Real.log (Real.log (1 / ε)) +
              Real.log (Real.log (Real.log (1 / ε))) / Real.log (Real.log (1 / ε))))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 + (0 + 0))) :=
      tendsto_const_nhds.add (h1.add h2)
    simpa [g, add_div, add_assoc] using hsum
  have hf_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (nhdsWithin 0 (Set.Ioi 0)) f := by
    refine ⟨4, ?_⟩
    rw [Filter.eventually_map]
    have hg4 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), g ε ≤ 4 :=
      hg_lim (Iic_mem_nhds (by norm_num : (3 : ℝ) < 4))
    filter_upwards [hg_ev, hg4] with ε h1 h2
    exact h1.trans h2
  have hf_cobdd : Filter.IsCoboundedUnder (· ≤ ·) (nhdsWithin 0 (Set.Ioi 0)) f := by
    refine Filter.isCoboundedUnder_le_of_eventually_le (nhdsWithin 0 (Set.Ioi 0))
      (x := Real.log (1 / 4)) ?_
    show ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), Real.log (1 / 4) ≤ f ε
    filter_upwards [hε_pos, hε_half, hu_ge] with ε hε0 hε1 hu
    have hu1 : (1 : ℝ) ≤ Real.log (Real.log (1 / ε)) := le_trans (le_max_left _ _) hu
    have hm1 := (hmH H hH ε hε0 hε1).1
    have hlog_le : Real.log (1 / 4 : ℝ) ≤ Real.log (m_H H ε) :=
      Real.log_le_log (by norm_num) hm1
    have hlog_neg : Real.log (1 / 4 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    dsimp [f]
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  refine ⟨hf_bdd_above, ?_⟩
  apply le_of_forall_pos_lt_add
  intro η hη
  have hg_lt : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), g ε ≤ 3 + η / 2 :=
    hg_lim (Iic_mem_nhds (by linarith : (3 : ℝ) < 3 + η / 2))
  have hf_le : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), f ε ≤ 3 + η / 2 := by
    filter_upwards [hg_ev, hg_lt] with ε h1 h2
    exact h1.trans h2
  have hlimsup : C85a H ≤ 3 + η / 2 := Filter.limsup_le_of_le hf_cobdd hf_le
  linarith

end Optim.Commutators
