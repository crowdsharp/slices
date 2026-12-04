import BrunTitchmarsh.ShiftedOriginOptimality

/-! The x ≥ 5 origin threshold for +2.315 cannot be lowered, already on 12<y≤15. -/
namespace BrunTitchmarsh
open Filter Topology

noncomputable def sixPrimeObstructionConstant : ℝ := 14 / 3 - Real.log 14

theorem primeClusterCount_five_nineteen : primeClusterCount 5 19 = 6 := by decide

theorem six_prime_witness_count (n : ℕ) :
    intervalPrimeCount (clusterOrigin 5 n) (clusterLength 5 19 n) = 6 := by
  rw [intervalPrimeCount_cluster 5 19 (by norm_num), primeClusterCount_five_nineteen]
  norm_num

theorem tendsto_six_prime_effectiveShift :
    Tendsto (fun n => primeEffectiveShift (clusterOrigin 5 n) (clusterLength 5 19 n)) atTop
      (𝓝 sixPrimeObstructionConstant) := by
  have h := tendsto_cluster_effectiveShift (a := 5) (b := 19) (by norm_num) (by norm_num)
    (by rw [primeClusterCount_five_nineteen]; norm_num)
  norm_num [primeClusterCount_five_nineteen, sixPrimeObstructionConstant] at h ⊢
  exact h

theorem sixPrimeObstructionConstant_lt_2315 : sixPrimeObstructionConstant < 463 / 200 := by
  have h := logNatLower_sound (n := 14) (k := 3) (by norm_num)
  have hv : 2500000000000 ≤ logNatLower 14 3 := by decide
  have hvR : (2500000000000 : ℝ) ≤ logNatLower 14 3 := by exact_mod_cast hv
  unfold sixPrimeObstructionConstant
  linarith

theorem exists_shifted2315_counterexample_below_five {x₀ : ℝ} (hx₀ : x₀ < 5) :
    ∃ x y : ℝ, 0 < x ∧ x₀ ≤ x ∧ x < 5 ∧ 12 < y ∧ y ≤ 15 ∧
      0 < Real.log y + 463 / 200 ∧
      2 * y / (Real.log y + 463 / 200) < intervalPrimeCount x y := by
  have hs := tendsto_six_prime_effectiveShift.eventually
    (eventually_lt_nhds sixPrimeObstructionConstant_lt_2315)
  have hx := (tendsto_clusterOrigin 5).eventually (eventually_gt_nhds hx₀)
  obtain ⟨n, hn, hn₀⟩ := (hs.and hx).exists
  have hp := clusterOrigin_pos (by norm_num : 2 ≤ 5) n
  have heps := clusterEpsilon_pos n
  have heps1 := clusterEpsilon_le_one n
  have hx5 : clusterOrigin 5 n < 5 := by unfold clusterOrigin; norm_num; linarith
  have hy : 12 < clusterLength 5 19 n := by unfold clusterLength; norm_num; linarith
  have hy15 : clusterLength 5 19 n ≤ 15 := by unfold clusterLength; norm_num; linarith
  have hP : 1 ≤ intervalPrimeCount (clusterOrigin 5 n) (clusterLength 5 19 n) := by
    rw [six_prime_witness_count]; norm_num
  have hD : 0 < Real.log (clusterLength 5 19 n) + 463 / 200 := by
    have hlog := Real.log_nonneg (show 1 ≤ clusterLength 5 19 n by linarith)
    linarith
  exact ⟨clusterOrigin 5 n, clusterLength 5 19 n, hp, hn₀.le, hx5, hy, hy15, hD,
    primeBound_lt_count_of_effectiveShift_lt hP hD hn⟩

theorem shifted2315_origin_threshold_necessary {x₀ : ℝ}
    (hb : ∀ x y : ℝ, 0 < x → x₀ ≤ x → 12 < y → y ≤ 15 →
      intervalPrimeCount x y < 2 * y / (Real.log y + 463 / 200)) : 5 ≤ x₀ := by
  by_contra h
  obtain ⟨x, y, hx, hx₀, _, hy, hy15, _, hbad⟩ :=
    exists_shifted2315_counterexample_below_five (lt_of_not_ge h)
  exact (hb x y hx hx₀ hy hy15).asymm hbad

/-- Exact threshold characterization on a subrange whose upper bound is fully verified. -/
theorem shifted2315_origin_threshold_iff {x₀ : ℝ} :
    (∀ x y : ℝ, 0 < x → x₀ ≤ x → 12 < y → y ≤ 15 →
      intervalPrimeCount x y < 2 * y / (Real.log y + 463 / 200)) ↔ 5 ≤ x₀ := by
  constructor
  · exact shifted2315_origin_threshold_necessary
  · intro hx₀ x y _ hx hy hy15
    exact primeCounting_shifted_2315_small (hx₀.trans hx) hy (by linarith)

end BrunTitchmarsh
