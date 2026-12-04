import BrunTitchmarsh.ShiftedOriginBounds

/-! Exact sharpness of the revised x ≥ 2 and x ≥ 3 bounds. -/
namespace BrunTitchmarsh
open Filter Topology

theorem primeClusterCount_three_seven : primeClusterCount 3 7 = 3 := by decide

theorem three_prime_witness_count (n : ℕ) :
    intervalPrimeCount (clusterOrigin 3 n) (clusterLength 3 7 n) = 3 := by
  rw [intervalPrimeCount_cluster 3 7 (by norm_num), primeClusterCount_three_seven]
  norm_num

theorem tendsto_three_prime_effectiveShift :
    Tendsto (fun n => primeEffectiveShift (clusterOrigin 3 n) (clusterLength 3 7 n)) atTop
      (𝓝 tripleSharpConstant) := by
  have h := tendsto_cluster_effectiveShift (a := 3) (b := 7) (by norm_num) (by norm_num)
    (by rw [primeClusterCount_three_seven]; norm_num)
  have hlog : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  norm_num [primeClusterCount_three_seven, tripleSharpConstant, hlog] at h ⊢
  exact h

theorem shifted2_infimum_eq : sharpShiftInfimum 2 = tripleSharpConstant := by
  apply le_antisymm
  · apply ge_of_tendsto tendsto_three_prime_effectiveShift
    apply Eventually.of_forall
    intro n
    have hx : (2 : ℝ) ≤ clusterOrigin 3 n := by
      have h := clusterEpsilon_le_one n
      unfold clusterOrigin
      norm_num
      linarith
    exact csInf_le (effectiveShiftValues_bddBelow 2)
      ⟨clusterOrigin 3 n, clusterLength 3 7 n, by linarith, hx,
        clusterLength_gt_one (by norm_num : 3 < 7) n, rfl⟩
  · exact le_shift_infimum_of_uniform_bound tripleSharpConstant_pos.le
      (tripleSharpConstant_le_129.trans (by norm_num))
      (fun x y _ hx hy => primeCounting_shifted2_sharp hx hy)

theorem exists_shifted2_counterexample {C : ℝ} (hC : tripleSharpConstant < C) :
    ∃ x y : ℝ, 2 ≤ x ∧ 1 < y ∧
      0 < Real.log y + C ∧ 2 * y / (Real.log y + C) < intervalPrimeCount x y := by
  have hs := tendsto_three_prime_effectiveShift.eventually (eventually_lt_nhds hC)
  obtain ⟨n, hn⟩ := hs.exists
  have hx : (2 : ℝ) ≤ clusterOrigin 3 n := by
    have h := clusterEpsilon_le_one n
    unfold clusterOrigin
    norm_num
    linarith
  have hy := clusterLength_gt_one (by norm_num : 3 < 7) n
  have hP : 1 ≤ intervalPrimeCount (clusterOrigin 3 n) (clusterLength 3 7 n) := by
    rw [three_prime_witness_count]; norm_num
  have hD : 0 < Real.log (clusterLength 3 7 n) + C := by
    have hlog := Real.log_nonneg hy.le
    have hpos := tripleSharpConstant_pos
    linarith
  exact ⟨clusterOrigin 3 n, clusterLength 3 7 n, hx, hy, hD,
    primeBound_lt_count_of_effectiveShift_lt hP hD hn⟩

theorem shifted2_uniform_shift_le_candidate {C : ℝ}
    (hbound : ∀ x y : ℝ, 2 ≤ x → 1 < y →
      intervalPrimeCount x y < 2 * y / (Real.log y + C)) : C ≤ tripleSharpConstant := by
  by_contra hc
  obtain ⟨x, y, hx, hy, _, hbad⟩ := exists_shifted2_counterexample (lt_of_not_ge hc)
  exact (hbound x y hx hy).asymm hbad

theorem manuscript_shifted_origin_ladder :
    (∀ x y : ℝ, 2 ≤ x → 1 < y →
      intervalPrimeCount x y < 2 * y / (Real.log y + (8 / 3 - 2 * Real.log 2))) ∧
    sharpShiftInfimum 2 = 8 / 3 - 2 * Real.log 2 ∧
    (∀ x y : ℝ, 3 ≤ x → 1 < y →
      intervalPrimeCount x y < 2 * y / (Real.log y + (2 - Real.log 2))) ∧
    sharpShiftInfimum 3 = 2 - Real.log 2 :=
  ⟨fun _ _ hx hy => primeCounting_shifted2_sharp hx hy, shifted2_infimum_eq,
    fun _ _ hx hy => primeCounting_shifted3_sharp hx hy, shifted3_infimum_eq⟩

end BrunTitchmarsh
