import BrunTitchmarsh.ClusterWitness
import BrunTitchmarsh.LogUpperCertificate

/-! The cluster {2,3,5,7} forbids any larger global denominator shift.
The upper inequality at the candidate constant is a separate obligation. -/
namespace BrunTitchmarsh
open Filter Topology

noncomputable def globalSharpConstant : ℝ := 5 / 2 - Real.log 5
noncomputable def twinSharpConstant : ℝ := 2 - Real.log 2

theorem log_five_le_two : Real.log (5 : ℝ) ≤ 2 := by
  have h := logNatUpper_certificate (n := 5) (k := 2) (N := 3) (R := 2)
    (by norm_num) (by norm_num [logNatUpper, logSeries, logSeriesError, Finset.sum_range_succ])
  norm_num at h
  exact h

theorem globalSharpConstant_pos : 0 < globalSharpConstant := by
  have h := log_five_le_two
  unfold globalSharpConstant
  linarith

theorem twinSharpConstant_pos : 0 < twinSharpConstant := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  unfold twinSharpConstant
  linarith

theorem primeClusterCount_two_seven : primeClusterCount 2 7 = 4 := by decide

theorem four_prime_witness_count (n : ℕ) :
    intervalPrimeCount (clusterOrigin 2 n) (clusterLength 2 7 n) = 4 := by
  rw [intervalPrimeCount_cluster 2 7 (by norm_num), primeClusterCount_two_seven]
  norm_num

theorem tendsto_four_prime_effectiveShift :
    Tendsto (fun n => primeEffectiveShift (clusterOrigin 2 n) (clusterLength 2 7 n)) atTop
      (𝓝 globalSharpConstant) := by
  have h := tendsto_cluster_effectiveShift (a := 2) (b := 7) (by norm_num) (by norm_num)
    (by rw [primeClusterCount_two_seven]; norm_num)
  norm_num [primeClusterCount_two_seven, globalSharpConstant] at h ⊢
  exact h

/-- Every proposed increase has a counterexample from the same finite cluster. -/
theorem exists_global_shift_counterexample {C : ℝ} (hC : globalSharpConstant < C) :
    ∃ x y : ℝ, 0 < x ∧ 1 < y ∧
      0 < Real.log y + C ∧ 2 * y / (Real.log y + C) < intervalPrimeCount x y := by
  have hs := tendsto_four_prime_effectiveShift.eventually (eventually_lt_nhds hC)
  obtain ⟨n, hn⟩ := hs.exists
  have hx := clusterOrigin_pos (by norm_num : 2 ≤ 2) n
  have hy := clusterLength_gt_one (by norm_num : 2 < 7) n
  have hP : 1 ≤ intervalPrimeCount (clusterOrigin 2 n) (clusterLength 2 7 n) := by
    rw [four_prime_witness_count]; norm_num
  have hD : 0 < Real.log (clusterLength 2 7 n) + C := by
    have hlog := Real.log_nonneg hy.le
    have hpos := globalSharpConstant_pos
    linarith
  exact ⟨clusterOrigin 2 n, clusterLength 2 7 n, hx, hy, hD,
    primeBound_lt_count_of_effectiveShift_lt hP hD hn⟩

theorem global_uniform_shift_le_candidate {C : ℝ}
    (hbound : ∀ x y : ℝ, 0 < x → 1 < y →
      intervalPrimeCount x y < 2 * y / (Real.log y + C)) : C ≤ globalSharpConstant := by
  by_contra hc
  obtain ⟨x, y, hx, hy, _, hbad⟩ := exists_global_shift_counterexample (lt_of_not_ge hc)
  exact (hbound x y hx hy).asymm hbad

end BrunTitchmarsh
