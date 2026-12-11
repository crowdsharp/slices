import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime

open Classical

namespace SharpBounds

/-- Truncated Zeta Logarithmic Derivative ∑_{p≤97} log(p) / (p² − 1) ≥ C (Lower Bound on −ζ'(2)/ζ(2)) (`sum_{p <= 97 prime} log(p) / (p^2 - 1) >= C  (approx 0.5653 vs -zeta'(2)/zeta(2) = 0.569961...)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 2 97).filter Nat.Prime).sum (fun p => Real.log (p : ℝ) / (((p : ℝ) ^ 2) - 1)))

end SharpBounds

namespace SharpBounds
private def logTable : List (ℕ × ℕ) := [(2,693147180),(3,1098612288),(5,1609437911),(7,1945910148),(11,2397895272),(13,2564949356),(17,2833213343),(19,2944438978),(23,3135494214),(29,3367295828),(31,3433987202),(37,3610917911),(41,3713572065),(43,3761200114),(47,3850147600),(53,3970291912),(59,4077537442),(61,4110873862),(67,4204692617),(71,4262679875),(73,4290459439),(79,4369447850),(83,4418840606),(89,4488636368),(97,4574710976)]

private def logLower (p : ℕ) : ℕ := ((logTable.lookup p).getD 0)
/-- Evaluate the finite logarithm series after scaling the argument by a power of two. -/
private theorem logLower_of_series {p t r lower : ℝ} (k : ℕ)
    (h0 : 0 ≤ t) (h1 : t < 1) (hRatio : (1 + t) / (1 - t) = r)
    (hr : 0 < r) (hScale : p = 2 ^ k * r)
    (hLower : lower ≤ (k : ℝ) * 0.6931471803 +
      2 * ∑ i ∈ Finset.range 8, t ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) :
    lower ≤ Real.log p := by
  have hSeries := Real.sum_range_le_log_div h0 h1 8
  rw [hRatio] at hSeries
  have hTail : 2 * (∑ i ∈ Finset.range 8, t ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) ≤ Real.log r := by
    linarith only [hSeries]
  have hTwo := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg k)
  rw [hScale, Real.log_mul (pow_ne_zero k (by norm_num)) hr.ne', Real.log_pow]
  exact hLower.trans (add_le_add hTwo hTail)

private theorem logLower2 : (693147180/1000000000 : ℝ) ≤ Real.log 2 := by
  apply logLower_of_series (t := 0) (r := 2/2) 1
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower3 : (1098612288/1000000000 : ℝ) ≤ Real.log 3 := by
  apply logLower_of_series (t := 1/5) (r := 3/2) 1
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower5 : (1609437911/1000000000 : ℝ) ≤ Real.log 5 := by
  apply logLower_of_series (t := 1/9) (r := 5/4) 2
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower7 : (1945910148/1000000000 : ℝ) ≤ Real.log 7 := by
  apply logLower_of_series (t := 3/11) (r := 7/4) 2
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower11 : (2397895272/1000000000 : ℝ) ≤ Real.log 11 := by
  apply logLower_of_series (t := 3/19) (r := 11/8) 3
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower13 : (2564949356/1000000000 : ℝ) ≤ Real.log 13 := by
  apply logLower_of_series (t := 5/21) (r := 13/8) 3
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower17 : (2833213343/1000000000 : ℝ) ≤ Real.log 17 := by
  apply logLower_of_series (t := 1/33) (r := 17/16) 4
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower19 : (2944438978/1000000000 : ℝ) ≤ Real.log 19 := by
  apply logLower_of_series (t := 3/35) (r := 19/16) 4
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower23 : (3135494214/1000000000 : ℝ) ≤ Real.log 23 := by
  apply logLower_of_series (t := 7/39) (r := 23/16) 4
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower29 : (3367295828/1000000000 : ℝ) ≤ Real.log 29 := by
  apply logLower_of_series (t := 13/45) (r := 29/16) 4
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower31 : (3433987202/1000000000 : ℝ) ≤ Real.log 31 := by
  apply logLower_of_series (t := 15/47) (r := 31/16) 4
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower37 : (3610917911/1000000000 : ℝ) ≤ Real.log 37 := by
  apply logLower_of_series (t := 5/69) (r := 37/32) 5
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower41 : (3713572065/1000000000 : ℝ) ≤ Real.log 41 := by
  apply logLower_of_series (t := 9/73) (r := 41/32) 5
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower43 : (3761200114/1000000000 : ℝ) ≤ Real.log 43 := by
  apply logLower_of_series (t := 11/75) (r := 43/32) 5
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower47 : (3850147600/1000000000 : ℝ) ≤ Real.log 47 := by
  apply logLower_of_series (t := 15/79) (r := 47/32) 5
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower53 : (3970291912/1000000000 : ℝ) ≤ Real.log 53 := by
  apply logLower_of_series (t := 21/85) (r := 53/32) 5
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower59 : (4077537442/1000000000 : ℝ) ≤ Real.log 59 := by
  apply logLower_of_series (t := 27/91) (r := 59/32) 5
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower61 : (4110873862/1000000000 : ℝ) ≤ Real.log 61 := by
  apply logLower_of_series (t := 29/93) (r := 61/32) 5
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower67 : (4204692617/1000000000 : ℝ) ≤ Real.log 67 := by
  apply logLower_of_series (t := 3/131) (r := 67/64) 6
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower71 : (4262679875/1000000000 : ℝ) ≤ Real.log 71 := by
  apply logLower_of_series (t := 7/135) (r := 71/64) 6
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower73 : (4290459439/1000000000 : ℝ) ≤ Real.log 73 := by
  apply logLower_of_series (t := 9/137) (r := 73/64) 6
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower79 : (4369447850/1000000000 : ℝ) ≤ Real.log 79 := by
  apply logLower_of_series (t := 15/143) (r := 79/64) 6
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower83 : (4418840606/1000000000 : ℝ) ≤ Real.log 83 := by
  apply logLower_of_series (t := 19/147) (r := 83/64) 6
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower89 : (4488636368/1000000000 : ℝ) ≤ Real.log 89 := by
  apply logLower_of_series (t := 25/153) (r := 89/64) 6
  all_goals norm_num [Finset.sum_range_succ]

private theorem logLower97 : (4574710976/1000000000 : ℝ) ≤ Real.log 97 := by
  apply logLower_of_series (t := 33/161) (r := 97/64) 6
  all_goals norm_num [Finset.sum_range_succ]

theorem target_bound : target_pred (11201369/20000000 : ℝ) := by
  let F : Finset ℕ := ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ).toFinset
  have hF : F = (Finset.Icc 2 97).filter Nat.Prime := by decide +kernel
  have hterm : ∀ p ∈ F, ((logLower p : ℕ) : ℝ)/1000000000 ≤ Real.log (p : ℝ) := by
    intro p hp
    simp only [F, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact logLower2
    · exact logLower3
    · exact logLower5
    · exact logLower7
    · exact logLower11
    · exact logLower13
    · exact logLower17
    · exact logLower19
    · exact logLower23
    · exact logLower29
    · exact logLower31
    · exact logLower37
    · exact logLower41
    · exact logLower43
    · exact logLower47
    · exact logLower53
    · exact logLower59
    · exact logLower61
    · exact logLower67
    · exact logLower71
    · exact logLower73
    · exact logLower79
    · exact logLower83
    · exact logLower89
    · exact logLower97
  have hq : (11201369/20000000 : ℚ) ≤ ∑ p ∈ F, (((logLower p : ℕ) : ℚ)/1000000000) / ((p : ℚ)^2 - 1) := by
    decide +kernel
  have hr : (11201369/20000000 : ℝ) ≤ ∑ p ∈ F, (((logLower p : ℕ) : ℝ)/1000000000) / ((p : ℝ)^2 - 1) := by
    have hC : ((11201369/20000000 : ℚ) : ℝ) ≤
      ((∑ p ∈ F, (((logLower p : ℕ) : ℚ)/1000000000) / ((p : ℚ)^2 - 1) : ℚ) : ℝ) := by exact_mod_cast hq
    simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,Rat.cast_one,
      Rat.cast_natCast,Rat.cast_ofNat] using hC
  refine hr.trans ?_
  rw [← hF]
  apply Finset.sum_le_sum
  intro p hp
  have hp2 : 2 ≤ p := (Finset.mem_Icc.mp ((Finset.mem_filter.mp (hF ▸ hp)).1)).1
  have hh : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  exact div_le_div_of_nonneg_right (hterm p hp) (by nlinarith)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
