import TwinBrunSieve.SpacedLogTails

namespace TwinBrunSieve
open scoped BigOperators

noncomputable def primeTailRatio (N : ℕ) : ℝ := ((N : ℝ)+1)/(N : ℝ)

theorem primeTailRatio_nonneg (N : ℕ) : 0 ≤ primeTailRatio N := by
  unfold primeTailRatio
  positivity

theorem neighbor_ratio_le_cutoff {N n : ℕ} (hN : 0 < N) (hn : N < n) :
    (n : ℝ)/((n : ℝ)-1) ≤ primeTailRatio N := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hnn : (N : ℝ)+1 ≤ n := by exact_mod_cast (Nat.succ_le_iff.mpr hn)
  have hn1 : (0 : ℝ) < (n : ℝ)-1 := by linarith
  unfold primeTailRatio
  apply (div_le_div_iff₀ hn1 hNR).mpr
  nlinarith

theorem largePrimeSlopeTerm_cutoff_bound {N n : ℕ} (hN : 0 < N) (hn : N < n) :
    |largePrimeSlopeTerm n| ≤ (2*primeTailRatio N)*logTailWeight 1 (n : ℝ) := by
  by_cases h5 : 5 ≤ n
  · have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast h5
    have hn0 : (0 : ℝ) < n := by linarith
    have hn1 : (0 : ℝ) < (n : ℝ)-1 := by linarith
    have he : |largePrimeSlopeTerm n| =
        (2*((n : ℝ)/((n : ℝ)-1)))*logTailWeight 1 (n : ℝ) := by
      rw [abs_of_nonneg (largePrimeSlopeTerm_nonneg n)]
      simp only [largePrimeSlopeTerm,if_pos h5,logTailWeight,pow_one]
      field_simp [ne_of_gt hn0,ne_of_gt hn1]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (neighbor_ratio_le_cutoff hN hn) (by norm_num))
      (logTailWeight_nat_nonneg 1 n)
  · simp only [largePrimeSlopeTerm,if_neg h5,abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (primeTailRatio_nonneg N))
      (logTailWeight_nat_nonneg 1 n)

theorem largePrimeCurvatureTerm_cutoff_bound {N n : ℕ} (hN : 0 < N) (hn : N < n) :
    |largePrimeCurvatureTerm n| ≤ (8*primeTailRatio N)*logTailWeight 2 (n : ℝ) := by
  by_cases h5 : 5 ≤ n
  · have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast h5
    have hn0 : (0 : ℝ) < n := by linarith
    have hn1 : (0 : ℝ) < (n : ℝ)-1 := by linarith
    have hc : 2*(4*(n : ℝ)^2-5*(n : ℝ)+2)/((n : ℝ)-1)^2 ≤
        8*((n : ℝ)/((n : ℝ)-1)) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (sq_pos_of_pos hn1) hn1).mpr
      nlinarith
    have he : |largePrimeCurvatureTerm n| =
        (2*(4*(n : ℝ)^2-5*(n : ℝ)+2)/((n : ℝ)-1)^2)*logTailWeight 2 (n : ℝ) := by
      rw [abs_of_nonpos (largePrimeCurvatureTerm_nonpos n)]
      simp only [largePrimeCurvatureTerm,if_pos h5,logTailWeight]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (hc.trans (mul_le_mul_of_nonneg_left (neighbor_ratio_le_cutoff hN hn) (by norm_num)))
      (logTailWeight_nat_nonneg 2 n)
  · simp only [largePrimeCurvatureTerm,if_neg h5,abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (primeTailRatio_nonneg N))
      (logTailWeight_nat_nonneg 2 n)

end TwinBrunSieve
