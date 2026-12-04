import TwinJacobsthal.Pass114Translations

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass115
open Goldbach Goldbach.LogDP Goldbach.ArithmeticSupports Pass107
noncomputable section

/-- The empty divisor supplies one unit of unnormalized mass. -/
theorem one_le_supportSum {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 3 ≤ p)
    {W : ℝ} (hW : 1 ≤ W) : 1 ≤ supportSum Q jWeight W := by
  classical
  unfold supportSum
  have h := Finset.single_le_sum
    (s:=Q.powerset)
    (f:=fun d : Finset ℕ => if (∏ p ∈ d, (p:ℝ)) ≤ W then ∏ p ∈ d, jWeight p else 0)
    (fun d hd => by
      dsimp only
      split_ifs
      · exact Finset.prod_nonneg (fun p hp =>
          jWeight_nonneg (hQ p ((Finset.mem_powerset.mp hd) hp)))
      · exact le_rfl)
    (Finset.empty_mem_powerset Q)
  simpa only [Finset.prod_empty,if_pos hW] using h

theorem density_le_normalizedJ {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 3 ≤ p)
    {W : ℝ} (hW : 1 ≤ W) : LogDP.sieveDensity Q ≤ normalizedJ Q W := by
  have h := mul_le_mul_of_nonneg_left (one_le_supportSum hQ hW) (LogDP.sieveDensity_pos hQ).le
  simpa only [mul_one,normalizedJ] using h

/-- A positive seed valid at every natural prime cutoff, including the small ones. -/
theorem arithmetic_seed {q : ℕ} (hq : 1 < (q:ℝ)) :
    (1/9:ℝ) ≤ arithmetic q 1 := by
  by_cases hlarge : 19 ≤ q
  · have h := Pass101.normalized_lower hlarge (W:=(q:ℝ)) le_rfl
    simpa only [arithmetic,Real.rpow_one] using
      (show (1/9:ℝ) ≤ normalizedJ (roughPrimes q) q by linarith only [h])
  · have hq19 : (q:ℝ) ≤ 19 := by exact_mod_cast (show q ≤ 19 by omega)
    have hv : (1/9:ℝ) ≤ sieveV 19 := by
      have he := Pass101.density_eq_V 19
      norm_num only [Nat.cast_ofNat] at he
      rw [←he]
      have hQ : roughPrimes 19 = {5,7,11,13,17} := by decide
      rw [hQ]
      norm_num [LogDP.sieveDensity]
    have hm := sieveV_antitone hq19
    have hn := density_le_normalizedJ
      (Q:=roughPrimes q)
      (fun p hp => by have := (mem_roughPrimes.mp hp).2.1; omega)
      (show (1:ℝ) ≤ q by linarith)
    rw [Pass101.density_eq_V] at hn
    simpa only [arithmetic,Real.rpow_one] using hv.trans (hm.trans hn)

theorem arithmetic_seed_from_one {q : ℕ} (hq : 1 < (q:ℝ))
    {x : ℝ} (hx : 1 ≤ x) : (1/9:ℝ) ≤ arithmetic q x :=
  (arithmetic_seed hq).trans (arithmetic_mono hq.le hx)

end
end TwinJacobsthal.Pass115
