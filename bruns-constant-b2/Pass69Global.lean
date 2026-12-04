import Pass69Counts
import Pass69Cost
import Pass69CreditTotal
import Pass69TwinTotal

namespace TwinBrunSieve.Certificate69
open Certificate52 Certificate53 Certificate56
open scoped BigOperators

theorem twinPrimeCount_2000 : twinPrimeCount 2000 = 61 := by
  rw [twinPrimeCount_2000_eq_sum, ← trialTwin_total, blockSum_eq, blockSum_eq]
  apply Finset.sum_congr rfl
  intro q hq
  exact (trialTwin_eq (by have := (Finset.mem_Ico.mp hq).2; omega)).symm

theorem total_credit_lower : 1181946621 ≤ blockSum credit 1 2000 := by
  rw [← checkedCredit_total, blockSum_eq, blockSum_eq]
  exact Finset.sum_le_sum fun q hq => checkedCredit_le (by have := (Finset.mem_Ico.mp hq).1; omega)

theorem cutoff_count_00846065 {x : ℝ} (hx : 4000000000000000000 ≤ x) :
    (twinPrimeCount (siftingCutoff x) : ℝ) < (846065/100000000)*Real.sqrt x := by
  let t := Real.sqrt x
  let Q := siftingCutoff x
  have ht : (2000000000:ℝ) ≤ t := by
    exact Real.le_sqrt_of_sq_le (by norm_num; exact hx)
  have hQ : (2000:ℝ) ≤ Q := by
    dsimp [Q]
    rw [siftingCutoff_eq_explicit_sqrt]
    apply Real.le_sqrt_of_sq_le
    linarith only [hx]
  have hLt : Q/6 ≤ 1021813/15000000*t := by
    dsimp [Q,t]
    linarith [siftingCutoff_scale_bound_sharp (by linarith : 0 ≤ x)]
  let S := ∑ q ∈ Finset.Icc (1:ℕ) 2000,
    (fiveRoughSieve q : ℝ)/(Q/6+(8988/10000)*(fareyRadiusStar 2000 q)⁻¹)
  have hc := reciprocal_sum_bound ht (by linarith : 0 ≤ Q/6) hLt
  change (blockSum credit 1 2000 : ℝ)/10000000 ≤ t*S at hc
  have htot : (1181946621:ℝ) ≤ (blockSum credit 1 2000 : ℝ) := by exact_mod_cast total_credit_lower
  have hb : (1181946621/10000000:ℝ) ≤ t*S := by linarith only [hc, htot]
  have hS : 0 < S := pos_of_mul_pos_right ((by norm_num : (0:ℝ) < 1181946621/10000000).trans_le hb) (Real.sqrt_nonneg x)
  have hi : 1/S ≤ t/(1181946621/10000000) :=
    (div_le_div_iff₀ hS (by norm_num)).mpr (by linarith only [hb])
  have hcount := twinPrimeCount_cost_2000 hQ
  rw [twinPrimeCount_2000] at hcount
  change (twinPrimeCount Q : ℝ) ≤ 61+1/S at hcount
  change (twinPrimeCount Q : ℝ) < (846065/100000000)*t
  linarith only [hcount, hi, ht]

end TwinBrunSieve.Certificate69
