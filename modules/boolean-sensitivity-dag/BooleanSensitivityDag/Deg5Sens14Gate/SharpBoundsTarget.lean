import BooleanSensitivityDag.Specs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace BooleanSensitivityDag.Deg5Sens14Gate
open BooleanSensitivityDag.Specs

private theorem exponent_lt : Real.log 6 / Real.log 3 < (18 : ℝ) / 11 := by
  have h := Real.strictMonoOn_log (show 0 < (6 : ℝ)^(11 : ℕ) by norm_num)
    (show 0 < (3 : ℝ)^(18 : ℕ) by norm_num)
    (show (6 : ℝ)^(11 : ℕ) < (3 : ℝ)^(18 : ℕ) by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))).mpr
  linear_combination h / 11

private theorem five_pow_lt : (5 : ℝ) ^ (Real.log 6 / Real.log 3) < 14 := by
  refine (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) exponent_lt).trans ?_
  apply (Real.rpow_lt_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 11)).mp
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
  rw [show (18 / 11 : ℝ) * 11 = (18 : ℕ) by norm_num,
    show (11 : ℝ) = (11 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  norm_num

theorem deg5_sens14_gate_ok : Deg5Sens14GateSpec := by
  rintro ⟨n, f, hn, hf, hdeg, hdeg₅, hs⟩
  refine ⟨n, f, hn, hf, hdeg, ?_⟩
  have hexp : 0 ≤ Real.log 6 / Real.log 3 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  change (mobiusDegree n f : ℝ) ^ (Real.log 6 / Real.log 3) < (zeroSensitivity n f : ℝ)
  exact ((Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hdeg₅) hexp).trans_lt
    five_pow_lt).trans_le (by exact_mod_cast hs)

#print axioms deg5_sens14_gate_ok
end BooleanSensitivityDag.Deg5Sens14Gate
