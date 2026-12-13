import OdlyzkoDiscriminantsDag.Specs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

namespace OdlyzkoDiscriminantsDag.OdlyzkoConstantAboveFortyFourWitness

open Specs

private theorem gamma_lower : (0.568 : ℝ) < Real.eulerMascheroniConstant := by
  have hh : (4728 / 1000 : ℚ) < harmonic 63 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hh' : (4728 / 1000 : ℝ) < (harmonic 63 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hh
  have hγ := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 63
  rw [Real.eulerMascheroniSeq] at hγ
  have hpow : Real.log (63 + 1 : ℝ) = 6 * Real.log 2 := by
    rw [show (63 + 1 : ℝ) = 2 ^ (6 : ℕ) by norm_num, Real.log_pow]
    norm_num
  simp only [Nat.cast_ofNat] at hγ
  rw [hpow] at hγ
  linarith only [hh', hγ, Real.log_two_lt_d9]

theorem odlyzko_const_above_44_ok : OdlyzkoConstantAboveFortyFourWitnessSpec := by
  have he := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.568 by norm_num) 4
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ] at he
  norm_num at he
  have hA : (1.759 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
    (show (1.759 : ℝ) < Real.exp 0.568 by linarith only [he]).trans (Real.exp_lt_exp.mpr gamma_lower)
  unfold OdlyzkoConstantAboveFortyFourWitnessSpec
  calc
    (44 : ℝ) < (8 * 3.14) * 1.759 := by norm_num
    _ ≤ (8 * Real.pi) * Real.exp Real.eulerMascheroniConstant :=
      mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_gt_d2.le (by norm_num)) hA.le
        (by norm_num) (mul_nonneg (by norm_num) Real.pi_pos.le)

#print axioms odlyzko_const_above_44_ok

end OdlyzkoDiscriminantsDag.OdlyzkoConstantAboveFortyFourWitness
