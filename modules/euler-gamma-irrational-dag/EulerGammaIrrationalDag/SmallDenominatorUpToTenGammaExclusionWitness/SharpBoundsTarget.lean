import EulerGammaIrrationalDag.Specs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace EulerGammaIrrationalDag.SmallDenominatorUpToTenGammaExclusionWitness

private theorem harmonic32 : harmonic 32 = (586061125622639 / 144403552893600 : ℚ) := by
  rw [harmonic_succ 31, harmonic_succ 30, harmonic_succ 29, harmonic_succ 28, harmonic_succ 27, 
    harmonic_succ 26, harmonic_succ 25, harmonic_succ 24, harmonic_succ 23, harmonic_succ 22, 
    harmonic_succ 21, harmonic_succ 20, harmonic_succ 19, harmonic_succ 18, harmonic_succ 17, 
    harmonic_succ 16, harmonic_succ 15, harmonic_succ 14, harmonic_succ 13, harmonic_succ 12, 
    harmonic_succ 11, harmonic_succ 10, harmonic_succ 9, harmonic_succ 8, harmonic_succ 7, 
    harmonic_succ 6, harmonic_succ 5, harmonic_succ 4, harmonic_succ 3, harmonic_succ 2, 
    harmonic_succ 1, harmonic_succ 0, harmonic_zero]
  norm_num

private theorem harmonic64 : harmonic 64 = (623171679694215690971693339 / 131362987122535807501262400 : ℚ) := by
  rw [harmonic_succ 63, harmonic_succ 62, harmonic_succ 61, harmonic_succ 60, harmonic_succ 59, 
    harmonic_succ 58, harmonic_succ 57, harmonic_succ 56, harmonic_succ 55, harmonic_succ 54, 
    harmonic_succ 53, harmonic_succ 52, harmonic_succ 51, harmonic_succ 50, harmonic_succ 49, 
    harmonic_succ 48, harmonic_succ 47, harmonic_succ 46, harmonic_succ 45, harmonic_succ 44, 
    harmonic_succ 43, harmonic_succ 42, harmonic_succ 41, harmonic_succ 40, harmonic_succ 39, 
    harmonic_succ 38, harmonic_succ 37, harmonic_succ 36, harmonic_succ 35, harmonic_succ 34, 
    harmonic_succ 33, harmonic_succ 32, harmonic32]
  norm_num

private theorem harmonic96 : harmonic 96 = (3699322246041458103739317199996707235031 / 718766754945489455304472257065075294400 : ℚ) := by
  rw [harmonic_succ 95, harmonic_succ 94, harmonic_succ 93, harmonic_succ 92, harmonic_succ 91, 
    harmonic_succ 90, harmonic_succ 89, harmonic_succ 88, harmonic_succ 87, harmonic_succ 86, 
    harmonic_succ 85, harmonic_succ 84, harmonic_succ 83, harmonic_succ 82, harmonic_succ 81, 
    harmonic_succ 80, harmonic_succ 79, harmonic_succ 78, harmonic_succ 77, harmonic_succ 76, 
    harmonic_succ 75, harmonic_succ 74, harmonic_succ 73, harmonic_succ 72, harmonic_succ 71, 
    harmonic_succ 70, harmonic_succ 69, harmonic_succ 68, harmonic_succ 67, harmonic_succ 66, 
    harmonic_succ 65, harmonic_succ 64, harmonic64]
  norm_num

private theorem harmonic127 : harmonic 127 = (36224297430743310519741406921577722033292201622850612663 / 6676878045498705789701874602220118271269436344024536000 : ℚ) := by
  rw [harmonic_succ 126, harmonic_succ 125, harmonic_succ 124, harmonic_succ 123, harmonic_succ 122, 
    harmonic_succ 121, harmonic_succ 120, harmonic_succ 119, harmonic_succ 118, harmonic_succ 117, 
    harmonic_succ 116, harmonic_succ 115, harmonic_succ 114, harmonic_succ 113, harmonic_succ 112, 
    harmonic_succ 111, harmonic_succ 110, harmonic_succ 109, harmonic_succ 108, harmonic_succ 107, 
    harmonic_succ 106, harmonic_succ 105, harmonic_succ 104, harmonic_succ 103, harmonic_succ 102, 
    harmonic_succ 101, harmonic_succ 100, harmonic_succ 99, harmonic_succ 98, harmonic_succ 97, 
    harmonic_succ 96, harmonic96]
  norm_num

private theorem gamma_lower_farey : (4 / 7 : ℝ) < Real.eulerMascheroniConstant := by
  have hl := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 127
  rw [Real.eulerMascheroniSeq, harmonic127] at hl
  norm_num at hl
  have hlog : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    calc
      _ = Real.log ((2 : ℝ)^7) := by norm_num
      _ = _ := by rw [Real.log_pow]; norm_num
  rw [hlog] at hl
  have hu := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at hu
  linarith only [hl, hu]

private theorem gamma_upper_farey : Real.eulerMascheroniConstant < (3 / 5 : ℝ) := by
  have hlog : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    calc
      _ = Real.log ((2 : ℝ)^5) := by norm_num
      _ = _ := by rw [Real.log_pow]; norm_num
  have hs := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at hs
  have h32 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 32
  rw [Real.eulerMascheroniSeq', ite_eq_right (by decide), harmonic32] at h32
  norm_num at h32
  rw [hlog] at h32
  linarith only [hs, h32]

theorem gamma_small_denom10_ok : EulerGammaIrrationalDag.Specs.SmallDenominatorUpToTenGammaExclusionWitnessSpec := by
  intro p q hq h10 he
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hl : (4 / 7 : ℝ) < (p : ℝ) / (q : ℝ) := he ▸ gamma_lower_farey
  have hu : (p : ℝ) / (q : ℝ) < (3 / 5 : ℝ) := he ▸ gamma_upper_farey
  have hl' := (lt_div_iff₀ hqR).mp hl
  have hu' := (div_lt_iff₀ hqR).mp hu
  have hlow : (4 : ℤ) * (q : ℤ) < 7 * p := by
    exact_mod_cast (show (4 : ℝ) * (q : ℝ) < 7 * (p : ℝ) by linarith only [hl'])
  have hupp : 5 * p < 3 * (q : ℤ) := by
    exact_mod_cast (show (5 : ℝ) * (p : ℝ) < 3 * (q : ℝ) by linarith only [hu'])
  omega

end EulerGammaIrrationalDag.SmallDenominatorUpToTenGammaExclusionWitness
