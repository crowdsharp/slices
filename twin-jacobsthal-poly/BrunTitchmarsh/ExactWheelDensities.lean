import BrunTitchmarsh.WheelAsymptoticParameters

/-! Generated exact pi formulas, attached to the existing wheel definitions.
No decimal value is an input to these identities. -/
namespace BrunTitchmarsh

theorem normalizedUpsilonDensity_1_exact_pi :
    normalizedUpsilonDensity 1 = (15/1 : ℝ)/Real.pi^2 := by
  rw [normalizedUpsilonDensity_eq (by norm_num)]
  norm_num [inverseSquareEulerFactor]

theorem upsilonDensity_1_exact_pi :
    upsilonDensity 1 = (15/1 : ℝ)/Real.pi^2 := by
  have h := normalizedUpsilonDensity_1_exact_pi
  unfold normalizedUpsilonDensity at h
  rw [discrepancyTable_one.1] at h
  linear_combination (1/1 : ℝ)*h

theorem wheelAsymptoticB_1_exact_pi :
    wheelAsymptoticB 1 = (225/1 : ℝ)/Real.pi^4 := by
  rw [wheelAsymptoticB,discrepancyTable_one.2.2,normalizedUpsilonDensity_1_exact_pi]
  ring

theorem normalizedUpsilonDensity_2_exact_pi :
    normalizedUpsilonDensity 2 = (12/1 : ℝ)/Real.pi^2 := by
  rw [show (2 : ℕ) = 1*2 by norm_num,
    normalizedUpsilonDensity_mul_new_prime (by norm_num) (by decide) (by decide),
    normalizedUpsilonDensity_1_exact_pi]
  norm_num
  ring

theorem upsilonDensity_2_exact_pi :
    upsilonDensity 2 = (6/1 : ℝ)/Real.pi^2 := by
  have h := normalizedUpsilonDensity_2_exact_pi
  unfold normalizedUpsilonDensity at h
  rw [discrepancyTable_2.1] at h
  linear_combination (1/2 : ℝ)*h

theorem wheelAsymptoticB_2_exact_pi :
    wheelAsymptoticB 2 = (144/1 : ℝ)/Real.pi^4 := by
  rw [wheelAsymptoticB,discrepancyTable_2.2.2,normalizedUpsilonDensity_2_exact_pi]
  ring

theorem normalizedUpsilonDensity_6_exact_pi :
    normalizedUpsilonDensity 6 = (54/5 : ℝ)/Real.pi^2 := by
  rw [show (6 : ℕ) = 2*3 by norm_num,
    normalizedUpsilonDensity_mul_new_prime (by norm_num) (by decide) (by decide),
    normalizedUpsilonDensity_2_exact_pi]
  norm_num
  ring

theorem upsilonDensity_6_exact_pi :
    upsilonDensity 6 = (18/5 : ℝ)/Real.pi^2 := by
  have h := normalizedUpsilonDensity_6_exact_pi
  unfold normalizedUpsilonDensity at h
  rw [discrepancyTable_6.1] at h
  linear_combination (1/3 : ℝ)*h

theorem wheelAsymptoticB_6_exact_pi :
    wheelAsymptoticB 6 = (3888/25 : ℝ)/Real.pi^4 := by
  rw [wheelAsymptoticB,discrepancyTable_6.2.2,normalizedUpsilonDensity_6_exact_pi]
  ring

theorem normalizedUpsilonDensity_30_exact_pi :
    normalizedUpsilonDensity 30 = (135/13 : ℝ)/Real.pi^2 := by
  rw [show (30 : ℕ) = 6*5 by norm_num,
    normalizedUpsilonDensity_mul_new_prime (by norm_num) (by decide) (by decide),
    normalizedUpsilonDensity_6_exact_pi]
  norm_num
  ring

theorem upsilonDensity_30_exact_pi :
    upsilonDensity 30 = (36/13 : ℝ)/Real.pi^2 := by
  have h := normalizedUpsilonDensity_30_exact_pi
  unfold normalizedUpsilonDensity at h
  rw [discrepancyTable_30.1] at h
  linear_combination (4/15 : ℝ)*h

theorem wheelAsymptoticB_30_exact_pi :
    wheelAsymptoticB 30 = (34020/169 : ℝ)/Real.pi^4 := by
  rw [wheelAsymptoticB,discrepancyTable_30.2.2,normalizedUpsilonDensity_30_exact_pi]
  ring

theorem normalizedUpsilonDensity_210_exact_pi :
    normalizedUpsilonDensity 210 = (1323/130 : ℝ)/Real.pi^2 := by
  rw [show (210 : ℕ) = 30*7 by norm_num,
    normalizedUpsilonDensity_mul_new_prime (by norm_num) (by decide) (by decide),
    normalizedUpsilonDensity_30_exact_pi]
  norm_num
  ring

theorem upsilonDensity_210_exact_pi :
    upsilonDensity 210 = (756/325 : ℝ)/Real.pi^2 := by
  have h := normalizedUpsilonDensity_210_exact_pi
  unfold normalizedUpsilonDensity at h
  rw [discrepancyTable_210.1] at h
  linear_combination (8/35 : ℝ)*h

theorem wheelAsymptoticB_210_exact_pi :
    wheelAsymptoticB 210 = (13252491/42250 : ℝ)/Real.pi^4 := by
  rw [wheelAsymptoticB,discrepancyTable_210.2.2,normalizedUpsilonDensity_210_exact_pi]
  ring

theorem normalizedUpsilonDensity_2310_exact_pi :
    normalizedUpsilonDensity 2310 = (160083/15860 : ℝ)/Real.pi^2 := by
  rw [show (2310 : ℕ) = 210*11 by norm_num,
    normalizedUpsilonDensity_mul_new_prime (by norm_num) (by decide) (by decide),
    normalizedUpsilonDensity_210_exact_pi]
  norm_num
  ring

theorem upsilonDensity_2310_exact_pi :
    upsilonDensity 2310 = (8316/3965 : ℝ)/Real.pi^2 := by
  have h := normalizedUpsilonDensity_2310_exact_pi
  unfold normalizedUpsilonDensity at h
  rw [discrepancyTable_2310.1] at h
  linear_combination (16/77 : ℝ)*h

theorem wheelAsymptoticB_2310_exact_pi :
    wheelAsymptoticB 2310 = (32282818029/62884900 : ℝ)/Real.pi^4 := by
  rw [wheelAsymptoticB,discrepancyTable_2310.2.2,normalizedUpsilonDensity_2310_exact_pi]
  ring

theorem normalizedUpsilonDensity_30030_exact_pi :
    normalizedUpsilonDensity 30030 = (2081079/207400 : ℝ)/Real.pi^2 := by
  rw [show (30030 : ℕ) = 2310*13 by norm_num,
    normalizedUpsilonDensity_mul_new_prime (by norm_num) (by decide) (by decide),
    normalizedUpsilonDensity_2310_exact_pi]
  norm_num
  ring

theorem upsilonDensity_30030_exact_pi :
    upsilonDensity 30030 = (49896/25925 : ℝ)/Real.pi^2 := by
  have h := normalizedUpsilonDensity_30030_exact_pi
  unfold normalizedUpsilonDensity at h
  rw [discrepancyTable_30030.1] at h
  linear_combination (192/1001 : ℝ)*h

theorem wheelAsymptoticB_30030_exact_pi :
    wheelAsymptoticB 30030 = (15363626068791/21507380000 : ℝ)/Real.pi^4 := by
  rw [wheelAsymptoticB,discrepancyTable_30030.2.2,normalizedUpsilonDensity_30030_exact_pi]
  ring

end BrunTitchmarsh
