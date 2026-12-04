import BrunTitchmarsh.SmallWheelMassBounds

/-! Exact and rational squarefree densities for the smaller tabulated wheels. -/
namespace BrunTitchmarsh
set_option Elab.async false

theorem squarefreeDensity_one_exact : squarefreeDensity 1 = 6/Real.pi^2 := by
  simp [squarefreeDensity]

theorem squarefreeDensity_2_exact : squarefreeDensity 2 = 4/Real.pi^2 := by
  have h := squarefreeDensity_mul_new_prime (by norm_num : 0 < (1 : ℕ))
    (by decide : Nat.Prime 2) (by decide : ¬2 ∣ 1)
  norm_num [squarefreeDensity_one_exact] at h
  rw [h]
  ring

theorem squarefreeDensity_6_exact : squarefreeDensity 6 = 3/Real.pi^2 := by
  have h := squarefreeDensity_mul_new_prime (by norm_num : 0 < (2 : ℕ))
    (by decide : Nat.Prime 3) (by decide : ¬3 ∣ 2)
  norm_num [squarefreeDensity_2_exact] at h
  rw [h]

theorem squarefreeDensity_30_exact : squarefreeDensity 30 = 5/(2*Real.pi^2) := by
  have h := squarefreeDensity_mul_new_prime (by norm_num : 0 < (6 : ℕ))
    (by decide : Nat.Prime 5) (by decide : ¬5 ∣ 6)
  norm_num [squarefreeDensity_6_exact] at h
  rw [h]
  ring

theorem squarefreeDensity_2_bounds :
    (40528/100000 : ℝ) ≤ squarefreeDensity 2 ∧ squarefreeDensity 2 ≤ 40529/100000 := by
  rw [squarefreeDensity_2_exact]
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < Real.pi^2)).mpr
    nlinarith [Real.pi_pos]
  · apply (div_le_iff₀ (by positivity : 0 < Real.pi^2)).mpr
    nlinarith [Real.pi_pos]

theorem squarefreeDensity_6_bounds :
    (30396/100000 : ℝ) ≤ squarefreeDensity 6 ∧ squarefreeDensity 6 ≤ 30397/100000 := by
  rw [squarefreeDensity_6_exact]
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < Real.pi^2)).mpr
    nlinarith [Real.pi_pos]
  · apply (div_le_iff₀ (by positivity : 0 < Real.pi^2)).mpr
    nlinarith [Real.pi_pos]

theorem squarefreeDensity_30_bounds :
    (25330/100000 : ℝ) ≤ squarefreeDensity 30 ∧ squarefreeDensity 30 ≤ 25331/100000 := by
  rw [squarefreeDensity_30_exact]
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 2*Real.pi^2)).mpr
    nlinarith [Real.pi_pos]
  · apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi^2)).mpr
    nlinarith [Real.pi_pos]

end BrunTitchmarsh
