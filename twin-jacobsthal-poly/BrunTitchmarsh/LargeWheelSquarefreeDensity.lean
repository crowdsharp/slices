import BrunTitchmarsh.HalfMassPrimeRemoval
import BrunTitchmarsh.SquarefreeLinearScan

/-! Exact squarefree densities and coarse rational enclosures sufficient
for the all-real squarefree error coefficients. -/
namespace BrunTitchmarsh
open Finset

theorem squarefreeDensity_mul_new_prime {M p : ℕ} (hM : 0 < M) (hp : p.Prime)
    (hnew : ¬p ∣ M) :
    squarefreeDensity (M*p) = squarefreeDensity M * ((p : ℝ)/(p+1)) := by
  have hn : p ∉ M.primeFactors := fun h => hnew (Nat.dvd_of_mem_primeFactors h)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℝ)+1 ≠ 0 := by positivity
  rw [squarefreeDensity, primeFactors_mul_prime_insert hM hp, prod_insert hn, squarefreeDensity]
  field_simp
  ring

theorem squarefreeDensity_2310_exact : squarefreeDensity 2310 = 385/(192*Real.pi^2) := by
  have h := squarefreeDensity_mul_new_prime (by norm_num : 0 < (210 : ℕ))
    (by decide : Nat.Prime 11) (by decide : ¬11 ∣ 210)
  norm_num [squarefreeDensity_210] at h
  rw [h]
  ring

theorem squarefreeDensity_30030_exact : squarefreeDensity 30030 = 715/(384*Real.pi^2) := by
  have h := squarefreeDensity_mul_new_prime (by norm_num : 0 < (2310 : ℕ))
    (by decide : Nat.Prime 13) (by decide : ¬13 ∣ 2310)
  norm_num [squarefreeDensity_2310_exact] at h
  rw [h]
  ring

theorem squarefreeDensity_2310_bounds :
    (20317/100000 : ℝ) ≤ squarefreeDensity 2310 ∧ squarefreeDensity 2310 ≤ 20318/100000 := by
  rw [squarefreeDensity_2310_exact]
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 192*Real.pi^2)).mpr
    nlinarith [Real.pi_pos]
  · apply (div_le_iff₀ (by positivity : 0 < 192*Real.pi^2)).mpr
    nlinarith [Real.pi_pos]

theorem squarefreeDensity_30030_bounds :
    (18865/100000 : ℝ) ≤ squarefreeDensity 30030 ∧ squarefreeDensity 30030 ≤ 18866/100000 := by
  rw [squarefreeDensity_30030_exact]
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 384*Real.pi^2)).mpr
    nlinarith [Real.pi_pos]
  · apply (div_le_iff₀ (by positivity : 0 < 384*Real.pi^2)).mpr
    nlinarith [Real.pi_pos]

end BrunTitchmarsh
