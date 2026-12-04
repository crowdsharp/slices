import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The extended domain in Proposition 4.4, with actual logarithms and real powers.
This does not assume or prove the explicit linear sieve itself. -/
namespace Oppermann

/-- The algebraic heart of the extension: the relevant ceiling is `k₁(1/2-α) ≤ 4`. -/
theorem affine_sieve_domain {k₁ k₂ α β : ℝ}
    (hk₁ : 0 < k₁) (hα : α < 1/2 - 1/k₂)
    (hcap : k₁ * (1/2 - α) ≤ 4)
    (hβlo : 1/k₁ ≤ β) (hβhi : β ≤ 1/k₂) :
    0 < k₁ * (1/2 - 1/k₂ - α) ∧
    k₁ * (1/2 - 1/k₂ - α) ≤ k₁ * (1/2 - α - β) ∧
    k₁ * (1/2 - α - β) ≤ 3 := by
  have hprod : k₁ * (1/k₁) = 1 := by field_simp
  have hlo := mul_le_mul_of_nonneg_left hβlo hk₁.le
  have hhi := mul_le_mul_of_nonneg_left hβhi hk₁.le
  refine ⟨mul_pos hk₁ (by linarith), ?_, ?_⟩ <;> nlinarith

/-- Revised equation (24), including the logarithm conversion, for every real `p` in `[z,y]`. -/
theorem logarithmic_sieve_domain {X p k₁ k₂ α : ℝ}
    (hX : 1 < X) (hk₁ : 0 < k₁)
    (hα : α < 1/2 - 1/k₂) (hcap : k₁ * (1/2 - α) ≤ 4)
    (hpLo : X ^ (1/k₁) ≤ p) (hpHi : p ≤ X ^ (1/k₂)) :
    0 < k₁ * (1/2 - 1/k₂ - α) ∧
    k₁ * (1/2 - 1/k₂ - α) ≤
      Real.log (X ^ (1/2 - α) / p) / Real.log (X ^ (1/k₁)) ∧
    Real.log (X ^ (1/2 - α) / p) / Real.log (X ^ (1/k₁)) ≤ 3 := by
  have hXpos : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos hX
  have hp : 0 < p := (Real.rpow_pos_of_pos hXpos _).trans_le hpLo
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hXpos (1/k₁)) hpLo
  have hh := Real.log_le_log hp hpHi
  rw [Real.log_rpow hXpos] at hl hh
  have hβlo : 1/k₁ ≤ Real.log p / Real.log X := (le_div_iff₀ hlog).2 hl
  have hβhi : Real.log p / Real.log X ≤ 1/k₂ := (div_le_iff₀ hlog).2 hh
  have heq : Real.log (X ^ (1/2 - α) / p) / Real.log (X ^ (1/k₁)) =
      k₁ * (1/2 - α - Real.log p / Real.log X) := by
    rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hXpos _)) hp.ne',
      Real.log_rpow hXpos, Real.log_rpow hXpos]
    field_simp
    ring
  rw [heq]
  exact affine_sieve_domain hk₁ hα hcap hβlo hβhi

/-- Window 1 violates the old `k₁ ≤ 8` cap but satisfies the needed domain. -/
theorem window1_domain :
    (8 : ℝ) < 87/10 ∧
    (8/125 : ℝ) < 1/2 - 1/(78/25) ∧
    (87/10 : ℝ) * (1/2 - 8/125) < 4 ∧
    (87/10 : ℝ) * (1/2 - 8/125) - 1 = 6983/2500 ∧
    (87/10 : ℝ) * (1/2 - 1/(78/25) - 8/125) = 16327/16250 ∧
    (1 : ℝ) < 16327/16250 ∧ (16327/16250 : ℝ) ≤ 2 := by norm_num

theorem window2_domain :
    (57/1000 : ℝ) < 1/2 - 1/(31/10) ∧
    (42/5 : ℝ) * (1/2 - 57/1000) < 4 ∧
    (42/5 : ℝ) * (1/2 - 57/1000) - 1 = 6803/2500 ∧
    (42/5 : ℝ) * (1/2 - 1/(31/10) - 57/1000) = 78393/77500 ∧
    (1 : ℝ) < 78393/77500 ∧ (78393/77500 : ℝ) ≤ 2 := by norm_num

/-- The exponent printed as -26/145 on manuscript page 12 must be -13/145. -/
theorem corrected_remainder_exponent :
    ((357/100 : ℝ) / (87/10) = 119/290) ∧
    ((119/290 : ℝ) - 1/2 = -(13/145)) ∧
    ((119/290 : ℝ) - 1/2 ≠ -(26/145)) := by norm_num

end Oppermann
