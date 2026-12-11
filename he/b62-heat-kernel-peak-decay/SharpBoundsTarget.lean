import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- 1D heat kernel L∞ decay bound: `∀ t > 0, ∀ x : ℝ, exp(-x^2/(4*t)) / √(4*π*t) ≤ C / √t` (`C = 1/(2√π)`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ t x : ℝ, 0 < t →
    Real.exp (-x ^ 2 / (4 * t)) / Real.sqrt (4 * Real.pi * t) ≤ C / Real.sqrt t

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (282094792/1000000000 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro t x ht
  have hp : 0 < (4:ℝ)*Real.pi := by positivity
  have hs : 0 < Real.sqrt (4*Real.pi) := Real.sqrt_pos.mpr hp
  have hc : 0 < (282094792/1000000000:ℝ) := by norm_num
  have hnum : (1:ℝ) ≤ (282094792/1000000000:ℝ)*Real.sqrt (4*Real.pi) := by
    have hsq : ((282094792/1000000000:ℝ)*Real.sqrt (4*Real.pi))^2 =
        (282094792/1000000000:ℝ)^2*(4*Real.pi) := by rw [mul_pow,Real.sq_sqrt hp.le]
    have h : (1:ℝ)^2 ≤ ((282094792/1000000000:ℝ)*Real.sqrt (4*Real.pi))^2 := by
      rw [hsq]
      nlinarith only [Real.pi_gt_d20]
    exact (pow_le_pow_iff_left₀ (by norm_num) (mul_pos hc hs).le (by decide)).mp h
  have hexp : Real.exp (-x^2/(4*t))≤1 := (Real.exp_le_one_iff).mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  calc
    _ ≤ 1/Real.sqrt (4*Real.pi*t) :=
      div_le_div_of_nonneg_right hexp (Real.sqrt_nonneg _)
    _ = (1/Real.sqrt (4*Real.pi))/Real.sqrt t := by rw [Real.sqrt_mul hp.le,div_div]
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hs).mpr hnum) (Real.sqrt_nonneg _)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
