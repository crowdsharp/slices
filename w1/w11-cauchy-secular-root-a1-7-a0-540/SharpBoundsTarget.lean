import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-cauchy-secular-root-a1-7-a0-540` — Polynomial Algebra · Cauchy Secular Root Radii):
    Cauchy–Descartes Exact Secular Root Radius for |c₁| ≤ 7, |c₀| ≤ 540 (R* = 27).
    A.-L. Cauchy's (1829) exact positive secular-equation root bound |x| ≤ 27 (solving R² − 7R − 540 = 0), strictly tighter than Cauchy's coarse disk 1 + max(|c₁|,|c₀|) = 541. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ c₁ c₀ x : ℝ,
    |c₁| ≤ (7 : ℝ) → |c₀| ≤ (540 : ℝ) →
    x ^ 2 + c₁ * x + c₀ = 0 →
    |x| ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (27) := by
  refine ⟨by norm_num, ?_⟩
  intro c₁ c₀ x hc₁ hc₀ hx
  have hx' : x^2 = -(c₁*x+c₀) := by linarith only [hx]
  have hmag : |x|^2 ≤ (7 : ℝ) * |x| + 540 := by
    calc
      _ = |x^2| := by rw [abs_pow]
      _ = |c₁*x+c₀| := by rw [hx', abs_neg]
      _ ≤ |c₁*x| + |c₀| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hc₁ (abs_nonneg _)) hc₀
  by_contra! hlarge
  have hprod := mul_pos (sub_pos.mpr hlarge)
    (show 0 < |x| + (20 : ℝ) by linarith only [abs_nonneg x])
  nlinarith only [hprod, hmag]

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (27 : ℝ) ≤ C := by
  have hh := h.2 (-7) (-540) 27 (by norm_num) (by norm_num) (by norm_num)
  norm_num at hh
  exact hh

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
