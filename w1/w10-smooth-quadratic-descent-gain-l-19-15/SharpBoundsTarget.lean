import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 10 Constant Specification (`w10-smooth-quadratic-descent-gain-l-19-15` — Optimization · Smooth Descent Conjugates):
    L-Smooth Quadratic Model Exact Dual Conjugate Constant 1/(2L) at L = 19/15.
    Exact Fenchel conjugate coefficient 1/(2L) = 15/38 of the L-smooth quadratic model ½L‖s‖₂² at L = 19/15, attained at the steepest-descent step s* = −(1/L)g. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (d : ℕ) (g s : Fin d → ℝ),
    -C * (∑ i : Fin d, (g i) ^ 2) ≤ (∑ i : Fin d, g i * s i) + ((19 : ℝ) / (30 : ℝ)) * (∑ i : Fin d, (s i) ^ 2)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (15/38 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro d g s
  have hterm (i : Fin d) : -(15/38 : ℝ) * (g i)^2 ≤ g i * s i + (19/30 : ℝ) * (s i)^2 := by
    have hs := mul_nonneg (by norm_num : (0 : ℝ) ≤ 19/30)
      (sq_nonneg (s i + (15/19 : ℝ) * g i))
    nlinarith only [hs]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simpa only [Finset.mul_sum, Finset.sum_add_distrib] using hsum

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (15/38 : ℝ) ≤ C := by
  have hw := h.2 1 (fun _ => (1 : ℝ)) (fun _ => (-(15/19) : ℝ))
  norm_num [Fin.sum_univ_one] at hw
  linarith only [hw]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant
