/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w1/w11-cauchy-secular-root-a1-1-a0-1056/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- @donor: quadratic-secular-root-envelope | Sharp absolute root bound from coefficient bounds and a secular radius.
-/
private theorem quadratic_root_le (a b r c₁ c₀ x : ℝ)
    (hba : a ≤ r) (hr : 0 < r) (hrad : r^2 = a*r+b)
    (h₁ : |c₁| ≤ a) (h₀ : |c₀| ≤ b) (hx : x^2+c₁*x+c₀ = 0) :
    |x| ≤ r := by
  have hsq : x^2 = |-(c₁*x + c₀)| := by
    rw [← show x^2 = -(c₁*x+c₀) by linarith, abs_of_nonneg (sq_nonneg x)]
  have hupper : |x|^2 ≤ a*|x|+b := calc
    |x|^2 = |-(c₁*x+c₀)| := (sq_abs x).trans hsq
    _ ≤ |c₁| * |x| + |c₀| := by
      rw [abs_neg, ← abs_mul]
      exact abs_add_le _ _
    _ ≤ a * |x| + b := add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg x)) h₀
  by_contra! h
  have hleft : 0 < |x|-r := sub_pos.mpr h
  have hright : 0 < |x|+r-a := by linarith
  have hp := mul_pos hleft hright
  nlinarith only [hp, hupper, hrad]

example (c₁ c₀ x : ℝ) (h₁ : |c₁| ≤ 3) (h₀ : |c₀| ≤ 10)
    (h : x^2+c₁*x+c₀ = 0) : |x| ≤ 5 :=
  quadratic_root_le 3 10 5 c₁ c₀ x (by norm_num) (by norm_num) (by norm_num) h₁ h₀ h
/- @end_donor -/


open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-cauchy-secular-root-a1-1-a0-1056` — Polynomial Algebra · Cauchy Secular Root Radii):
    Cauchy–Descartes Exact Secular Root Radius for |c₁| ≤ 1, |c₀| ≤ 1056 (R* = 33).
    A.-L. Cauchy's (1829) exact positive secular-equation root bound |x| ≤ 33 (solving R² − 1R − 1056 = 0), strictly tighter than Cauchy's coarse disk 1 + max(|c₁|,|c₀|) = 1057. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ c₁ c₀ x : ℝ,
    |c₁| ≤ (1 : ℝ) → |c₀| ≤ (1056 : ℝ) →
    x ^ 2 + c₁ * x + c₀ = 0 →
    |x| ≤ C

theorem target_bound : target_pred (33) := by
  refine ⟨by norm_num, ?_⟩
  intro c₁ c₀ x h₁ h₀ hx
  exact quadratic_root_le 1 1056 33 c₁ c₀ x
    (by norm_num) (by norm_num) (by norm_num) h₁ h₀ hx

end SharpBounds

#print axioms SharpBounds.target_bound
