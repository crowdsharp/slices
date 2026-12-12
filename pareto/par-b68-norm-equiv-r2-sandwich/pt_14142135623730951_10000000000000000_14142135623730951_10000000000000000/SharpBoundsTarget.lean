import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b68-norm-equiv-r2-sandwich`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: ℝ² Norm Equivalence Frontier: ||x||₂/||x||_∞ (c₁) vs. ||x||₁/||x||₂ (c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c1 ∧ 0 < c2 ∧ ∀ x1 x2 : ℝ,
    Real.sqrt (x1^2 + x2^2) ≤ c1 * max |x1| |x2| ∧
    |x1| + |x2| ≤ c2 * Real.sqrt (x1^2 + x2^2)

theorem target_point : pareto_pred (14142135623730951/10000000000000000) (14142135623730951/10000000000000000) := by
  let q : ℝ := 14142135623730951 / 10000000000000000
  have hq : 0<q := by norm_num [q]
  have hq2 : 2≤q^2 := by norm_num [q]
  refine ⟨hq,hq,?_⟩
  intro x y
  let s := Real.sqrt (x^2+y^2)
  let b := max |x| |y|
  have hs : 0≤s := Real.sqrt_nonneg _
  have hs2 : s^2=x^2+y^2 := Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))
  have hb : 0≤b := (abs_nonneg _).trans (le_max_left _ _)
  change s ≤ q*b ∧ |x|+|y| ≤ q*s
  constructor
  · apply le_of_sq_le_sq _ (mul_nonneg hq.le hb)
    have h1 : |x|^2 ≤ b^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_max_left |x| |y|)) (add_nonneg hb (abs_nonneg x))]
    have h2 : |y|^2 ≤ b^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_max_right |x| |y|)) (add_nonneg hb (abs_nonneg y))]
    rw [sq_abs] at h1 h2
    nlinarith [mul_nonneg (sub_nonneg.mpr hq2) (sq_nonneg b)]
  · apply le_of_sq_le_sq _ (mul_nonneg hq.le hs)
    have h := sq_nonneg (|x|-|y|)
    nlinarith [mul_nonneg (sub_nonneg.mpr hq2) (sq_nonneg s),sq_abs x,sq_abs y]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
