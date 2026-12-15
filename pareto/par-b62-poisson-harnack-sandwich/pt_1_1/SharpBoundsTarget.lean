import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b62-poisson-harnack-sandwich`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Poisson Kernel Harnack Lower vs. Upper Frontier (c₁, c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c2 ∧ ∀ r θ : ℝ, 0 ≤ r → r < 1 →
    let P := (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)
    c1 * ((1 - r) / (1 + r)) ≤ P ∧ P ≤ c2 * ((1 + r) / (1 - r))

theorem target_point : pareto_pred (1) (1) := by
  constructor
  · norm_num
  · intro r θ hr hr1
    dsimp only
    simp only [one_mul]
    let D := 1 - 2 * r * Real.cos θ + r ^ 2
    change (1-r)/(1+r) ≤ (1-r^2)/D ∧ (1-r^2)/D ≤ (1+r)/(1-r)
    have hp : 0 < 1+r := by linarith only [hr]
    have hm : 0 < 1-r := sub_pos.mpr hr1
    have ht : 0 ≤ (2 : ℝ)*r := mul_nonneg (by norm_num) hr
    have hlower : (1-r)^2 ≤ D := by
      dsimp only [D]
      nlinarith only [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) ht]
    have hupper : D ≤ (1+r)^2 := by
      dsimp only [D]
      nlinarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) ht]
    have hd : 0 < D := (sq_pos_of_pos hm).trans_le hlower
    constructor
    · apply (div_le_div_iff₀ hp hd).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hupper hm.le]
    · apply (div_le_div_iff₀ hd hm).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hlower hp.le]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
