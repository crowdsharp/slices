import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b62-euler-vs-ftcs-stability`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Explicit Euler vs. FTCS Heat Stability Interval Frontier (c₁, c₂) -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 ≤ c1 ∧ 0 ≤ c2 ∧
  (∀ z : ℝ, -c1 ≤ z → z ≤ 0 → |1 + z| ≤ 1) ∧
  (∀ r θ : ℝ, 0 ≤ r → r ≤ c2 → |1 - 2 * r * (1 - Real.cos θ)| ≤ 1)

theorem target_point : pareto_pred (2) (1/2) := by
  refine ⟨by norm_num,by norm_num,?_,?_⟩
  · intro z hz hz'
    exact abs_le.2 ⟨by linarith only [hz],by linarith only [hz']⟩
  · intro r θ hr hr'
    have hcos : 0 ≤ 1-Real.cos θ := sub_nonneg.2 (Real.cos_le_one _)
    have hmax : 2*r*(1-Real.cos θ) ≤ 2 := by
      calc
        _ ≤ (2*(1/2))*(1-Real.cos θ) :=
          mul_le_mul_of_nonneg_right (by linarith only [hr']) hcos
        _ ≤ _ := by linarith only [Real.neg_one_le_cos θ]
    have hmin : 0 ≤ 2*r*(1-Real.cos θ) :=
      mul_nonneg (mul_nonneg (by norm_num) hr) hcos
    exact abs_le.2 ⟨by linarith only [hmax],by linarith only [hmin]⟩

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
