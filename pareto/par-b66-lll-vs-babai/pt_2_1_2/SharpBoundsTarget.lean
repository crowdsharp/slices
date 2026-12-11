import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b66-lll-vs-babai`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Lattice Reduction Frontier: 2D LLL Factor c₁ vs. Babai Rounding c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c1 ∧
  (∀ mu b1 b2s : ℝ, 0 ≤ b1 → 0 ≤ b2s → |mu| ≤ (1 : ℝ)/2 → (3 : ℝ)/4 * b1 ≤ mu^2 * b1 + b2s → b1 ≤ c1 * b2s) ∧
  (∀ x : ℝ, ∃ k : ℤ, |x - (k : ℝ)| ≤ c2)

theorem target_point : pareto_pred (2) (1/2) := by
  refine ⟨by norm_num, ?_, fun x => ⟨round x, abs_sub_round x⟩⟩
  intro mu b1 b2 h1 _ hmu hred
  have hleft : |mu| ≤ |(1 / 2 : ℝ)| := by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact hmu
  have hsq : mu ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr hleft
  norm_num at hsq
  have hm := mul_le_mul_of_nonneg_right hsq h1
  linarith only [hm, hred]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
