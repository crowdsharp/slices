import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w10-chernoff-delta-vs-base`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Deviation δ vs. Multiplicative Chernoff Base -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1 ≤ x ∧ 0 < y ∧ ∃ k ∈ ({5, 10, 15} : Finset ℕ), ((k : ℝ) / 5) ≤ x ∧ Real.exp ((k : ℝ) / 5) / ((1 + (k : ℝ) / 5) ^ (1 + (k : ℝ) / 5)) ≤ y

theorem target_point : pareto_pred (1) (339785229/500000000) := by
  refine ⟨by norm_num,by norm_num,5,by decide,by norm_num,?_ ⟩
  rw [show ((5:ℕ):ℝ)/5=1 by norm_num,
    show (1+(1:ℝ))=((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hu := Real.exp_one_lt_d9
  norm_num
  linarith

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
