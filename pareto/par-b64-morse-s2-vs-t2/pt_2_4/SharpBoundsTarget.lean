import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (c1 c2 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `par-b64-morse-s2-vs-t2`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Morse Critical Point Floor Frontier: S² c₁ vs. T² c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  (∀ a b c : ℕ, 1 ≤ a → 1 ≤ c → c1 ≤ ((a + b + c : ℕ) : ℝ)) ∧
  (∀ a b c : ℕ, 1 ≤ a → 2 ≤ b → 1 ≤ c → c2 ≤ ((a + b + c : ℕ) : ℝ))

theorem target_point : pareto_pred (2) (4) := by
  constructor
  · intro a b c ha hc
    exact_mod_cast (show 2 ≤ a + b + c by omega)
  · intro a b c ha hb hc
    exact_mod_cast (show 4 ≤ a + b + c by omega)

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
