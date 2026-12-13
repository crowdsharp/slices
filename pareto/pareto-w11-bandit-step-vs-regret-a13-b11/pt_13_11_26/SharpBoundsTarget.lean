import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (v_cap reg_c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-w11-bandit-step-vs-regret-a13-b11`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier (`pareto-w11-bandit-step-vs-regret-a13-b11`): Learning-rate aggressiveness `eta` (minimize step size for stability)
    vs. total exploration-plus-variance regret bound `reg_c` (minimize regret) in `13/eta + 11 * eta ≤ reg_c`? -/
-- Monotone Pareto trade-off: variance budget `v_cap` (maximize tolerated variance) vs regret ceiling `reg_c` (minimize)!
def pareto_pred (v_cap reg_c : ℝ) : Prop :=
  0 < v_cap ∧ 0 < reg_c ∧ ∃ η : ℝ,
    0 < η ∧ ∀ v : ℝ, 0 ≤ v → v ≤ v_cap → ((13 : ℝ) / η + (11 : ℝ) * v * η) ≤ reg_c

theorem target_point : pareto_pred (13/11) (26) := by
  refine ⟨by norm_num, by norm_num, 1 / 1, by norm_num, ?_⟩
  intro v _ hv
  norm_num at hv ⊢
  linarith only [hv]

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
