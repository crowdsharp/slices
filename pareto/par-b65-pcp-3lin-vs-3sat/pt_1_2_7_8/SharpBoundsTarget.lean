import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Håstad Optimal PCP Soundness Frontier: 3-LIN c₁ vs. 3-SAT c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  (∀ b : Bool, ((((Finset.univ : Finset (Bool × Bool × Bool)).filter (fun t => xor (xor t.1 t.2.1) t.2.2 = b)).card : ℝ) / 8) ≤ c1) ∧
  ((((Finset.univ : Finset (Bool × Bool × Bool)).filter (fun t => t.1 || t.2.1 || t.2.2)).card : ℝ) / 8 ≤ c2)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (1/2) (7/8) := by
  unfold pareto_pred
  constructor
  · intro b
    have h : ((Finset.univ : Finset (Bool × Bool × Bool)).filter
        (fun t => xor (xor t.1 t.2.1) t.2.2 = b)).card = 4 := by cases b <;> decide
    rw [h]
    norm_num
  · have h : ((Finset.univ : Finset (Bool × Bool × Bool)).filter
        (fun t => t.1 || t.2.1 || t.2.2)).card = 7 := by decide
    rw [h]
    norm_num

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
