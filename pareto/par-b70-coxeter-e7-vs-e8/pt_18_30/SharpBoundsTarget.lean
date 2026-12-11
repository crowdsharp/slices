import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Exceptional Coxeter Number Frontier: h(E₇) c₁ vs. h(E₈) c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  let coxeterH (roots rank : ℕ) : ℝ := (roots : ℝ) / (rank : ℝ); c1 ≤ coxeterH 126 7 ∧ c2 ≤ coxeterH 240 8 ∧ ∀ k : ℕ, 1 ≤ k → 0 < coxeterH k 1

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

theorem target_point : pareto_pred (18) (30) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro k hk
  simpa using (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk) : 0 < (k : ℝ))

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
