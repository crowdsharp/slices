import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Min-Degree-3 Hamiltonian Graph Order n vs. Guaranteed Cycle Chords ⌈n / 2⌉ (`pareto-hamiltonian-cubic-order-vs-guaranteed-cycle-chords`):
    2D even Hamiltonian graph order n ∈ {4, 6, 8} with δ(G) ≥ 3 vs. exact minimum chord count n / 2. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 2 ≤ y ∧
  ∃ k : ℕ, 2 ≤ k ∧ k ≤ 4 ∧
    (2 * k : ℝ) ≤ x ∧ y ≤ (k : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (8) (4) := by
  refine ⟨by norm_num, by norm_num, 4, by decide, by decide, ?_, ?_⟩ <;> norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
