import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Boolean Parity Input Width n vs. Exact Minimum CNF Clause Count 2^{n−1} (`pareto-parity-bit-width-vs-exact-cnf-clause-minimum`):
    2D parity bit-width n ∈ {2, 3, 4} vs. exact minimum CNF clause count 2^{n−1}. -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 2 ≤ y ∧
  ∃ n : ℕ, 2 ≤ n ∧ n ≤ 4 ∧
    (n : ℝ) ≤ x ∧ y ≤ ((2 ^ (n - 1) : ℕ) : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (4) (8) := by
  refine ⟨by norm_num,by norm_num,4,by decide,by decide,?_,?_⟩ <;> norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
