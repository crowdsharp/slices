import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Necklace Length n vs. Pólya–Burnside Binary Cyclic Orbit Count N₂(n) (`pareto-polya-bead-length-vs-binary-cyclic-necklace-count`):
    2D bead count n ∈ {4, 5, 6} vs. exact Pólya–Burnside binary necklace count N₂(n). -/
def binaryNecklaces (n : ℕ) : ℕ :=
  (∑ r ∈ Finset.range n, 2 ^ Nat.gcd r n) / n

noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 6 ≤ y ∧
  ∃ n : ℕ, 4 ≤ n ∧ n ≤ 6 ∧
    (n : ℝ) ≤ x ∧ y ≤ (binaryNecklaces n : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (6) (14) := by
  refine ⟨by norm_num, by norm_num, 6, by omega, by omega, by norm_num, ?_⟩
  have h : binaryNecklaces 6 = 14 := by decide +kernel
  norm_num [h]
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
