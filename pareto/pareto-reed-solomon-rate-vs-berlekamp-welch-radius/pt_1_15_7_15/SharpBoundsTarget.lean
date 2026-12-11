import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Reed–Solomon Information Rate k / n vs. Berlekamp–Welch Unique-Decoding Fraction e / n (`pareto-reed-solomon-rate-vs-berlekamp-welch-radius`):
    2D code rate k/n vs. unique-decoding error fraction ⌊(n−k)/2⌋/n frontier for Reed–Solomon codes (3 ≤ n ≤ 15). -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧
  ∃ (n k : ℕ), 1 ≤ k ∧ k < n ∧ n ≤ 15 ∧
    x ≤ (k : ℝ) / (n : ℝ) ∧
    y ≤ (((n - k) / 2 : ℕ) : ℝ) / (n : ℝ)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
theorem target_point : pareto_pred (1/15) (7/15) := by
  refine ⟨by norm_num, by norm_num, 15, 1, by decide, by decide, le_rfl, ?_, ?_⟩ <;> norm_num
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
