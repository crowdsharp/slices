import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring

namespace SharpBounds

/-- Shannon–Fano ceiling overhead bound: `(⌈x⌉ : ℝ) - x ≤ C` for all `x : ℝ` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : ℝ, (Int.ceil x : ℝ) - x ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro x
  have h := Int.ceil_lt_add_one x
  exact (sub_le_iff_le_add).mpr (by simpa [add_comm] using h.le)

end SharpBounds

#print axioms SharpBounds.target_bound
