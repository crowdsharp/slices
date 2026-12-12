import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Arithmetic progression doubling ratio `(2*k - 1) / k ≤ C` for all `k ≥ 1` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ k : ℕ, 1 ≤ k → (2 * (k : ℝ) - 1) / (k : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num,?_⟩
  intro k hk
  have kpos : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (by omega : k≠0)
  apply (div_le_iff₀ kpos).2
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
