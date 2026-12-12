import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SharpBounds

/-- Binary search depth lower bound at `n = 1000`: `1000 ≤ 2^h - 1 → C ≤ h` (`C = 10`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ h : ℕ, 1000 ≤ 2 ^ h - 1 → C ≤ (h : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (10 : ℝ) := by
  intro h hh
  suffices hn : 10 ≤ h by exact_mod_cast hn
  by_contra! ht
  have hsmall : h ≤ 9 := by omega
  have hpow : 2 ^ h ≤ (2 : ℕ) ^ 9 := Nat.pow_le_pow_right (by norm_num) hsmall
  norm_num at hpow hh
  omega

end SharpBounds

#print axioms SharpBounds.target_bound
