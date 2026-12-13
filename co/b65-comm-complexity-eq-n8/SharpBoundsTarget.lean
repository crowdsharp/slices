import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SharpBounds

/-- Deterministic communication lower bound for 8-bit Equality: `256 ≤ 2^c → C ≤ c` (`C = 8`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ c : ℕ, 2 ^ 8 ≤ 2 ^ c → C ≤ (c : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (8 : ℝ) := by
  intro h hh
  suffices hn : 8 ≤ h by exact_mod_cast hn
  by_contra! ht
  have hsmall : h ≤ 7 := by omega
  have hpow : 2 ^ h ≤ (2 : ℕ) ^ 7 := Nat.pow_le_pow_right (by norm_num) hsmall
  norm_num at hpow hh
  omega

end SharpBounds

#print axioms SharpBounds.target_bound
