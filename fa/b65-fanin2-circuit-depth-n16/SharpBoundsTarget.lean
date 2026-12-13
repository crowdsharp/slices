import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SharpBounds

/-- Fan-in-2 circuit depth lower bound for `16` inputs: `16 ≤ 2^d → C ≤ d` (`C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ d : ℕ, 16 ≤ 2 ^ d → C ≤ (d : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (4 : ℝ) := by
  intro h hh
  suffices hn : 4 ≤ h by exact_mod_cast hn
  by_contra! ht
  have hsmall : h ≤ 3 := by omega
  have hpow : 2 ^ h ≤ (2 : ℕ) ^ 3 := Nat.pow_le_pow_right (by norm_num) hsmall
  norm_num at hpow hh
  omega

end SharpBounds

#print axioms SharpBounds.target_bound
