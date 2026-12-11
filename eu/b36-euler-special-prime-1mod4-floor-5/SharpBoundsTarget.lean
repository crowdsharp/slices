import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Minimum Eligible Special Euler Prime p ≡ 1 (mod 4) for Odd Perfect Numbers: p ≥ C (`forall p prime, p % 4 = 1 -> p >= C  (sharp minimum p = 5)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p % 4 = 1 → C ≤ (p : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (5 : ℝ) := by
  intro p hp hm
  exact_mod_cast (show 5 ≤ p by have := hp.two_le; omega)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
