import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Smallest Wieferich Prime p ≤ C Satisfying 2^{p − 1} ≡ 1 (mod p²) (`min{p prime : (2^(p - 1) - 1) mod p^2 = 0} <= C  (3511 -> sharp 1093, Meissner 1913)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ (2 ^ (p - 1) - 1) % (p ^ 2) = 0 ∧ (p : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1093 : ℝ) := by
  exact ⟨1093,by norm_num,by decide +kernel,le_rfl⟩
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
