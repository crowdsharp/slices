import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Second Base-2 Wieferich Prime p₂ ≤ C Beyond 1,093 (Beeger 1922: 2^{3510} ≡ 1 mod 3511²) (`min{p > 1093 prime : 2^(p - 1) == 1 (mod p^2)} <= C  (5000 -> sharp 3511)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p ∈ Finset.Icc 1094 5000, Nat.Prime p ∧ (2 ^ (p - 1)) % (p ^ 2) = 1 ∧ ((p : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (3511 : ℝ) := by
  exact ⟨3511,by norm_num,by norm_num,by decide +kernel,le_rfl⟩
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
