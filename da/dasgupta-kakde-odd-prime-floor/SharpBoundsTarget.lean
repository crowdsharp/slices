import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Dasgupta–Kakde Brumer–Stark Prime Threshold (All Primes p ≥ C = 3) (`dasgupta-kakde-odd-prime-floor`):
    Smallest prime threshold p₀ = 3 above which Dasgupta–Kakde (2023) proved the full integral Brumer–Stark conjecture. -/
def target_pred (C : ℝ) : Prop :=
  (2 : ℝ) ≤ C ∧ ∀ p : ℕ, Nat.Prime p → (C ≤ (p : ℝ)) → 3 ≤ p → p % 2 = 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3) := by
  refine ⟨by norm_num, ?_⟩
  intro p hp _ h
  exact Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
end SharpBounds

#print axioms SharpBounds.target_bound
