import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Künneth total Betti number of the `n`-torus `T^n`: `∑_{k=0}^n choose n k ≥ C * 2^n` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, C * ((2 : ℝ) ^ n) ≤ ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1) := by
  intro n
  rw [one_mul,←Nat.cast_sum]
  exact_mod_cast (Nat.sum_range_choose n).symm.le
end SharpBounds

#print axioms SharpBounds.target_bound
