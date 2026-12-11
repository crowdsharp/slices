import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Erdős #688 Shifted-Prime Covering Maximum on [1, 30] Using Primes 7 ≤ p ≤ 29: max |⋃_{p∈[7,29]} (a_p mod p)| ≥ C (`max_{a_p} |{1 <= m <= 30 : exists p in {7,11,13,17,19,23,29}, m == a_p (mod p)}| >= C  (14 -> sharp 18)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ a7 a11 a13 a17 a19 a23 a29 : ℕ, C ≤ ((((Finset.Icc 1 30).filter (fun m => m % 7 = a7 % 7 ∨ m % 11 = a11 % 11 ∨ m % 13 = a13 % 13 ∨ m % 17 = a17 % 17 ∨ m % 19 = a19 % 19 ∨ m % 23 = a23 % 23 ∨ m % 29 = a29 % 29)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (18 : ℝ) := by
  refine ⟨1, 2, 4, 3, 6, 5, 7, ?_⟩
  have hc : ((Finset.Icc 1 30).filter (fun m => m % 7 = 1 % 7 ∨ m % 11 = 2 % 11 ∨ m % 13 = 4 % 13 ∨ m % 17 = 3 % 17 ∨ m % 19 = 6 % 19 ∨ m % 23 = 5 % 23 ∨ m % 29 = 7 % 29)).card = 18 := by
    decide +kernel
  simp [hc]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
