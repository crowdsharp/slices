import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Number of Distinct 6-Bead Binary Necklaces Under Cyclic Rotation ((64 + 8 + 8 + 4)/6 = 14) (`polya-binary-6bead-necklace-count`):
    Exact Pólya–Burnside count (14) of 6-bead 2-color cyclic necklaces. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ (((∑ d ∈ (6 : ℕ).divisors, Nat.totient (6 / d) * (2 ^ d)) / 6 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (14 : ℝ) := by
  have h : ((∑ d ∈ (6 : ℕ).divisors, Nat.totient (6 / d) * 2 ^ d) / 6 : ℕ) = 14 := by decide +kernel
  norm_num [target_prop, h]
end SharpBounds

#print axioms SharpBounds.target_bound
