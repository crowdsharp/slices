import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Row-5 Squared Binomial Sum ∑_{k=0}⁵ C(5, k)² = C(10, 5) = 252 (`chu-vandermonde-central-binomial-n5`):
    Exact evaluation 252 of ∑_{k=0}⁵ C(5, k)² = C(10, 5). -/
def target_prop (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range 6, (Nat.choose 5 k) ^ 2 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (252 : ℝ) := by
  have h : (∑ k ∈ Finset.range 6, (Nat.choose 5 k)^2) = 252 := by decide +kernel
  norm_num [target_prop, h]
end SharpBounds

#print axioms SharpBounds.target_bound
