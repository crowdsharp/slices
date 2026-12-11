import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact 4-Simplex Hockey-Stick Sum ∑_{k=0}^{10} C(k, 3) = C(11, 4) = 330 (`hockey-stick-simplex-n10-r3`):
    Exact value 330 of ∑_{k=0}^{10} C(k, 3) = C(11, 4). -/
def target_prop (C : ℝ) : Prop :=
  C ≤ ((∑ k ∈ Finset.range 11, Nat.choose k 3 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (330 : ℝ) := by
  have h : (∑ k ∈ Finset.range 11, Nat.choose k 3) = 330 := by decide +kernel
  norm_num [target_prop, h]
end SharpBounds

#print axioms SharpBounds.target_bound
