import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact 5th Catalan Number C₅ = C(10, 5) − C(10, 4) = 252 − 210 = 42 (`catalan-c5-exact-dyck-paths`):
    Exact fifth Catalan number C₅ = 42. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ ((Nat.choose 10 5 - Nat.choose 10 4 : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_prop (42 : ℝ) := by
  have h : Nat.choose 10 5 - Nat.choose 10 4 = 42 := by decide
  simp [target_prop, h]
end SharpBounds

#print axioms SharpBounds.target_bound
