import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Varshamov–Tenengolts Code Size |VT₀(22)| (length n = 22). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∑ d ∈ Finset.filter (fun d => d % 2 = 1) (Nat.divisors (22 + 1)), Nat.totient d * 2 ^ ((22 + 1) / d)) / (2 * (22 + 1)) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

private theorem exactCount :
    ((∑ d ∈ (Nat.divisors (22+1)).filter (fun d => d % 2 = 1),
      Nat.totient d * 2 ^ ((22+1) / d)) / (2 * (22+1)) : ℕ) = 182362 := by
  decide +kernel

theorem target_bound : target_pred (182362 : ℝ) := by
  change (182362 : ℝ) ≤ _
  exact_mod_cast exactCount.ge

end SharpBounds

#print axioms SharpBounds.target_bound
