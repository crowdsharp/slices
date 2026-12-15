import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Varshamov–Tenengolts Code Size |VT₀(7)| (length n = 7). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∑ d ∈ Finset.filter (fun d => d % 2 = 1) (Nat.divisors (7 + 1)), Nat.totient d * 2 ^ ((7 + 1) / d)) / (2 * (7 + 1)) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

private theorem exactCount :
    ((∑ d ∈ (Nat.divisors (7+1)).filter (fun d => d % 2 = 1),
      Nat.totient d * 2 ^ ((7+1) / d)) / (2 * (7+1)) : ℕ) = 16 := by
  decide +kernel

theorem target_bound : target_pred (16 : ℝ) := by
  change (16 : ℝ) ≤ _
  exact_mod_cast exactCount.ge

end SharpBounds

#print axioms SharpBounds.target_bound
