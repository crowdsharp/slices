import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace SharpBounds

/-- Varshamov–Tenengolts Code Size |VT₀(6)| (length n = 6). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∑ d ∈ Finset.filter (fun d => d % 2 = 1) (Nat.divisors (6 + 1)), Nat.totient d * 2 ^ ((6 + 1) / d)) / (2 * (6 + 1)) : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

private theorem exactCount :
    ((∑ d ∈ (Nat.divisors (6+1)).filter (fun d => d % 2 = 1),
      Nat.totient d * 2 ^ ((6+1) / d)) / (2 * (6+1)) : ℕ) = 10 := by
  decide +kernel

theorem target_bound : target_pred (10 : ℝ) := by
  change (10 : ℝ) ≤ _
  exact_mod_cast exactCount.ge

end SharpBounds

#print axioms SharpBounds.target_bound
