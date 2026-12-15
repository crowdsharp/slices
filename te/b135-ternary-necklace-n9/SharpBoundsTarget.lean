import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Simproc.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SharpBounds

/-- Ternary Necklace Count N₃(9) ≥ C (Exact 2195) (Cyclic equivalence classes of length-9 ternary strings). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∑ d ∈ Nat.divisors 9, Nat.totient d * 3 ^ (9 / d)) / 9 : ℕ) : ℝ)

theorem target_bound : target_pred (2195) := by
  have h1 : Nat.totient 1 = 1 := rfl
  have h3 : Nat.totient 3 = 2 := rfl
  have h9 : Nat.totient 9 = 6 := rfl
  simp only [target_pred, Nat.divisors_ofNat]
  norm_num [h1, h3, h9, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
