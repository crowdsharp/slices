module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Simproc.Divisors

@[expose] public section

namespace SharpBounds

/-- Ternary Necklace Count N₃(8) ≥ C (Exact 834) (Cyclic equivalence classes of length-8 ternary strings). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∑ d ∈ Nat.divisors 8, Nat.totient d * 3 ^ (8 / d)) / 8 : ℕ) : ℝ)

theorem target_bound : target_pred (834) := by
  have h1 : Nat.totient 1 = 1 := rfl
  have h2 : Nat.totient 2 = 1 := rfl
  have h4 : Nat.totient 4 = 2 := rfl
  have h8 : Nat.totient 8 = 4 := rfl
  simp only [target_pred, Nat.divisors_ofNat]
  norm_num [h1, h2, h4, h8, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

#print axioms SharpBounds.target_bound
