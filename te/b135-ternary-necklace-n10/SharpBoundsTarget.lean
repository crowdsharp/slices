module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Simproc.Divisors

@[expose] public section

namespace SharpBounds

/-- Ternary Necklace Count N₃(10) ≥ C (Exact 5934) (Cyclic equivalence classes of length-10 ternary strings). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∑ d ∈ Nat.divisors 10, Nat.totient d * 3 ^ (10 / d)) / 10 : ℕ) : ℝ)

theorem target_bound : target_pred (5934) := by
  have h1 : Nat.totient 1 = 1 := rfl
  have h2 : Nat.totient 2 = 1 := rfl
  have h5 : Nat.totient 5 = 4 := rfl
  have h10 : Nat.totient 10 = 4 := rfl
  simp only [target_pred, Nat.divisors_ofNat]
  norm_num [h1, h2, h5, h10, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

#print axioms SharpBounds.target_bound
