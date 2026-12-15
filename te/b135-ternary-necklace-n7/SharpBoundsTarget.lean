module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Simproc.Divisors

@[expose] public section

namespace SharpBounds

/-- Ternary Necklace Count N₃(7) ≥ C (Exact 315) (Cyclic equivalence classes of length-7 ternary strings). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∑ d ∈ Nat.divisors 7, Nat.totient d * 3 ^ (7 / d)) / 7 : ℕ) : ℝ)

theorem target_bound : target_pred (315) := by
  have h1 : Nat.totient 1 = 1 := rfl
  have h7 : Nat.totient 7 = 6 := rfl
  simp only [target_pred, Nat.divisors_ofNat]
  norm_num [h1, h7, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

#print axioms SharpBounds.target_bound
