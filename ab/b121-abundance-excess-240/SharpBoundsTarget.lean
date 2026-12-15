module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Simproc.Divisors

@[expose] public section

namespace SharpBounds

/-- Superabundant Excess σ(240) - 2·240 ≥ C (Exact 264) (Exact aliquot excess at superabundant checkpoint n = 240). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∑ d ∈ Nat.divisors 240, d) - 2 * 240 : ℕ) : ℝ)

theorem target_bound : target_pred (264) := by
  simp only [target_pred, Nat.divisors_ofNat]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

#print axioms SharpBounds.target_bound
