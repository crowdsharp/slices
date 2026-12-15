module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Simproc.Divisors

@[expose] public section

namespace SharpBounds

/-- Superabundant Excess σ(720) - 2·720 ≥ C (Exact 978) (Exact aliquot excess at superabundant checkpoint n = 720). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((∑ d ∈ Nat.divisors 720, d) - 2 * 720 : ℕ) : ℝ)

theorem target_bound : target_pred (978) := by
  simp only [target_pred, Nat.divisors_ofNat]
  norm_num [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton]

end SharpBounds

#print axioms SharpBounds.target_bound
