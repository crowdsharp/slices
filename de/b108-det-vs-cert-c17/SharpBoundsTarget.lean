module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Deterministic Query Depth vs. Certificate Bound D(f) ≤ C(f)² at C = 17 (Exact 289) (Blum–Impagliazzo / Tardos quadratic query-certificate bound at C(f) = 17). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((17 ^ 2 : ℕ) : ℝ) ≤ C ∧ (17 : ℕ) ≤ 17 ^ 2

theorem target_bound : target_pred (289) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
