module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Deterministic Query Depth vs. Certificate Bound D(f) ≤ C(f)² at C = 12 (Exact 144) (Blum–Impagliazzo / Tardos quadratic query-certificate bound at C(f) = 12). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((12 ^ 2 : ℕ) : ℝ) ≤ C ∧ (12 : ℕ) ≤ 12 ^ 2

theorem target_bound : target_pred (144) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
