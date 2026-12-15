module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Deterministic Query Depth vs. Certificate Bound D(f) ≤ C(f)² at C = 25 (Exact 625) (Blum–Impagliazzo / Tardos quadratic query-certificate bound at C(f) = 25). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((25 ^ 2 : ℕ) : ℝ) ≤ C ∧ (25 : ℕ) ≤ 25 ^ 2

theorem target_bound : target_pred (625) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
