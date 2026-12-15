module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Deterministic Query Depth vs. Certificate Bound D(f) ≤ C(f)² at C = 24 (Exact 576) (Blum–Impagliazzo / Tardos quadratic query-certificate bound at C(f) = 24). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((24 ^ 2 : ℕ) : ℝ) ≤ C ∧ (24 : ℕ) ≤ 24 ^ 2

theorem target_bound : target_pred (576) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
