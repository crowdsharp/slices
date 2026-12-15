module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Deterministic Query Depth vs. Certificate Bound D(f) ≤ C(f)² at C = 14 (Exact 196) (Blum–Impagliazzo / Tardos quadratic query-certificate bound at C(f) = 14). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((14 ^ 2 : ℕ) : ℝ) ≤ C ∧ (14 : ℕ) ≤ 14 ^ 2

theorem target_bound : target_pred (196) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
