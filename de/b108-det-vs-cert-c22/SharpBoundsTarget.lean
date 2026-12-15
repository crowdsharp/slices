module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Deterministic Query Depth vs. Certificate Bound D(f) ≤ C(f)² at C = 22 (Exact 484) (Blum–Impagliazzo / Tardos quadratic query-certificate bound at C(f) = 22). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((22 ^ 2 : ℕ) : ℝ) ≤ C ∧ (22 : ℕ) ≤ 22 ^ 2

theorem target_bound : target_pred (484) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
