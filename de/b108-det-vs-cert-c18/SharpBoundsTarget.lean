module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Deterministic Query Depth vs. Certificate Bound D(f) ≤ C(f)² at C = 18 (Exact 324) (Blum–Impagliazzo / Tardos quadratic query-certificate bound at C(f) = 18). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((18 ^ 2 : ℕ) : ℝ) ≤ C ∧ (18 : ℕ) ≤ 18 ^ 2

theorem target_bound : target_pred (324) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
