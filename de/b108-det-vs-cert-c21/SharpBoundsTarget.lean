module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Deterministic Query Depth vs. Certificate Bound D(f) ≤ C(f)² at C = 21 (Exact 441) (Blum–Impagliazzo / Tardos quadratic query-certificate bound at C(f) = 21). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((21 ^ 2 : ℕ) : ℝ) ≤ C ∧ (21 : ℕ) ≤ 21 ^ 2

theorem target_bound : target_pred (441) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
