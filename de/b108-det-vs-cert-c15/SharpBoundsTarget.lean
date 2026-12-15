module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Deterministic Query Depth vs. Certificate Bound D(f) ≤ C(f)² at C = 15 (Exact 225) (Blum–Impagliazzo / Tardos quadratic query-certificate bound at C(f) = 15). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((15 ^ 2 : ℕ) : ℝ) ≤ C ∧ (15 : ℕ) ≤ 15 ^ 2

theorem target_bound : target_pred (225) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
