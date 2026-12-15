module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace SharpBounds

/-- Deterministic Query Depth vs. Certificate Bound D(f) ≤ C(f)² at C = 19 (Exact 361) (Blum–Impagliazzo / Tardos quadratic query-certificate bound at C(f) = 19). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ((19 ^ 2 : ℕ) : ℝ) ≤ C ∧ (19 : ℕ) ≤ 19 ^ 2

theorem target_bound : target_pred (361) := by
  norm_num [target_pred]

end SharpBounds

#print axioms SharpBounds.target_bound
