module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ei/b72-eisenstein-norm-nonneg/ (exclude .lake/) -/


namespace SharpBounds

/-- Eisenstein norm positivity ratio: `C * (a^2 + b^2) ≤ a^2 - a*b + b^2` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℝ, C * (a ^ 2 + b ^ 2) ≤ a ^ 2 - a * b + b ^ 2

theorem target_bound : target_pred (1 / 2) := by
  intro a b
  nlinarith only [sq_nonneg (a-b)]

end SharpBounds

#print axioms SharpBounds.target_bound
