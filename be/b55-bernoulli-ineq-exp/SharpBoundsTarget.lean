module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b55-bernoulli-ineq-exp/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Sharp Exponential Tangent Inequality:
    `1 + x ≤ exp(C x)` for all `x ≥ 0` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → 1 + x ≤ Real.exp (C * x)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro x _
  simpa only [one_mul, add_comm] using Real.add_one_le_exp x

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
