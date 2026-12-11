module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ko/b55-kober-cos-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Sharp Cosine Quadratic Bound on `ℝ`:
    `1 - C x² ≤ cos x` (exact `C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, 1 - C * x ^ 2 ≤ Real.cos x

theorem target_bound : target_pred (1 / 2) := by
  unfold target_pred
  intro x
  linarith only [Real.one_sub_sq_div_two_le_cos (x:=x)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
