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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/je/b63-jensen-convex-quad/ (exclude .lake/) -/


namespace SharpBounds

/-- Midpoint convexity of `x^2`: `((x + y) / 2)^2 ≤ C * ((x^2 + y^2) / 2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x y : ℝ, ((x + y) / 2) ^ 2 ≤ C * ((x ^ 2 + y ^ 2) / 2)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro x y
  nlinarith only [sq_nonneg (x - y)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
