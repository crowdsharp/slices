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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b74-bernstein-x2-error/ (exclude .lake/) -/


namespace SharpBounds

/-- Sharp Bernstein uniform error numerator for `f(x) = x^2` on `[0, 1]`: `x * (1 - x) ≤ C` (`1/4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x * (1 - x) ≤ C

theorem target_bound : target_pred (1 / 4) := by
  intro x _ _
  nlinarith only [sq_nonneg (x-1/2)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
