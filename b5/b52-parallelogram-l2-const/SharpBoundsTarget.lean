module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pa/b52-parallelogram-l2-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Jordan–von Neumann Parallelogram Constant in `ℝ^d`:
    `‖x+y‖² + ‖x-y‖² ≤ C (‖x‖² + ‖y‖²)` (exact `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (d : ℕ) (x y : Fin d → ℝ),
    (∑ k : Fin d, (x k + y k) ^ 2) + (∑ k : Fin d, (x k - y k) ^ 2) ≤
      C * ((∑ k : Fin d, (x k) ^ 2) + (∑ k : Fin d, (y k) ^ 2))

theorem target_bound : target_pred (2) := by
  unfold target_pred
  intro d x y
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  exact le_of_eq (by ring)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
