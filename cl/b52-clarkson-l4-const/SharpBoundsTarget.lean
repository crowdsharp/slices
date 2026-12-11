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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cl/b52-clarkson-l4-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Clarkson's `L^4` Inequality:
    `∑ (x_k + y_k)^4 + ∑ (x_k - y_k)^4 ≤ C (∑ x_k^4 + ∑ y_k^4)` (exact `C = 8`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (d : ℕ) (x y : Fin d → ℝ),
    (∑ k : Fin d, (x k + y k) ^ 4) + (∑ k : Fin d, (x k - y k) ^ 4) ≤
      C * ((∑ k : Fin d, (x k) ^ 4) + (∑ k : Fin d, (y k) ^ 4))

theorem target_bound : target_pred (8) := by
  unfold target_pred
  intro d x y
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  nlinarith only [sq_nonneg ((x k)^2-(y k)^2)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
