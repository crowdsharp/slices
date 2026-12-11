module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tr/b56-trace-cauchy-schwarz/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Trace Cauchy–Schwarz:
    `(∑ i, ∑ j, A i j * B i j)² ≤ C² · ‖A‖_F² · ‖B‖_F²` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    (∑ i : Fin n, ∑ j : Fin n, A i j * B i j) ^ 2 ≤
      C ^ 2 * (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) * (∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro n A B
  simpa only [one_pow, one_mul, Fintype.sum_prod_type] using
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
       (fun p => A p.1 p.2) (fun p => B p.1 p.2))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
