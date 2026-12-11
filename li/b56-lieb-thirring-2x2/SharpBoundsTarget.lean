module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/li/b56-lieb-thirring-2x2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for 2×2 Lieb–Thirring Trace Inequality (`k = 2`):
    for 2×2 symmetric `A, B`, `tr((A B)²) ≤ C · tr(A² B²)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
    A 0 1 = A 1 0 → B 0 1 = B 1 0 →
    (∑ i : Fin 2, ((A * B) * (A * B)) i i) ≤ C * ∑ i : Fin 2, ((A * A) * (B * B)) i i

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro A B ha hb
  simp only [one_mul, Fin.sum_univ_two, Matrix.mul_apply]
  rw [← ha, ← hb]
  nlinarith only [sq_nonneg ((A 0 0 - A 1 1) * B 0 1 - (B 0 0 - B 1 1) * A 0 1)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
