module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/do/b56-doubly-stochastic-l1-isometry/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Doubly Stochastic `ℓ_1` Contraction:
    `‖A x‖_1 ≤ C · ‖x‖_1` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
    (∀ i j, 0 ≤ A i j) →
    (∀ i, (∑ j : Fin n, A i j) = 1) →
    (∀ j, (∑ i : Fin n, A i j) = 1) →
    (∑ i : Fin n, |∑ j : Fin n, A i j * x j|) ≤ C * ∑ j : Fin n, |x j|

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n A x nn rows cols
  rw [one_mul]
  calc
    (∑ i : Fin n, |∑ j : Fin n, A i j * x j|) ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j * x j| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, ∑ i : Fin n, A i j * |x j| := by
      simp only [abs_mul, abs_of_nonneg (nn _ _)]
      exact Finset.sum_comm
    _ = ∑ j : Fin n, |x j| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, cols j, one_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
