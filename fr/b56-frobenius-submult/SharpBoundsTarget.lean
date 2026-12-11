module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fr/b56-frobenius-submult/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Frobenius Norm Submultiplicativity:
    `‖A B‖_F² ≤ C² · ‖A‖_F² · ‖B‖_F²` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    (∑ i : Fin n, ∑ j : Fin n, ((A * B) i j) ^ 2) ≤
      C ^ 2 * (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) * (∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro n A B
  simp only [one_pow, one_mul]
  calc
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
        (∑ k : Fin n, (A i k)^2) * (∑ k : Fin n, (B k j)^2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [Matrix.mul_apply]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
    _ = _ := by
      have hs : (∑ j : Fin n, ∑ k : Fin n, (B k j)^2) =
          ∑ k : Fin n, ∑ j : Fin n, (B k j)^2 := Finset.sum_comm
      rw [← hs, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
