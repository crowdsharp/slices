module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/do/b56-doubly-stochastic-l2-contraction/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Doubly Stochastic `ℓ_2` Contraction:
    for every doubly stochastic `A` and vector `x`, `‖A x‖_2² ≤ C · ‖x‖_2²` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
    (∀ i j, 0 ≤ A i j) →
    (∀ i, (∑ j : Fin n, A i j) = 1) →
    (∀ j, (∑ i : Fin n, A i j) = 1) →
    (∑ i : Fin n, (∑ j : Fin n, A i j * x j) ^ 2) ≤ C * ∑ j : Fin n, (x j) ^ 2

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n A x nn rows cols
  rw [one_mul]
  calc
    (∑ i : Fin n, (∑ j : Fin n, A i j * x j)^2) ≤
        ∑ i : Fin n, ∑ j : Fin n, A i j * (x j)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
        (r := fun j => A i j * x j) (f := A i) (g := fun j => A i j * (x j)^2)
        Finset.univ (fun j _ => nn i j)
        (fun j _ => mul_nonneg (nn i j) (sq_nonneg _)) (fun j _ => by ring_nf; rfl)
      rwa [rows i, one_mul] at h
    _ = ∑ j : Fin n, ∑ i : Fin n, A i j * (x j)^2 := Finset.sum_comm
    _ = ∑ j : Fin n, (x j)^2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, cols j, one_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
