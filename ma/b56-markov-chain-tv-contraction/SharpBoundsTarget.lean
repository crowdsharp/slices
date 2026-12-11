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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b56-markov-chain-tv-contraction/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Markov Chain Total-Variation Contraction:
    for any row-stochastic `P`, `‖Pᵀ(p - q)‖_1 ≤ C · ‖p - q‖_1` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n → ℝ),
    (∀ i j, 0 ≤ P i j) → (∀ i, (∑ j : Fin n, P i j) = 1) →
    (∑ j : Fin n, |∑ i : Fin n, P i j * (p i - q i)|) ≤ C * ∑ i : Fin n, |p i - q i|

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n P p q nn rows
  rw [one_mul]
  calc
    (∑ j : Fin n, |∑ i : Fin n, P i j * (p i - q i)|) ≤ ∑ j : Fin n, ∑ i : Fin n, |P i j * (p i - q i)| :=
      Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, ∑ j : Fin n, P i j * |(p i - q i)| := by
      simp only [abs_mul, abs_of_nonneg (nn _ _)]
      exact Finset.sum_comm
    _ = ∑ i : Fin n, |(p i - q i)| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_mul, rows i, one_mul]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
