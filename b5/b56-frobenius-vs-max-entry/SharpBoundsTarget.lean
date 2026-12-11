module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fr/b56-frobenius-vs-max-entry/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Frobenius vs. Max Entry:
    if `|A i j| ≤ M` for all `i, j`, then `‖A‖_F² ≤ C² · n² · M²` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (M : ℝ),
    0 ≤ M → (∀ i j, |A i j| ≤ M) →
    (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) ≤ C ^ 2 * ((n : ℝ) ^ 2) * M ^ 2

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro n A M hM hA
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, M ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      calc
        (A i j) ^ 2 = |A i j| ^ 2 := (sq_abs (A i j)).symm
        _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
