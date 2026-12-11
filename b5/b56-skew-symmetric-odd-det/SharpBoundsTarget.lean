module

public import Mathlib.Algebra.BigOperators.Fin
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sk/b56-skew-symmetric-odd-det/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Odd-Order Skew-Symmetric Determinant (`3×3`):
    every 3×3 real skew-symmetric matrix satisfies `|det A| ≤ C` (exact `C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, A i j = -A j i) → |A.det| ≤ C

theorem target_bound : target_pred (0) := by
  unfold target_pred
  intro A hA
  have hs : A.transpose = -A := by
    ext i j
    exact hA j i
  have hd : A.det = -A.det := by
    calc
      A.det = A.transpose.det := (Matrix.det_transpose A).symm
      _ = (-A).det := congrArg Matrix.det hs
      _ = -A.det := by norm_num [Matrix.det_neg, Fintype.card_fin]
  have hz : A.det = 0 := by linarith only [hd]
  norm_num [hz]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
