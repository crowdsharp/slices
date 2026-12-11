module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lo/b58-log-rank-identity-n4/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for `4×4` Identity Matrix Full Rank (`C ≤ 4`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let A : Matrix (Fin 4) (Fin 4) ℝ := 1
  C ≤ (Matrix.rank A : ℝ)

theorem target_bound : target_pred (4) := by
  norm_num [target_pred, Matrix.rank_one, Fintype.card_fin]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
