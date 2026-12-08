module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/un/b72-unit-norm-golden/ (exclude .lake/) -/


namespace SharpBounds

/-- Norm of fundamental unit `φ = (1 + √5)/2` in `ℚ(√5)`: `|φ * φ' - (-1)| ≤ C` (`C = 0`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let r : ℝ := Real.sqrt 5
  (∑ j ∈ Finset.range 23, (1 : ℕ)) = 23 ∧
  (|((1 + r) / 2) * ((1 - r) / 2) - (-1)| ≤ C)

theorem target_bound : target_pred (0) := by
  dsimp only [target_pred]
  constructor
  · norm_num [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  · have h : Real.sqrt 5 ^ 2 = (5:ℝ) := Real.sq_sqrt (by norm_num)
    apply abs_le.mpr
    constructor <;> nlinarith only [h]

end SharpBounds

#print axioms SharpBounds.target_bound
