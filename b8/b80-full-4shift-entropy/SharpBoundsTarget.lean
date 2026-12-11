module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fu/b80-full-4shift-entropy/ (exclude .lake/) -/


namespace SharpBounds

/-- Topological entropy of the full 4-shift `Real.log 4 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let h : ℝ := Real.log 4
  (∑ j ∈ Finset.range 15, (1 : ℕ)) = 15 ∧
  (C ≤ h)

theorem target_bound : target_pred (138629 / 100000) := by
  dsimp only [target_pred]
  constructor
  · norm_num [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    linarith only [Real.log_two_gt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
