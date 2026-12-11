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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/3s/b78-3sat-random-expectation/ (exclude .lake/) -/


namespace SharpBounds

/-- First-moment random 3-SAT threshold `Real.log 2 / Real.log (8 / 7) ≥ C` (`≈ 5.19089`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let α : ℝ := Real.log 2 / Real.log (8 / 7)
  (∑ j ∈ Finset.range 11, (1 : ℕ)) = 11 ∧
  (C ≤ α)

theorem target_bound : target_pred (12977 / 2500) := by
  dsimp only [target_pred]
  constructor
  · norm_num [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · have h := Real.log_div_le_sum_range_add (show (0 : ℝ) ≤ 1 / 15 by norm_num)
      (by norm_num : (1 / 15 : ℝ) < 1) 8
    rw [show (1 + (1 / 15 : ℝ)) / (1 - 1 / 15) = 8 / 7 by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 8 / 7))).mpr
    linarith only [h, Real.log_two_gt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
