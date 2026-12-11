module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ar/b80-arnold-cat-map-entropy/ (exclude .lake/) -/


namespace SharpBounds

/-- Topological entropy of Arnold's cat map `Real.log ((3 + Real.sqrt 5) / 2) ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let h : ℝ := Real.log ((3 + Real.sqrt 5) / 2)
  (∑ j ∈ Finset.range 20, (1 : ℕ)) = 20 ∧
  (C ≤ h)

theorem target_bound : target_pred (48121 / 50000) := by
  dsimp only [target_pred]
  constructor
  · norm_num [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · have hs : (22360679 / 10000000 : ℝ) ≤ Real.sqrt 5 := by
      apply Real.le_sqrt_of_sq_le
      norm_num
    have harg : (52360679/20000000:ℝ) ≤ (3 + Real.sqrt 5) / 2 := by linarith only [hs]
    have hmon := Real.log_le_log (by norm_num : 0 < (52360679/20000000:ℝ)) harg
    have h := Real.sum_range_le_log_div (by norm_num : 0 ≤ (12360679/92360679:ℝ)) (by norm_num : (12360679/92360679:ℝ) < 1) 12
    rw [show (1 + (12360679/92360679:ℝ)) / (1 - (12360679/92360679:ℝ)) = (52360679/40000000:ℝ) by norm_num] at h
    norm_num [Finset.sum_range_succ] at h
    have hsplit : Real.log (52360679/20000000:ℝ) = Real.log 2 + Real.log (52360679/40000000:ℝ) := by
      rw [show (52360679/20000000:ℝ) = 2 * (52360679/40000000:ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    rw [hsplit] at hmon
    linarith only [hmon, h, Real.log_two_gt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
