/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/do/b82-doubling-time-ln2/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Exact continuous doubling-time constant `Real.log 2 ≤ C` (`≈ 0.693147`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let x : ℝ := 2
  (∑ j ∈ Finset.range 18, (1 : ℕ)) = 18 ∧
  (Real.log x ≤ C)

theorem target_bound : target_pred (693147180559945311/1000000000000000000) := by
  refine ⟨by simp, ?_⟩
  have h := Real.log_div_le_sum_range_add (x:=1/3) (by norm_num) (by norm_num) 20
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

#print axioms target_bound

end SharpBounds
