/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sh/b82-sharpe-annualization-252/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Annualized Sharpe ratio scaling factor `Real.sqrt 252 ≥ C` (`≈ 15.8745`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℝ := 252
  (∑ j ∈ Finset.range 16, (1 : ℕ)) = 16 ∧
  (C ≤ Real.sqrt n)

theorem target_bound : target_pred (15874507866387543/1000000000000000) := by
  refine ⟨by simp, ?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 252)]
  norm_num

#print axioms target_bound

end SharpBounds
