/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lo/b79-lovasz-theta-c5/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Lovász theta & Shannon capacity of `C₅`: `Real.sqrt 5 ≥ C` (`≈ 2.236068`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℝ := 5
  (∑ j ∈ Finset.range 22, (1 : ℕ)) = 22 ∧
  (C ≤ Real.sqrt n)

theorem target_bound : target_pred ((2236067977499789696 : ℝ)/10^18) := by
  refine ⟨by simp, ?_⟩
  apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
