/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pp/b87-ppsz-3sat-1307/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Current world-record randomized 3-SAT base `1.306995 ≤ C` (HKZZ 2019). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let b : ℝ := 1306995 / 1000000
  (∑ j ∈ Finset.range 21, (1 : ℕ)) = 21 ∧
  (b ≤ C)

theorem target_bound : target_pred (261399/200000) := by
  refine ⟨by simp, ?_⟩
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
