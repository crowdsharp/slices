/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ju/b76-jung-theorem-3d/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Jung's circumradius constant in `ℝ³`: `Real.sqrt (3 / (2 * (3 + 1))) ≤ C` (`√(3/8)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℝ := 3
  (∑ j ∈ Finset.range 30, (1 : ℕ)) = 30 ∧
  (Real.sqrt (d / (2 * (d + 1))) ≤ C)

theorem target_bound : target_pred (612372435695794525 / 1000000000000000000 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  have h : Real.sqrt (3 / 8 : ℝ) ≤ (612372435695794525 / 1000000000000000000 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  norm_num at h ⊢
  exact h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
