/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ju/b76-jung-theorem-2d/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Jung's circumradius constant in `ℝ²`: `Real.sqrt (2 / (2 * (2 + 1))) ≤ C` (`1/√3`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℝ := 2
  (∑ j ∈ Finset.range 29, (1 : ℕ)) = 29 ∧
  (Real.sqrt (d / (2 * (d + 1))) ≤ C)

theorem target_bound : target_pred (577350269189625765 / 1000000000000000000 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  have h : Real.sqrt (1 / 3 : ℝ) ≤ (577350269189625765 / 1000000000000000000 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  norm_num at h ⊢
  exact h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
