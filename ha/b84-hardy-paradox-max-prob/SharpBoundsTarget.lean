/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ha/b84-hardy-paradox-max-prob/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Sqrt

namespace SharpBounds

/-- Hardy's paradox maximum quantum probability `(5 * Real.sqrt 5 - 11) / 2 ≥ C` (`≈ 0.09017`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℝ := (5 * Real.sqrt 5 - 11) / 2
  (∑ j ∈ Finset.range 10, (1 : ℕ)) = 10 ∧
  (C ≤ p)

theorem target_bound : target_pred (9016994374947424102293 / 100000000000000000000000) := by
  refine ⟨by simp, ?_⟩
  change (9016994374947424102293 / 100000000000000000000000 : ℝ) ≤ (5 * Real.sqrt 5 - 11) / 2
  have h := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 559016994374947424102293 / 250000000000000000000000)
    (by norm_num : (0 : ℝ) ≤ 5)).2 (by norm_num)
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
