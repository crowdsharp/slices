/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under un/b76-unit-ball-vol-4d/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Pi.Bounds

namespace SharpBounds

/-- Volume of unit Euclidean 4-ball `Real.pi ^ 2 / 2 ≥ C` (`≈ 4.934802`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let k : ℕ := 2
  (∑ j ∈ Finset.range 19, (1 : ℕ)) = 19 ∧
  (C ≤ Real.pi ^ k / ((Nat.factorial k : ℕ) : ℝ))

theorem target_bound : target_pred (4934802200544679309 / 1000000000000000000 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  change (4934802200544679309 / 1000000000000000000 : ℝ) ≤ Real.pi ^ 2 / 2
  have h := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 3.14159265358979323846) Real.pi_gt_d20.le
  nlinarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
