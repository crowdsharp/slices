/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pl/b96-planar-max-edges-n20/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Planar Graph Edge Upper Bound on 20 Vertices ≤ C (Exact 54) (Euler's formula triangulation edge maximum for n = 20 vertices). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  3 ≤ 20 ∧ ((3 * 20 - 6 : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred 54 := by
  norm_num [target_pred]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
