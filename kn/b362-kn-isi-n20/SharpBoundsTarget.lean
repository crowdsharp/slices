/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kn/b362-kn-isi-n20/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete Graph K_n Inverse Sum Indeg ISI(K_n) at n = 20 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((20 : ℝ) * (((20 : ℝ) - 1) ^ 2) / 4)

theorem target_bound : target_pred 1805 := by
  norm_num [target_pred]

#print axioms target_bound

end SharpBounds
