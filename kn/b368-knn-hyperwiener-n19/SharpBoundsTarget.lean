/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kn/b368-knn-hyperwiener-n19/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Complete Bipartite K_{n,n} Hyper-Wiener WW(K_{n,n}) at n = 19 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (4 * ((19 : ℝ) ^ 2) - 3 * (19 : ℝ))

theorem target_bound : target_pred 1387 := by
  norm_num [target_pred]

#print axioms target_bound

end SharpBounds
