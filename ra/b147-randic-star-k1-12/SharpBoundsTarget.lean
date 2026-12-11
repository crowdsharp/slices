/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ra/b147-randic-star-k1-12/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Randić Index of Star Graph R(K_{1,12}) (leaves n = 12). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.sqrt (12 : ℝ)

theorem target_bound : target_pred (3464101 / 1000000) := by
  unfold target_pred
  exact Real.le_sqrt_of_sq_le (by norm_num)

#print axioms target_bound

end SharpBounds
