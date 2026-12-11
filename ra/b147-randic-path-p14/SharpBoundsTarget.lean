/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ra/b147-randic-path-p14/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Randić Index of Path Graph R(P_14) (n = 14). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((14 - 3 : ℕ) : ℝ) / 2 + Real.sqrt 2

theorem target_bound : target_pred (172855339 / 25000000) := by
  unfold target_pred
  have h : (141421356 / 100000000 : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  norm_num only [Nat.reduceSub, Nat.cast_ofNat]
  linarith only [h]

#print axioms target_bound

end SharpBounds
