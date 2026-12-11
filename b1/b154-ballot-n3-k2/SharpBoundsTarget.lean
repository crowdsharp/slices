/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ba/b154-ballot-n3-k2/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Catalan Ballot Number B(3, 2) (n = 3, k = 2). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((((3 - 2 + 1) * Nat.choose (3 + 2) 2) / (3 + 1) : ℕ) : ℝ)

theorem target_bound : target_pred 5 := by
  unfold target_pred
  have h : ((3 - 2 + 1) * Nat.choose (3 + 2) 2) / (3 + 1) =
      5 := by decide +kernel
  rw [h]
  norm_num

#print axioms target_bound

end SharpBounds
