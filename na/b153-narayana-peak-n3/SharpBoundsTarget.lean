/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/na/b153-narayana-peak-n3/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Central Narayana Peak N(3, 2) (n = 3, k = 2). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 3 2 * Nat.choose 3 1) / 3 : ℕ) : ℝ)

theorem target_bound : target_pred 3 := by
  unfold target_pred
  have hcount : (Nat.choose 3 2 * Nat.choose 3 1) / 3 = 3 := by
    decide +kernel
  rw [hcount]
  norm_num

#print axioms target_bound

end SharpBounds
