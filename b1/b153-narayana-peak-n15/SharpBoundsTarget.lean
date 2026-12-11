/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/na/b153-narayana-peak-n15/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Central Narayana Peak N(15, 8) (n = 15, k = 8). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 15 8 * Nat.choose 15 7) / 15 : ℕ) : ℝ)

theorem target_bound : target_pred 2760615 := by
  unfold target_pred
  have hcount : (Nat.choose 15 8 * Nat.choose 15 7) / 15 = 2760615 := by
    decide +kernel
  rw [hcount]
  norm_num

#print axioms target_bound

end SharpBounds
