/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/na/b153-narayana-peak-n10/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Central Narayana Peak N(10, 5) (n = 10, k = 5). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 10 5 * Nat.choose 10 4) / 10 : ℕ) : ℝ)

theorem target_bound : target_pred 5292 := by
  unfold target_pred
  have hcount : (Nat.choose 10 5 * Nat.choose 10 4) / 10 = 5292 := by
    decide +kernel
  rw [hcount]
  norm_num

#print axioms target_bound

end SharpBounds
