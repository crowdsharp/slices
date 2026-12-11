/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/la/b174-lah-n9-k3/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Unsigned Lah Number L(9, 3) (n = 9, k = 3). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Nat.choose (9 - 1) (3 - 1) * (Nat.factorial 9 / Nat.factorial 3) : ℕ) : ℝ)

theorem target_bound : target_pred 1693440 := by
  unfold target_pred
  have h : Nat.choose (9 - 1) (3 - 1) * (Nat.factorial 9 / Nat.factorial 3) =
      1693440 := by decide +kernel
  rw [h]
  norm_num

#print axioms target_bound

end SharpBounds
