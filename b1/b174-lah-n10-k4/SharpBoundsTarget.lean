/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/la/b174-lah-n10-k4/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Unsigned Lah Number L(10, 4) (n = 10, k = 4). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Nat.choose (10 - 1) (4 - 1) * (Nat.factorial 10 / Nat.factorial 4) : ℕ) : ℝ)

theorem target_bound : target_pred 12700800 := by
  unfold target_pred
  have h : Nat.choose (10 - 1) (4 - 1) * (Nat.factorial 10 / Nat.factorial 4) =
      12700800 := by decide +kernel
  rw [h]
  norm_num

#print axioms target_bound

end SharpBounds
