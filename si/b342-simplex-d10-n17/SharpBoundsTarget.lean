/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b342-simplex-d10-n17/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace SharpBounds

/-- 10-Simplex Figurate Number C(17+9, 10) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (17 + 9) 10) : ℝ))

theorem target_bound : target_pred 5311735 := by
  unfold target_pred
  rw [show Nat.choose ((17 : ℕ) + 9) 10 = 5311735 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_bound

end SharpBounds
