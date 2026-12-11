/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/jo/b380-johnson-k4-edges-n20/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace SharpBounds

/-- Johnson Graph J(n, 4) Edge Count at n = 20 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (2 * ((20 : ℝ) - 4) * ((Nat.choose 20 4) : ℝ))

theorem target_bound : target_pred 155040 := by
  unfold target_pred
  rw [show Nat.choose 20 4 = 4845 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_bound

end SharpBounds
