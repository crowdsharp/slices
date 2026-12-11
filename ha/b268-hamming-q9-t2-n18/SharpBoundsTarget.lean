/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b268-hamming-q9-t2-n18/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace SharpBounds

/-- 9-ary Hamming Ball Volume V_9(18, 2) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (1 + (8 : ℝ) * (18 : ℝ) + ((8 : ℝ) ^ 2) * ((Nat.choose 18 2) : ℝ))

theorem target_bound : target_pred 9937 := by
  unfold target_pred
  rw [show Nat.choose 18 2 = 153 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_bound

end SharpBounds
