/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b389-hamming-q5-t3-n21/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace SharpBounds

/-- 5-ary Radius-3 Hamming Ball V_5(21, 3) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (1 + (4 : ℝ) * (21 : ℝ) + ((4 : ℝ) ^ 2) * ((Nat.choose 21 2) : ℝ) + ((4 : ℝ) ^ 3) * ((Nat.choose 21 3) : ℝ))

theorem target_bound : target_pred 88565 := by
  unfold target_pred
  rw [show Nat.choose 21 2 = 210 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl,
    show Nat.choose 21 3 = 1330 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_bound

end SharpBounds
