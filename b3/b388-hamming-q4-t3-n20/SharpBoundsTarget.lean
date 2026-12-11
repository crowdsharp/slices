/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b388-hamming-q4-t3-n20/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace SharpBounds

/-- 4-ary Radius-3 Hamming Ball V_4(20, 3) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (1 + (3 : ℝ) * (20 : ℝ) + ((3 : ℝ) ^ 2) * ((Nat.choose 20 2) : ℝ) + ((3 : ℝ) ^ 3) * ((Nat.choose 20 3) : ℝ))

theorem target_bound : target_pred 32551 := by
  unfold target_pred
  rw [show Nat.choose 20 2 = 190 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl,
    show Nat.choose 20 3 = 1140 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_bound

end SharpBounds
