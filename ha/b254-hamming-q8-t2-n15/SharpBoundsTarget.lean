/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/b254-hamming-q8-t2-n15/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace SharpBounds

/-- 8-ary Hamming Ball Volume V_8(15, 2) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (1 + (7 : ℝ) * (15 : ℝ) + ((7 : ℝ) ^ 2) * ((Nat.choose 15 2) : ℝ))

theorem target_bound : target_pred 5251 := by
  unfold target_pred
  rw [show Nat.choose 15 2 = 105 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_bound

end SharpBounds
