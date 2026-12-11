/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kn/b251-kneser-k3-edges-n21/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace SharpBounds

/-- Kneser Graph KG(n, 3) Edge Count at n = 21 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 21 3) : ℝ) * ((Nat.choose (21 - 3) 3) : ℝ) / 2)

theorem target_bound : target_pred 542640 := by
  unfold target_pred
  rw [show Nat.choose 21 3 = 1330 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  rw [show Nat.choose (21 - 3) 3 = 816 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_bound

end SharpBounds
