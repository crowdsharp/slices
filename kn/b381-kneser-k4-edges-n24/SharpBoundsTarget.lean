/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kn/b381-kneser-k4-edges-n24/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic

namespace SharpBounds

/-- Kneser Graph KG(n, 4) Edge Count at n = 24 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose 24 4) : ℝ) * ((Nat.choose (24 - 4) 4) : ℝ) / 2)

theorem target_bound : target_pred 25741485 := by
  unfold target_pred
  rw [show Nat.choose 24 4 = 10626 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  rw [show Nat.choose (24 - 4) 4 = 4845 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_bound

end SharpBounds
