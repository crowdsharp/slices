/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b63-concave-utility-risk-aversion/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Risk aversion for log utility: `log((a + b)/2) - (log a + log b)/2 ≥ C` for all `a, b > 0` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b →
    C ≤ Real.log ((a + b) / 2) - (Real.log a + Real.log b) / 2

theorem target_bound : target_pred (0) := by
  intro a b ha hb
  let m := (a+b)/2
  have hm : 0 < m := by dsimp [m]; linarith
  have h₁ := Real.log_le_sub_one_of_pos (div_pos ha hm)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hb hm)
  rw [Real.log_div ha.ne' hm.ne'] at h₁
  rw [Real.log_div hb.ne' hm.ne'] at h₂
  have he : a/m+b/m=2 := by
    field_simp [hm.ne']
    dsimp [m]
    ring
  change 0 ≤ Real.log m - (Real.log a + Real.log b) / 2
  linarith only [h₁,h₂,he]

#print axioms target_bound

end SharpBounds
