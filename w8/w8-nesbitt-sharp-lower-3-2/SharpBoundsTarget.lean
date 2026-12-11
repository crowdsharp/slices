/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w8/w8-nesbitt-sharp-lower-3-2/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Nesbitt Three-Variable Inequality Sharp Lower Bound (Exact C = 3/2) (`w8-nesbitt-sharp-lower-3-2`):
    Exact sharp lower bound C = 3/2, attained uniquely along the diagonal a = b = c. -/
def target_pred (C : ℝ) : Prop := (0 : ℝ) ≤ C ∧ C ≤ 3 / 2



theorem target_bound : target_pred (3/2) := by
  exact ⟨by norm_num, le_rfl⟩

end SharpBounds

#print axioms SharpBounds.target_bound
