/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mu/b337-multinom6-n9/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Central 6-Multinomial (6·9)!/(9!)^6 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (6 * 9)) : ℝ) / (((Nat.factorial 9) : ℝ) ^ 6))

theorem target_bound : target_pred 101097362223624462291180422369532000000 := by
  norm_num [target_pred, Nat.factorial]

#print axioms target_bound

end SharpBounds
