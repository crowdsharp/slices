/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mu/b337-multinom6-n17/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Central 6-Multinomial (6·17)!/(17!)^6 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (6 * 17)) : ℝ) / (((Nat.factorial 17) : ℝ) ^ 6))

theorem target_bound : target_pred 474803716065650257645132261362636743546031216257693468862573629302668000000 := by
  norm_num [target_pred, Nat.factorial]

#print axioms target_bound

end SharpBounds
