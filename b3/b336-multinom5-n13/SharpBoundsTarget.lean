/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mu/b336-multinom5-n13/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Central 5-Multinomial (5·13)!/(13!)^5 -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.factorial (5 * 13)) : ℝ) / (((Nat.factorial 13) : ℝ) ^ 5))

theorem target_bound : target_pred 880904182555008823696060440775388083200000 := by
  norm_num [target_pred, Nat.factorial]

#print axioms target_bound

end SharpBounds
