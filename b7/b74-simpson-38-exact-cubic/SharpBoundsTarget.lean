/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/b74-simpson-38-exact-cubic/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Simpson's 3/8 rule on `[-1, 1]` is exact for all cubics (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b c d : ℝ,
    let p := fun x : ℝ => a * x ^ 3 + b * x ^ 2 + c * x + d
    |(p (-1) + 3 * p (-1/3) + 3 * p (1/3) + p 1) / 4 - (2 * b / 3 + 2 * d)| ≤ C

theorem target_bound : target_pred (0) := by
  intro a b c d
  dsimp only
  rw [abs_le]
  constructor <;> ring_nf <;> norm_num

#print axioms target_bound

end SharpBounds
