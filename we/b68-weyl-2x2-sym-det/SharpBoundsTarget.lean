import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under we/b68-weyl-2x2-sym-det/ (exclude .lake/) -/


namespace SharpBounds

/-- 2×2 symmetric eigenvalue product equals determinant (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b d : ℝ,
    let disc := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
    |((a + d + disc) / 2) * ((a + d - disc) / 2) - (a * d - b ^ 2)| ≤ C

theorem target_bound : target_pred (0) := by
  intro a b d
  dsimp only
  have hh := Real.sq_sqrt (show 0 ≤ (a - d) ^ 2 + 4 * b ^ 2 by positivity)
  have he : ((a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2) *
      ((a + d - Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2) = a * d - b ^ 2 := by
    nlinarith only [hh]
  rw [he, sub_self, abs_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
