/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sh/b63-shapley-3player-efficiency/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- 3-player Shapley value efficiency over all `3! = 6` permutations (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ v1 v2 v3 v12 v13 v23 v123 : ℝ, 0 ≤ v123 →
    let p1 := (2*v1 + (v12 - v2) + (v13 - v3) + 2*(v123 - v23)) / 6
    let p2 := (2*v2 + (v12 - v1) + (v23 - v3) + 2*(v123 - v13)) / 6
    let p3 := (2*v3 + (v13 - v1) + (v23 - v2) + 2*(v123 - v12)) / 6
    C * v123 ≤ p1 + p2 + p3

theorem target_bound : target_pred (1) := by
  intro v1 v2 v3 v12 v13 v23 v123 _
  dsimp only
  apply le_of_eq
  ring

#print axioms target_bound

end SharpBounds
