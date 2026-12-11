/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w6-geometric-series-partial-sum`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w6-geometric-series-partial-sum/ (exclude .lake/) -/

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Finite Geometric Series Identity ((1 − r) ∑_{k=0}^n r^k = 1 − r^{n+1} for All n ∈ ℕ, r ∈ ℝ) (`summit-w6-geometric-series-partial-sum`):
    The universal algebraic telescoping identity (1 − r) ∑_{k=0}^n r^k = 1 − r^{n+1}, yielding the sharp convergent ceiling ∑_{k=0}^n r^k < 1 / (1 − r) for all r ∈ [0, 1). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w6-geometric-series-partial-sum/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (r : ℝ), (1 - r) * (∑ k ∈ Finset.range (n + 1), r ^ k) = 1 - r ^ (n + 1)



theorem target_theorem : target_conjecture  := by
  intro n r
  rw [mul_comm]
  exact geom_sum_mul_neg r (n + 1)

end SharpBounds.Summits

#print axioms SharpBounds.Summits.target_theorem
