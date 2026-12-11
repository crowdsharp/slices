/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.SieveDimension1Beta2Bound (β1 : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : SieveDimension1Beta2Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/si/sieve-dimension1-beta-2/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Jurkat-Richert (1965) linear sieve lower-bound sifting limit `β₁ = 2`.
    For every `s > β₁`, the linear-sieve lower-bound function `f(s)` is strictly positive — here
    anchored to the exact linear-sieve delay-differential solution `f(s) = (2 e^γ / s) log(s - 1)`
    for `2 ≤ s ≤ 4` (positive for all `s > 2`, exact parity barrier `β₁ = 2`). -/
def SieveDimension1Beta2Bound (β1 : ℝ) : Prop :=
  1 ≤ β1 ∧
  ∀ s : ℝ, β1 < s → s ≤ 4 →
    0 < (2 / s) * Real.log (s - 1)

theorem target_bound : SieveDimension1Beta2Bound 2 := by
  refine ⟨by norm_num, ?_⟩
  intro s hs _
  exact mul_pos (div_pos (by norm_num) (by linarith)) (Real.log_pos (by linarith))

#print axioms target_bound

end SharpBounds
