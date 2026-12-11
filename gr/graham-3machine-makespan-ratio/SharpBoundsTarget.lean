import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Graham3machineMakespanRatioBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Graham3machineMakespanRatioBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gr/graham-3machine-makespan-ratio/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Graham List-Scheduling 3-Machine Worst-Case Approximation Ratio (`graham-3machine-makespan-ratio`):
    Sharp worst-case makespan ratio 2 − 1/3 = 5/3 for Graham list scheduling on 3 machines. -/
def Graham3machineMakespanRatioBound (C : ℝ) : Prop :=
  ∀ (s_last p_last sum_other OPT : ℝ),
    0 ≤ s_last → 0 ≤ p_last → 0 ≤ sum_other → p_last ≤ OPT →
    sum_other + p_last ≤ 3 * OPT → 3 * s_last ≤ sum_other →
    s_last + p_last ≤ C * OPT

theorem target_bound : Graham3machineMakespanRatioBound (5/3) := by
  intro s p other opt _ _ _ hp hsum hstart
  linarith only [hp, hsum, hstart]

end SharpBounds

#print axioms SharpBounds.target_bound
