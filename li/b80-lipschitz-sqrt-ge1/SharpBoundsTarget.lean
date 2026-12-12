import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under li/b80-lipschitz-sqrt-ge1/ (exclude .lake/) -/


namespace SharpBounds

/-- Sharp Lipschitz constant of `Real.sqrt` on `[1, ∞)`: `|√x - √y| ≤ C * |x - y|` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → |Real.sqrt x - Real.sqrt y| ≤ C * |x - y|

theorem target_bound : target_pred (1/2) := by
  intro x y hx hy
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hu : 1 ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by norm_num) hx0).2
    simpa only [one_pow] using hx
  have hv : 1 ≤ Real.sqrt y := by
    apply (Real.le_sqrt (by norm_num) hy0).2
    simpa only [one_pow] using hy
  have hfac : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x-y := by
    calc
      _ = (Real.sqrt x)^2 - (Real.sqrt y)^2 := by ring
      _ = x-y := by rw [Real.sq_sqrt hx0,Real.sq_sqrt hy0]
  rw [← hfac,abs_mul,abs_of_nonneg (by linarith : 0 ≤ Real.sqrt x + Real.sqrt y)]
  nlinarith only [mul_nonneg (abs_nonneg (Real.sqrt x - Real.sqrt y))
    (show 0 ≤ Real.sqrt x + Real.sqrt y - 2 by linarith)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
