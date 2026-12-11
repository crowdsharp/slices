/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b74-gauss-legendre-2pt-exact/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- 2-point Gauss–Legendre rule at `±1/√3` is exact for all cubics on `[-1, 1]` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b c d : ℝ,
    let p := fun x : ℝ => a * x ^ 3 + b * x ^ 2 + c * x + d
    let r := 1 / Real.sqrt 3
    |(p (-r) + p r) - (2 * b / 3 + 2 * d)| ≤ C

theorem target_bound : target_pred (0) := by
  intro a b c d
  let r : ℝ := 1 / Real.sqrt 3
  let p : ℝ → ℝ := fun x => a*x^3 + b*x^2 + c*x + d
  have hr : r^2 = 1/3 := by
    rw [show r = 1 / Real.sqrt 3 from rfl, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  change |(p (-r) + p r) - (2*b/3 + 2*d)| ≤ 0
  have he : (p (-r) + p r) - (2*b/3 + 2*d) = 0 := calc
    _ = 2*b*r^2 - 2*b/3 := by dsimp [p]; ring
    _ = 0 := by rw [hr]; ring
  rw [he, abs_zero]

#print axioms target_bound

end SharpBounds
