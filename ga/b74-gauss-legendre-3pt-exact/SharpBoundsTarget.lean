/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b74-gauss-legendre-3pt-exact/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- 3-point Gauss–Legendre rule is identically exact on all degree-5 polynomials on `[-1, 1]` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a₀ a₁ a₂ a₃ a₄ a₅ : ℝ,
    let p := fun x : ℝ => a₀ + a₁*x + a₂*x^2 + a₃*x^3 + a₄*x^4 + a₅*x^5
    let r := Real.sqrt (3 / 5)
    |(5/9)*p (-r) + (8/9)*p 0 + (5/9)*p r - (2*a₀ + 2*a₂/3 + 2*a₄/5)| ≤ C

theorem target_bound : target_pred (0) := by
  intro a₀ a₁ a₂ a₃ a₄ a₅
  let r := Real.sqrt (3 / 5)
  let p : ℝ → ℝ := fun x => a₀ + a₁*x + a₂*x^2 + a₃*x^3 + a₄*x^4 + a₅*x^5
  change |(5/9)*p (-r) + (8/9)*p 0 + (5/9)*p r - (2*a₀ + 2*a₂/3 + 2*a₄/5)| ≤ 0
  have hr : r^2 = 3/5 := Real.sq_sqrt (by norm_num)
  have he : (5/9)*p (-r) + (8/9)*p 0 + (5/9)*p r - (2*a₀ + 2*a₂/3 + 2*a₄/5) = 0 := calc
    _ = (10/9)*a₂*r^2 + (10/9)*a₄*(r^2)^2 - 2*a₂/3 - 2*a₄/5 := by dsimp [p]; ring
    _ = 0 := by rw [hr]; ring
  rw [he, abs_zero]

#print axioms target_bound

end SharpBounds
